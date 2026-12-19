/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Process.Filtration
public import MathlibExt.Probability.TotalVariationDistance
import MathlibExt.InformationTheory.MeasurePinsker
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Tactic

/-!
# Blackwell–Dubins merging of conditional laws

The distance is the supremum over events, half the total variation norm of a difference of
probability measures. We condition the identity map: the predictions concern the entire
outcome, not just the next coordinate. The exceptional set is independent of the event.
-/

noncomputable section
namespace ProbabilityTheory.BlackwellDubins
open MeasureTheory Filter Set Topology
open MathlibExt.Probability.TotalVariationDistance
open scoped ENNReal ProbabilityTheory

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [mE : MeasurableSpace E]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private abbrev d (Q P : Measure Ω) (ω : Ω) := (Q.rnDeriv P ω).toReal
private abbrev K (g : Ω → E) (P : Measure Ω) [IsProbabilityMeasure P] := condDistrib id g P
private abbrev distance (g : Ω → E) (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ω : Ω) := totalVariationDist (K g Q (g ω)) (K g P (g ω))

private lemma density (hQP : Q ≪ P) (g : Ω → E) (hg : Measurable g) :
    ∀ᵐ a ∂P.map g, ∀ᵐ y ∂K g P a,
    d Q P y = d (Q.map g) (P.map g) a * d (K g Q a) (K g P a) y := by
  -- The joint observation/outcome map `j` loses no information: its second projection is id.
  -- Since `Q = P.withDensity (dQ/dP)`, the image `Q.map j` has density `(dQ/dP) ∘ Prod.snd`
  -- against `P.map j`; no measurable embedding (hence no standard Borel `E`) is needed.
  let j (ω : Ω) := (g ω, ω)
  have hjm : Measurable j := hg.prodMk measurable_id
  have hcomp (μ : Measure Ω) [IsProbabilityMeasure μ] : (μ.map g) ⊗ₘ K g μ = μ.map j :=
    compProd_map_condDistrib hg.aemeasurable aemeasurable_id
  have hdm : Measurable fun p : E × Ω ↦ Q.rnDeriv P p.2 :=
    (Measure.measurable_rnDeriv Q P).comp measurable_snd
  have hwd : Q.map j = (P.map j).withDensity (fun p ↦ Q.rnDeriv P p.2) := by
    ext s hs
    rw [Measure.map_apply hjm hs, withDensity_apply _ hs, setLIntegral_map hs hdm hjm]
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq Q P hQP]
    rw [withDensity_apply _ (hjm hs)]
  have h := rnDeriv_measure_compProd (Q.map g) (P.map g) (K g Q) (K g P)
  have hmap : ∀ᵐ p ∂(P.map g) ⊗ₘ K g P,
      ((Q.map g) ⊗ₘ K g Q).rnDeriv ((P.map g) ⊗ₘ K g P) p = Q.rnDeriv P p.2 := by
    rw [hcomp, hcomp, hwd]; exact Measure.rnDeriv_withDensity _ hdm
  have h' := Measure.ae_ae_of_ae_compProd (p := fun p : E × Ω ↦ Q.rnDeriv P p.2 =
      (Q.map g).rnDeriv (P.map g) p.1 * (K g Q).rnDeriv (K g P) p.1 p.2)
    (hmap.and h |>.mono fun x hx ↦ hx.1.symm.trans hx.2)
  filter_upwards [h'] with a ha
  filter_upwards [ha, Kernel.rnDeriv_eq_rnDeriv_measure (κ := K g Q) (η := K g P) (a := a)]
    with y hy hr
  change Q.rnDeriv P y = (Q.map g).rnDeriv (P.map g) a * (K g Q).rnDeriv (K g P) a y at hy
  simp only [d, hy, hr, ENNReal.toReal_mul]

private lemma bayes (hQP : Q ≪ P) (g : Ω → E) (hg : Measurable g) :
    let z := P[d Q P | mE.comap g]
    ∀ᵐ ω ∂P, 2 * z ω * distance g P Q ω = P[fun y ↦ |d Q P y - z y| | mE.comap g] ω := by
  intro z
  let t := d (Q.map g) (P.map g)
  have ht : Measurable t := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hd : Measurable (d Q P) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have htz : (fun ω ↦ t (g ω)) =ᵐ[P] z := toReal_rnDeriv_map hQP hg
  have he : (fun y ↦ |d Q P y - z y|) =ᵐ[P] fun y ↦ |d Q P y - t (g y)| :=
    htz.mono fun y hy ↦ congrArg (fun r ↦ |d Q P y - r|) hy.symm
  have hi : Integrable (fun y ↦ |d Q P y - t (g y)|) P :=
    (Measure.integrable_toReal_rnDeriv.sub integrable_condExp).abs.congr he
  let F (p : E × Ω) := |d Q P p.2 - t p.1|
  have hf : StronglyMeasurable F :=
    ((hd.comp measurable_snd).sub (ht.comp measurable_fst)).norm.stronglyMeasurable
  have hcond := (condExp_congr_ae (m := mE.comap g) he).trans
    (condExp_prod_ae_eq_integral_condDistrib (f := F) hg (aemeasurable_id (μ := P)) hf hi)
  have hac : (Q.map g) ⊗ₘ K g Q ≪ (P.map g) ⊗ₘ K g P := by
    rw [compProd_map_condDistrib hg.aemeasurable aemeasurable_id,
      compProd_map_condDistrib hg.aemeasurable aemeasurable_id]
    exact hQP.map (hg.prodMk measurable_id)
  have hac' := Measure.ae_rnDeriv_ne_zero_imp_of_ae (P.map g) hac.kernel_of_compProd
  filter_upwards [htz, hcond, ae_of_ae_map hg.aemeasurable (density hQP g hg),
    ae_of_ae_map hg.aemeasurable hac'] with ω hz hω hh ha
  rw [← hz, hω]; change 2 * t (g ω) * totalVariationDist _ _ = ∫ y, |d Q P y - t (g ω)| ∂K g P (g ω)
  -- Use the multiplied form even where the marginal likelihood vanishes.
  by_cases hzero : t (g ω) = 0
  · rw [hzero]; simp only [mul_zero, zero_mul, sub_zero]
    apply Eq.symm; apply integral_eq_zero_of_ae; filter_upwards [hh] with y hy
    change d Q P y = t (g ω) * _ at hy; simp [hy, hzero]
  · have ha' := ha (fun h ↦ hzero (by simp [t, d, h]))
    rw [mul_right_comm,
      ← MathlibExt.InformationTheory.MeasurePinsker.tvDist_eq_two_mul_totalVariationDist,
      tvDist_eq_integral_abs_rnDeriv_of_ac ha', mul_comm, ← integral_const_mul]
    apply integral_congr_ae; filter_upwards [hh] with y hy
    change d Q P y = t (g ω) * _ at hy; rw [hy]
    change t (g ω)*|1 - d (K g Q (g ω)) (K g P (g ω)) y| = _
    rw [← abs_sub_comm (t (g ω))]
    nth_rw 1 [← abs_of_nonneg (show 0 ≤ t (g ω) from ENNReal.toReal_nonneg)]
    rw [← abs_mul]; congr 1; ring

private abbrev Z (f : Ω → ℝ) (P : Measure Ω) (m : MeasurableSpace Ω) := P[f | m]
private abbrev dev (f : Ω → ℝ) (P : Measure Ω) (m : MeasurableSpace Ω) :=
  condExp (m₀ := mΩ) m P (fun y ↦ |f y - condExp (m₀ := mΩ) m P f y|)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private lemma deviation_limit (ℱ : Filtration ℕ mΩ) (hgen : ⨆ n, ℱ n = mΩ)
    {f : Ω → ℝ} (hf : StronglyMeasurable f) (hI : Integrable f P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ dev f P (ℱ n) ω) atTop (𝓝 0) := by
  let z (k : ℕ) := Z f P (ℱ k)
  let e (k : ℕ) (ω : Ω) := |f ω - z k ω|
  have hz (k) : Integrable (z k) P := integrable_condExp
  have hi (k) : Integrable (e k) P := (hI.sub (hz k)).abs
  have hm (k) : StronglyMeasurable (e k) := (hf.sub (stronglyMeasurable_condExp.mono (ℱ.le k))).norm
  have hlim (k) := (hi k).tendsto_ae_condExp (ℱ := ℱ) (by rw [hgen]; exact hm k)
  have hlimz := hI.tendsto_ae_condExp (ℱ := ℱ) (by rw [hgen]; exact hf)
  -- Freeze an earlier density estimate. Both of the resulting errors have ordinary
  -- upward-martingale limits, so no maximal density or square integrability is needed.
  have hbound (k n : ℕ) : ∀ᵐ ω ∂P, k ≤ n → dev f P (ℱ n) ω ≤ P[e k | ℱ n] ω + |z n ω - z k ω| := by
    by_cases hkn : k ≤ n
    · let w (ω : Ω) := |z n ω - z k ω|
      have hw : Integrable w P := ((hz n).sub (hz k)).abs
      have hwm : StronglyMeasurable[ℱ n] w :=
        (show StronglyMeasurable[ℱ n] (z n) from stronglyMeasurable_condExp).sub
          ((show StronglyMeasurable[ℱ k] (z k) from stronglyMeasurable_condExp).mono
            (ℱ.mono hkn)) |>.norm
      have h₁ : e n ≤ᵐ[P] e k + w := ae_of_all _ fun y ↦ by
        dsimp [e, w]; rw [abs_sub_comm (z n y)]; exact abs_sub_le _ _ _
      have h₂ := condExp_mono (m := ℱ n) (hi n) ((hi k).add hw) h₁
      have h₃ := condExp_add (hi k) hw (ℱ n)
      rw [condExp_of_stronglyMeasurable (ℱ.le n) hwm hw] at h₃
      filter_upwards [h₂, h₃] with ω h₂ h₃ _; exact h₂.trans_eq h₃
    · exact ae_of_all _ fun _ h ↦ (hkn h).elim
  have hnon (n : ℕ) : 0 ≤ᵐ[P] dev f P (ℱ n) := condExp_nonneg (ae_of_all _ fun ω ↦ abs_nonneg _)
  filter_upwards [ae_all_iff.2 fun k ↦ ae_all_iff.2 (hbound k), ae_all_iff.2 hnon,
    ae_all_iff.2 hlim, hlimz] with ω hbound hnon hlim hlimz
  apply tendsto_order.2; constructor
  · exact fun b hb ↦ Eventually.of_forall fun n ↦ hb.trans_le (hnon n)
  · intro b hb
    have herr : Tendsto (fun n ↦ e n ω) atTop (𝓝 0) := by
      simpa only [e, sub_self, abs_zero] using ((tendsto_const_nhds (x := f ω)).sub hlimz).abs
    obtain ⟨k, hk⟩ := (herr.eventually_lt_const (half_pos hb)).exists
    have hh := (hlim k).add (hlimz.sub (tendsto_const_nhds (x := z k ω))).abs
    change Tendsto _ atTop (𝓝 (e k ω + e k ω)) at hh
    filter_upwards [eventually_ge_atTop k,
      hh.eventually_lt_const (by linarith : e k ω + e k ω < b)] with n hn hω
    exact (hbound k n hn).trans_lt hω

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private lemma zpos (hQP : Q ≪ P) (g : Ω → E) (hg : Measurable g) :
    ∀ᵐ ω ∂Q, 0 < Z (d Q P) P (mE.comap g) ω := by
  have ha := hQP.map hg
  filter_upwards [hQP.ae_le (toReal_rnDeriv_map hQP hg),
    ae_of_ae_map hg.aemeasurable (Measure.rnDeriv_pos ha),
    ae_of_ae_map hg.aemeasurable (ha.ae_le (Measure.rnDeriv_lt_top (Q.map g) (P.map g)))]
    with ω hz hp ht
  exact lt_of_lt_of_eq (ENNReal.toReal_pos hp.ne' ht.ne) hz

/-- **Posterior total variation as a conditional likelihood error.** Let $Q\ll P$ be laws
on a nonempty standard Borel space. For a measurable observation $G$ taking values in any
measurable space, put $L=dQ/dP$,
$Z=E_P[L\mid G]$, and let $D$ be the total variation distance (supremum over events) of
the two conditional laws of the full outcome given $G$. Then $2ZD=E_P[|L-Z|\mid G]$
$P$-almost surely and $2E_Q[D]=E_P[|L-Z|]$.

Sources:
- C. McDonald and S. Yüksel, [Lemma 4.8, p. 26](https://arxiv.org/pdf/1812.01772v5#page=26),
  give the conditional likelihood-ratio formula for their filtering model, with the total
  variation norm equal to twice the event-supremum distance used here.
- T. Sargent and J. Stachurski, [§35.3.2, (35.1) and the following display](https://python.quantecon.org/merging_of_opinions.html#connecting-conditional-measures-to-the-likelihood-ratio),
  give the ratio and expectation formulas for finite histories. Here the multiplied identity
  holds $P$-almost surely, including on $Z=0$, for a single measurable observation. -/
public theorem _root_.ProbabilityTheory.posterior_tv_likelihood_identity
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [mE : MeasurableSpace E] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (g : Ω → E) (hg : Measurable g) :
    let f (ω : Ω) := (Q.rnDeriv P ω).toReal
    let z := P[f | mE.comap g]
    let D (ω : Ω) := totalVariationDist (condDistrib id g Q (g ω)) (condDistrib id g P (g ω))
    (∀ᵐ ω ∂P, 2 * z ω * D ω = P[fun y ↦ |f y - z y| | mE.comap g] ω) ∧
      2 * (∫ ω, D ω ∂Q) = ∫ ω, |f ω - z ω| ∂P := by
  intro f z D
  let v := dev f P (mE.comap g)
  let u (ω : Ω) := v ω / (2 * z ω)
  have hvm : StronglyMeasurable[mE.comap g] v := stronglyMeasurable_condExp
  have hzm : StronglyMeasurable[mE.comap g] z := stronglyMeasurable_condExp
  have hub : StronglyMeasurable[mE.comap g] u :=
    (hvm.measurable.div (hzm.measurable.const_mul (2 : ℝ))).stronglyMeasurable
  have hu := hub.mono hg.comap_le
  have h := bayes hQP g hg
  change ∀ᵐ ω ∂P, 2 * z ω * D ω = v ω at h
  refine ⟨h, ?_⟩
  have heu : ∀ᵐ ω ∂Q, u ω = D ω := by
    filter_upwards [hQP.ae_le h, zpos hQP g hg] with ω he hz
    change 0 < z ω at hz; dsimp only [u]; rw [← he]; field_simp [hz.ne']
  have hbound : ∀ᵐ ω ∂P, ‖u ω‖ ≤ 1 := by
    filter_upwards [h] with ω he
    by_cases hz : z ω = 0
    · simp [u, hz]
    · have hh : u ω = D ω := by dsimp only [u]; rw [← he]; field_simp
      rw [hh, Real.norm_eq_abs, abs_of_nonneg totalVariationDist_nonneg]
      exact totalVariationDist_le_one
  have hfi : Integrable f P := Measure.integrable_toReal_rnDeriv
  have hui : Integrable (u * f) P := hfi.bdd_mul hu.aestronglyMeasurable hbound
  have hweight := condExp_mul_of_stronglyMeasurable_left hub hui hfi
  have hew : ∀ᵐ ω ∂P, 2 * (u * z) ω = v ω := by
    filter_upwards [h] with ω he; dsimp [u]; rw [← he]
    by_cases hz : z ω = 0 <;> simp [hz]; field_simp
  calc 2 * (∫ ω, D ω ∂Q) = 2 * (∫ ω, u ω ∂Q) := by rw [integral_congr_ae heu]
       _ = 2 * (∫ ω, (u * f) ω ∂P) := by
         rw [← integral_toReal_rnDeriv_mul hQP]; congr 1
         apply integral_congr_ae; exact ae_of_all _ fun ω ↦ mul_comm ..
       _ = 2 * (∫ ω, (u * z) ω ∂P) := by
         rw [← integral_condExp hg.comap_le (f := u * f), integral_congr_ae hweight]
       _ = ∫ ω, v ω ∂P := by rw [← integral_const_mul, integral_congr_ae hew]
       _ = _ := integral_condExp hg.comap_le

section Sequence
variable {S : Type*} [mS : MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
private abbrev H (n : ℕ) := Preorder.restrictLe (π := fun _ : ℕ ↦ S) n
private abbrev Filt (S : Type*) [MeasurableSpace S] := Filtration.piLE (X := fun _ : ℕ ↦ S)
omit [StandardBorelSpace S] [Nonempty S] in
private lemma generates : ⨆ n, Filt S n = MeasurableSpace.pi := by
  apply le_antisymm (iSup_le (Filt S).le)
  change (⨆ i : ℕ, mS.comap (Function.eval i)) ≤ _
  refine iSup_le fun i ↦ le_iSup_of_le i ?_
  exact MeasurableSpace.comap_le_comap_pi
    (g := fun j : Set.Iic i ↦ (Function.eval j.val : (ℕ → S) → S)) ⟨i, Set.mem_Iic.2 le_rfl⟩

variable (p q : Measure (ℕ → S)) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
private lemma forward (hac : q ≪ p) :
    ∀ᵐ ω ∂q, Tendsto (fun n ↦ distance (H n) p q ω) atTop (𝓝 0) := by
  let f := d q p
  have hf : StronglyMeasurable f :=
    (Measure.measurable_rnDeriv q p).ennreal_toReal.stronglyMeasurable
  have hi : Integrable f p := Measure.integrable_toReal_rnDeriv
  have hdev := deviation_limit (Filt S) generates hf hi
  have hz := hi.tendsto_ae_condExp (ℱ := Filt S) (by rw [generates]; exact hf)
  filter_upwards [hac.ae_le hdev, hac.ae_le hz, Measure.rnDeriv_pos hac,
    hac.ae_le (Measure.rnDeriv_lt_top q p),
    ae_all_iff.2 (fun n ↦ hac.ae_le (bayes hac (H n) (Preorder.measurable_restrictLe n)))]
      with ω hd hz hp hfin he
  have hfp : 0 < f ω := ENNReal.toReal_pos hp.ne' hfin.ne
  have hh := hd.div ((tendsto_const_nhds (x := (2 : ℝ))).mul hz) (mul_pos (by norm_num) hfp).ne'
  rw [zero_div] at hh
  apply hh.congr'; filter_upwards [hz.eventually (eventually_gt_nhds hfp)] with n hn
  have h := he n
  change 2 * Z f p (Filt S n) ω * distance (H n) p q ω = dev f p (Filt S n) ω at h
  change dev f p (Filt S n) ω / (2 * Z f p (Filt S n) ω) = _; rw [← h]; field_simp [hn.ne']

omit [IsProbabilityMeasure q] in
private lemma obs_null {A : Set (ℕ → S)} (hA : MeasurableSet A) (hp : p A = 0)
    (n : ℕ) (hl : q.map (H n) ≪ p.map (H n)) :
    ∀ᵐ ω ∂q, (K (H n) p (H n ω)).real A = 0 := by
  have hh := condDistrib_ae_eq_condExp (μ := p) (Preorder.measurable_restrictLe n) measurable_id hA
  have he : A.indicator (1 : (ℕ → S) → ℝ) =ᵐ[p] 0 :=
    (measure_eq_zero_iff_ae_notMem.1 hp).mono fun ω hω ↦ Set.indicator_of_notMem hω _
  have hz := condExp_congr_ae (m := Filt S n) he
  rw [condExp_zero] at hz
  have hnull : ∀ᵐ ω ∂p, (K (H n) p (H n ω)).real A = 0 := hh.trans hz
  have hm : MeasurableSet {x | (K (H n) p x).real A = 0} :=
    ((Kernel.measurable_coe _ hA).ennreal_toReal) (measurableSet_singleton 0)
  have hmH := (Preorder.measurable_restrictLe (X := fun _ : ℕ ↦ S) n).aemeasurable (μ := p)
  exact ae_of_ae_map (Preorder.measurable_restrictLe n).aemeasurable
    (hl.ae_le ((ae_map_iff hmH hm).2 hnull))

private lemma reverse (hl : ∀ n, q.map (H n) ≪ p.map (H n))
    (hmerge : ∀ᵐ ω ∂q, Tendsto (fun n ↦ distance (H n) p q ω) atTop (𝓝 0)) : q ≪ p := by
  apply Measure.AbsolutelyContinuous.mk; intro A hA hp
  let a := A.indicator (1 : (ℕ → S) → ℝ)
  have ha : StronglyMeasurable a := stronglyMeasurable_const.indicator hA
  have hi : Integrable a q := (integrable_const (1 : ℝ)).indicator hA
  have hh := hi.tendsto_ae_condExp (ℱ := Filt S) (by rw [generates]; exact ha)
  have he (n) : (fun ω ↦ (K (H n) q (H n ω)).real A) =ᵐ[q] q[a | Filt S n] :=
    condDistrib_ae_eq_condExp (Preorder.measurable_restrictLe n) measurable_id hA
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_all_iff.2 (fun n ↦ obs_null p q hA hp n (hl n)), ae_all_iff.2 he, hh, hmerge]
    with ω hz he hlim hd
  -- A null event for p is conditionally null on q-typical histories by local domination.
  -- Merging then forces its q-conditional probabilities to tend to zero as well.
  have hb (n : ℕ) : (K (H n) q (H n ω)).real A ≤ distance (H n) p q ω := by
    let Q := K (H n) q (H n ω); let P := K (H n) p (H n ω)
    have h : |Q.real A - P.real A| ≤ totalVariationDist Q P := by
      exact MathlibExt.InformationTheory.MeasurePinsker.abs_sub_le_totalVariationDist hA
    have hh : P.real A = 0 := hz n
    simpa only [hh, sub_zero, abs_of_nonneg measureReal_nonneg] using h
  have h0 := squeeze_zero (fun n ↦ measureReal_nonneg (μ := K (H n) q (H n ω)) (s := A)) hb hd
  have he₀ := tendsto_nhds_unique (h0.congr (fun n ↦ he n)) hlim
  intro hω; simp [a, hω] at he₀

/-- **Blackwell–Dubins merging of opinions.** For two probability laws $P,Q$ on infinite
sequences in a standard Borel signal space, let $H_n$ be the history through coordinate $n$.
Then $Q\ll P$ if and only if every finite-history law under $Q$ is absolutely continuous
with respect to its counterpart under $P$ and the total variation distance between the two
conditional laws of the entire sequence given $H_n$ tends to zero $Q$-almost surely.

Sources:
- D. Blackwell and L. Dubins, *Merging of Opinions with Increasing Information* (1962),
  [§2, Main Theorem, p. 883](http://dklevine.com/archive/refs4565.pdf#page=3), for almost-sure merging of conditional
  laws of the future under absolute continuity. Here the observed prefix is included in the
  outcome and is already fixed when conditioning.
- E. Kalai and E. Lehrer, *Weak and Strong Merging of Opinions*,
  [Definition 1, p. 4](https://www.econstor.eu/bitstream/10419/221341/1/cmsems-dp0983.pdf#page=8) and [Theorem 2, p. 11](https://www.econstor.eu/bitstream/10419/221341/1/cmsems-dp0983.pdf#page=15) of the
  1992 discussion paper, give the converse for generating finite or countable partitions with
  local domination; their Theorem 2 is stated for the multiplicative closeness of their
  Definition 2. Proposition 2 of the January 1993 revision of their Discussion Paper 983,
  working-paper pp. 9–11, relates multiplicative closeness on a set of high mass to the
  event-supremum distance used here. The extension to finite-history observations with
  possibly uncountably many values is derived here.
- L. Pomatto, N. Al-Najjar and A. Sandroni, *Merging and Testing Opinions*,
  [§3, Definition 5 and Proposition 1, pp. 5–6](https://arxiv.org/pdf/1405.7481v1#page=6), give a converse
  on binary sequences for merging in probability when every finite cylinder has positive
  reference mass. Here the convergence is almost sure and full cylinder support is not assumed. -/
public theorem _root_.ProbabilityTheory.blackwell_dubins_merging
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    (P Q : Measure (ℕ → S)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    let h (n : ℕ) := Preorder.restrictLe (π := fun _ : ℕ ↦ S) n
    Q ≪ P ↔ (∀ n, Q.map (h n) ≪ P.map (h n)) ∧ ∀ᵐ ω ∂Q,
      Tendsto (fun n ↦ totalVariationDist (condDistrib id (h n) Q (h n ω))
        (condDistrib id (h n) P (h n ω))) atTop (𝓝 0) := by
  intro h; exact ⟨fun ha ↦ ⟨fun n ↦ ha.map (Preorder.measurable_restrictLe n), forward P Q ha⟩,
    fun ⟨hl, hm⟩ ↦ reverse P Q hl hm⟩

end Sequence

end ProbabilityTheory.BlackwellDubins
