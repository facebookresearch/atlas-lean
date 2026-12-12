/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Distributions.Beta
import MathlibExt.Probability.Distributions.GammaLIntegral
import MathlibExt.MeasureTheory.Measure.MomentDeterminacy
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# Lukacs' characterization of the gamma laws

For independent positive summands the sum can be independent of the share only for common-rate
gamma laws or for a pair of constants. All transforms below are used at negative arguments:
ordinary moments of the summands are not hypotheses.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ProbabilityTheory ENNReal
namespace ProbabilityTheory.Lukacs

private lemma laplace_ext {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : ∀ᵐ x ∂μ, 0 ≤ x) (hn : ∀ᵐ x ∂ν, 0 ≤ x)
    (h : ∀ t < 0, mgf id μ t = mgf id ν t) : μ = ν := by
  let f (x : ℝ) := exp (-x)
  have supp (ρ : Measure ℝ) (hr : ∀ᵐ x ∂ρ, 0 ≤ x) : (ρ.map f) (Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply (by dsimp [f]; fun_prop) measurableSet_Icc.compl]
    apply (ae_iff (p := fun x ↦ f x ∈ Icc 0 1)).1
    filter_upwards [hr] with x hx using ⟨(exp_pos _).le, exp_le_one_iff.2 (by linarith)⟩
  have pow (ρ : Measure ℝ) (n : ℕ) : ∫ x, x ^ n ∂(ρ.map f) = mgf id ρ (-(n : ℝ)) := by
    rw [integral_map (by dsimp [f]; fun_prop) (by fun_prop), mgf]; congr with x
    simp [f, ← exp_nat_mul]
  have eq := ext_of_forall_integral_pow_eq_of_compl_Icc (supp μ hm) (supp ν hn) (by
    intro n; rw [pow, pow]
    cases n with
    | zero => simp
    | succ n => exact h _ (neg_lt_zero.2 (by positivity)))
  have undo (ρ : Measure ℝ) : (ρ.map f).map (fun y ↦ -log y) = ρ := by
    rw [Measure.map_map (by fun_prop) (by dsimp [f]; fun_prop)]
    simp [Function.comp_def, f]
  rw [← undo μ, eq, undo ν]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma integral_pos_ae {Z : Ω → ℝ} (hz : ∀ᵐ ω ∂P, 0 < Z ω) (hi : Integrable Z P) :
    0 < ∫ ω, Z ω ∂P := by
  rw [integral_pos_iff_support_of_nonneg_ae (hz.mono fun _ h ↦ h.le) hi]
  have e : Function.support Z =ᵐ[P] univ := by filter_upwards [hz] with x hx; simp [hx.ne']
  rw [measure_congr e, measure_univ]; norm_num

private lemma neg_dom {Z : Ω → ℝ} (hm : AEMeasurable Z P) (hz : ∀ᵐ ω ∂P, 0 ≤ Z ω) {t : ℝ}
    (ht : t < 0) : t ∈ interior (integrableExpSet Z P) := by
  apply mem_interior_iff_mem_nhds.2 (mem_of_superset (Iio_mem_nhds ht) ?_)
  intro u hu; apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
  filter_upwards [hz] with x hx; rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hu) hx)

private lemma boundary {Z : Ω → ℝ} (hm : AEMeasurable Z P) (hz : ∀ᵐ ω ∂P, 0 ≤ Z ω) :
    Tendsto (mgf Z P) (𝓝[<] (0 : ℝ)) (𝓝 1) := by
  have L := tendsto_integral_filter_of_dominated_convergence (μ := P) (l := 𝓝[<] (0 : ℝ))
    (F := fun t ω ↦ exp (t * Z ω)) (f := fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun _ ↦ by fun_prop) (by
      filter_upwards [self_mem_nhdsWithin] with t ht; filter_upwards [hz] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ht) hx)) (integrable_const _) (by
      apply Eventually.of_forall; intro x
      simpa only [zero_mul, exp_zero] using ((show Continuous (fun t : ℝ ↦ exp (t * Z x)) by
        fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0)))
  change Tendsto (fun t ↦ ∫ ω, exp (t * Z ω) ∂P) _ _; simpa using L

private lemma flat {f : ℝ → ℝ} (h : ∀ t < 0, HasDerivAt f 0 t) {s t : ℝ} (hs : s < 0)
    (ht : t < 0) : f s = f t :=
  isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
    (fun x hx ↦ (h x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (h x hx).deriv) hs ht

private lemma flat_boundary {f : ℝ → ℝ} (h : ∀ t < 0, HasDerivAt f 0 t) {b : ℝ}
    (hb : Tendsto f (𝓝[<] (0 : ℝ)) (𝓝 b)) {s : ℝ} (hs : s < 0) : f s = b := by
  apply tendsto_nhds_unique _ hb
  apply tendsto_const_nhds.congr'; filter_upwards [self_mem_nhdsWithin] with t ht using flat h hs ht

private lemma affine {H J K : ℝ → ℝ} (hH : ∀ t < 0, 0 < H t) (hJ : ∀ t < 0, 0 < J t)
    (dH : ∀ t < 0, HasDerivAt H (J t) t) (dJ : ∀ t < 0, HasDerivAt J (K t) t)
    {k : ℝ} (ode : ∀ t < 0, K t * H t = (1 + k) * (J t) ^ 2) :
    ∃ h : ℝ, 0 ≤ h ∧ 0 ≤ k ∧ ∀ t < 0, H t / J t = h - k * t := by
  let f t := H t / J t + k * t
  have df (t) (ht : t < 0) : HasDerivAt f 0 t := by
    convert! ((dH t ht).div (dJ t ht) (hJ t ht).ne').add ((hasDerivAt_id t).const_mul k) using 1
    change 0 = (J t * J t - H t * K t) / J t ^ 2 + k * 1
    field_simp [(hJ t ht).ne']; nlinarith [ode t ht]
  let h := f (-1)
  have eq (t) (ht : t < 0) : H t / J t = h - k * t := by
    have e := flat df ht (by norm_num : (-1 : ℝ) < 0); dsimp [f, h] at e ⊢; linarith
  have pos (t) (ht : t < 0) : 0 < h - k * t := eq t ht ▸ div_pos (hH t ht) (hJ t ht)
  have lim : Tendsto (fun t ↦ h - k * t) (𝓝[<] (0 : ℝ)) (𝓝 h) := by
    simpa using ((show Continuous (fun t : ℝ ↦ h - k * t) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Iio 0))
  have hle : 0 ≤ h := ge_of_tendsto lim (by
    filter_upwards [self_mem_nhdsWithin] with x hx using (pos _ hx).le)
  refine ⟨h, hle, ?_, eq⟩
  by_contra! hk
  have ht := pos ((|h| + 1) / k) (div_neg_of_pos_of_neg (by positivity) hk)
  rw [mul_comm k, div_mul_cancel₀ _ hk.ne] at ht; linarith [le_abs_self h]

-- Integrate the first-order transform equation with its one-sided boundary value.
private lemma gamma_profile {F : ℝ → ℝ} {a h k : ℝ} (ha : 0 < a) (hk : 0 < k) (hh : 0 ≤ h)
    (hF : ∀ t < 0, 0 < F t) (hb : Tendsto F (𝓝[<] (0 : ℝ)) (𝓝 1))
    (df : ∀ t < 0, HasDerivAt F (a * F t / (h - k * t)) t) :
    0 < h ∧ ∀ t < 0, F t = ((h / k) / (h / k - t)) ^ (a / k) := by
  let u := a / k
  have hu : 0 < u := div_pos ha hk
  let B (t : ℝ) := h - k * t
  have pos t (ht : t < 0) : 0 < B t := by dsimp [B]; nlinarith [mul_neg_of_pos_of_neg hk ht]
  have d t (ht : t < 0) : HasDerivAt (fun s ↦ F s * (B s) ^ u) 0 t := by
    have dB : HasDerivAt B (-k) t := by simpa [B] using ((hasDerivAt_id t).const_mul k).const_sub h
    convert (df t ht).mul (dB.rpow_const (p := u) (Or.inl (pos t ht).ne')) using 1
    change 0 = a * F t / B t * (B t) ^ u + F t * (-k * u * (B t) ^ (u - 1))
    rw [Real.rpow_sub_one (pos t ht).ne']; dsimp [u]; field_simp; ring
  have bl : Tendsto B (𝓝[<] (0 : ℝ)) (𝓝 h) := by
    simpa [B] using ((show Continuous B by dsimp [B]; fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Iio 0))
  have bv := hb.mul (bl.rpow_const (Or.inr hu.le))
  rw [one_mul] at bv
  have val t (ht : t < 0) := flat_boundary d bv ht
  have hp : 0 < h := by
    by_contra! nh; have z : h = 0 := le_antisymm nh hh
    have v := val (-1) (by norm_num); rw [z, Real.zero_rpow hu.ne'] at v
    exact (mul_pos (hF _ (by norm_num)) (Real.rpow_pos_of_pos (pos _ (by norm_num)) _)).ne' v
  refine ⟨hp, fun t ht ↦ ?_⟩
  have v := val t ht
  have er : (h / k) / (h / k - t) = h / B t := by dsimp [B]; field_simp
  rw [er, Real.div_rpow hp.le (pos t ht).le]
  exact (eq_div_iff (Real.rpow_pos_of_pos (pos t ht) u).ne').2 v

private lemma const_profile {F : ℝ → ℝ} {a : ℝ} (df : ∀ t < 0, HasDerivAt F (a * F t) t)
    (hb : Tendsto F (𝓝[<] (0 : ℝ)) (𝓝 1)) (t : ℝ) (ht : t < 0) : F t = exp (t * a) := by
  have d s (hs : s < 0) : HasDerivAt (fun x ↦ F x * exp (-(x * a))) 0 s := by
    have e : HasDerivAt (fun x : ℝ ↦ -(x * a)) (-a) s := by
      simpa only [id_eq, one_mul, Pi.neg_apply, Pi.neg_def] using
        ((hasDerivAt_id s).mul_const a).neg
    convert! (df s hs).mul e.exp using 1; ring
  have l : Tendsto (fun x : ℝ ↦ exp (-(x * a))) (𝓝[<] 0) (𝓝 1) := by
    simpa using ((show Continuous (fun x : ℝ ↦ exp (-(x * a))) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Iio 0))
  have e := flat_boundary d (hb.mul l) ht
  simpa [exp_neg, ← div_eq_mul_inv, div_eq_iff (exp_ne_zero _)] using e

private def weighted (P : Measure Ω) (X : Ω → ℝ) (n : ℕ) (t : ℝ) :=
  ∫ ω, X ω ^ n * exp (t * X ω) ∂P

omit [IsProbabilityMeasure P] in
private lemma factor {X Y : Ω → ℝ} (mx : Measurable X) (my : Measurable Y)
    (ind : IndepFun X Y P) (i j : ℕ) (t : ℝ) :
    ∫ ω, X ω ^ i * Y ω ^ j * exp (t * (X ω + Y ω)) ∂P = weighted P X i t * weighted P Y j t := by
  have eq := ind.integral_fun_comp_mul_comp (f := fun x ↦ x ^ i * exp (t * x))
    (g := fun y ↦ y ^ j * exp (t * y)) mx.aemeasurable my.aemeasurable (by fun_prop) (by fun_prop)
  unfold weighted; rw [← eq]; congr with ω; rw [mul_add, exp_add]; ring

private lemma as_law {X : Ω → ℝ} (mx : Measurable X) (hx : ∀ᵐ ω ∂P, 0 ≤ X ω)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ∀ᵐ x ∂ρ, 0 ≤ x)
    (he : ∀ t < 0, mgf X P t = mgf id ρ t) : HasLaw X ρ P := by
  refine ⟨mx.aemeasurable, laplace_ext ?_ hρ ?_⟩
  · exact (ae_map_iff mx.aemeasurable measurableSet_Ici).2 hx
  · intro t ht; rw [mgf_id_map mx.aemeasurable]; exact he t ht

/-- **Gamma characterization from two exponentially weighted share identities.** Let $X,Y$ be
independent, almost surely positive real variables and $S=X+Y$. Suppose for every $t<0$ that
$E[Xe^{tS}]=aE[Se^{tS}]$ and $E[XYe^{tS}]=dE[S^2e^{tS}]$, with $0<a<1$ and $d>0$.
Put $k=a(1-a)/d-1$. Either $k=0$ and the summands are positive constants, or $k>0$ and the
summands are gamma with shapes $a/k,(1-a)/k$ and a common positive rate. No ordinary moments
are assumed finite.

Sources:
- C.-W. Chou and W.-J. Huang, [*Recent works on characterizations of the gamma distribution and related studies*, §2, pp. 6–7](https://www.stat.nuk.edu.tw/huangwj/paper_new/2004-1.pdf#page=6), credit Bolger and Harkness (1965) for characterization by the first and second conditional moments given the sum.
- K. Bobecka and J. Wesołowski, [*Multivariate Lukacs theorem*, (3.1)–(3.8), pp. 152–153, and Remark 2, p. 158](https://pages.mini.pw.edu.pl/~wesolowskij/publikacje/2004BobWes.pdf#page=10), use the share regressions and negative Laplace arguments and give the shape formula. Here the hypotheses are expressed as two tilted integral identities and include the point-mass boundary. -/
public theorem laws_of_weighted_identities {X Y : Ω → ℝ} (mx : Measurable X) (my : Measurable Y)
    (hx : ∀ᵐ ω ∂P, 0 < X ω) (hy : ∀ᵐ ω ∂P, 0 < Y ω) (ind : IndepFun X Y P)
    {a d : ℝ} (ha : a ∈ Ioo 0 1) (hd : 0 < d)
    (first : ∀ t < 0, ∫ ω, X ω * exp (t * (X ω + Y ω)) ∂P =
      a * ∫ ω, (X ω + Y ω) * exp (t * (X ω + Y ω)) ∂P)
    (cross : ∀ t < 0, ∫ ω, X ω * Y ω * exp (t * (X ω + Y ω)) ∂P =
      d * ∫ ω, (X ω + Y ω) ^ 2 * exp (t * (X ω + Y ω)) ∂P) :
    let k := a * (1 - a) / d - 1
    (k = 0 ∧ ∃ h > 0, HasLaw X (Measure.dirac (a / h)) P ∧
      HasLaw Y (Measure.dirac ((1 - a) / h)) P) ∨
      (0 < k ∧ ∃ r > 0, HasLaw X (gammaMeasure (a / k) r) P ∧
        HasLaw Y (gammaMeasure ((1 - a) / k) r) P) := by
  intro k
  let S := X + Y
  let F := mgf X P; let G := mgf Y P; let H := mgf S P
  let U := weighted P X 1; let V := weighted P Y 1; let J := weighted P S 1; let K := weighted P S 2
  have ms : Measurable S := mx.add my
  have hs : ∀ᵐ ω ∂P, 0 < S ω := by filter_upwards [hx, hy] with ω h1 h2 using add_pos h1 h2
  have dom {Z : Ω → ℝ} (m : Measurable Z) (z : ∀ᵐ ω ∂P, 0 < Z ω) (t) (ht : t < 0) :=
    neg_dom m.aemeasurable (z.mono fun _ h ↦ h.le) ht
  have mpos {Z : Ω → ℝ} (m : Measurable Z) (z : ∀ᵐ ω ∂P, 0 < Z ω) (t) (ht : t < 0) :
      0 < mgf Z P t := mgf_pos (interior_subset (s := integrableExpSet Z P) (dom m z t ht))
  have md {Z : Ω → ℝ} (m : Measurable Z) (z : ∀ᵐ ω ∂P, 0 < Z ω) (t) (ht : t < 0) :
      HasDerivAt (mgf Z P) (weighted P Z 1 t) t := by
    simpa [weighted] using hasDerivAt_mgf (dom m z t ht)
  have dJ (t) (ht : t < 0) : HasDerivAt J (K t) t :=
    hasDerivAt_integral_pow_mul_exp_real (dom ms hs t ht) 1
  have jpos t (ht : t < 0) : 0 < J t := integral_pos_ae (by
    filter_upwards [hs] with ω hω using mul_pos (pow_pos hω _) (exp_pos _))
    (integrable_pow_mul_exp_of_mem_interior_integrableExpSet (dom ms hs t ht) 1)
  have fg (t : ℝ) : H t = F t * G t := ind.mgf_add (by fun_prop) (by fun_prop)
  have u t (ht : t < 0) : U t * G t = a * J t := by
    simpa [U, G, J, weighted, mgf, S] using
      (factor mx my ind 1 0 t).symm.trans (by simpa [S, weighted] using first t ht)
  have v t (ht : t < 0) : F t * V t = (1 - a) * J t := by
    have h1 := (md ms hs t ht).deriv
    have h2 := ((md mx hx t ht).mul (md my hy t ht)).deriv
    change deriv H t = J t at h1
    change deriv (F * G) t = U t * G t + F t * V t at h2
    have he : H = F * G := funext fg
    rw [he, h2, u t ht] at h1; linarith
  have uv t (ht : t < 0) : U t * V t = d * K t := by
    have e := factor mx my ind 1 1 t
    simpa only [U, V, K, S, Pi.add_apply, pow_one, weighted] using e.symm.trans (by
      simpa only [pow_one, S, Pi.add_apply] using cross t ht)
  obtain ⟨h, hh, hk, aff⟩ := affine (k := k) (mpos ms hs) jpos (md ms hs) dJ (by
    intro t ht; have c : d * K t * H t = (a * J t) * ((1 - a) * J t) := by
      rw [← u t ht, ← v t ht, ← uv t ht, fg]; ring
    dsimp only [k]; field_simp; nlinarith [c])
  have calcD (f g f' : ℝ → ℝ) (p : ℝ)
      (df : ∀ t < 0, HasDerivAt f (f' t) t) (fg' : ∀ t, H t = f t * g t)
      (w : ∀ t < 0, f' t * g t = p * J t) (t) (ht : t < 0) :
      HasDerivAt f (p * f t / (h - k * t)) t := by
    convert df t ht using 1
    rw [← aff t ht]; change p * f t / (H t / J t) = f' t
    rw [div_div_eq_mul_div]; apply (div_eq_iff (mpos ms hs t ht).ne').2
    change _ = f' t * H t; rw [fg']; linear_combination - (f t) * w t ht
  have df := calcD F G U a (md mx hx) fg u
  have dg := calcD G F V (1 - a) (md my hy) (fun t ↦ by rw [fg, mul_comm])
    (fun t ht ↦ by rw [mul_comm, v t ht])
  have bF := boundary mx.aemeasurable (hx.mono fun _ h ↦ h.le)
  have bG := boundary my.aemeasurable (hy.mono fun _ h ↦ h.le)
  have det {Z : Ω → ℝ} (mz : Measurable Z) (hz : ∀ᵐ ω ∂P, 0 < Z ω) (c : ℝ) (hc : 0 ≤ c)
      (e : ∀ t < 0, mgf Z P t = exp (t * c)) : HasLaw Z (Measure.dirac c) P :=
    as_law mz (hz.mono fun _ h ↦ h.le) _ (by simpa using hc) (fun t ht ↦ by rw [e t ht]; simp [mgf])
  have gam {Z : Ω → ℝ} (mz : Measurable Z) (hz : ∀ᵐ ω ∂P, 0 < Z ω) {p r : ℝ} (hp : 0 < p)
      (hr : 0 < r) (e : ∀ t < 0, mgf Z P t = (r / (r - t)) ^ p) :
      HasLaw Z (gammaMeasure p r) P := by
    let : IsProbabilityMeasure (gammaMeasure p r) := isProbabilityMeasure_gammaMeasure hp hr
    exact as_law mz (hz.mono fun _ h ↦ h.le) _ (ae_nonneg_gammaMeasure _ _) fun t ht ↦
      (e t ht).trans (mgf_gammaMeasure_of_lt hp hr (ht.trans hr)).symm
  rcases hk.eq_or_lt with hzero | hk
  · have hk0 := hzero.symm
    have hp : 0 < h := by
      have e := aff (-1) (by norm_num); rw [hk0, zero_mul, sub_zero] at e
      exact e ▸ div_pos (mpos ms hs _ (by norm_num)) (jpos _ (by norm_num))
    refine Or.inl ⟨hk0, h, hp, det mx hx _ (div_nonneg ha.1.le hp.le) ?_,
      det my hy _ (div_nonneg (sub_nonneg.2 ha.2.le) hp.le) ?_⟩
    · exact const_profile (fun t ht ↦ by simpa [hk0, div_mul_eq_mul_div] using df t ht) bF
    · exact const_profile (fun t ht ↦ by simpa [hk0, div_mul_eq_mul_div] using dg t ht) bG
  · obtain ⟨hp, eF⟩ := gamma_profile ha.1 hk hh (mpos mx hx) bF df
    obtain ⟨_, eG⟩ := gamma_profile (sub_pos.2 ha.2) hk hh (mpos my hy) bG dg
    exact Or.inr ⟨hk, h / k, div_pos hp hk, gam mx hx (div_pos ha.1 hk) (div_pos hp hk) eF,
      gam my hy (div_pos (sub_pos.2 ha.2) hk) (div_pos hp hk) eG⟩

private lemma laws_of_indep_sum_share {X Y : Ω → ℝ} (mx : Measurable X) (my : Measurable Y)
    (hx : ∀ᵐ ω ∂P, 0 < X ω) (hy : ∀ᵐ ω ∂P, 0 < Y ω) (ind : IndepFun X Y P)
    (share : IndepFun (fun ω ↦ X ω / (X ω + Y ω)) (X + Y) P) :
    (∃ x > 0, ∃ y > 0, HasLaw X (Measure.dirac x) P ∧ HasLaw Y (Measure.dirac y) P) ∨
      ∃ α > 0, ∃ β > 0, ∃ r > 0,
          HasLaw X (gammaMeasure α r) P ∧ HasLaw Y (gammaMeasure β r) P := by
  let S := X + Y
  let R (ω : Ω) := X ω / S ω
  have mr : Measurable R := mx.div (mx.add my)
  have hr : ∀ᵐ ω ∂P, R ω ∈ Ioo 0 1 := by
    filter_upwards [hx, hy] with ω x y; dsimp [R, S]
    exact ⟨div_pos x (add_pos x y), (div_lt_one (add_pos x y)).2 (by linarith)⟩
  let a := ∫ ω, R ω ∂P
  let d := ∫ ω, R ω * (1 - R ω) ∂P
  have ir : Integrable R P := (integrable_const (1 : ℝ)).mono' mr.aestronglyMeasurable
    (hr.mono fun ω h ↦ by rw [norm_eq_abs, abs_of_pos h.1]; exact h.2.le)
  have ha : a ∈ Ioo 0 1 := by
    refine ⟨integral_pos_ae (hr.mono fun _ h ↦ h.1) ir, ?_⟩
    have H := integral_pos_ae (hr.mono fun _ h ↦ sub_pos.2 h.2) ((integrable_const 1).sub ir)
    rw [integral_sub (integrable_const 1) ir, integral_const] at H; simpa [a] using H
  have ip : Integrable (fun ω ↦ R ω * (1 - R ω)) P :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (by
    filter_upwards [hr] with ω h
    rw [norm_eq_abs, abs_of_pos (mul_pos h.1 (sub_pos.2 h.2))]; nlinarith [h.2, sq_nonneg (R ω)])
  have hd : 0 < d := integral_pos_ae (hr.mono fun _ h ↦ mul_pos h.1 (sub_pos.2 h.2)) ip
  have hs : IndepFun R S P := share
  have first (t : ℝ) : ∫ ω, X ω * exp (t * S ω) ∂P = a * ∫ ω, S ω * exp (t * S ω) ∂P := by
    have H := hs.integral_fun_comp_mul_comp (f := id) (g := fun s ↦ s * exp (t * s))
      mr.aemeasurable (mx.add my).aemeasurable (by fun_prop) (by fun_prop)
    refine Eq.trans (integral_congr_ae ?_) H
    filter_upwards [hx, hy] with ω x y; dsimp [R, S]; field_simp [(add_pos x y).ne']
  have mixed (t : ℝ) : ∫ ω, X ω * Y ω * exp (t * S ω) ∂P = d * ∫ ω, S ω ^ 2 * exp (t * S ω) ∂P := by
    have H := hs.integral_fun_comp_mul_comp (f := fun r ↦ r * (1 - r))
      (g := fun s ↦ s ^ 2 * exp (t * s))
      mr.aemeasurable (mx.add my).aemeasurable (by fun_prop) (by fun_prop)
    refine Eq.trans (integral_congr_ae ?_) H
    filter_upwards [hx, hy] with ω x y; dsimp [R, S]; field_simp [(add_pos x y).ne']; ring
  rcases laws_of_weighted_identities mx my hx hy ind ha hd
    (fun t _ ↦ first t) (fun t _ ↦ mixed t) with
    ⟨_, h, hp, e1, e2⟩ | ⟨hk, r, hr', e1, e2⟩
  · exact Or.inl ⟨_, div_pos ha.1 hp, _, div_pos (sub_pos.2 ha.2) hp, e1, e2⟩
  · exact Or.inr ⟨_, div_pos ha.1 hk, _, div_pos (sub_pos.2 ha.2) hk, r, hr', e1, e2⟩

private lemma jac_density {a b r s u : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hs : 0 < s) (hu : u ≠ 0) (hu' : u ≠ 1) :
    ENNReal.ofReal s * (gammaPDF a r (s * u) * gammaPDF b r (s - s * u)) =
      gammaPDF (a + b) r s * betaPDF a b u := by
  rcases lt_or_gt_of_ne hu with hn | hp
  · rw [gammaPDF_of_neg (mul_neg_of_pos_of_neg hs hn), betaPDF_eq_zero_of_nonpos hn.le]; simp
  rcases lt_or_gt_of_ne hu' with hlt | hgt
  · rw [show s - s * u = s * (1 - u) by ring, gammaPDF_of_nonneg (mul_pos hs hp).le,
      gammaPDF_of_nonneg (mul_pos hs (sub_pos.2 hlt)).le, gammaPDF_of_nonneg hs.le,
      betaPDF_of_pos_lt_one hp hlt, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_rpow hs.le hp.le, mul_rpow hs.le (sub_nonneg.2 hlt.le), rpow_add hr, beta]
    have e : exp (-(r * s)) = exp (-(r * (s * u))) * exp (-(r * (s * (1 - u)))) := by
      rw [← exp_add]; congr 1; ring
    have p : s ^ (a + b - 1) = s * s ^ (a - 1) * s ^ (b - 1) := by
      rw [show a + b - 1 = (1 + (a - 1)) + (b - 1) by ring, rpow_add hs, rpow_add hs, rpow_one]
    rw [e, p]; field_simp [(Gamma_pos_of_pos ha).ne', (Gamma_pos_of_pos hb).ne',
      (Gamma_pos_of_pos (add_pos ha hb)).ne']
  · rw [gammaPDF_of_neg (show s - s * u < 0 by nlinarith [mul_pos hs (sub_pos.2 hgt)]),
      betaPDF_eq_zero_of_one_le hgt.le]; simp

private lemma integrate_pair (g f : ℝ → ℝ≥0∞) (T : ℝ × ℝ → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) (hT : Measurable T) :
    ∫⁻ z, T z ∂((volume.withDensity f).prod (volume.withDensity g)) =
      ∫⁻ x, ∫⁻ y, (f x * g y) * T (x, y) := by
  rw [prod_withDensity hf hg, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hT,
    lintegral_prod _ (by fun_prop)]; rfl

/-- **Joint beta–gamma law of the sum and share.** Under independent gamma laws of positive
shapes $a,b$ and common positive rate $r$, the map $(x,y)\mapsto(x+y,x/(x+y))$ has pushforward
$\operatorname{Gamma}(a+b,r)\otimes\operatorname{Beta}(a,b)$. Thus the share and sum are
independent, and their full distributions are specified, not just their moments.

Source: C.-W. Chou and W.-J. Huang, [§2, opening paragraph and (2), p. 4](https://www.stat.nuk.edu.tw/huangwj/paper_new/2004-1.pdf#page=4), give independence and both normalized laws in the common-scale convention. Here the rate is the reciprocal of their scale and the result is an equality of pushforward measures. -/
public theorem map_sum_share_gamma {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ((gammaMeasure a r).prod (gammaMeasure b r)).map (fun z ↦ (z.1 + z.2, z.1 / (z.1 + z.2))) =
      (gammaMeasure (a + b) r).prod (betaMeasure a b) := by
  apply Measure.ext_of_lintegral; intro f hf
  rw [lintegral_map hf (by fun_prop)]
  let g (s x : ℝ) := (gammaPDF a r x * gammaPDF b r (s - x)) * f (s, x / s)
  let V (s u : ℝ) := (gammaPDF (a + b) r s * betaPDF a b u) * f (s, u)
  have Mg : Measurable (Function.uncurry g) := by
    dsimp [g, Function.uncurry]; exact ((measurable_gammaPDF _ _).comp measurable_snd |>.mul
      ((measurable_gammaPDF _ _).comp (by fun_prop))).mul (hf.comp (by fun_prop))
  have eq₁ (x) : (∫⁻ y, (gammaPDF a r x * gammaPDF b r y) * f (x + y, x / (x + y))) =
      ∫⁻ s, g s x := by
    rw [← lintegral_add_right_eq_self (fun s ↦ g s x) x]; simp [g, add_comm]
  have eq₂ : ∀ᵐ s : ℝ ∂volume, (∫⁻ x, g s x) = ∫⁻ u, V s u := by
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with s hs
    rcases lt_or_gt_of_ne hs with hn | hp
    · have e (x) : g s x = 0 := by
        by_cases hx : x < 0
        · simp [g, gammaPDF_of_neg hx]
        · simp [g, gammaPDF_of_neg (show s - x < 0 by linarith)]
      simp [e, V, gammaPDF_of_neg hn]
    · rw [lintegral_comp_mul_left_of_pos hp, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae; filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0,
        Measure.ae_ne (volume : Measure ℝ) 1] with u hu hu'
      dsimp [g, V]; rw [mul_div_cancel_left₀ _ hp.ne', ← mul_assoc, jac_density ha hb hr hp hu hu']
  rw [gammaMeasure, gammaMeasure, gammaMeasure, betaMeasure,
    integrate_pair _ _ (fun z ↦ f (z.1 + z.2, z.1 / (z.1 + z.2)))
      (measurable_gammaPDF _ _) (measurable_gammaPDF _ _) (by fun_prop),
    integrate_pair _ _ _ (measurable_gammaPDF _ _) (by unfold betaPDF; fun_prop) hf]
  simp_rw [eq₁]; rw [← lintegral_lintegral_swap Mg.aemeasurable]; exact lintegral_congr_ae eq₂

/-- **Lukacs' sum–proportion characterization, including constants.** For independent strictly
positive random variables, the sum and the share of the first summand are independent exactly
when the two summand laws are either both point masses or gamma laws with positive shapes
and a common positive rate. No ordinary moments or density hypotheses on the inputs are needed.

Sources:
- R. Ger, J. Misiewicz and J. Wesołowski, [*The Lukacs theorem and the Olkin-Baker equation*, §1, p. 1](https://arxiv.org/pdf/1112.1226v2#page=1), state E. Lukacs’ 1955 characterization for nondegenerate positive summands and identify his Laplace-transform proof. The point-mass alternative is made explicit here.
- C.-W. Chou and W.-J. Huang, [§2, p. 4](https://www.stat.nuk.edu.tw/huangwj/paper_new/2004-1.pdf#page=4), state the beta–gamma law giving the converse. -/
public theorem indep_sum_share_iff {X Y : Ω → ℝ} (mx : Measurable X) (my : Measurable Y)
    (hx : ∀ᵐ ω ∂P, 0 < X ω) (hy : ∀ᵐ ω ∂P, 0 < Y ω) (ind : IndepFun X Y P) :
    IndepFun (X + Y) (fun ω ↦ X ω / (X ω + Y ω)) P ↔
      (∃ x > 0, ∃ y > 0, HasLaw X (Measure.dirac x) P ∧ HasLaw Y (Measure.dirac y) P) ∨
        ∃ α > 0, ∃ β > 0, ∃ r > 0,
          HasLaw X (gammaMeasure α r) P ∧ HasLaw Y (gammaMeasure β r) P := by
  refine ⟨fun h ↦ laws_of_indep_sum_share mx my hx hy ind h.symm, ?_⟩
  rintro (⟨x, _, y, _, h₁, h₂⟩ | ⟨a, ha, b, hb, r, hr, h₁, h₂⟩)
  · exact (indepFun_const_left (x + y) _).congr (h₁.ae_eq_of_dirac.add h₂.ae_eq_of_dirac).symm .rfl
  · have : IsProbabilityMeasure (gammaMeasure (a + b) r) :=
      isProbabilityMeasure_gammaMeasure (add_pos ha hb) hr
    have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
    let S := X + Y; let R (ω : Ω) := X ω / (X ω + Y ω)
    have law : HasLaw (fun ω ↦ (S ω, R ω)) ((gammaMeasure (a + b) r).prod (betaMeasure a b)) P :=
      (show HasLaw (fun z : ℝ × ℝ ↦ (z.1 + z.2, z.1 / (z.1 + z.2))) _ _ from
        ⟨by fun_prop, map_sum_share_gamma ha hb hr⟩).comp (ind.hasLaw_prod h₁ h₂)
    exact (indepFun_iff_hasLaw_prodMk_prod (measurePreserving_fst.hasLaw.comp law)
      (measurePreserving_snd.hasLaw.comp law)).2 law

end ProbabilityTheory.Lukacs
