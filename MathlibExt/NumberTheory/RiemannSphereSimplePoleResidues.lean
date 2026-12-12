/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Meromorphic.RiemannSphere
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-!
# Meromorphic differentials with simple poles on the sphere

## References

* J. S. Milne, *Elliptic Curves*, second edition, III, Example 3.2 and the differential example.
-/
open Complex Filter Set Polynomial Topology
namespace MeromorphicOn
private noncomputable abbrev infChart (f : ℂ → ℂ) (w : ℂ) :=
  -(w ^ 2)⁻¹ * f w⁻¹

private noncomputable abbrev poleSum (S : Finset ℂ) (r : S → ℂ) (z : ℂ) :=
  ∑ a : S, r a / (z - a.val)

private abbrev regular (f : ℂ → ℂ) (z : ℂ) :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ f =ᶠ[𝓝[≠] z] g

private lemma zeroSphere {h : ℂ → ℂ} (hm : MeromorphicOn h univ)
    (hi : MeromorphicAt (fun w : ℂ => h w⁻¹) 0) (fin : ∀ z, ∃ c, Tendsto h (𝓝[≠] z) (𝓝 c))
    (lim : Tendsto (fun w : ℂ => h w⁻¹) (𝓝[≠] 0) (𝓝 0)) : ∀ z, h =ᶠ[𝓝[≠] z] 0 := by
  by_contra! non; obtain ⟨z, nz⟩ := non
  have hn : ∃ z, meromorphicOrderAt h z ≠ ⊤ :=
    ⟨z, fun e => nz (meromorphicOrderAt_eq_top_iff.mp e)⟩
  obtain ⟨p, q, np, nq, _, atInf⟩ := hm.exists_polynomial_eventuallyEq_div_of_ne_top hi hn
  have pos := (tendsto_zero_iff_meromorphicOrderAt_pos hi).mp lim
  have sum :=
    (hm.finsum_meromorphicOrderAt_add_meromorphicOrderAt_comp_inv_eq_zero hi hn).2
  have nn : 0 ≤ ∑ᶠ z, (meromorphicOrderAt h z).untop₀ :=
    finsum_nonneg fun z =>
      WithTop.untop₀_nonneg.mpr
        ((tendsto_nhds_iff_meromorphicOrderAt_nonneg (hm z trivial)).mp (fin z))
  rw [meromorphicOrderAt_congr atInf,
    Polynomial.meromorphicOrderAt_eval_div_comp_inv np nq] at pos sum
  simp only [WithTop.untop₀_coe] at sum
  exact
    (not_lt_of_ge nn)
      (by
        have pp : (0 : ℤ) < (q.natDegree : ℤ) - p.natDegree := by exact_mod_cast pos
        omega)

private lemma smoothOff (S : Finset ℂ) (r : S → ℂ) {z : ℂ} (hz : z ∉ S) :
    AnalyticAt ℂ (poleSum S r) z := by
  apply Finset.analyticAt_fun_sum; intro i _
  exact
    analyticAt_const.div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr fun e => hz (e ▸ i.prop))

private noncomputable abbrev rest (S : Finset ℂ) (r : S → ℂ) (a : S) (z : ℂ) :=
  ∑ i ∈ Finset.univ.erase a, r i / (z - i.val)

private lemma smoothRest (S : Finset ℂ) (r : S → ℂ) (a : S) :
    AnalyticAt ℂ (rest S r a) a.val := by
  apply Finset.analyticAt_fun_sum; intro i hi
  exact
    analyticAt_const.div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr fun e => (Finset.ne_of_mem_erase hi) (Subtype.ext e.symm))

private lemma decomposition (S : Finset ℂ) (r : S → ℂ) (a : S) (z : ℂ) :
    poleSum S r z = rest S r a z + r a / (z - a.val) :=
  (Finset.sum_erase_add _ _ (Finset.mem_univ a)).symm

private lemma scaledPartial (S : Finset ℂ) (r : S → ℂ) (a : S) :
    Tendsto (fun z => (z - a.val) * poleSum S r z) (𝓝[≠] a.val) (𝓝 (r a)) := by
  have t : Tendsto (fun z => (z - a.val) * rest S r a z + r a) (𝓝[≠] a.val) (𝓝 (r a)) := by
    have ct : ContinuousAt (fun z => (z - a.val) * rest S r a z + r a) a.val :=
      ((continuousAt_id.sub continuousAt_const).mul (smoothRest S r a).continuousAt).add
        continuousAt_const
    simpa only [sub_self, zero_mul, zero_add] using
      ct.tendsto.mono_left (nhdsWithin_le_nhds (s := { a.val }ᶜ))
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin (a := a.val) (s := { a.val }ᶜ)] with z hz
  rw [decomposition]; field_simp [sub_ne_zero.mpr (show z ≠ a.val from hz)]

private noncomputable abbrev remInf (S : Finset ℂ) (r : S → ℂ) (w : ℂ) :=
  -∑ a : S, r a / (1 - a.val * w)

private lemma remAnalytic (S : Finset ℂ) (r : S → ℂ) : AnalyticAt ℂ (remInf S r) 0 := by
  apply AnalyticAt.neg; apply Finset.analyticAt_fun_sum; intro i _
  exact
    analyticAt_const.div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
      (by simp)

private lemma reciprocalPartial (S : Finset ℂ) (r : S → ℂ) :
    (fun w => w * infChart (poleSum S r) w) =ᶠ[𝓝[≠] 0] remInf S r := by
  filter_upwards [self_mem_nhdsWithin (a := 0) (s := ({0} : Set ℂ)ᶜ)] with w hw
  have nw : w ≠ 0 := hw
  simp only [infChart, poleSum, remInf, ← mul_assoc, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro a _
  have eq : w⁻¹ - a.val = (1 - a.val * w) / w := by field_simp
  rw [eq, div_div_eq_mul_div]; field_simp

private lemma germLimit {f : ℂ → ℂ} {z : ℂ} (h : regular f z) :
    ∃ c, Tendsto f (𝓝[≠] z) (𝓝 c) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨g z, (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' e.symm⟩

private lemma germMero {f : ℂ → ℂ} {z : ℂ} (h : regular f z) : MeromorphicAt f z := by
  obtain ⟨g, hg, e⟩ := h; exact hg.meromorphicAt.congr e.symm

private lemma cancelPole {f : ℂ → ℂ} {a : ℂ} {g : ℂ → ℂ} (an : AnalyticAt ℂ g a)
    (eq : (fun z => (z - a) * f z) =ᶠ[𝓝[≠] a] g) :
    ∃ c, Tendsto (fun z => f z - g a / (z - a)) (𝓝[≠] a) (𝓝 c) := by
  refine ⟨deriv g a, an.differentiableAt.hasDerivAt.tendsto_slope.congr' ?_⟩
  filter_upwards [eq, self_mem_nhdsWithin (a := a) (s := { a }ᶜ)] with z hz ne
  rw [slope_def_field, ← hz]; field_simp [sub_ne_zero.mpr (show z ≠ a from ne)]

private lemma classify (S : Finset ℂ) (f : ℂ → ℂ) (off : ∀ z ∉ S, regular f z)
    (atS : ∀ a : S, regular (fun z => (z - a.val) * f z) a.val)
    (atI : regular (fun w => w * infChart f w) 0) :
    ∃! r : S → ℂ,
      (∀ z, f =ᶠ[𝓝[≠] z] poleSum S r) ∧
        (fun w => w * infChart f w) =ᶠ[𝓝[≠] 0] remInf S r := by
  classical
  choose g an eq using atS; let r (a : S) := g a a.val
  let h (z : ℂ) := f z - poleSum S r z
  have fm : MeromorphicOn f univ := by
    intro z _; by_cases hz : z ∈ S
    · let a : S := ⟨z, hz⟩
      refine ((an a).meromorphicAt.div
        (show AnalyticAt ℂ (fun t : ℂ => t-z) z from
          analyticAt_id.sub analyticAt_const).meromorphicAt).congr ?_
      filter_upwards [eq a, self_mem_nhdsWithin (a := z) (s := { z }ᶜ)] with t ht nt
      change g a t / (t - z) = f t; rw [← ht]
      exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr nt)
    · exact germMero (off z hz)
  have reg (z : ℂ) : MeromorphicAt (poleSum S r) z :=
    MeromorphicAt.fun_sum fun a _ =>
      analyticAt_const.meromorphicAt.div
        ((analyticAt_id.sub analyticAt_const).meromorphicAt)
  have hm : MeromorphicOn h univ := fun z _ => (fm z trivial).sub (reg z)
  have fin (z : ℂ) : ∃ c, Tendsto h (𝓝[≠] z) (𝓝 c) := by
    by_cases hz : z ∈ S
    · let a : S := ⟨z, hz⟩; obtain ⟨c, hc⟩ := cancelPole (an a) (eq a)
      refine
        ⟨c - rest S r a z,
          (hc.sub
                ((smoothRest S r a).continuousAt.tendsto.mono_left
                  nhdsWithin_le_nhds)).congr'
            ?_⟩
      filter_upwards with t; dsimp [h]; rw [decomposition S r a]; dsimp [r]; ring
    · obtain ⟨c, hc⟩ := germLimit (off z hz)
      exact
        ⟨_, hc.sub ((smoothOff S r hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)⟩
  obtain ⟨gI, anI, eI⟩ := atI
  have e : (fun w : ℂ => h w⁻¹) =ᶠ[𝓝[≠] 0] fun w => -w * (gI w - remInf S r w) := by
    filter_upwards [eI, reciprocalPartial S r,
      self_mem_nhdsWithin (a := 0) (s := ({0} : Set ℂ)ᶜ)] with w e1 e2 nw
    dsimp [h]; rw [← e1, ← e2]; dsimp [infChart]; field_simp [show w ≠ 0 from nw]; ring
  have aI : AnalyticAt ℂ (fun w => -w * (gI w - remInf S r w)) 0 :=
    analyticAt_id.neg.mul (anI.sub (remAnalytic S r))
  have lim :=
    aI.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  simp only [neg_zero, zero_mul] at lim
  have h0 := zeroSphere hm (aI.meromorphicAt.congr e.symm) fin (lim.congr' e.symm)
  have germs (z : ℂ) : f =ᶠ[𝓝[≠] z] poleSum S r := by
    filter_upwards [h0 z] with t ht
    exact sub_eq_zero.mp ht
  have ei : gI =ᶠ[𝓝[≠] 0] remInf S r := by
    by_contra ne
    have dich :=
      (anI.sub (remAnalytic S r)).meromorphicAt.eventually_eq_zero_or_eventually_ne_zero
    have diff := dich.resolve_left (fun hh => ne (hh.mono fun _ v => sub_eq_zero.mp v))
    have ev : ∀ᶠ z in Bornology.cobounded ℂ, h z ≠ 0 := by
      filter_upwards [tendsto_inv₀_cobounded'.eventually (diff.and e),
        Bornology.eventually_ne_cobounded (0 : ℂ)] with z hz nz
      have ee := hz.2; change h (z⁻¹)⁻¹ = -z⁻¹ * (gI z⁻¹ - remInf S r z⁻¹) at ee
      rw [inv_inv] at ee
      exact ee.trans_ne (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero nz)) hz.1)
    rw [← comap_norm_atTop, eventually_comap, eventually_atTop] at ev
    obtain ⟨R, hR⟩ := ev; let z : ℂ := (max R 0 + 1 : ℝ)
    have hz : R < ‖z‖ := by
      rw [show ‖z‖ = |max R 0 + 1| from Complex.norm_real _ ▸ Real.norm_eq_abs _,
        abs_of_pos (by positivity)]
      linarith [le_max_left R 0]
    have nearby : ∀ᶠ v in 𝓝[≠] z, R < ‖v‖ :=
      eventually_nhdsWithin_of_eventually_nhds
        ((show IsOpen {v : ℂ | R < ‖v‖} from
              isOpen_lt continuous_const continuous_norm).mem_nhds
          hz)
    obtain ⟨v, hv, rv⟩ := ((h0 z).and nearby).exists; exact hR ‖v‖ rv.le v rfl hv
  refine ⟨r, ⟨germs, eI.trans ei⟩, ?_⟩; intro s prop; funext a
  apply tendsto_nhds_unique (scaledPartial S s a) ((scaledPartial S r a).congr' ?_)
  filter_upwards [germs a.val, prop.1 a.val] with t ht hs; rw [← ht, ← hs]

private lemma holCriterion (f : ℂ → ℂ) (a : ℂ) {g : ℂ → ℂ} (an : AnalyticAt ℂ g a)
    (eq : (fun z => (z - a) * f z) =ᶠ[𝓝[≠] a] g) : regular f a ↔ g a = 0 := by
  constructor
  · intro reg; obtain ⟨c, hc⟩ := germLimit reg
    have t :=
      ((show ContinuousAt (fun z : ℂ => z - a) a from
                continuousAt_id.sub continuousAt_const).tendsto.mono_left
            nhdsWithin_le_nhds).mul
        hc
    have t0 : Tendsto g (𝓝[≠] a) (𝓝 0) :=
      (show Tendsto (fun z => (z - a) * f z) (𝓝[≠] a) (𝓝 0) by simpa using t).congr' eq
    exact tendsto_nhds_unique (an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) t0
  · intro z; obtain ⟨c, hc⟩ := cancelPole an eq; rw [z] at hc
    simp only [zero_div, sub_zero] at hc
    have fm : MeromorphicAt f a := by
      refine (an.meromorphicAt.div
        (show AnalyticAt ℂ (fun t : ℂ => t-a) a from
          analyticAt_id.sub analyticAt_const).meromorphicAt).congr ?_
      filter_upwards [eq, self_mem_nhdsWithin (a := a) (s := { a }ᶜ)] with w e ne
      change g w / (w - a) = f w; rw [← e]
      exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr ne)
    exact
      fm.meromorphicOrderAt_nonneg_iff.mp
        ((tendsto_nhds_iff_meromorphicOrderAt_nonneg fm).mp ⟨c, hc⟩)

/-- **Simple-pole differentials on the Riemann sphere.**
Let $a_1,\dots,a_n$ be distinct complex numbers. A meromorphic differential on the Riemann sphere
with at most simple poles at the $a_i$ and at $\infty$ is uniquely $\sum_i c_i\,dz/(z-a_i)$, where
$c_i$ is its residue at $a_i$. Its residue at infinity is minus their sum. It is holomorphic there
precisely when the finite residues sum to zero. In particular the sphere has no nonzero holomorphic
differential.

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second
edition, III, Example 3.2, p. 92, and the Riemann-sphere example closing the subsection on
differential one-forms on Riemann surfaces, §3, p. 93. The classification by residues is derived
here.
-/
public theorem riemann_sphere_simple_pole_differentials_by_residues (S : Finset ℂ) :
    let reg (f : ℂ → ℂ) (a : ℂ) := ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ f =ᶠ[𝓝[≠] a] g
    let north (f : ℂ → ℂ) (w : ℂ) := -(w ^ 2)⁻¹ * f w⁻¹
    let F (r : S → ℂ) (z : ℂ) := ∑ a : S, r a / (z - a.val)
    (∀ f : ℂ → ℂ,
        (∀ z ∉ S, reg f z) →
          (∀ a : S, reg (fun z => (z - a.val) * f z) a.val) →
            reg (fun w => w * north f w) 0 →
              ∃! r : S → ℂ,
                (∀ z, f =ᶠ[𝓝[≠] z] F r) ∧
                  (∀ a : S, Tendsto (fun z => (z - a.val) * f z) (𝓝[≠] a.val) (𝓝 (r a))) ∧
                    Tendsto (fun w => w * north f w) (𝓝[≠] 0) (𝓝 (-∑ a, r a)) ∧
                      (reg (north f) 0 ↔ ∑ a, r a = 0)) ∧
      (∀ r : S → ℂ,
          (∀ z ∉ S, reg (F r) z) ∧
            (∀ a : S, reg (fun z => (z - a.val) * F r z) a.val) ∧
              reg (fun w => w * north (F r) w) 0) ∧
        ∀ f : ℂ → ℂ, (∀ z, reg f z) → reg (north f) 0 → ∀ z, f =ᶠ[𝓝[≠] z] 0 := by
  intro reg north F; constructor
  · intro f off atS atI; obtain ⟨r, ⟨hf, hi⟩, _⟩ := classify S f off atS atI
    have val : remInf S r 0 = -∑ a, r a := by simp [remInf]
    have an := remAnalytic S r
    have lim :=
      (an.continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))).congr'
        hi.symm
    rw [val] at lim
    have hi' : (fun w => (w - 0) * north f w) =ᶠ[𝓝[≠] 0] remInf S r := by
      simpa only [sub_zero] using hi
    refine ⟨r, ⟨hf, ?_, lim, ?_⟩, ?_⟩
    · intro a; apply (scaledPartial S r a).congr'; filter_upwards [hf a.val] with z h
      rw [h]
    · simpa only [val, neg_eq_zero] using holCriterion (north f) 0 an hi'
    · intro t ht; funext a
      apply tendsto_nhds_unique (ht.2.1 a) ((scaledPartial S r a).congr' ?_)
      filter_upwards [hf a.val] with z h; rw [h]
  · constructor
    · intro r
      refine
        ⟨fun z hz => ⟨_, smoothOff S r hz, EventuallyEq.rfl⟩, ?_,
          ⟨_, remAnalytic S r, reciprocalPartial S r⟩⟩
      intro a
      refine
        ⟨fun z => (z - a.val) * rest S r a z + r a,
          ((analyticAt_id.sub analyticAt_const).mul (smoothRest S r a)).add
            analyticAt_const,
          ?_⟩
      filter_upwards [self_mem_nhdsWithin (a := a.val) (s := { a.val }ᶜ)] with z nz
      change (z - a.val) * poleSum S r z = _; rw [decomposition]
      field_simp [sub_ne_zero.mpr (show z ≠ a.val from nz)]
    · intro f hf hi; obtain ⟨g, an, eq⟩ := hi
      have atI : regular (fun w => w * infChart f w) 0 :=
        ⟨fun w => w * g w, analyticAt_id.mul an, eq.mono fun w h => congrArg (w * ·) h⟩
      obtain ⟨r, ⟨h, _⟩, _⟩ :=
        classify ∅ f (fun a _ => hf a) (fun a => (Finset.notMem_empty a.val a.prop).elim)
          atI
      intro z; apply (h z).trans; apply Eventually.of_forall; intro x
      change (∑ a : (∅ : Finset ℂ), r a / (x - a.val)) = 0; simp


end MeromorphicOn
