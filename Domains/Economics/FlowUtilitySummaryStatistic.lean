/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.SummaryStatistic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Flow utility in terms of the summary statistic is increasing and single-crossing

Let `Θ` and `X` be open sets of reals and `A` an open interval, `f (θ, a)` a twice continuously
differentiable summary statistic of a type `θ ∈ Θ` and a hidden action `a ∈ A`, and `u (θ, a, x)`
a twice continuously differentiable flow utility of type, action and decision `x ∈ X`. On the set
`D` of pairs `(θ, y)` with `θ ∈ Θ` and `y = f (θ, a)` for some `a ∈ A`, let `a (θ, y)` be the
action producing `y` (`summaryAction`) and `w (θ, y, x) = u (θ, a (θ, y), x)` (`flowUtility`).
Under the sign conditions of Lemma 2 of Eső and Szentes on the partial derivatives of `f` and `u`,
`D` is open, `a` is twice continuously differentiable on `D` and inverts `f` on `D`
(`a (θ, y) ∈ A` and `f (θ, a (θ, y)) = y`), and `w` is strictly increasing in `θ` and
single-crossing in `(θ, y)` and in `(θ, x)`.

## Main results

* `Domains.Economics.SummaryStatistic.flow_utility_single_crossing_of_isOpen`: the result for open
  sets of types and decisions.
* `WantedExt.Economics.FlowUtilitySingleCrossingWanted.flow_utility_single_crossing`: the case of
  nonempty open intervals of types, actions and decisions.

## Implementation notes

The second theorem keeps the full name and statement it had as a wanted statement in
`WantedExt.Economics.FlowUtilitySingleCrossingWanted` (`WantedExt/README.md`), so it is declared
in that namespace and its page stays linked. It follows from the first, whose proof uses neither
that types and decisions form intervals nor that the three sets are nonempty.

Since `f_a > 0`, each `f θ` is strictly increasing on the interval `A`, so the action producing
`y` is unique. The `C²` inverse function theorem for `(θ, a) ↦ (θ, f θ a)` shows that `D` is open
and that `a` agrees near each point of `D` with a component of a `C²` local inverse.
Differentiating `f θ (a (θ, y)) = y` gives `a_θ = -f_θ / f_a` and `a_y = 1 / f_a`, and the chain
rule gives `w_θ = u_θ + u_a a_θ`. The signs of `w_θ`, `w_{θy}` and `w_{θx}` then follow from the
hypotheses; the symmetry of the second derivative of `f` identifies `∂/∂a (f_θ)` with
`∂/∂θ (f_a)`.

## References

* [P. Eső and B. Szentes, *Dynamic contracting: An irrelevance theorem* (Lemma 2, p. 125, and its
  proof in Appendix A, pp. 135–136)][eso2017dynamic]
-/

open Filter Topology

namespace Domains.Economics.SummaryStatistic

/-- If `G` has derivative `G'` at `(θ, a)`, then `t ↦ G (t, a)` has derivative `G' (1, 0)` at
`θ`. -/
private theorem hasDerivAt_slice_fst {G : ℝ × ℝ → ℝ} {G' : ℝ × ℝ →L[ℝ] ℝ} {θ a : ℝ}
    (h : HasFDerivAt G G' (θ, a)) : HasDerivAt (fun t ↦ G (t, a)) (G' (1, 0)) θ :=
  h.comp_hasDerivAt θ ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ a))

/-- If `G` has derivative `G'` at `(θ, a)`, then `s ↦ G (θ, s)` has derivative `G' (0, 1)` at
`a`. -/
private theorem hasDerivAt_slice_snd {G : ℝ × ℝ → ℝ} {G' : ℝ × ℝ →L[ℝ] ℝ} {θ a : ℝ}
    (h : HasFDerivAt G G' (θ, a)) : HasDerivAt (fun s ↦ G (θ, s)) (G' (0, 1)) a :=
  h.comp_hasDerivAt a ((hasDerivAt_const a θ).prodMk (hasDerivAt_id' a))

/-- If `G` has derivative `G'` at `(θ, a, x)`, then `t ↦ G (t, a, x)` has derivative
`G' (1, 0, 0)` at `θ`. -/
private theorem hasDerivAt_slice_fst₃ {G : ℝ × ℝ × ℝ → ℝ} {G' : ℝ × ℝ × ℝ →L[ℝ] ℝ} {θ a x : ℝ}
    (h : HasFDerivAt G G' (θ, a, x)) : HasDerivAt (fun t ↦ G (t, a, x)) (G' (1, 0, 0)) θ :=
  h.comp_hasDerivAt θ ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ (a, x)))

/-- If `G` has derivative `G'` at `(θ, a, x)`, then `s ↦ G (θ, s, x)` has derivative
`G' (0, 1, 0)` at `a`. -/
private theorem hasDerivAt_slice_snd₃ {G : ℝ × ℝ × ℝ → ℝ} {G' : ℝ × ℝ × ℝ →L[ℝ] ℝ} {θ a x : ℝ}
    (h : HasFDerivAt G G' (θ, a, x)) : HasDerivAt (fun s ↦ G (θ, s, x)) (G' (0, 1, 0)) a :=
  h.comp_hasDerivAt a
    ((hasDerivAt_const a θ).prodMk ((hasDerivAt_id' a).prodMk (hasDerivAt_const a x)))

/-- If `G` has derivative `G'` at `(θ, a, x)`, then `s ↦ G (θ, a, s)` has derivative
`G' (0, 0, 1)` at `x`. -/
private theorem hasDerivAt_slice_thd₃ {G : ℝ × ℝ × ℝ → ℝ} {G' : ℝ × ℝ × ℝ →L[ℝ] ℝ} {θ a x : ℝ}
    (h : HasFDerivAt G G' (θ, a, x)) : HasDerivAt (fun s ↦ G (θ, a, s)) (G' (0, 0, 1)) x :=
  h.comp_hasDerivAt x
    ((hasDerivAt_const x θ).prodMk ((hasDerivAt_const x a).prodMk (hasDerivAt_id' x)))

/-- A continuous linear form `L` on `ℝ × ℝ` satisfies `L (s, t) = s L (1, 0) + t L (0, 1)`. -/
private theorem clm_apply_mk (L : ℝ × ℝ →L[ℝ] ℝ) (s t : ℝ) :
    L (s, t) = s * L (1, 0) + t * L (0, 1) := by
  have e : ((s, t) : ℝ × ℝ) = s • ((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- A continuous linear form `L` on `ℝ × ℝ × ℝ` satisfies
`L (1, d, 0) = L (1, 0, 0) + L (0, 1, 0) d`; `(1, d, 0)` is the velocity of `t ↦ (t, a t, x)`
when `a' = d`. -/
private theorem clm_apply_one_mk_zero (L : ℝ × ℝ × ℝ →L[ℝ] ℝ) (d : ℝ) :
    L (1, d, 0) = L (1, 0, 0) + L (0, 1, 0) * d := by
  have e : ((1, d, 0) : ℝ × ℝ × ℝ) =
      ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + d • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
    ext <;> simp
  rw [e, map_add, map_smul, smul_eq_mul, mul_comm d]

/-- If `G` is `C²` at `p`, the directional derivative `q ↦ fderiv ℝ G q v` has derivative
`w ↦ fderiv ℝ (fderiv ℝ G) p w v` at `p`. -/
private theorem hasFDerivAt_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} {p : E} (h : ContDiffAt ℝ 2 G p) (v : E) :
    HasFDerivAt (fun q ↦ fderiv ℝ G q v) ((fderiv ℝ (fderiv ℝ G) p).flip v) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) p :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  simpa only [ContinuousLinearMap.comp_zero, zero_add] using
    hd.hasFDerivAt.clm_apply (hasFDerivAt_const v p)

/-- If `G` is `C²` at `(θ, a)`, the `a`-derivative of `∂G/∂θ` and the `θ`-derivative of `∂G/∂a`
agree at `(θ, a)`. -/
private theorem deriv_slice_fderiv_comm {G : ℝ × ℝ → ℝ} {θ a : ℝ}
    (h : ContDiffAt ℝ 2 G (θ, a)) :
    deriv (fun s ↦ fderiv ℝ G (θ, s) (1, 0)) a =
      deriv (fun t ↦ fderiv ℝ G (t, a) (0, 1)) θ := by
  rw [(hasDerivAt_slice_snd (hasFDerivAt_fderiv_apply h (1, 0))).deriv,
    (hasDerivAt_slice_fst (hasFDerivAt_fderiv_apply h (0, 1))).deriv,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
  exact h.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)

/-- A function with positive derivative at each point of an interval is injective there. -/
private theorem injOn_of_deriv_pos {A : Set ℝ} (hAconn : A.OrdConnected)
    {g : ℝ → ℝ} (hpos : ∀ a ∈ A, 0 < deriv g a) : Set.InjOn g A :=
  (strictMonoOn_of_deriv_pos hAconn.convex
    (fun a ha ↦
      (differentiableAt_of_deriv_ne_zero (hpos a ha).ne').continuousAt.continuousWithinAt)
    fun a ha ↦ hpos a (interior_subset ha)).injOn

/-- If some `a ∈ A` has `f θ a = y`, the summary action at `(θ, y)` is such an action. -/
private theorem summaryAction_spec {f : ℝ → ℝ → ℝ} {A : Set ℝ} {θ y : ℝ}
    (h : ∃ a ∈ A, f θ a = y) :
    summaryAction f A θ y ∈ A ∧ f θ (summaryAction f A θ y) = y := by
  rw [summaryAction, dite_eq_left h]
  exact Classical.choose_spec h

/-- If `a ∈ A` and `f θ` is injective on `A`, the summary action at `(θ, f θ a)` is `a`. -/
private theorem summaryAction_apply {f : ℝ → ℝ → ℝ} {A : Set ℝ} {θ a : ℝ} (ha : a ∈ A)
    (hinj : Set.InjOn (f θ) A) : summaryAction f A θ (f θ a) = a :=
  have h := summaryAction_spec ⟨a, ha, rfl⟩
  hinj h.1 ha h.2

/-- The inverse function theorem for `(θ, a) ↦ (θ, f θ a)`: the summary set is a neighborhood
of each of its points, near which the summary action is `C²`. -/
private theorem summarySet_mem_nhds_and_contDiffAt {Θ A : Set ℝ} (hΘopen : IsOpen Θ)
    (hAopen : IsOpen A) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ f p.1 p.2) (Θ ×ˢ A))
    (hfa : ∀ θ ∈ Θ, ∀ a ∈ A, fderiv ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (θ, a) (0, 1) ≠ 0)
    (hinj : ∀ θ ∈ Θ, Set.InjOn (f θ) A) {p : ℝ × ℝ} (hp : p ∈ summarySet f Θ A) :
    summarySet f Θ A ∈ 𝓝 p ∧
      ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ summaryAction f A q.1 q.2) p := by
  obtain ⟨θ₀, y₀⟩ := p
  obtain ⟨ha₀A, ha₀⟩ := summaryAction_spec (θ := θ₀) (y := y₀) hp.2
  have hθ₀ : θ₀ ∈ Θ := hp.1
  set a₀ := summaryAction f A θ₀ y₀
  set F : ℝ × ℝ → ℝ := fun p ↦ f p.1 p.2
  have hS : Θ ×ˢ A ∈ 𝓝 (θ₀, a₀) := (hΘopen.prod hAopen).mem_nhds ⟨hθ₀, ha₀A⟩
  have hFC : ContDiffAt ℝ 2 F (θ₀, a₀) := hf.contDiffAt hS
  have hFd : HasFDerivAt F (fderiv ℝ F (θ₀, a₀)) (θ₀, a₀) :=
    (hFC.differentiableAt (by norm_num)).hasFDerivAt
  set F' := fderiv ℝ F (θ₀, a₀)
  let L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (ContinuousLinearEquiv.refl ℝ ℝ).skewProd
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (F' (0, 1)) (hfa θ₀ hθ₀ a₀ ha₀A)))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (F' (1, 0)))
  set G : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, F q)
  have hGC : ContDiffAt ℝ 2 G (θ₀, a₀) := contDiffAt_fst.prodMk hFC
  have hGd : HasFDerivAt G (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (θ₀, a₀) := by
    refine (hasFDerivAt_fst.prodMk hFd).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨s, t⟩ ↦ ?_)
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', clm_apply_mk F' s t,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.skewProd_apply,
      ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Prod.mk.injEq, true_and, L]
    ring
  have hGs := hGC.hasStrictFDerivAt hGd (by norm_num)
  have hGa : G (θ₀, a₀) = (θ₀, y₀) := by simp only [ha₀, G, F]
  have hgC : ContDiffAt ℝ 2 (hGs.localInverse G L (θ₀, a₀)) (θ₀, y₀) := by
    rw [← hGa]
    exact hGC.to_localInverse hGd (by norm_num)
  have hgimg := hGs.localInverse_apply_image
  have hright := hGs.eventually_right_inverse
  rw [hGa] at hright hgimg
  have hgS : ∀ᶠ q in 𝓝 (θ₀, y₀), hGs.localInverse G L (θ₀, a₀) q ∈ Θ ×ˢ A :=
    hgC.continuousAt.eventually_mem (by rw [hgimg]; exact hS)
  have key : ∀ᶠ q in 𝓝 (θ₀, y₀), q ∈ summarySet f Θ A ∧
      summaryAction f A q.1 q.2 = (hGs.localInverse G L (θ₀, a₀) q).2 := by
    filter_upwards [hright, hgS] with q hq hqS
    set r := hGs.localInverse G L (θ₀, a₀) q
    have e1 : r.1 = q.1 := (congrArg Prod.fst hq :)
    have e2 : f q.1 r.2 = q.2 := by rw [← e1]; exact (congrArg Prod.snd hq :)
    have hq1 : q.1 ∈ Θ := e1 ▸ hqS.1
    refine ⟨⟨hq1, r.2, hqS.2, e2⟩, ?_⟩
    rw [← e2]
    exact summaryAction_apply hqS.2 (hinj _ hq1)
  exact ⟨key.mono fun q hq ↦ hq.1,
    (contDiffAt_snd.comp _ hgC).congr_of_eventuallyEq (key.mono fun q hq ↦ hq.2)⟩

/-- Implicit differentiation of `f θ (summaryAction f A θ y) = y`: if the summary set is a
neighborhood of `(θ, y)`, the summary action `a` is differentiable at `(θ, y)`, `F'` is the
derivative of `(θ, a) ↦ f θ a` at `(θ, a (θ, y))` and `F' (0, 1) ≠ 0`, then
`a_θ = -F' (1, 0) / F' (0, 1)` and `a_y = 1 / F' (0, 1)` at `(θ, y)`. -/
private theorem hasDerivAt_summaryAction {Θ A : Set ℝ} {f : ℝ → ℝ → ℝ} {θ y : ℝ}
    {F' : ℝ × ℝ →L[ℝ] ℝ} (hD : summarySet f Θ A ∈ 𝓝 (θ, y))
    (hα : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ summaryAction f A q.1 q.2) (θ, y))
    (hF : HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1 p.2) F' (θ, summaryAction f A θ y))
    (hFa : F' (0, 1) ≠ 0) :
    HasDerivAt (fun t ↦ summaryAction f A t y) (-F' (1, 0) / F' (0, 1)) θ ∧
      HasDerivAt (fun s ↦ summaryAction f A θ s) (1 / F' (0, 1)) y := by
  have hαθ := hasDerivAt_slice_fst hα.hasFDerivAt
  have hαy := hasDerivAt_slice_snd hα.hasFDerivAt
  constructor
  · have hc := hF.comp_hasDerivAt θ ((hasDerivAt_id' θ).prodMk hαθ)
    have hev : (fun t ↦ f t (summaryAction f A t y)) =ᶠ[𝓝 θ] fun _ ↦ y :=
      ((continuous_id.prodMk continuous_const).continuousAt.eventually_mem hD).mono
        fun t ht ↦ (summaryAction_spec (θ := t) (y := y) ht.2).2
    have h0 := hc.unique ((hasDerivAt_const θ y).congr_of_eventuallyEq hev)
    rw [clm_apply_mk F'] at h0
    convert hαθ using 1
    rw [div_eq_iff hFa]
    linarith
  · have hc := hF.comp_hasDerivAt y ((hasDerivAt_const y θ).prodMk hαy)
    have hev : (fun s ↦ f θ (summaryAction f A θ s)) =ᶠ[𝓝 y] fun s ↦ s :=
      ((continuous_const.prodMk continuous_id).continuousAt.eventually_mem hD).mono
        fun s hs ↦ (summaryAction_spec (θ := θ) (y := s) hs.2).2
    have h0 := hc.unique ((hasDerivAt_id' y).congr_of_eventuallyEq hev)
    rw [clm_apply_mk F'] at h0
    convert hαy using 1
    rw [div_eq_iff hFa]
    linarith

/-- If `φ` agrees near `y` with `(P + Q * (-R / V)) ∘ β`, where `β' = 1 / V`, and at `β y`
`P' ≥ 0`, `Q' ≤ 0`, `Q ≤ 0`, `R ≥ 0`, `V > 0` and `V' R ≤ V R'`, then `φ' y ≥ 0`. This is the
sign of `w_{θy}`, with `P = u_θ`, `Q = u_a`, `R = f_θ` and `V = f_a` along the action
`β y = a (θ, y)`. -/
private theorem deriv_comp_add_mul_div_nonneg {φ P Q R V β : ℝ → ℝ} {y P' Q' R' V' : ℝ}
    (hφ : φ =ᶠ[𝓝 y] fun s ↦ P (β s) + Q (β s) * (-R (β s) / V (β s)))
    (hβ : HasDerivAt β (1 / V (β y)) y)
    (hP : HasDerivAt P P' (β y)) (hQ : HasDerivAt Q Q' (β y))
    (hR : HasDerivAt R R' (β y)) (hV : HasDerivAt V V' (β y))
    (hP' : 0 ≤ P') (hQ' : Q' ≤ 0) (hQ0 : Q (β y) ≤ 0) (hR0 : 0 ≤ R (β y))
    (hV0 : 0 < V (β y)) (hRV : V' * R (β y) ≤ V (β y) * R') :
    0 ≤ deriv φ y := by
  have hH : HasDerivAt (fun b ↦ P b + Q b * (-R b / V b))
      (P' + (Q' * (-R (β y) / V (β y)) +
        Q (β y) * ((-R' * V (β y) - -R (β y) * V') / V (β y) ^ 2))) (β y) :=
    hP.fun_add (hQ.fun_mul (hR.fun_neg.fun_div hV hV0.ne'))
  rw [((hH.comp y hβ).congr_of_eventuallyEq hφ).deriv]
  refine mul_nonneg ?_ (one_div_pos.mpr hV0).le
  have t2 : 0 ≤ Q' * (-R (β y) / V (β y)) := mul_nonneg_of_nonpos_of_nonpos hQ'
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR0) hV0.le)
  have t3 : 0 ≤ Q (β y) * ((-R' * V (β y) - -R (β y) * V') / V (β y) ^ 2) := by
    rw [← mul_div_assoc]
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos hQ0 (by linarith)) (sq_nonneg _)
  linarith

/-- If `φ` agrees near `x` with `P + Q * (-r / v)` for constants `r` and `v > 0`, and
`Q' r ≤ P' v`, then `φ' x ≥ 0`. This is the sign of `w_{θx}`, with `P = u_θ`, `Q = u_a`,
`r = f_θ` and `v = f_a`. -/
private theorem deriv_add_mul_div_nonneg {φ P Q : ℝ → ℝ} {x P' Q' r v : ℝ}
    (hφ : φ =ᶠ[𝓝 x] fun s ↦ P s + Q s * (-r / v))
    (hP : HasDerivAt P P' x) (hQ : HasDerivAt Q Q' x) (hv : 0 < v) (h5 : Q' * r ≤ P' * v) :
    0 ≤ deriv φ x := by
  rw [((hP.fun_add (hQ.mul_const _)).congr_of_eventuallyEq hφ).deriv]
  have h : Q' * r / v ≤ P' := (div_le_iff₀ hv).mpr h5
  have e : Q' * (-r / v) = -(Q' * r / v) := by ring
  linarith

/-- **Flow utility in terms of the summary statistic is increasing and single-crossing, for open
sets of types and decisions.** Let $\Theta$ and $X$ be open sets of real numbers and $A$ an open
interval of real numbers; each of them may be empty or unbounded, and $\Theta$ and $X$ need not be
intervals. Let $f(\theta, a)$ be a real function of two real variables, twice continuously
differentiable on $\Theta \times A$, and $u(\theta, a, x)$ a real function of three real
variables, twice continuously differentiable on $\Theta \times A \times X$. Subscripts denote
partial derivatives, each taken in one variable with the others fixed, in the order of the
subscripts: $u_{\theta a}$ is the derivative in $a$ of $u_\theta$, and $f_{a\theta}$ the
derivative in $\theta$ of $f_a$; a derivative that does not exist counts as $0$. Suppose that for
all $\theta \in \Theta$ and $a \in A$ we have $f_a > 0$, $f_\theta > 0$ and
$f_{aa} f_\theta \le f_a f_{a\theta}$, and that for all $\theta \in \Theta$, $a \in A$ and
$x \in X$ we have $u_\theta > 0$, $u_a < 0$, $u_{aa} \le 0$, $u_{\theta a} \ge 0$ and
$u_{ax} f_\theta \le u_{\theta x} f_a$. Let $D$ be the set of pairs $(\theta, y)$ with
$\theta \in \Theta$ and $y = f(\theta, a)$ for some $a \in A$.
For real $\theta$ and $y$, let $a(\theta, y)$ be an $a \in A$ with $f(\theta, a) = y$, picked by a
fixed choice function, when there is one, and $0$ otherwise, and let
$w(\theta, y, x) = u(\theta, a(\theta, y), x)$. Then $D$ is open, $a$ is twice continuously
differentiable on $D$, and for all $(\theta, y) \in D$ we have $a(\theta, y) \in A$ and
$f(\theta, a(\theta, y)) = y$, and, for all $x \in X$, $w_\theta > 0$, $w_{\theta y} \ge 0$ and
$w_{\theta x} \ge 0$ at $(\theta, y, x)$. If $\Theta$ or $A$ is empty then $D$ is empty, and if
$X$ is empty the claims about $w$ are vacuous.

Source: [P. Eső and B. Szentes, *Dynamic contracting: An irrelevance theorem* (Section 4.2, the
definition of w_t and Lemma 2, p. 125, with Section 2, p. 113, Assumption 2, p. 122,
Assumption 3, p. 123, and Assumption 5, p. 124; proof of Lemma 2 in Appendix A,
pp. 135–136)][eso2017dynamic]. The source states Lemma 2 for every period of a dynamic model
whose types form a closed interval, whose actions form an open interval and whose decisions lie
in $\mathbb{R}^n$ (Section 2), and its proof of the single crossing in type and decision treats
one-dimensional decisions only; this theorem is one period with one-dimensional decisions, for
types and decisions in any open sets. The source assumes continuous differentiability (Section 2
and Assumption 2(i)) and states Assumptions 3(i) and 5(iii)–(iv) with second partial
derivatives; this theorem assumes twice continuous differentiability. Of Assumptions 2–5, under
which the source states Lemma 2, it assumes, in derivative form, Assumption 2(ii) as the source's
proof reads it ($u_\theta > 0$, where the assumption asks only that $u$ increase strictly in
$\theta$), Assumption 3(i)–(ii) ($u_{aa} \le 0$ and $u_{\theta a} \ge 0$), and Assumption 5 with
part (ii), a lower bound $1/K$ on $f_a$ and $f_\theta$ for a positive integer $K$, weakened to
$f_a > 0$ and $f_\theta > 0$; it does not assume Assumptions 2(iii), 3(iii) and 4. The source
defines $a(\theta, y)$ by solving $f(\theta, a) = y$ for $a$, for every type and every value of
$f$ (p. 125); $D$ keeps the pairs for which a solution exists. The three sign conclusions are the
sign claims of the source's proof; $w_\theta > 0$ is stronger than the strict increase in $\theta$
that Assumption 2(ii), applied to $w$ in Lemma 2, asks for. The extension to types and decisions
in open sets that need not be intervals, the openness of $D$ and the twice continuous
differentiability of $a$ on $D$ are derived here. -/
public theorem flow_utility_single_crossing_of_isOpen
    {Θ A X : Set ℝ}
    (hΘopen : IsOpen Θ) (hAopen : IsOpen A) (hAconn : A.OrdConnected) (hXopen : IsOpen X)
    (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => f p.1 p.2) (Θ ×ˢ A))
    (hu : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2)
      (Θ ×ˢ (A ×ˢ X)))
    (h1 : ∀ θ ∈ Θ, ∀ a ∈ A,
      0 < deriv (f θ) a ∧ 0 < deriv (fun θ' => f θ' a) θ)
    (h2 : ∀ θ ∈ Θ, ∀ a ∈ A, ∀ x ∈ X,
      0 < deriv (fun θ' => u θ' a x) θ ∧ deriv (fun a' => u θ a' x) a < 0)
    (h3 : ∀ θ ∈ Θ, ∀ a ∈ A, ∀ x ∈ X,
      deriv (fun a' => deriv (fun a'' => u θ a'' x) a') a ≤ 0 ∧
      0 ≤ deriv (fun a' => deriv (fun θ' => u θ' a' x) θ) a)
    (h4 : ∀ θ ∈ Θ, ∀ a ∈ A,
      deriv (fun a' => deriv (f θ) a') a * deriv (fun θ' => f θ' a) θ ≤
      deriv (f θ) a * deriv (fun θ' => deriv (f θ') a) θ)
    (h5 : ∀ θ ∈ Θ, ∀ a ∈ A, ∀ x ∈ X,
      deriv (fun x' => deriv (fun a' => u θ a' x') a) x *
        deriv (fun θ' => f θ' a) θ ≤
      deriv (fun x' => deriv (fun θ' => u θ' a x') θ) x * deriv (f θ) a) :
    IsOpen (summarySet f Θ A) ∧
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => summaryAction f A p.1 p.2)
      (summarySet f Θ A) ∧
    (∀ θ y, (θ, y) ∈ summarySet f Θ A →
      summaryAction f A θ y ∈ A ∧
      f θ (summaryAction f A θ y) = y) ∧
    ∀ θ y, (θ, y) ∈ summarySet f Θ A → ∀ x ∈ X,
      0 < deriv (fun θ' => flowUtility u f A θ' y x) θ ∧
      0 ≤ deriv (fun y' =>
        deriv (fun θ' => flowUtility u f A θ' y' x) θ) y ∧
      0 ≤ deriv (fun x' =>
        deriv (fun θ' => flowUtility u f A θ' y x') θ) x := by
  set F : ℝ × ℝ → ℝ := fun p ↦ f p.1 p.2
  set U : ℝ × ℝ × ℝ → ℝ := fun p ↦ u p.1 p.2.1 p.2.2
  have hFC : ∀ θ ∈ Θ, ∀ a ∈ A, ContDiffAt ℝ 2 F (θ, a) := fun θ hθ a ha ↦
    hf.contDiffAt ((hΘopen.prod hAopen).mem_nhds ⟨hθ, ha⟩)
  have hUC : ∀ θ ∈ Θ, ∀ a ∈ A, ∀ x ∈ X, ContDiffAt ℝ 2 U (θ, a, x) := fun θ hθ a ha x hx ↦
    hu.contDiffAt ((hΘopen.prod (hAopen.prod hXopen)).mem_nhds ⟨hθ, ha, hx⟩)
  have hFd : ∀ θ ∈ Θ, ∀ a ∈ A, HasFDerivAt F (fderiv ℝ F (θ, a)) (θ, a) := fun θ hθ a ha ↦
    ((hFC θ hθ a ha).differentiableAt (by norm_num)).hasFDerivAt
  have hUd : ∀ θ ∈ Θ, ∀ a ∈ A, ∀ x ∈ X, HasFDerivAt U (fderiv ℝ U (θ, a, x)) (θ, a, x) :=
    fun θ hθ a ha x hx ↦ ((hUC θ hθ a ha x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hfθ : ∀ θ ∈ Θ, ∀ a ∈ A, deriv (fun θ' ↦ f θ' a) θ = fderiv ℝ F (θ, a) (1, 0) :=
    fun θ hθ a ha ↦ (hasDerivAt_slice_fst (hFd θ hθ a ha)).deriv
  have hfa : ∀ θ ∈ Θ, ∀ a ∈ A, deriv (f θ) a = fderiv ℝ F (θ, a) (0, 1) :=
    fun θ hθ a ha ↦ (hasDerivAt_slice_snd (hFd θ hθ a ha)).deriv
  have huθ : ∀ θ ∈ Θ, ∀ a ∈ A, ∀ x ∈ X,
      deriv (fun θ' ↦ u θ' a x) θ = fderiv ℝ U (θ, a, x) (1, 0, 0) :=
    fun θ hθ a ha x hx ↦ (hasDerivAt_slice_fst₃ (hUd θ hθ a ha x hx)).deriv
  have hua : ∀ θ ∈ Θ, ∀ a ∈ A, ∀ x ∈ X,
      deriv (fun a' ↦ u θ a' x) a = fderiv ℝ U (θ, a, x) (0, 1, 0) :=
    fun θ hθ a ha x hx ↦ (hasDerivAt_slice_snd₃ (hUd θ hθ a ha x hx)).deriv
  have hfa_pos : ∀ θ ∈ Θ, ∀ a ∈ A, 0 < fderiv ℝ F (θ, a) (0, 1) := fun θ hθ a ha ↦
    hfa θ hθ a ha ▸ (h1 θ hθ a ha).1
  have hfθ_pos : ∀ θ ∈ Θ, ∀ a ∈ A, 0 < fderiv ℝ F (θ, a) (1, 0) := fun θ hθ a ha ↦
    hfθ θ hθ a ha ▸ (h1 θ hθ a ha).2
  have hinj : ∀ θ ∈ Θ, Set.InjOn (f θ) A := fun θ hθ ↦
    injOn_of_deriv_pos hAconn fun a ha ↦ (h1 θ hθ a ha).1
  have hloc : ∀ p ∈ summarySet f Θ A, summarySet f Θ A ∈ 𝓝 p ∧
      ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ summaryAction f A q.1 q.2) p := fun p hp ↦
    summarySet_mem_nhds_and_contDiffAt hΘopen hAopen hf
      (fun θ hθ a ha ↦ (hfa_pos θ hθ a ha).ne') hinj hp
  have hspec : ∀ θ y, (θ, y) ∈ summarySet f Θ A →
      summaryAction f A θ y ∈ A ∧ f θ (summaryAction f A θ y) = y :=
    fun θ y h ↦ summaryAction_spec (θ := θ) (y := y) h.2
  have hα : ∀ θ y, (θ, y) ∈ summarySet f Θ A →
      HasDerivAt (fun t ↦ summaryAction f A t y)
        (-fderiv ℝ F (θ, summaryAction f A θ y) (1, 0) /
          fderiv ℝ F (θ, summaryAction f A θ y) (0, 1)) θ ∧
      HasDerivAt (fun s ↦ summaryAction f A θ s)
        (1 / fderiv ℝ F (θ, summaryAction f A θ y) (0, 1)) y :=
    fun θ y h ↦ hasDerivAt_summaryAction (hloc _ h).1
      ((hloc _ h).2.differentiableAt (by norm_num)) (hFd θ h.1 _ (hspec θ y h).1)
      (hfa_pos θ h.1 _ (hspec θ y h).1).ne'
  have hw : ∀ θ y, (θ, y) ∈ summarySet f Θ A → ∀ x ∈ X,
      HasDerivAt (fun θ' ↦ flowUtility u f A θ' y x)
        (fderiv ℝ U (θ, summaryAction f A θ y, x) (1, 0, 0) +
          fderiv ℝ U (θ, summaryAction f A θ y, x) (0, 1, 0) *
            (-fderiv ℝ F (θ, summaryAction f A θ y) (1, 0) /
              fderiv ℝ F (θ, summaryAction f A θ y) (0, 1))) θ := by
    intro θ y h x hx
    have hc := (hUd θ h.1 _ (hspec θ y h).1 x hx).comp_hasDerivAt θ
      ((hasDerivAt_id' θ).prodMk ((hα θ y h).1.prodMk (hasDerivAt_const θ x)))
    rwa [clm_apply_one_mk_zero (fderiv ℝ U _)] at hc
  refine ⟨isOpen_iff_mem_nhds.mpr fun p hp ↦ (hloc p hp).1,
    fun p hp ↦ (hloc p hp).2.contDiffWithinAt, hspec, ?_⟩
  intro θ y h x hx
  obtain ⟨haA, -⟩ := hspec θ y h
  have hθ : θ ∈ Θ := h.1
  set a := summaryAction f A θ y
  have hC := hUC θ hθ a haA x hx
  have h2' := h2 θ hθ a haA x hx
  rw [huθ θ hθ a haA x hx, hua θ hθ a haA x hx] at h2'
  refine ⟨?_, ?_, ?_⟩
  · rw [(hw θ y h x hx).deriv]
    exact add_pos h2'.1 (mul_pos_of_neg_of_neg h2'.2
      (div_neg_of_neg_of_pos (neg_neg_of_pos (hfθ_pos θ hθ a haA)) (hfa_pos θ hθ a haA)))
  · have h3' := h3 θ hθ a haA x hx
    rw [(eventuallyEq_of_mem (hAopen.mem_nhds haA) fun b hb ↦ hua θ hθ b hb x hx).deriv_eq,
      (eventuallyEq_of_mem (hAopen.mem_nhds haA) fun b hb ↦ huθ θ hθ b hb x hx).deriv_eq]
      at h3'
    have h4' := h4 θ hθ a haA
    rw [(eventuallyEq_of_mem (hAopen.mem_nhds haA) fun b hb ↦ hfa θ hθ b hb).deriv_eq,
      (eventuallyEq_of_mem (hΘopen.mem_nhds hθ) fun t ht ↦ hfa t ht a haA).deriv_eq,
      hfθ θ hθ a haA, hfa θ hθ a haA, ← deriv_slice_fderiv_comm (hFC θ hθ a haA)] at h4'
    have hev : ∀ᶠ y' in 𝓝 y, (θ, y') ∈ summarySet f Θ A :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually_mem (hloc _ h).1
    have hFC' := hFC θ hθ a haA
    exact deriv_comp_add_mul_div_nonneg (β := fun s ↦ summaryAction f A θ s)
      (P := fun b ↦ fderiv ℝ U (θ, b, x) (1, 0, 0))
      (Q := fun b ↦ fderiv ℝ U (θ, b, x) (0, 1, 0))
      (R := fun b ↦ fderiv ℝ F (θ, b) (1, 0)) (V := fun b ↦ fderiv ℝ F (θ, b) (0, 1))
      (hev.mono fun y' hy' ↦ (hw θ y' hy' x hx).deriv) (hα θ y h).2
      (hasDerivAt_slice_snd₃ (hasFDerivAt_fderiv_apply hC (1, 0, 0))).differentiableAt.hasDerivAt
      (hasDerivAt_slice_snd₃ (hasFDerivAt_fderiv_apply hC (0, 1, 0))).differentiableAt.hasDerivAt
      (hasDerivAt_slice_snd (hasFDerivAt_fderiv_apply hFC' (1, 0))).differentiableAt.hasDerivAt
      (hasDerivAt_slice_snd (hasFDerivAt_fderiv_apply hFC' (0, 1))).differentiableAt.hasDerivAt
      h3'.2 h3'.1 h2'.2.le (hfθ_pos θ hθ a haA).le (hfa_pos θ hθ a haA) h4'
  · have h5' := h5 θ hθ a haA x hx
    rw [(eventuallyEq_of_mem (hXopen.mem_nhds hx) fun s hs ↦ hua θ hθ a haA s hs).deriv_eq,
      (eventuallyEq_of_mem (hXopen.mem_nhds hx) fun s hs ↦ huθ θ hθ a haA s hs).deriv_eq,
      hfθ θ hθ a haA, hfa θ hθ a haA] at h5'
    exact deriv_add_mul_div_nonneg
      (P := fun s ↦ fderiv ℝ U (θ, a, s) (1, 0, 0))
      (Q := fun s ↦ fderiv ℝ U (θ, a, s) (0, 1, 0))
      (eventuallyEq_of_mem (hXopen.mem_nhds hx) fun s hs ↦ (hw θ y h s hs).deriv)
      (hasDerivAt_slice_thd₃ (hasFDerivAt_fderiv_apply hC (1, 0, 0))).differentiableAt.hasDerivAt
      (hasDerivAt_slice_thd₃ (hasFDerivAt_fderiv_apply hC (0, 1, 0))).differentiableAt.hasDerivAt
      (hfa_pos θ hθ a haA) h5'

end Domains.Economics.SummaryStatistic

namespace WantedExt.Economics.FlowUtilitySingleCrossingWanted

open Domains.Economics.SummaryStatistic

-- `hΘconn`, `hΘne`, `hAne`, `hXconn` and `hXne` belong to the wanted statement, which keeps its
-- binder names; `flow_utility_single_crossing_of_isOpen` is the version without them.
set_option linter.unusedVariables false in
/-- **Flow utility in terms of the summary statistic is increasing and
single-crossing** (one period of Lemma 2 of Eső–Szentes with one-dimensional
decisions). Let `Θ`, `A` and `X` be open intervals (possibly unbounded, encoded
as nonempty open `OrdConnected` sets of reals), `f` a twice continuously
differentiable summary statistic on `Θ × A` and `u` a twice continuously
differentiable flow utility on `Θ × A × X`. Subscripts denote partial derivatives
taken with `deriv` (a derivative that does not exist is `0` by convention); mixed
partials differentiate in subscript order, e.g. `u_{θa} = ∂/∂a (∂u/∂θ)`. Suppose
that on their domains `f_a > 0` and `f_θ > 0`; `u_θ > 0` and `u_a < 0`;
`u_{aa} ≤ 0` and `u_{θa} ≥ 0`; `f_{aa} f_θ ≤ f_a f_{aθ}`; and
`u_{θx} f_a ≥ u_{ax} f_θ`. With `D` the `summarySet`, `a` the `summaryAction`
and `w` the `flowUtility`, `D` is open, `a` is twice continuously differentiable
on `D`, `a` inverts `f` on `D`, and on `D × X` the utility `w` is strictly
increasing in `θ` (`w_θ > 0`) and satisfies `w_{θy} ≥ 0` (single crossing in type
and summary statistic) and `w_{θx} ≥ 0` (single crossing in type and decision).

The hypotheses that `Θ` and `X` are order-connected and that `Θ`, `A` and `X` are nonempty are
not needed: `Domains.Economics.SummaryStatistic.flow_utility_single_crossing_of_isOpen` is the
version without them, for open sets `Θ` and `X` and an open interval `A`, and this theorem is
proved from it.

Source: [P. Eső and B. Szentes, *Dynamic contracting: An irrelevance theorem* (Section 4.2,
the definition of w_t and Lemma 2, p. 125, with Assumption 2(ii)–(iii), p. 122,
Assumption 3(i)–(ii), p. 123, and Assumption 5, p. 124; proof of Lemma 2 in Appendix A,
pp. 135–136)][eso2017dynamic]. This states one period of the lemma with one-dimensional
decisions, the case the source's proof treats, on open intervals of types and decisions (the
source's types form a closed interval), and assumes twice continuous differentiability, which
the proof uses; the source assumes continuous differentiability and states Assumptions 3(i) and
5(iii)–(iv) with second partial derivatives. It takes `u_θ > 0`, as the source's proof of
Lemma 2 reads Assumption 2(ii), and concludes `w_θ > 0`, both stronger than strict increase in
`θ`, and it weakens Assumption 5(ii) to `f_a > 0` and `f_θ > 0`. The openness of `D` and the
twice continuous differentiability of `a` on `D` are derived here. -/
@[nolint unusedArguments]
public theorem flow_utility_single_crossing
    {Θ A X : Set ℝ}
    (hΘopen : IsOpen Θ) (hΘconn : Θ.OrdConnected) (hΘne : Θ.Nonempty)
    (hAopen : IsOpen A) (hAconn : A.OrdConnected) (hAne : A.Nonempty)
    (hXopen : IsOpen X) (hXconn : X.OrdConnected) (hXne : X.Nonempty)
    (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => f p.1 p.2) (Θ ×ˢ A))
    (hu : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2)
      (Θ ×ˢ (A ×ˢ X)))
    (h1 : ∀ θ ∈ Θ, ∀ a ∈ A,
      0 < deriv (f θ) a ∧ 0 < deriv (fun θ' => f θ' a) θ)
    (h2 : ∀ θ ∈ Θ, ∀ a ∈ A, ∀ x ∈ X,
      0 < deriv (fun θ' => u θ' a x) θ ∧ deriv (fun a' => u θ a' x) a < 0)
    (h3 : ∀ θ ∈ Θ, ∀ a ∈ A, ∀ x ∈ X,
      deriv (fun a' => deriv (fun a'' => u θ a'' x) a') a ≤ 0 ∧
      0 ≤ deriv (fun a' => deriv (fun θ' => u θ' a' x) θ) a)
    (h4 : ∀ θ ∈ Θ, ∀ a ∈ A,
      deriv (fun a' => deriv (f θ) a') a * deriv (fun θ' => f θ' a) θ ≤
      deriv (f θ) a * deriv (fun θ' => deriv (f θ') a) θ)
    (h5 : ∀ θ ∈ Θ, ∀ a ∈ A, ∀ x ∈ X,
      deriv (fun x' => deriv (fun a' => u θ a' x') a) x *
        deriv (fun θ' => f θ' a) θ ≤
      deriv (fun x' => deriv (fun θ' => u θ' a x') θ) x * deriv (f θ) a) :
    IsOpen (summarySet f Θ A) ∧
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => summaryAction f A p.1 p.2)
      (summarySet f Θ A) ∧
    (∀ θ y, (θ, y) ∈ summarySet f Θ A →
      summaryAction f A θ y ∈ A ∧
      f θ (summaryAction f A θ y) = y) ∧
    ∀ θ y, (θ, y) ∈ summarySet f Θ A → ∀ x ∈ X,
      0 < deriv (fun θ' => flowUtility u f A θ' y x) θ ∧
      0 ≤ deriv (fun y' =>
        deriv (fun θ' => flowUtility u f A θ' y' x) θ) y ∧
      0 ≤ deriv (fun x' =>
        deriv (fun θ' => flowUtility u f A θ' y x') θ) x :=
  flow_utility_single_crossing_of_isOpen hΘopen hAopen hAconn hXopen f u hf hu h1 h2 h3 h4 h5

end WantedExt.Economics.FlowUtilitySingleCrossingWanted
