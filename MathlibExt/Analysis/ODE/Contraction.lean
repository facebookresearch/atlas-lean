/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Contracting systems and the matrix measure

A system `ẋ = f(x, t)` on a real normed space `E` is contracting when any two of its solutions
converge to each other exponentially. The matrix measure (logarithmic norm) of a continuous linear
operator `A` on `E`, for the operator norm induced by the norm of `E`, is
`μ(A) = lim_{h ↓ 0} (‖1 + h A‖ - 1) / h`. A negative bound `μ(Θ J Θ⁻¹) ≤ -c` on the generalized
Jacobian of the field, for a fixed continuous linear automorphism `Θ` of `E`, makes the system
contracting.

## Main definitions

* `matrixMeasure A`: the matrix measure of `A`, defined as the infimum over `h > 0` of
  `(‖1 + h A‖ - 1) / h`.
* `IsContractingWith f c K`: any two solutions of `ẋ = f(x, t)` on `[0, ∞)` satisfy
  `‖x(t) - y(t)‖ ≤ K e^{-c t} ‖x(0) - y(0)‖`; `IsContracting f`: this holds for some `c > 0`
  and some `K`.

## Main results

* `tendsto_matrixMeasure`: on a nonzero space, `(‖1 + h A‖ - 1) / h → matrixMeasure A` as
  `h ↓ 0`.
* `norm_sub_le_of_matrixMeasure_le`: on a convex set `s`, if `μ(Θ J(x, t) Θ⁻¹) ≤ -c` for all
  `x ∈ s` and `t ≥ t₀`, then any two solutions on `[t₀, ∞)` staying in `s` satisfy
  `‖Θ (x(t) - y(t))‖ ≤ e^{-c (t - t₀)} ‖Θ (x(t₀) - y(t₀))‖`.
* `isContracting_of_matrixMeasure_le`: if `μ(Θ J(x, t) Θ⁻¹) ≤ -c < 0` for all `x` and `t ≥ 0`,
  the system is contracting.

## Implementation notes

* The quotients `(‖1 + h A‖ - 1) / h` do not decrease in `h`, since `1 + h₁ A` is a convex
  combination of `1` and `1 + h₂ A` for `0 < h₁ ≤ h₂`, and they are at least `-‖A‖` on a nonzero
  space. So their infimum over `h > 0` is their limit as `h ↓ 0`, which is how the source defines
  the matrix measure (`tendsto_matrixMeasure`). On the zero space every quotient is `-1 / h`, the
  infimum of the reals is the junk value `0`, and every solution is constant anyway.
* A solution on `[t₀, ∞)` is a curve with derivative `f(x(t), t)` within `[t₀, ∞)` at every
  `t ≥ t₀` (`IsForwardSolution`). The field needs no regularity in `t`: at each time, only the
  field at that time is used.
* Proof of `norm_sub_le_of_matrixMeasure_le`. For a time `t`, the map
  `u ↦ u + h Θ f(Θ⁻¹ u, t)` has derivative `1 + h Θ J Θ⁻¹`. On the segment from `Θ y(t)` to
  `Θ x(t)`, by compactness and the monotonicity of the quotients, its norm is at most
  `1 - h (c - ε)` for all small `h`, so the mean value inequality shrinks the `Θ`-distance of the
  two points by that factor. Comparing with the first-order expansion of the solutions bounds the
  right Dini derivative of `‖Θ (x - y)‖` by `-c ‖Θ (x - y)‖`, and Mathlib's Grönwall inequality
  (`le_gronwallBound_of_liminf_deriv_right_le`) gives the exponential bound.
* The Jacobian is assumed continuous in `x`, as for the source's smooth fields; the uniform bound
  on the segment uses it.

## References

* G. Russo and J.-J. E. Slotine, "Global convergence of quorum-sensing networks", Phys. Rev. E 82
  (2010), 041919; numbering of arXiv:1003.5704v2 (the version read): §2.1, Theorem 1 (contracting
  systems and the generalized Jacobian) and Table 1 (the matrix measures of the norms `|·|₁`,
  `|·|₂` and `|·|∞`).
* G. Russo, M. di Bernardo and E. D. Sontag, "Global entrainment of transcriptional systems to
  periodic inputs", PLoS Comput. Biol. 6(4) (2010), e1000739: Introduction, "Mathematical tools"
  (the matrix measure as a limit, and Theorem 1, global contraction on a convex set).
-/

@[expose] public section

open Set Filter Topology

namespace MathlibExt.Analysis.ODE.Contraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The matrix measure -/

/-- **Matrix measure.** The matrix measure (logarithmic norm) of a continuous linear operator `A`
on a real normed space `E`, for the operator norm induced by the norm of `E`: the infimum over
`h > 0` of `(‖1 + h A‖ - 1) / h`.

Source: introduced here, for the matrix measure of G. Russo, M. di Bernardo and E. D. Sontag,
"Global entrainment of transcriptional systems to periodic inputs", PLoS Comput. Biol. 6(4)
(2010), e1000739, Introduction, "Mathematical tools", which is stated there as the limit of
`(‖I + h A‖ - 1) / h` as `h ↓ 0`, for real square matrices and the matrix norm induced by a
vector norm on `ℝⁿ`. -/
noncomputable def matrixMeasure (A : E →L[ℝ] E) : ℝ :=
  ⨅ h : Ioi (0 : ℝ), (‖1 + (h : ℝ) • A‖ - 1) / h

/-- The difference quotients of the operator norm that define the matrix measure do not decrease
in `h`. -/
private theorem quotient_mono (A : E →L[ℝ] E) {h₁ h₂ : ℝ} (h₁0 : 0 < h₁) (h₁₂ : h₁ ≤ h₂) :
    (‖1 + h₁ • A‖ - 1) / h₁ ≤ (‖1 + h₂ • A‖ - 1) / h₂ := by
  have h₂0 : 0 < h₂ := lt_of_lt_of_le h₁0 h₁₂
  set θ := h₁ / h₂ with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := div_le_one_of_le₀ h₁₂ h₂0.le
  have hθh : θ * h₂ = h₁ := by rw [hθ]; field_simp
  have hdecomp : (1 : E →L[ℝ] E) + h₁ • A = (1 - θ) • (1 : E →L[ℝ] E) + θ • (1 + h₂ • A) := by
    rw [smul_add, smul_smul, hθh, sub_smul, one_smul]
    abel
  have hnorm : ‖(1 : E →L[ℝ] E) + h₁ • A‖ ≤ (1 - θ) + θ * ‖1 + h₂ • A‖ := by
    rw [hdecomp]
    calc ‖(1 - θ) • (1 : E →L[ℝ] E) + θ • (1 + h₂ • A)‖
        ≤ ‖(1 - θ) • (1 : E →L[ℝ] E)‖ + ‖θ • (1 + h₂ • A)‖ := norm_add_le _ _
      _ = (1 - θ) * ‖(1 : E →L[ℝ] E)‖ + θ * ‖1 + h₂ • A‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg hθ0]
      _ ≤ (1 - θ) * 1 + θ * ‖1 + h₂ • A‖ := by
          gcongr
          exact ContinuousLinearMap.norm_id_le
      _ = (1 - θ) + θ * ‖1 + h₂ • A‖ := by ring
  rw [div_le_div_iff₀ h₁0 h₂0]
  have : (‖(1 : E →L[ℝ] E) + h₁ • A‖ - 1) ≤ θ * (‖1 + h₂ • A‖ - 1) := by linarith
  calc (‖(1 : E →L[ℝ] E) + h₁ • A‖ - 1) * h₂ ≤ θ * (‖1 + h₂ • A‖ - 1) * h₂ :=
        mul_le_mul_of_nonneg_right this h₂0.le
    _ = (‖1 + h₂ • A‖ - 1) * h₁ := by rw [← hθh]; ring

private theorem neg_norm_le_quotient [Nontrivial E] (A : E →L[ℝ] E) {h : ℝ} (hh : 0 < h) :
    -‖A‖ ≤ (‖1 + h • A‖ - 1) / h := by
  rw [le_div_iff₀ hh]
  have h1 : ‖(1 : E →L[ℝ] E)‖ = 1 := norm_one
  have h2 : ‖(1 : E →L[ℝ] E)‖ - ‖h • A‖ ≤ ‖1 + h • A‖ := by
    have := norm_add_le ((1 : E →L[ℝ] E) + h • A) (-(h • A))
    have h3 : (1 : E →L[ℝ] E) + h • A + -(h • A) = 1 := by abel
    rw [h3, norm_neg] at this
    linarith
  rw [norm_smul, Real.norm_of_nonneg hh.le, h1] at h2
  nlinarith

private theorem bddBelow_quotient [Nontrivial E] (A : E →L[ℝ] E) :
    BddBelow (range fun h : Ioi (0 : ℝ) => (‖1 + (h : ℝ) • A‖ - 1) / h) :=
  ⟨-‖A‖, by
    rintro _ ⟨h, rfl⟩
    exact neg_norm_le_quotient A h.2⟩

theorem matrixMeasure_le_quotient [Nontrivial E] (A : E →L[ℝ] E) {h : ℝ} (hh : 0 < h) :
    matrixMeasure A ≤ (‖1 + h • A‖ - 1) / h :=
  ciInf_le (bddBelow_quotient A) (⟨h, hh⟩ : Ioi (0 : ℝ))

theorem neg_norm_le_matrixMeasure [Nontrivial E] (A : E →L[ℝ] E) : -‖A‖ ≤ matrixMeasure A :=
  le_ciInf fun h => neg_norm_le_quotient A h.2

theorem exists_quotient_lt_of_matrixMeasure_lt {A : E →L[ℝ] E} {r : ℝ}
    (hr : matrixMeasure A < r) : ∃ h > 0, (‖1 + h • A‖ - 1) / h < r := by
  obtain ⟨⟨h, hh⟩, hlt⟩ := exists_lt_of_ciInf_lt hr
  exact ⟨h, hh, hlt⟩

/-- **Matrix measure as a limit.** On a nonzero real normed space, the matrix measure of a
continuous linear operator `A` is the limit of `(‖1 + h A‖ - 1) / h` as `h` tends to `0` from
above.

Source: G. Russo, M. di Bernardo and E. D. Sontag, "Global entrainment of transcriptional systems
to periodic inputs", PLoS Comput. Biol. 6(4) (2010), e1000739, Introduction, "Mathematical tools",
which states that the limit exists and is monotonic, for real square matrices. -/
theorem tendsto_matrixMeasure [Nontrivial E] (A : E →L[ℝ] E) :
    Tendsto (fun h : ℝ => (‖1 + h • A‖ - 1) / h) (𝓝[>] 0) (𝓝 (matrixMeasure A)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact lt_of_lt_of_le ha (matrixMeasure_le_quotient A hh)
  · obtain ⟨h₁, hh₁, hlt⟩ := exists_quotient_lt_of_matrixMeasure_lt hb
    filter_upwards [Ioo_mem_nhdsGT hh₁] with h hh
    exact lt_of_le_of_lt (quotient_mono A hh.1 hh.2.le) hlt

private theorem norm_one_add_smul_smul_one [Nontrivial E] (a h : ℝ) :
    ‖(1 : E →L[ℝ] E) + h • a • (1 : E →L[ℝ] E)‖ = |1 + h * a| := by
  have : (1 : E →L[ℝ] E) + h • a • (1 : E →L[ℝ] E) = (1 + h * a) • (1 : E →L[ℝ] E) := by
    rw [smul_smul, add_smul, one_smul]
  rw [this, norm_smul, norm_one, mul_one, Real.norm_eq_abs]

theorem matrixMeasure_smul_one [Nontrivial E] (a : ℝ) :
    matrixMeasure (a • (1 : E →L[ℝ] E)) = a := by
  refine le_antisymm ?_ (le_ciInf fun h => ?_)
  · -- for small `h`, the quotient is `a`
    obtain ⟨h, hh, hsmall⟩ : ∃ h : ℝ, 0 < h ∧ 0 ≤ 1 + h * a := by
      refine ⟨1 / (|a| + 1), by positivity, ?_⟩
      have h1 : 0 < |a| + 1 := by positivity
      have h2 : |1 / (|a| + 1) * a| < 1 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (|a| + 1)), div_mul_eq_mul_div,
          one_mul, div_lt_one h1]
        linarith
      linarith [neg_abs_le (1 / (|a| + 1) * a)]
    calc matrixMeasure (a • (1 : E →L[ℝ] E))
        ≤ (‖1 + h • a • (1 : E →L[ℝ] E)‖ - 1) / h := matrixMeasure_le_quotient _ hh
      _ = a := by
          rw [norm_one_add_smul_smul_one, abs_of_nonneg hsmall]
          field_simp
          ring
  · have hh : (0 : ℝ) < h := h.2
    rw [norm_one_add_smul_smul_one, le_div_iff₀ hh]
    linarith [le_abs_self (1 + (h : ℝ) * a)]

/-! ### Contracting systems -/

-- A solution of `ẋ = f(x, t)` on `[t₀, ∞)`: a curve with derivative `f(x(t), t)` within `[t₀, ∞)`
-- at every `t ≥ t₀`, so a two-sided derivative after `t₀` and a right derivative at `t₀`.
def IsForwardSolution (f : E → ℝ → E) (t₀ : ℝ) (x : ℝ → E) : Prop :=
  ∀ t, t₀ ≤ t → HasDerivWithinAt x (f (x t) t) (Ici t₀) t

/-- **Contracting system with a given rate.** The system `ẋ = f(x, t)` on a real normed space `E`
is contracting with rate `c` and gain `K` if any two of its solutions `x`, `y` on `[0, ∞)` satisfy
`‖x(t) - y(t)‖ ≤ K e^{-c t} ‖x(0) - y(0)‖` for every `t ≥ 0`. A solution on `[0, ∞)` is a curve
with derivative `f(x(t), t)` at every `t > 0` and right derivative `f(x(0), 0)` at `0`.

Source: introduced here, for the contracting systems of G. Russo and J.-J. E. Slotine, "Global
convergence of quorum-sensing networks", Phys. Rev. E 82 (2010), 041919; numbering of
arXiv:1003.5704v2 (the version read), §2.1, Theorem 1, which are stated there as the smooth
systems on `ℝᵐ` whose trajectories converge exponentially to each other, at the rate `λ`. -/
def IsContractingWith (f : E → ℝ → E) (c K : ℝ) : Prop :=
  ∀ x y : ℝ → E, IsForwardSolution f 0 x → IsForwardSolution f 0 y → ∀ t, 0 ≤ t →
    ‖x t - y t‖ ≤ K * Real.exp (-(c * t)) * ‖x 0 - y 0‖

/-- **Contracting system.** The system `ẋ = f(x, t)` on a real normed space `E` is contracting if
it is contracting with some rate `c > 0` and some gain `K` (`IsContractingWith`): any two of its
solutions on `[0, ∞)` converge to each other exponentially.

Source: introduced here, for the contracting systems of G. Russo and J.-J. E. Slotine, "Global
convergence of quorum-sensing networks", Phys. Rev. E 82 (2010), 041919; numbering of
arXiv:1003.5704v2 (the version read), §2.1, Theorem 1, which are stated there as the smooth
systems on `ℝᵐ` whose trajectories converge exponentially to each other. -/
def IsContracting (f : E → ℝ → E) : Prop :=
  ∃ c > 0, ∃ K, IsContractingWith f c K

/-! ### Contraction from a negative matrix measure -/

/-- On a compact set where a continuous family of operators has matrix measure at most `-c`, the
quotients defining it are at most `-c + ε` for all small `h`, uniformly. -/
private theorem exists_uniform_quotient {S : Set E} (hS : IsCompact S) {F : E → E →L[ℝ] E}
    (hF : ContinuousOn F S) {c ε : ℝ} (hε : 0 < ε) (hμ : ∀ w ∈ S, matrixMeasure (F w) ≤ -c) :
    ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ → ∀ w ∈ S, ‖1 + h • F w‖ ≤ 1 - h * (c - ε) := by
  by_contra hcon
  push Not at hcon
  have hseq : ∀ n : ℕ, ∃ h : ℝ, 0 < h ∧ h ≤ 1 / ((n : ℝ) + 1) ∧
      ∃ w ∈ S, 1 - h * (c - ε) < ‖1 + h • F w‖ := fun n => hcon _ (by positivity)
  choose hs hs0 hs1 ws hwS hlt using hseq
  obtain ⟨w, hw, φ, hφ, hlim⟩ := hS.tendsto_subseq hwS
  obtain ⟨h₁, hh₁, hq⟩ := exists_quotient_lt_of_matrixMeasure_lt
    (lt_of_le_of_lt (hμ w hw) (by linarith : -c < -c + ε))
  have hFt : Tendsto (fun n => F (ws (φ n))) atTop (𝓝 (F w)) :=
    (hF w hw).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hwS _⟩)
  have hcont : Tendsto (fun n => (‖1 + h₁ • F (ws (φ n))‖ - 1) / h₁) atTop
      (𝓝 ((‖1 + h₁ • F w‖ - 1) / h₁)) :=
    ((tendsto_const_nhds.add (hFt.const_smul h₁)).norm.sub_const 1).div_const h₁
  have hev1 : ∀ᶠ n in atTop, (‖1 + h₁ • F (ws (φ n))‖ - 1) / h₁ < -c + ε :=
    hcont.eventually (gt_mem_nhds hq)
  have hsmall : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hev2 : ∀ᶠ n in atTop, hs (φ n) ≤ h₁ := by
    filter_upwards [hsmall.eventually (gt_mem_nhds hh₁)] with n hn
    exact (hs1 _).trans hn.le
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  have hmono := quotient_mono (F (ws (φ n))) (hs0 (φ n)) hn2
  have hq' : -c + ε < (‖1 + hs (φ n) • F (ws (φ n))‖ - 1) / hs (φ n) := by
    rw [lt_div_iff₀ (hs0 _)]
    linarith [hlt (φ n)]
  linarith

/-- One step of length `h` along the field contracts the `Θ`-distance of two points of a convex
set by the factor `1 - h (c - ε)`, for all small `h`. -/
private theorem exists_step_le {f : E → E} {J : E → E →L[ℝ] E} {s : Set E} (hs : Convex ℝ s)
    (hJ : ∀ x ∈ s, HasFDerivAt f (J x) x) (hJc : ContinuousOn J s) (Θ : E ≃L[ℝ] E) {c : ℝ}
    (hμ : ∀ x ∈ s, matrixMeasure ((Θ : E →L[ℝ] E) ∘L J x ∘L (Θ.symm : E →L[ℝ] E)) ≤ -c)
    {p q : E} (hp : p ∈ s) (hq : q ∈ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ →
      ‖Θ (p - q) + h • Θ (f p - f q)‖ ≤ (1 - h * (c - ε)) * ‖Θ (p - q)‖ := by
  set S := segment ℝ q p with hSdef
  have hSs : S ⊆ s := hs.segment_subset hq hp
  have hS : IsCompact S := by
    rw [hSdef, segment_eq_image_lineMap]
    exact isCompact_Icc.image (AffineMap.lineMap_continuous)
  set F : E → E →L[ℝ] E := fun x => (Θ : E →L[ℝ] E) ∘L J x ∘L (Θ.symm : E →L[ℝ] E) with hFdef
  have hFc : ContinuousOn F S := by
    have hcomp : Continuous fun A : E →L[ℝ] E =>
        (Θ : E →L[ℝ] E) ∘L A ∘L (Θ.symm : E →L[ℝ] E) :=
      ((ContinuousLinearMap.compL ℝ E E E (Θ : E →L[ℝ] E)).continuous).comp
        ((ContinuousLinearMap.compL ℝ E E E).flip (Θ.symm : E →L[ℝ] E)).continuous
    exact hcomp.comp_continuousOn (hJc.mono hSs)
  obtain ⟨h₀, hh₀, hunif⟩ := exists_uniform_quotient hS hFc hε fun w hw => hμ w (hSs hw)
  refine ⟨h₀, hh₀, fun h hh hhh₀ => ?_⟩
  set T := segment ℝ (Θ q) (Θ p) with hTdef
  have hT : T = Θ '' S := by
    rw [hTdef, hSdef]
    exact (image_segment ℝ ((Θ : E →L[ℝ] E).toLinearMap.toAffineMap) q p).symm
  have hmem : ∀ u ∈ T, Θ.symm u ∈ S := by
    intro u hu
    rw [hT] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    simpa using hv
  have hderiv : ∀ u ∈ T, HasFDerivWithinAt (fun u => u + h • Θ (f (Θ.symm u)))
      (ContinuousLinearMap.id ℝ E + h • F (Θ.symm u)) T u := by
    intro u hu
    have h1 : HasFDerivAt (fun u => Θ (f (Θ.symm u))) (F (Θ.symm u)) u :=
      (Θ : E →L[ℝ] E).hasFDerivAt.comp u
        ((hJ _ (hSs (hmem u hu))).comp u (Θ.symm : E →L[ℝ] E).hasFDerivAt)
    exact ((hasFDerivAt_id u).add (h1.const_smul h)).hasFDerivWithinAt
  have hbound : ∀ u ∈ T, ‖ContinuousLinearMap.id ℝ E + h • F (Θ.symm u)‖ ≤ 1 - h * (c - ε) :=
    fun u hu => hunif h hh hhh₀ _ (hmem u hu)
  have hmvt := (convex_segment (Θ q) (Θ p)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hderiv hbound (left_mem_segment ℝ (Θ q) (Θ p)) (right_mem_segment ℝ (Θ q) (Θ p))
  have hψ : (Θ p + h • Θ (f (Θ.symm (Θ p)))) - (Θ q + h • Θ (f (Θ.symm (Θ q)))) =
      Θ (p - q) + h • Θ (f p - f q) := by
    simp only [ContinuousLinearEquiv.symm_apply_apply, map_sub, smul_sub]
    abel
  rw [hψ, ← map_sub] at hmvt
  exact hmvt

/-- **Contraction from a negative matrix measure.** Let `s` be a convex set in a real normed
space `E`, and let `ẋ = f(x, t)` be a system whose field `f(·, t)` has, for every `t ≥ t₀`, a
derivative `J(x, t)` at every `x ∈ s`, continuous in `x` on `s`. If, for some continuous linear
automorphism `Θ` of `E` and every `x ∈ s` and `t ≥ t₀`, the matrix measure of the generalized
Jacobian `Θ J(x, t) Θ⁻¹` is at most `-c`, then any two solutions `x`, `y` on `[t₀, ∞)` that stay
in `s` satisfy `‖Θ (x(t) - y(t))‖ ≤ e^{-c (t - t₀)} ‖Θ (x(t₀) - y(t₀))‖` for every `t ≥ t₀`.

Source's version: for `Θ = I`, `t₀ = 0`, a convex set `s` of `ℝⁿ` invariant for the flow, a field
continuous in `(t, x)` and differentiable in `x` with Jacobian continuous in `(t, x)`, and the
matrix measure of some vector norm, infinitesimal contraction with rate `c²` gives
`|x(t) - y(t)| ≤ e^{-c² t} |x(0) - y(0)|` for every `t ≥ 0`.

Source: G. Russo, M. di Bernardo and E. D. Sontag, "Global entrainment of transcriptional systems
to periodic inputs", PLoS Comput. Biol. 6(4) (2010), e1000739, Introduction, "Mathematical tools",
Theorem 1; G. Russo and J.-J. E. Slotine, "Global convergence of quorum-sensing networks",
Phys. Rev. E 82 (2010), 041919, numbering of arXiv:1003.5704v2 (the version read), §2.1,
Theorem 1 (the generalized Jacobian). -/
theorem norm_sub_le_of_matrixMeasure_le {f : E → ℝ → E} {J : E → ℝ → E →L[ℝ] E} {s : Set E}
    (hs : Convex ℝ s) {t₀ c : ℝ}
    (hJ : ∀ t, t₀ ≤ t → ∀ x ∈ s, HasFDerivAt (fun y => f y t) (J x t) x)
    (hJc : ∀ t, t₀ ≤ t → ContinuousOn (fun x => J x t) s) (Θ : E ≃L[ℝ] E)
    (hμ : ∀ t, t₀ ≤ t → ∀ x ∈ s,
      matrixMeasure ((Θ : E →L[ℝ] E) ∘L J x t ∘L (Θ.symm : E →L[ℝ] E)) ≤ -c)
    {x y : ℝ → E} (hx : IsForwardSolution f t₀ x) (hy : IsForwardSolution f t₀ y)
    (hxs : ∀ t, t₀ ≤ t → x t ∈ s) (hys : ∀ t, t₀ ≤ t → y t ∈ s) (t : ℝ) (ht : t₀ ≤ t) :
    ‖Θ (x t - y t)‖ ≤ Real.exp (-(c * (t - t₀))) * ‖Θ (x t₀ - y t₀)‖ := by
  set D : ℝ → ℝ := fun τ => ‖Θ (x τ - y τ)‖ with hDdef
  have he : ∀ τ, t₀ ≤ τ → HasDerivWithinAt (fun τ => Θ (x τ - y τ))
      (Θ (f (x τ) τ - f (y τ) τ)) (Ici t₀) τ := fun τ hτ =>
    (Θ : E →L[ℝ] E).hasFDerivAt.comp_hasDerivWithinAt τ ((hx τ hτ).sub (hy τ hτ))
  have hDc : ContinuousOn D (Icc t₀ t) := fun τ hτ =>
    ((he τ hτ.1).continuousWithinAt.norm).mono Icc_subset_Ici_self
  have hslope : ∀ τ ∈ Ico t₀ t, ∀ r, -c * D τ < r →
      ∃ᶠ z in 𝓝[>] τ, (z - τ)⁻¹ * (D z - D τ) < r := by
    intro τ hτ r hr
    have hD0 : 0 ≤ D τ := norm_nonneg _
    set δ := (r + c * D τ) / 2 with hδdef
    have hδ : 0 < δ := by rw [hδdef]; linarith
    set ε := δ / (D τ + 1) with hεdef
    have hε : 0 < ε := by positivity
    have hεD : ε * D τ ≤ δ := by
      rw [hεdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    obtain ⟨h₀, hh₀, hstep⟩ := exists_step_le hs (hJ τ hτ.1) (hJc τ hτ.1) Θ (hμ τ hτ.1)
      (hxs τ hτ.1) (hys τ hτ.1) hε
    have hlo := hasDerivWithinAt_iff_isLittleO.1
      ((he τ hτ.1).mono (Ioi_subset_Ici hτ.1))
    have hlo' := hlo.def (by positivity : (0 : ℝ) < δ / 2)
    refine Eventually.frequently ?_
    filter_upwards [hlo', Ioo_mem_nhdsGT (by linarith : τ < τ + h₀)] with z hz hzI
    have hzτ : 0 < z - τ := sub_pos.2 hzI.1
    have hstepz := hstep (z - τ) hzτ (by linarith [hzI.2])
    have hDz : D z ≤ (1 - (z - τ) * (c - ε)) * D τ + δ / 2 * (z - τ) := by
      have htri : D z ≤ ‖Θ (x τ - y τ) + (z - τ) • Θ (f (x τ) τ - f (y τ) τ)‖ +
          ‖Θ (x z - y z) - Θ (x τ - y τ) - (z - τ) • Θ (f (x τ) τ - f (y τ) τ)‖ := by
        have := norm_add_le (Θ (x τ - y τ) + (z - τ) • Θ (f (x τ) τ - f (y τ) τ))
          (Θ (x z - y z) - Θ (x τ - y τ) - (z - τ) • Θ (f (x τ) τ - f (y τ) τ))
        rw [hDdef]
        convert this using 2
        abel
      rw [Real.norm_of_nonneg hzτ.le] at hz
      linarith
    rw [inv_mul_lt_iff₀ hzτ]
    nlinarith
  have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := D) (f' := fun τ => -c * D τ)
    (δ := D t₀) (K := -c) (ε := 0) hDc hslope le_rfl (fun τ _ => by simp) t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0] at hgr
  calc ‖Θ (x t - y t)‖ = D t := rfl
    _ ≤ D t₀ * Real.exp (-c * (t - t₀)) := hgr
    _ = Real.exp (-(c * (t - t₀))) * ‖Θ (x t₀ - y t₀)‖ := by
        rw [mul_comm, neg_mul]

theorem isContractingWith_of_matrixMeasure_le {f : E → ℝ → E} {J : E → ℝ → E →L[ℝ] E}
    (hJ : ∀ t, 0 ≤ t → ∀ x, HasFDerivAt (fun y => f y t) (J x t) x)
    (hJc : ∀ t, 0 ≤ t → Continuous fun x => J x t) (Θ : E ≃L[ℝ] E) {c : ℝ}
    (hμ : ∀ t, 0 ≤ t → ∀ x,
      matrixMeasure ((Θ : E →L[ℝ] E) ∘L J x t ∘L (Θ.symm : E →L[ℝ] E)) ≤ -c) :
    IsContractingWith f c (‖(Θ.symm : E →L[ℝ] E)‖ * ‖(Θ : E →L[ℝ] E)‖) := by
  intro x y hx hy t ht
  have h := norm_sub_le_of_matrixMeasure_le convex_univ (fun τ hτ z _ => hJ τ hτ z)
    (fun τ hτ => (hJc τ hτ).continuousOn) Θ (fun τ hτ z _ => hμ τ hτ z) hx hy
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) t ht
  rw [sub_zero] at h
  calc ‖x t - y t‖ = ‖(Θ.symm : E →L[ℝ] E) (Θ (x t - y t))‖ := by simp
    _ ≤ ‖(Θ.symm : E →L[ℝ] E)‖ * ‖Θ (x t - y t)‖ :=
        (Θ.symm : E →L[ℝ] E).le_opNorm (Θ (x t - y t))
    _ ≤ ‖(Θ.symm : E →L[ℝ] E)‖ * (Real.exp (-(c * t)) * ‖Θ (x 0 - y 0)‖) := by
        gcongr
    _ ≤ ‖(Θ.symm : E →L[ℝ] E)‖ * (Real.exp (-(c * t)) *
          (‖(Θ : E →L[ℝ] E)‖ * ‖x 0 - y 0‖)) := by
        gcongr
        exact (Θ : E →L[ℝ] E).le_opNorm (x 0 - y 0)
    _ = ‖(Θ.symm : E →L[ℝ] E)‖ * ‖(Θ : E →L[ℝ] E)‖ * Real.exp (-(c * t)) * ‖x 0 - y 0‖ := by
        ring

/-- **Contraction criterion.** Let `ẋ = f(x, t)` be a system on a real normed space `E`
whose field `f(·, t)` has, for every `t ≥ 0`, a derivative `J(x, t)` at every `x`, continuous in
`x`. If, for some continuous linear automorphism `Θ` of `E` and some `c > 0`, the matrix measure
of the generalized Jacobian `Θ J(x, t) Θ⁻¹` is at most `-c` for every `x` and `t ≥ 0`, then the
system is contracting.

Source's version: for a smooth field on `ℝᵐ` and the matrix measures of the norms `|·|₁`, `|·|₂`
and `|·|∞`.

Source: G. Russo and J.-J. E. Slotine, "Global convergence of quorum-sensing networks", Phys.
Rev. E 82 (2010), 041919, numbering of arXiv:1003.5704v2 (the version read), §2.1, Theorem 1 and
Table 1. -/
theorem isContracting_of_matrixMeasure_le {f : E → ℝ → E} {J : E → ℝ → E →L[ℝ] E}
    (hJ : ∀ t, 0 ≤ t → ∀ x, HasFDerivAt (fun y => f y t) (J x t) x)
    (hJc : ∀ t, 0 ≤ t → Continuous fun x => J x t) (Θ : E ≃L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hμ : ∀ t, 0 ≤ t → ∀ x,
      matrixMeasure ((Θ : E →L[ℝ] E) ∘L J x t ∘L (Θ.symm : E →L[ℝ] E)) ≤ -c) :
    IsContracting f :=
  ⟨c, hc, _, isContractingWith_of_matrixMeasure_le hJ hJc Θ hμ⟩

end MathlibExt.Analysis.ODE.Contraction
