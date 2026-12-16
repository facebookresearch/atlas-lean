/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
import MathlibExt.Analysis.ODE.LyapunovStability
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Testing threshold for a polarized, partially vaccinated population

The thermodynamic mean-field model of Frieswijk, Zino and Cao, arXiv:2209.08045,
uses population-normalized fractions. The four coordinates are infectious and quarantined
non-vaccinated individuals, followed by infectious and quarantined vaccinated individuals.
Susceptible fractions are recovered from the two conserved subpopulation sizes.

The six faces of the physical region give forward invariance and existence. Above the
threshold, the infectious two-by-two block supplies positive weights for a linear Lyapunov
function that also counts the quarantined compartments.

## References

* [K. Frieswijk, L. Zino and M. Cao, *A Polarized Temporal Network Model to Study the Spread of
  Recurrent Epidemic Diseases in a Partially Vaccinated Population* (arXiv v1, §IV, Theorem 1,
  Remark 5 and Corollary 1)][frieswijk2022polarized].
* [K. Frieswijk, L. Zino and M. Cao, *A Polarized Temporal Network Model to Study the Spread of
  Recurrent Epidemic Diseases in a Partially Vaccinated Population*][frieswijk2023polarized].
-/

namespace WantedExt.Biology.PolarizedEpidemicTestingWanted

@[expose] public section

open Filter Topology

/-- Physical states `(Iₙ, Qₙ, Iᵥ, Qᵥ)`, normalized by total population size;
`Sₙ = 1 - v - Iₙ - Qₙ` and `Sᵥ = v - Iᵥ - Qᵥ` are nonnegative. -/
def admissibleStates (v : ℝ) : Set (Fin 4 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ x 0 + x 1 ≤ 1 - v ∧ x 2 + x 3 ≤ v}

/-- The mean-field vector field of equation (16) on `(Iₙ, Qₙ, Iᵥ, Qᵥ)`, with
`Sₙ = 1 - v - Iₙ - Qₙ` and `Sᵥ = v - Iᵥ - Qᵥ` (Remark 4). With
`cₙ = 2 λ Sₙ ((θ / (1 - v) + 1 - θ) (1 - σ_n) Iₙ + (1 - θ) (1 - σ_v) Iᵥ)` and
`cᵥ = 2 λ (1 - γ_t) Sᵥ ((1 - θ) (1 - σ_n) Iₙ + (θ / v + 1 - θ) (1 - σ_v) Iᵥ)`, its components are
`(1 - p_q) cₙ - (β + τ) Iₙ`, `p_q cₙ + τ Iₙ - β Qₙ`, `(1 - p_q (1 - γ_q)) cᵥ - (β + τ) Iᵥ` and
`p_q (1 - γ_q) cᵥ + τ Iᵥ - β Qᵥ`. The factor `2` accounts for contacts initiated by either
individual. -/
noncomputable def meanField (v θ lam p_q γ_t γ_q σ_n σ_v β τ : ℝ)
    (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let c_n := 2 * lam * (1 - v - x 0 - x 1) *
    ((θ / (1 - v) + 1 - θ) * (1 - σ_n) * x 0 + (1 - θ) * (1 - σ_v) * x 2)
  let c_v := 2 * lam * (1 - γ_t) * (v - x 2 - x 3) *
    ((1 - θ) * (1 - σ_n) * x 0 + (θ / v + 1 - θ) * (1 - σ_v) * x 2)
  ![(1 - p_q) * c_n - (β + τ) * x 0,
    p_q * c_n + τ * x 0 - β * x 1,
    (1 - p_q * (1 - γ_q)) * c_v - (β + τ) * x 2,
    p_q * (1 - γ_q) * c_v + τ * x 2 - β * x 3]

/-- The quantity `ξ` of equation (18): `(1 - p_q) (1 - σ_n) (θ + (1 - θ) (1 - v)) +
(1 - γ_t) (1 - p_q (1 - γ_q)) (1 - σ_v) (θ + (1 - θ) v)`. -/
noncomputable def xi (v θ p_q γ_t γ_q σ_n σ_v : ℝ) : ℝ :=
  (1 - p_q) * (1 - σ_n) * (θ + (1 - θ) * (1 - v)) +
    (1 - γ_t) * (1 - p_q * (1 - γ_q)) * (1 - σ_v) * (θ + (1 - θ) * v)

/-- The critical testing rate `τ̄` of equation (17):
`λ ξ - β + λ √(ξ ^ 2 - 4 θ (1 - γ_t) (1 - p_q) (1 - p_q (1 - γ_q)) (1 - σ_n) (1 - σ_v))`, with
`ξ` as in `xi`. -/
noncomputable def testingThreshold (v θ lam p_q γ_t γ_q σ_n σ_v β : ℝ) : ℝ :=
  let ξ := xi v θ p_q γ_t γ_q σ_n σ_v
  lam * ξ - β + lam * Real.sqrt (ξ ^ 2 -
    4 * θ * (1 - γ_t) * (1 - p_q) * (1 - p_q * (1 - γ_q)) * (1 - σ_n) * (1 - σ_v))

/-- Local asymptotic stability of the disease-free state `0` in the physical state space:
forward solutions exist and stay physical, `0` is Lyapunov stable, and all sufficiently
close physical initial states converge to `0`. Solutions use the derivative within
`[0, ∞)` at time zero, and distances use the sup norm on the four fractions. -/
def DiseaseFreeLocallyAsymptoticallyStable (v : ℝ) (F : (Fin 4 → ℝ) → Fin 4 → ℝ) : Prop :=
  F 0 = 0 ∧
    (∀ y ∈ admissibleStates v, ∃ x : ℝ → Fin 4 → ℝ,
      x 0 = y ∧ IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) ∧
        ∀ t, 0 ≤ t → x t ∈ admissibleStates v) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 4 → ℝ,
      IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) → x 0 ∈ admissibleStates v →
        dist (x 0) 0 < δ → ∀ t, 0 ≤ t → dist (x t) 0 < ε) ∧
    ∃ δ > 0, ∀ x : ℝ → Fin 4 → ℝ,
      IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) → x 0 ∈ admissibleStates v →
        dist (x 0) 0 < δ → Tendsto x atTop (𝓝 0)

end

open Set Filter Topology MathlibExt.Analysis.ODE

-- Four contact coefficients at full susceptibility, and the fractions entering I rather than Q.
private structure Rates where
  v : ℝ
  l : ℝ
  p : ℝ
  q : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  hv : v ∈ Ioo 0 1
  hl : 0 ≤ l
  hp : p ∈ Icc 0 1
  hq : q ∈ Icc 0 1
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d

private noncomputable def Rates.flowN (R : Rates) (x : Fin 4 → ℝ) : ℝ :=
  ((1 - R.v - x 0 - x 1) / (1 - R.v)) * (2 * R.l * (R.a * x 0 + R.b * x 2))

private noncomputable def Rates.flowV (R : Rates) (x : Fin 4 → ℝ) : ℝ :=
  ((R.v - x 2 - x 3) / R.v) * (2 * R.l * (R.c * x 0 + R.d * x 2))

private noncomputable def Rates.field (R : Rates) (β τ : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![R.p * R.flowN x - (β + τ) * x 0, (1 - R.p) * R.flowN x + τ * x 0 - β * x 1,
    R.q * R.flowV x - (β + τ) * x 2, (1 - R.q) * R.flowV x + τ * x 2 - β * x 3]

-- The susceptible fraction of each group lies in [0,1].
private theorem flow_bounds {s i j z : ℝ} (hs : 0 < s) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hij : i + j ≤ s) (hz : 0 ≤ z) : (s - i - j) / s * z ∈ Icc 0 z :=
  ⟨mul_nonneg (div_nonneg (by linarith) hs.le) hz,
    mul_le_of_le_one_left hz ((div_le_one hs).2 (by linarith))⟩

private theorem Rates.bounds (R : Rates) {x : Fin 4 → ℝ} (hx : x ∈ admissibleStates R.v) :
    R.flowN x ∈ Icc 0 (2 * R.l * (R.a * x 0 + R.b * x 2)) ∧
    R.flowV x ∈ Icc 0 (2 * R.l * (R.c * x 0 + R.d * x 2)) := by
  have hz (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ 2 * R.l * (a * x 0 + b * x 2) :=
    mul_nonneg (mul_nonneg (by norm_num) R.hl)
      (add_nonneg (mul_nonneg ha (hx.1 0)) (mul_nonneg hb (hx.1 2)))
  exact ⟨flow_bounds (sub_pos.2 R.hv.2) (hx.1 0) (hx.1 1) hx.2.1 (hz _ _ R.ha R.hb),
    flow_bounds R.hv.1 (hx.1 2) (hx.1 3) hx.2.2 (hz _ _ R.hc R.hd)⟩

-- The first four inequalities enforce nonnegativity; the last two bound the group totals.
private noncomputable abbrev coord (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

private noncomputable def face : Fin 4 ⊕ Bool → (Fin 4 → ℝ) →L[ℝ] ℝ
  | .inl i => -coord i
  | .inr false => coord 0 + coord 1
  | .inr true => coord 2 + coord 3

private def cap (v : ℝ) : Fin 4 ⊕ Bool → ℝ
  | .inl _ => 0
  | .inr false => 1 - v
  | .inr true => v

private theorem physical_eq (v : ℝ) : admissibleStates v = polyhedron face (cap v) := by
  ext x
  simp [admissibleStates, polyhedron, Sum.forall, Bool.forall_bool, face, cap]

private theorem Rates.inward (R : Rates) {β τ : ℝ} (hβ : 0 ≤ β) (hτ : 0 ≤ τ) :
    ∀ x ∈ polyhedron face (cap R.v), ∀ k, face k x = cap R.v k → face k (R.field β τ x) ≤ 0 := by
  intro x hx k hk
  rw [← physical_eq] at hx
  obtain ⟨hn, hv⟩ := R.bounds hx
  rcases k with i | b
  · change -(x i) = 0 at hk
    change -R.field β τ x i ≤ 0
    rw [neg_eq_zero] at hk
    rw [neg_nonpos]
    have hp := R.hp.1; have hq := R.hq.1
    have hp' := sub_nonneg.2 R.hp.2; have hq' := sub_nonneg.2 R.hq.2
    have h0 := hx.1 0; have h2 := hx.1 2
    have hfn := hn.1; have hfv := hv.1
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk <;>
      dsimp [Rates.field] <;> rw [hk, mul_zero, sub_zero] <;> positivity
  · cases b
    · change x 0 + x 1 = 1 - R.v at hk
      have he : R.flowN x = 0 := by simp [Rates.flowN, show 1 - R.v - x 0 - x 1 = 0 by linarith]
      change R.field β τ x 0 + R.field β τ x 1 ≤ 0
      simp [Rates.field, he]
      nlinarith [mul_nonneg hβ (hx.1 0), mul_nonneg hβ (hx.1 1)]
    · change x 2 + x 3 = R.v at hk
      have he : R.flowV x = 0 := by simp [Rates.flowV, show R.v - x 2 - x 3 = 0 by linarith]
      change R.field β τ x 2 + R.field β τ x 3 ≤ 0
      simp [Rates.field, he]
      nlinarith [mul_nonneg hβ (hx.1 2), mul_nonneg hβ (hx.1 3)]

private theorem Rates.forward (R : Rates) {β τ : ℝ} (hβ : 0 ≤ β) (hτ : 0 ≤ τ) :
    (∀ y ∈ admissibleStates R.v, ∃ x : ℝ → Fin 4 → ℝ,
      x 0 = y ∧ IsIntegralCurveOn x (fun _ => R.field β τ) (Ici 0) ∧
        ∀ t, 0 ≤ t → x t ∈ admissibleStates R.v) ∧
    (∀ x : ℝ → Fin 4 → ℝ, IsIntegralCurveOn x (fun _ => R.field β τ) (Ici 0) →
      x 0 ∈ admissibleStates R.v → ∀ t, 0 ≤ t → x t ∈ admissibleStates R.v) := by
  have hF : ContDiff ℝ 1 (R.field β τ) := by
    apply contDiff_pi.2
    intro i
    fin_cases i <;> dsimp [Rates.field, Rates.flowN, Rates.flowV] <;> fun_prop
  have hK : Bornology.IsBounded (admissibleStates R.v) := by
    apply (Metric.isBounded_Icc (0 : Fin 4 → ℝ) 1).subset
    rintro x ⟨hx, hn, hv⟩
    refine ⟨hx, fun i => ?_⟩
    change x i ≤ 1
    fin_cases i <;> simp <;> linarith [hx 0, hx 1, hx 2, hx 3, R.hv.1, R.hv.2]
  rw [physical_eq] at hK ⊢
  constructor
  · intro y hy
    obtain ⟨x, hx, h⟩ := exists_forward_solution_polyhedron hF.locallyLipschitz hK
      (R.inward hβ hτ) 0 hy
    exact ⟨x, hx, fun t ht => (h t ht).2.hasDerivWithinAt, fun t ht => (h t ht).1⟩
  · intro x hx hx₀ t ht
    exact mapsTo_polyhedron hF.locallyLipschitz (R.inward hβ hτ)
      (fun s hs => (hx s hs.1).mono Icc_subset_Ici_self) hx₀ (right_mem_Icc.2 ht)

-- Trace plus the square root of the discriminant of the infectious block, with its rate scale.
private noncomputable def growth (l A B C D : ℝ) : ℝ :=
  l * (A + D + Real.sqrt ((A - D) ^ 2 + 4 * B * C))

-- Above the larger root, the shifted block has positive diagonal entries and determinant.
private theorem block_gap {l A B C D s : ℝ} (hl : 0 ≤ l) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hs : growth l A B C D < s) :
    0 < s - 2 * l * A ∧ 0 < s - 2 * l * D ∧
    0 < (s - 2 * l * A) * (s - 2 * l * D) - (2 * l * B) * (2 * l * C) := by
  let r := Real.sqrt ((A - D) ^ 2 + 4 * B * C)
  change l * (A + D + r) < s at hs
  have hBC : 0 ≤ 4 * B * C := by positivity
  have hh : (A - D) ^ 2 ≤ (A - D) ^ 2 + 4 * B * C := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hh) hl
  have h₂ := mul_le_mul_of_nonneg_left (Real.neg_sqrt_le_of_sq_le hh) hl
  change l * (A - D) ≤ l * r at h₁
  change l * -r ≤ l * (A - D) at h₂
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hsq : r ^ 2 = (A - D) ^ 2 + 4 * B * C := Real.sq_sqrt (by positivity)
  refine ⟨by linarith, by linarith, ?_⟩
  have hpos : 0 < s - l * (A + D - r) := by nlinarith [mul_nonneg hl hr]
  convert mul_pos (sub_pos.2 hs) hpos using 1
  linear_combination l ^ 2 * hsq

-- Multiply (1,1) by the adjugate of the shifted infectious block. Unlike using a positive
-- Perron eigenvector, this also works when either off-diagonal entry is zero.
private theorem block_weights {a b c d H : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 < d) (hdet : 0 < a * d - b * c) (hH : 0 < H) :
    ∃ u > 0, ∃ w > 0, u * a - w * c = H ∧ w * d - u * b = H := by
  let k := H / (a * d - b * c)
  have hk : 0 < k := div_pos hH hdet
  have he : k * (a * d - b * c) = H := div_mul_cancel₀ _ hdet.ne'
  refine ⟨k * (d + c), by positivity, k * (a + b), by positivity, ?_, ?_⟩ <;>
    linarith only [he]

private noncomputable def burden (u w : ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  (1 + u) • coord 0 + coord 1 + (1 + w) • coord 2 + coord 3

private theorem norm_le_burden {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) {x : Fin 4 → ℝ}
    (hx : ∀ i, 0 ≤ x i) : ‖x‖ ≤ burden u w x := by
  apply (pi_norm_le_iff_of_nonempty x).2
  intro i
  rw [Real.norm_of_nonneg (hx i)]
  change x i ≤ (1 + u) * x 0 + x 1 + (1 + w) * x 2 + x 3
  fin_cases i <;> simp <;>
    linarith [hx 0, hx 1, hx 2, hx 3, mul_nonneg hu (hx 0), mul_nonneg hw (hx 2)]

-- Give each compartment unit weight, then add extra weight to the infectious compartments.
-- The two column margins absorb the flow into quarantine, including in the reducible cases.
private theorem Rates.certificate (R : Rates) {β τ : ℝ} (hβ : 0 < β)
    (hgap : growth R.l (R.p * R.a) (R.p * R.b) (R.q * R.c) (R.q * R.d) < β + τ) :
    ∃ (V : (Fin 4 → ℝ) →L[ℝ] ℝ) (α : ℝ), 0 < α ∧
      ∀ x ∈ admissibleStates R.v, ‖x‖ ≤ V x ∧ V (R.field β τ x) ≤ -α * V x := by
  let ρ := growth R.l (R.p * R.a) (R.p * R.b) (R.q * R.c) (R.q * R.d)
  let α := min β (β + τ - ρ) / 2
  have hα : 0 < α := half_pos (lt_min hβ (sub_pos.2 hgap))
  have hαβ : α ≤ β := (half_le_self (le_of_lt (lt_min hβ (sub_pos.2 hgap)))).trans (min_le_left _ _)
  have hαρ : ρ < β + τ - α := by
    have : 2 * α = min β (β + τ - ρ) := by dsimp [α]; ring
    linarith [min_le_right β (β + τ - ρ)]
  obtain ⟨ha, hd, hdet⟩ := block_gap R.hl (mul_nonneg R.hp.1 R.hb) (mul_nonneg R.hq.1 R.hc) hαρ
  let H := 2 * R.l * (R.a + R.b + R.c + R.d) + 1
  have ha₀ := R.ha; have hb₀ := R.hb; have hc₀ := R.hc; have hd₀ := R.hd; have hl := R.hl
  have Hp : 0 < H := by dsimp [H]; positivity
  have Hn : 2 * R.l * (R.a + R.c) ≤ H := by
    dsimp [H]; linarith [mul_nonneg hl hb₀, mul_nonneg hl hd₀]
  have Hv : 2 * R.l * (R.b + R.d) ≤ H := by
    dsimp [H]; linarith [mul_nonneg hl ha₀, mul_nonneg hl hc₀]
  obtain ⟨u, hu, w, hw, h₁, h₂⟩ := block_weights ha
    (mul_nonneg (mul_nonneg (by norm_num) hl) (mul_nonneg R.hp.1 hb₀))
    (mul_nonneg (mul_nonneg (by norm_num) hl) (mul_nonneg R.hq.1 hc₀)) hd hdet Hp
  refine ⟨burden u w, α, hα, fun x hx => ⟨norm_le_burden hu.le hw.le hx.1, ?_⟩⟩
  obtain ⟨hn, hv⟩ := R.bounds hx
  have hp := R.hp.1; have hq := R.hq.1
  have fn := mul_le_mul_of_nonneg_left hn.2 (show 0 ≤ 1 + u * R.p by positivity)
  have fv := mul_le_mul_of_nonneg_left hv.2 (show 0 ≤ 1 + w * R.q by positivity)
  have hsum : 0 ≤ x 0 + x 1 + x 2 + x 3 := by linarith [hx.1 0, hx.1 1, hx.1 2, hx.1 3]
  simp [burden, Rates.field, coord]
  linarith only [fn, fv, congrArg (· * x 0) h₁, congrArg (· * x 2) h₂,
    mul_le_mul_of_nonneg_right Hn (hx.1 0), mul_le_mul_of_nonneg_right Hv (hx.1 2),
    mul_nonneg (sub_nonneg.2 hαβ) hsum]

private theorem Rates.stable (R : Rates) {β τ : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hgap : growth R.l (R.p * R.a) (R.p * R.b) (R.q * R.c) (R.q * R.d) < β + τ) :
    DiseaseFreeLocallyAsymptoticallyStable R.v (R.field β τ) := by
  obtain ⟨hexists, hphys⟩ := R.forward hβ.le hτ
  obtain ⟨V, α, hα, hV⟩ := R.certificate hβ hgap
  -- The square of the weighted sum has the quadratic norm bounds of the Lyapunov criterion.
  let D := fun x => V x • V + V x • V
  have hnonneg (x) (hx : x ∈ admissibleStates R.v) : 0 ≤ V x := (norm_nonneg x).trans (hV x hx).1
  obtain ⟨hst, hatt⟩ := trajectory_bound_and_tendsto_of_lyapunov
    (f := fun _ => R.field β τ) (V := fun x => V x * V x) (V' := D) (x₀ := 0)
    (c₁ := 1) (c₂ := ‖V‖ ^ 2) (a := 2 * α) (s := admissibleStates R.v)
    (fun x _ => V.hasFDerivAt.mul V.hasFDerivAt) (fun t _ x hx => by
      simp [D]
      linarith only [mul_le_mul_of_nonneg_left (hV x hx).2 (hnonneg x hx)])
    (by positivity) one_pos (fun x hx => by
      simpa [sq] using mul_self_le_mul_self (norm_nonneg x) (hV x hx).1) (fun x hx => by
      have hb := V.le_opNorm x
      rw [Real.norm_of_nonneg (hnonneg x hx)] at hb
      simpa [mul_pow, sq, mul_mul_mul_comm] using mul_self_le_mul_self (hnonneg x hx) hb)
  refine ⟨?_, hexists, ?_, 1, one_pos, fun x hx h₀ _ => hatt x hx (hphys x hx h₀)⟩
  · ext i
    fin_cases i <;> simp [Rates.field, Rates.flowN, Rates.flowV]
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := hst ε hε
    exact ⟨δ, hδ, fun x hx h₀ => by simpa [dist_eq_norm] using h x hx (hphys x hx h₀)⟩

/-- **Epidemic testing threshold.** For the mean-field dynamics in the large-population
limit, every nonnegative testing rate above `τ̄` makes the disease-free equilibrium locally
asymptotically stable. If recovery exceeds `λξ` plus `λ` times the square-root term, every
nonnegative testing rate works, including zero. With no homophily, `τ̄` is equation (20).
The transmission and severity effects of vaccination are separate parameters.

The hypotheses require both subpopulations to be nonempty
(`0 < v < 1`), homophily satisfies `0 ≤ θ < 1`, recovery is strictly positive, and
transmission, severity, vaccine effectiveness and responsibility are probabilities.
The dynamics are equation (16), with the conservation laws of Remark 4; this states
stability within the physical state space of the limiting mean-field system.

Source: Kathinka Frieswijk, Lorenzo Zino and Ming Cao, "A Polarized Temporal Network Model
to Study the Spread of Recurrent Epidemic Diseases in a Partially Vaccinated Population",
arXiv (2022), Sections III–IV, Theorem 1 and the following remark and corollary,
https://doi.org/10.48550/arXiv.2209.08045. Published in IEEE Transactions on Network Science
and Engineering 10(6) (2023), https://doi.org/10.1109/TNSE.2023.3272472;
locators refer to the arXiv version. -/
public theorem diseaseFree_testingThreshold (v θ lam p_q γ_t γ_q σ_n σ_v β : ℝ)
    (hv : v ∈ Set.Ioo 0 1) (hθ : θ ∈ Set.Ico 0 1)
    (h_lam : lam ∈ Set.Icc 0 1) (hp_q : p_q ∈ Set.Icc 0 1)
    (hγ_t : γ_t ∈ Set.Icc 0 1) (hγ_q : γ_q ∈ Set.Icc 0 1)
    (hσ_n : σ_n ∈ Set.Icc 0 1) (hσ_v : σ_v ∈ Set.Icc 0 1) (hβ : 0 < β) :
    (∀ τ : ℝ, 0 ≤ τ → testingThreshold v θ lam p_q γ_t γ_q σ_n σ_v β < τ →
      DiseaseFreeLocallyAsymptoticallyStable v (meanField v θ lam p_q γ_t γ_q σ_n σ_v β τ)) ∧
    (testingThreshold v θ lam p_q γ_t γ_q σ_n σ_v 0 < β →
      ∀ τ : ℝ, 0 ≤ τ →
        DiseaseFreeLocallyAsymptoticallyStable v (meanField v θ lam p_q γ_t γ_q σ_n σ_v β τ)) ∧
    (θ = 0 → testingThreshold v θ lam p_q γ_t γ_q σ_n σ_v β =
      2 * lam * (1 - p_q) * (1 - v) * (1 - σ_n) +
        2 * lam * (1 - γ_t) * v * (1 - p_q * (1 - γ_q)) * (1 - σ_v) - β) := by
  have hn := sub_nonneg.2 hσ_n.2; have hz := sub_nonneg.2 hσ_v.2
  have hg := sub_nonneg.2 hγ_t.2; have hp := sub_nonneg.2 hp_q.2
  have hq : 0 ≤ 1 - p_q * (1 - γ_q) := by nlinarith [hp_q.2, mul_nonneg hp_q.1 hγ_q.1]
  have hθ' := sub_nonneg.2 hθ.2.le; have hv' := sub_pos.2 hv.2
  have hv₀ := hv.1; have hθ₀ := hθ.1
  let R : Rates := {
    v := v, l := lam, p := 1 - p_q, q := 1 - p_q * (1 - γ_q)
    a := (1 - σ_n) * (θ + (1 - θ) * (1 - v))
    b := (1 - σ_v) * (1 - θ) * (1 - v)
    c := (1 - γ_t) * (1 - σ_n) * (1 - θ) * v
    d := (1 - γ_t) * (1 - σ_v) * (θ + (1 - θ) * v)
    hv := hv, hl := h_lam.1, hp := ⟨hp, sub_le_self _ hp_q.1⟩
    hq := ⟨hq, sub_le_self _ (mul_nonneg hp_q.1 (sub_nonneg.2 hγ_q.2))⟩
    ha := by positivity, hb := by positivity, hc := by positivity, hd := by positivity }
  have hfield (τ : ℝ) : R.field β τ = meanField v θ lam p_q γ_t γ_q σ_n σ_v β τ := by
    funext x
    have hN : R.flowN x = 2 * lam * (1 - v - x 0 - x 1) *
        ((θ / (1 - v) + 1 - θ) * (1 - σ_n) * x 0 + (1 - θ) * (1 - σ_v) * x 2) := by
      dsimp [Rates.flowN, R]
      field_simp [hv'.ne']
      ring
    have hV : R.flowV x = 2 * lam * (1 - γ_t) * (v - x 2 - x 3) *
        ((1 - θ) * (1 - σ_n) * x 0 + (θ / v + 1 - θ) * (1 - σ_v) * x 2) := by
      dsimp [Rates.flowV, R]
      field_simp [hv₀.ne']
      ring
    simp [Rates.field, meanField, hN, hV, R]
  have hρ (b : ℝ) : testingThreshold v θ lam p_q γ_t γ_q σ_n σ_v b =
      growth R.l (R.p * R.a) (R.p * R.b) (R.q * R.c) (R.q * R.d) - b := by
    have htrace : xi v θ p_q γ_t γ_q σ_n σ_v = R.p * R.a + R.q * R.d := by
      dsimp [xi, R]; ring
    have hdisc : (R.p * R.a + R.q * R.d) ^ 2 -
        4 * θ * (1 - γ_t) * (1 - p_q) * (1 - p_q * (1 - γ_q)) * (1 - σ_n) * (1 - σ_v) =
        (R.p * R.a - R.q * R.d) ^ 2 + 4 * (R.p * R.b) * (R.q * R.c) := by
      dsimp [R]; ring
    simp only [testingThreshold, growth, htrace, hdisc]
    change _ = lam * _ - b
    ring
  have habove (τ : ℝ) (hτ : 0 ≤ τ) (h : testingThreshold v θ lam p_q γ_t γ_q σ_n σ_v β < τ) :
      DiseaseFreeLocallyAsymptoticallyStable v (meanField v θ lam p_q γ_t γ_q σ_n σ_v β τ) := by
    rw [← hfield]
    apply R.stable hβ hτ
    linarith only [h, hρ β]
  refine ⟨habove, fun h τ hτ => habove τ hτ (by linarith only [h, hτ, hρ β, hρ 0]), ?_⟩
  rintro rfl
  have hξ : 0 ≤ xi v 0 p_q γ_t γ_q σ_n σ_v := by
    simp only [xi, sub_zero, one_mul, zero_add]
    positivity
  simp only [testingThreshold, mul_zero, zero_mul, sub_zero, Real.sqrt_sq hξ]
  simp [xi]
  ring

end WantedExt.Biology.PolarizedEpidemicTestingWanted
