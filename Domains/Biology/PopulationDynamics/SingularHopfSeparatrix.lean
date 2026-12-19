/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ODE.LienardFirstArc
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sadhu's ecological critical manifold and frozen singular Hopf equation

The ecological fast field and the rescaled cubic are different vector fields. The latter is
only the displayed polynomial part of the normal form. The last result tests the unrestricted
supremum in (15) against the graph curvature in (19), without an assumption about the
three-dimensional return map.
-/

@[expose] public section

namespace SingularHopfSeparatrix

open Set LienardFirstArc

noncomputable section

/-- The per-capita prey growth is `1 - x - y/(β₁+x) - z/(β₂+x)`.
The ecological parameters have `0 < β₁, β₂ < 1` and abundances are nonnegative; the formula
extends to all real arguments with Lean's convention `a/0 = 0`.
Sources: S. Sadhu, arXiv:2105.09411v1, §2, (2). -/
def preyGrowth (β₁ β₂ x y z : ℝ) : ℝ := 1 - x - y / (β₁ + x) - z / (β₂ + x)

/-- For any real parameters and abundances, the singular fast prey equation has zero velocity
exactly on the union of the extinction plane and the per-capita nullcline (`a/0 = 0` in Lean).
For the ecological parameters `0 < β₁ < 1` and `0 < β₂ < 1`, the part of this union in the
nonnegative octant is the ecological critical manifold.
Sources: S. Sadhu, arXiv:2105.09411v1, §2, immediately after (2). -/
theorem criticalManifold (β₁ β₂ x y z : ℝ) :
    x * preyGrowth β₁ β₂ x y z = 0 ↔ x = 0 ∨ preyGrowth β₁ β₂ x y z = 0 :=
  mul_eq_zero

/-- On the nontrivial prey nullcline, at `x ≠ 0` and away from both poles `βᵢ + x = 0`,
the fast eigenvalue vanishes exactly when `y/(β₁+x)² + z/(β₂+x)² = 1`.
Sources: S. Sadhu, arXiv:2105.09411v1, §2 (fold curve following (2)); derivative computed here. -/
theorem preyFold_iff {β₁ β₂ x y z : ℝ} (hx : x ≠ 0) (h₁ : β₁ + x ≠ 0)
    (h₂ : β₂ + x ≠ 0) (hφ : preyGrowth β₁ β₂ x y z = 0) :
    deriv (fun a => a * preyGrowth β₁ β₂ a y z) x = 0 ↔
      y / (β₁ + x) ^ 2 + z / (β₂ + x) ^ 2 = 1 := by
  have hi := hasDerivAt_id x
  have hφ' := ((hi.const_sub 1).sub ((hasDerivAt_const x y).fun_div (hi.const_add β₁) h₁)).sub
    ((hasDerivAt_const x z).fun_div (hi.const_add β₂) h₂)
  have hg : HasDerivAt (fun a => preyGrowth β₁ β₂ a y z)
      (-1 + y / (β₁ + x) ^ 2 + z / (β₂ + x) ^ 2) x := by
    apply (hφ'.congr_of_eventuallyEq (f₁ := fun a => preyGrowth β₁ β₂ a y z) (by
      filter_upwards [] with a
      rfl)).congr_deriv
    simp only [id_eq, zero_mul, mul_one, zero_sub, neg_div, sub_neg_eq_add]
  have hd : HasDerivAt (fun a => a * preyGrowth β₁ β₂ a y z)
      (1 * preyGrowth β₁ β₂ x y z + x * (-1 + y / (β₁ + x) ^ 2 + z / (β₂ + x) ^ 2)) x :=
    hi.mul hg
  rw [hd.deriv, hφ]
  simp only [mul_zero, zero_add, mul_eq_zero, hx, false_or]
  constructor <;> intro h <;> linarith

/-- The frozen cubic drift is `f(u) = δ(α+F₁₃λ)u + u²/2 + (δ F₁₁₁/6)u³`.
There are no sign assumptions for the polynomial; `λ` is the fixed slow coordinate.
Sources: S. Sadhu, arXiv:2105.09411v1, (12), (16). -/
def frozenDrift (δ α F₁₃ F₁₁₁ lam u : ℝ) : ℝ :=
  δ * (α + F₁₃ * lam) * u + u ^ 2 / 2 + (δ * F₁₁₁ / 6) * u ^ 3

/-- The polynomial part of the three-dimensional normal form sends `(u,v,w)` to
`(v+f_w(u), -u, δ(H₃w + H₁₁u²/2))`, for arbitrary real coefficients. The `O(δ²)`
remainders in the source are not part of this polynomial.
Sources: S. Sadhu, arXiv:2105.09411v1, Theorem 3.1, (4), and (12). -/
def normalFormJet (δ α F₁₃ F₁₁₁ H₃ H₁₁ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.2.1 + frozenDrift δ α F₁₃ F₁₁₁ p.2.2 p.1, -p.1,
    δ * (H₃ * p.2.2 + H₁₁ * p.1 ^ 2 / 2))

/-- For `δ = 0`, and arbitrary real coefficients and coordinates, the equilibria of the
normal-form layer are precisely the line `u = v = 0`, with `w` free.
Sources: S. Sadhu, arXiv:2105.09411v1, §3.2, (10). -/
theorem layerEquilibrium_iff (α F₁₃ F₁₁₁ H₃ H₁₁ u v w : ℝ) :
    normalFormJet 0 α F₁₃ F₁₁₁ H₃ H₁₁ (u, v, w) = 0 ↔ u = 0 ∧ v = 0 := by
  change (_, _, _) = ((0, 0, 0) : ℝ × ℝ × ℝ) ↔ _
  simp only [frozenDrift, zero_mul, zero_div, zero_add, add_zero,
    Prod.mk.injEq, neg_eq_zero]
  constructor
  · rintro ⟨h, hu, _⟩
    exact ⟨hu, by simpa [hu] using h⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- At any time at which `u' = v + u²/2` and `v' = -u`, the derivative of the layer first
integral `(u² + 2v - 2) exp(v)` is zero. No approximation in `δ` is used.
Sources: S. Sadhu, arXiv:2105.09411v1, §3.2, (10)–(11). -/
theorem layerFirstIntegral {u v : ℝ → ℝ} {t : ℝ}
    (hu : HasDerivAt u (v t + u t ^ 2 / 2) t) (hv : HasDerivAt v (-u t) t) :
    HasDerivAt (fun s => (u s ^ 2 + 2 * v s - 2) * Real.exp (v s)) 0 t := by
  apply ((((hu.pow 2).add (hv.const_mul 2)).sub_const 2).mul hv.exp).congr_deriv
  simp only [Pi.add_apply, Pi.pow_apply]
  ring

/-- For any real arguments the derivative of the frozen drift is
`δ(α+F₁₃λ) + u + (δ F₁₁₁/2)u²`.
Sources: S. Sadhu, arXiv:2105.09411v1, §3.3.1, (16)–(19). -/
theorem hasDerivAt_frozenDrift (δ α F₁₃ F₁₁₁ lam u : ℝ) :
    HasDerivAt (frozenDrift δ α F₁₃ F₁₁₁ lam)
      (δ * (α + F₁₃ * lam) + u + (δ * F₁₁₁ / 2) * u ^ 2) u := by
  have hi := hasDerivAt_id u
  apply (((hi.const_mul (δ * (α + F₁₃ * lam))).add ((hi.pow 2).div_const 2)).add
    ((hi.pow 3).const_mul (δ * F₁₁₁ / 6))).congr_deriv
  dsimp
  ring

/-- If `δ > 0` and `F₁₁₁ < 0`, with arbitrary `α, F₁₃, λ`, every sufficiently high
first rightward arc of the frozen cubic has `q''(u) < 0` at every interior abscissa.
This is an estimate on actual graph arcs, not an existence assertion for the ODE.
Sources: derived here from S. Sadhu, arXiv:2105.09411v1, §3.3.1, (12), (15)–(19). -/
theorem highFirstArcs_concave {δ F₁₁₁ : ℝ} (hδ : 0 < δ) (hF : F₁₁₁ < 0)
    (α F₁₃ lam : ℝ) :
    ∃ H : ℝ, ∀ {q : ℝ → ℝ} {U : ℝ}, IsFirstArc (frozenDrift δ α F₁₃ F₁₁₁ lam) q U →
      H < q 0 → ∀ u ∈ Ioo 0 U, deriv (deriv q) u < 0 := by
  let a := δ * (α + F₁₃ * lam)
  let b := -(δ * F₁₁₁ / 2)
  have hb : 0 < b := by dsimp [b]; nlinarith [mul_neg_of_pos_of_neg hδ hF]
  have hd := hasDerivAt_frozenDrift δ α F₁₃ F₁₁₁ lam
  have he : deriv (frozenDrift δ α F₁₃ F₁₁₁ lam) = fun u => a + u - b * u ^ 2 := by
    funext u
    rw [(hd u).deriv]
    dsimp [a, b]
    ring
  apply eventually_concave_firstArc (fun u => (hd u).differentiableAt) (by rw [he]; fun_prop)
    (R := max 1 ((|a| + 2) / b))
  · intro u hu
    rw [he]
    have h1 : 1 < u := lt_of_le_of_lt (le_max_left ..) hu
    have h2 : |a| + 2 < u * b := (div_lt_iff₀ hb).mp (lt_of_le_of_lt (le_max_right ..) hu)
    nlinarith [mul_pos (sub_pos.mpr h2) (zero_lt_one.trans h1),
      mul_nonneg (abs_nonneg a) (sub_nonneg.mpr h1.le), le_abs_self a]

/-- Suppose `δ > 0`, `F₁₁₁ < 0`, and every positive launch height has a first rightward
arc for the frozen cubic with the given `α, F₁₃, λ`. Then the positive heights for which
such an arc has `q'' < 0` throughout its interior have **no real upper bound**.
Sources: derived here for the unrestricted set in S. Sadhu, arXiv:2105.09411v1, (15). -/
theorem not_bddAbove_concaveHeights {δ F₁₁₁ : ℝ} (hδ : 0 < δ) (hF : F₁₁₁ < 0)
    (α F₁₃ lam : ℝ) (harc : ∀ v : ℝ, 0 < v → ∃ (q : ℝ → ℝ) (U : ℝ),
      IsFirstArc (frozenDrift δ α F₁₃ F₁₁₁ lam) q U ∧ q 0 = v) :
    ¬ BddAbove {v : ℝ | 0 < v ∧ ∃ (q : ℝ → ℝ) (U : ℝ),
      IsFirstArc (frozenDrift δ α F₁₃ F₁₁₁ lam) q U ∧ q 0 = v ∧
        ∀ u ∈ Ioo 0 U, deriv (deriv q) u < 0} := by
  obtain ⟨H, hH⟩ := highFirstArcs_concave hδ hF α F₁₃ lam
  rintro ⟨M, hM⟩
  obtain ⟨v, hv⟩ := exists_gt (max (max M H) 0)
  have hvM := (le_max_left M H).trans (le_max_left (max M H) 0) |>.trans_lt hv
  have hvH := (le_max_right M H).trans (le_max_left (max M H) 0) |>.trans_lt hv
  have hv0 := (le_max_right (max M H) 0).trans_lt hv
  obtain ⟨q, U, hq, hq0⟩ := harc v hv0
  exact (not_le_of_gt hvM) (hM ⟨hv0, q, U, hq, hq0, hH hq (by simpa only [hq0] using hvH)⟩)

end

end SingularHopfSeparatrix
