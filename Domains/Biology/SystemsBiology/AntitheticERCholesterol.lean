/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination

/-!
# Antithetic integral control of ER cholesterol

The controller species are the SREBP/Scap/Insig complex and active cholesterol.
Their rates share one loss term. Subtracting the rates identifies the integral variable;
combining the stationary balances also identifies three other input-independent concentrations.
Neither result asserts that a trajectory converges to an equilibrium. At unit rates the LDL input
witnesses a strict failure of the proposed ideal equality after specialization. Independently,
the species, complex, and linkage-class counts put a lower bound on the network deficiency.
-/

@[expose] public section

namespace AntitheticERCholesterol

/-- The thirteen mass-action rates, in the order of equations (1)–(13). The state `x` is ordered
as `(Sci, C, Sr, Sh, R, Cf, Cp, Ce, E, HR, H, Sp, P)`; `ldl` is the external input `CL`, not
another dynamical coordinate. The functions `k` and `p` use the paper's one-based rate indices.
`μ, θ, η, α` are the reference, sensing, sequestration and HMG-CoA production rates. These are
polynomial expressions over any commutative ring; evaluation at real concentrations gives the
vector field, with no positivity restriction needed for evaluation.

Sources: R. Scheepers and R. P. Araujo, doi:10.3389/fcell.2023.1244297, §4.2, Eqs. (1)–(13). -/
def massAction {A : Type*} [CommRing A] (k p : ℕ → A) (μ θ η α ldl : A)
    (x : Fin 13 → A) : Fin 13 → A :=
  let sci := x 0; let c := x 1; let sr := x 2; let sh := x 3; let r := x 4
  let cf := x 5; let cp := x 6; let ce := x 7; let e := x 8; let hr := x 9
  let h := x 10; let sp := x 11; let pcsk := x 12
  ![μ - η * sci * c,
    θ * ce - η * sci * c,
    k 1 * sci - k 2 * sr,
    k 1 * sci - k 10 * sh,
    p 1 * sr - k 11 * r - k 14 * pcsk * r,
    k 3 * ldl * r - k 4 * cf,
    k 4 * cf - k 5 * cp + k 6 * ce,
    k 5 * cp - k 6 * ce + k 9 * hr * h - k 12 * ce - k 7 * ce + k 8 * e,
    k 7 * ce - k 8 * e,
    p 2 * sh - k 15 * hr * ce,
    α - k 9 * hr * h,
    k 1 * sci - k 13 * sp,
    p 3 * sp - k 16 * pcsk]

/-- At any real time `t` at which the real concentrations `C` and `Sci` have the two controller
rates `θ Ce − η Sci C` and `μ − η Sci C`, respectively, the derivative of `C − Sci` is `θ Ce − μ`.
Only the value of the ER concentration `ce` at `t` enters; the sequestration rate cancels.

Sources: R. Scheepers and R. P. Araujo, doi:10.3389/fcell.2023.1244297, §4.2,
Eqs. (1), (2), (16). -/
theorem hasDerivAt_controllerDifference {c sci : ℝ → ℝ} {μ θ η ce t : ℝ}
    (hc : HasDerivAt c (θ * ce - η * sci t * c t) t)
    (hsci : HasDerivAt sci (μ - η * sci t * c t) t) :
    HasDerivAt (fun s ↦ c s - sci s) (θ * ce - μ) t :=
  (hc.sub hsci).congr_deriv (by ring)

/-- At any real steady state of all thirteen mass-action equations, for any LDL input, if `θ`,
`k₄`, `k₅` and `k₈` are nonzero, the equilibria of `Ce, E, Cp, Cf` are respectively `μ/θ`,
`k₇ μ/(k₈ θ)`, `((k₆+k₁₂)μ−θα)/(k₅ θ)` and `(k₁₂ μ−θα)/(k₄ θ)`. The expressions do not
involve the input. Positivity and stability are not needed for this equilibrium implication.

Sources: R. Scheepers and R. P. Araujo, doi:10.3389/fcell.2023.1244297, §4.2, after Eq. (15). -/
theorem steadyState_setPoints {k p : ℕ → ℝ} {μ θ η α ldl : ℝ} {x : Fin 13 → ℝ}
    (hθ : θ ≠ 0) (h₄ : k 4 ≠ 0) (h₅ : k 5 ≠ 0) (h₈ : k 8 ≠ 0)
    (hx : massAction k p μ θ η α ldl x = 0) :
    x 7 = μ / θ ∧ x 8 = k 7 * μ / (k 8 * θ) ∧
      x 6 = ((k 6 + k 12) * μ - θ * α) / (k 5 * θ) ∧
      x 5 = (k 12 * μ - θ * α) / (k 4 * θ) := by
  have hs : μ - η * x 0 * x 1 = 0 := congrFun hx 0
  have hc : θ * x 7 - η * x 0 * x 1 = 0 := congrFun hx 1
  have hp : k 4 * x 5 - k 5 * x 6 + k 6 * x 7 = 0 := congrFun hx 6
  have he : k 5 * x 6 - k 6 * x 7 + k 9 * x 9 * x 10 - k 12 * x 7 - k 7 * x 7 +
      k 8 * x 8 = 0 := congrFun hx 7
  have hE : k 7 * x 7 - k 8 * x 8 = 0 := congrFun hx 8
  have hH : α - k 9 * x 9 * x 10 = 0 := congrFun hx 10
  have hset : θ * x 7 = μ := by linear_combination hc - hs
  refine ⟨(eq_div_iff hθ).2 ?_, (eq_div_iff (mul_ne_zero h₈ hθ)).2 ?_,
    (eq_div_iff (mul_ne_zero h₅ hθ)).2 ?_, (eq_div_iff (mul_ne_zero h₄ hθ)).2 ?_⟩
  · linear_combination hset
  · linear_combination k 7 * hset - θ * hE
  · linear_combination θ * (he + hE + hH) + (k 6 + k 12) * hset
  · linear_combination θ * (hp + he + hE + hH) + k 12 * hset

open MvPolynomial

/-- The thirteen steady-state polynomials over `ℝ` obtained by setting every rate constant to one
in `massAction`. The first thirteen indeterminates are the dynamical species, in equation order;
`X 7` is ER cholesterol and `X 13` is the external LDL input. The input is an indeterminate, not
one of the specialized rates.

Sources: R. Scheepers and R. P. Araujo, doi:10.3389/fcell.2023.1244297, §4.2, Eqs. (1)–(13);
the specialization is taken here. -/
noncomputable def unitRatePolynomials : Fin 13 → MvPolynomial (Fin 14) ℝ :=
  massAction (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1 (X 13) (fun i ↦ X i.castSucc)

private theorem input_mem_unitIdeal : X 13 ∈ Ideal.span (Set.range unitRatePolynomials) := by
  let f := unitRatePolynomials
  let I := Ideal.span (Set.range f)
  have hf (i : Fin 13) : f i ∈ I := Ideal.subset_span ⟨i, rfl⟩
  -- The first coefficient uses the receptor and sequestration balances; the other uses
  -- the cholesterol flux balances. Together they give a polynomial certificate for the input.
  have cert : (X 13 : MvPolynomial (Fin 14) ℝ) =
      X 13 * (f 0 + X 1 * (f 2 + f 4)) +
      X 1 * (1 + X 12) * (f 5 + f 6 + f 7 + f 8 + f 10 + f 1 - f 0) := by
    have hc : (1 : Fin 13).castSucc = 1 := by decide
    have hp : (12 : Fin 13).castSucc = 12 := by decide
    simp only [f, unitRatePolynomials, massAction, Matrix.cons_val, one_mul, hc, hp]
    ring
  have receptor := I.add_mem (hf 0) (I.mul_mem_left (X 1) (I.add_mem (hf 2) (hf 4)))
  have transport := I.add_mem (I.add_mem (I.add_mem (hf 5) (hf 6)) (hf 7)) (hf 8)
  have balance := I.sub_mem (I.add_mem (I.add_mem transport (hf 10)) (hf 1)) (hf 0)
  rw [cert]
  exact I.add_mem (I.mul_mem_left _ receptor) (I.mul_mem_left _ balance)

/-- When all rate constants equal one, in the real polynomial ring on `(Ce, CL)` the input `CL`
**belongs to the elimination ideal but not to the principal ideal generated by `Ce − 1`**.
Here the elimination ideal is the inverse image of the ideal of all thirteen steady-state
polynomials under the inclusion `Ce ↦ X 7`, `CL ↦ X 13`. This is an obstruction to specializing
the generic formula at arbitrary positive rates, not a statement about positive equilibria.

Sources: R. Scheepers and R. P. Araujo, doi:10.3389/fcell.2023.1244297, §4.2, Eqs. (1)–(15);
the specialization obstruction is derived here. -/
theorem unitRate_input_witness :
    X (1 : Fin 2) ∈ Ideal.comap (rename (R := ℝ) (![7, 13] : Fin 2 → Fin 14)).toRingHom
      (Ideal.span (Set.range unitRatePolynomials)) ∧
    (X 1 : MvPolynomial (Fin 2) ℝ) ∉ Ideal.span {X 0 - 1} := by
  constructor
  · change rename (![7, 13] : Fin 2 → Fin 14) (X 1 : MvPolynomial (Fin 2) ℝ) ∈
      Ideal.span (Set.range unitRatePolynomials)
    rw [rename_X]
    exact input_mem_unitIdeal
  · intro h
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp h
    have := congrArg (eval (fun _ : Fin 2 ↦ (1 : ℝ))) hq
    simp at this

open MathlibExt.Biology.Dynamics.ComplexBalanced in
/-- For any reaction network on fourteen species with a finite set of complexes, if it has
23 complexes and two linkage classes, its deficiency is at least seven. Indeed the reaction
vectors lie in a fourteen-dimensional real space, so `23 − 2 − rank ≥ 7`. This rules out
deficiency six under these counts; it does not assume that all fourteen directions occur.

Sources: R. Scheepers and R. P. Araujo, doi:10.3389/fcell.2023.1244297, Table 2 and §§3.1, 4.1
(species, complex and linkage-class counts); the rank obstruction is derived here. -/
theorem seven_le_deficiency_of_counts {ρ : Type*} (N : ReactionNetwork (Fin 14) ρ)
    [Finite N.complexes] (hm : Nat.card N.complexes = 23) (hl : N.numLinkageClasses = 2) :
    7 ≤ N.deficiency := by
  have hr := Submodule.finrank_le N.stoichiometricSubspace
  rw [Module.finrank_fin_fun] at hr
  unfold ReactionNetwork.deficiency
  rw [hm, hl]
  omega

end AntitheticERCholesterol
