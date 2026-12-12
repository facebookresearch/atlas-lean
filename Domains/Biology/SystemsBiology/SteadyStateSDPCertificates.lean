/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.QuadraticLiftCertificate
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Set.Basic

/-!
# Excluding steady states in a box of concentrations and rate constants

The certificate is tested on the joint lift of the state **and** parameters. The equality
multipliers follow the sign in the displayed dual (9), so a strictly positive normalization
multiplier excludes the box. Only soundness is asserted: failure to find a certificate does
not establish the existence of a steady state.
-/

@[expose] public section

namespace ReactionNetwork

open Matrix

/-- Given `k` pairs of nonnegative-integer exponent vectors `uⱼ, wⱼ` on `n` species and `m`
reactions, the joint lift of real concentrations `x` and real rates `p` has first coordinate `1`;
its remaining coordinates are `(∏ᵢ xᵢ ^ uⱼᵢ) (∏ᵣ pᵣ ^ wⱼᵣ)`. Empty products are one.

Sources: S. Waldherr, R. Findeisen and F. Allgöwer, *Global Sensitivity Analysis of Biochemical
Reaction Networks via Semidefinite Programming*, §3.1, before (5),
https://arxiv.org/abs/0904.4592. -/
noncomputable def stateParameterMonomials {n m k : ℕ} (u : Fin k → Fin n → ℕ)
    (w : Fin k → Fin m → ℕ) (x : Fin n → ℝ) (p : Fin m → ℝ) : Fin (k + 1) → ℝ :=
  vecCons 1 fun j => (∏ i, x i ^ u j i) * ∏ r, p r ^ w j r

/-- **Semidefinite infeasibility certificates for steady states of uncertain reaction networks.**
Let `S` be the real species-by-reaction stoichiometric matrix, with nonnegative integer reactant
exponents `σⱼᵢ` and fluxes `vⱼ(x,p) = pⱼ ∏ᵢ xᵢ ^ σⱼᵢ`. In the joint monomial lift `ξ` with
first coordinate one, suppose the real symmetric `Qᵢ` represent `(Sv)ᵢ = ξᵀQᵢξ`, and the
`2k` rows of `B` give `Bξ ≥ 0` throughout the closed coordinate boxes for `x` and `p`.
There are `k` nonconstant slots in addition to the first slot (a selected monomial may be `1`).
Let `e` be the first basis vector. Suppose `r` and the symmetric matrix `T` are entrywise
nonnegative, `Z` is positive semidefinite and the unrestricted `aᵢ, c` satisfy
`BᵀTB + e(Bᵀr)ᵀ + (Bᵀr)eᵀ + Z + ∑ᵢ aᵢQᵢ + c eeᵀ = 0`, with `c > 0`.
Then there is no PSD `X` with `X₁₁ = 1`, all `tr(QᵢX) = 0`, and both `BXe` and `BXBᵀ`
entrywise nonnegative; nor is there a state and parameter in the two boxes with `Sv(x,p) = 0`.

Sources: Steffen Waldherr, Rolf Findeisen and Frank Allgöwer, *Global Sensitivity Analysis of
Biochemical Reaction Networks via Semidefinite Programming*, IFAC Proceedings Volumes 41 (2008),
9701–9706, https://doi.org/10.3182/20080706-5-kr-1001.01641; §§2–3, (2), (4), (6), (8), (9)
and Theorem 1 in https://arxiv.org/abs/0904.4592. -/
theorem noSteadyState_of_positiveSDPCertificate {n m k : ℕ} (S : Matrix (Fin n) (Fin m) ℝ)
    (σ : Fin m → Fin n → ℕ) (xl xu : Fin n → ℝ) (pl pu : Fin m → ℝ)
    (u : Fin k → Fin n → ℕ) (w : Fin k → Fin m → ℕ)
    (Q : Fin n → {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ // M.IsSymm})
    (B : Matrix (Fin (2 * k)) (Fin (k + 1)) ℝ) :
    let ξ := stateParameterMonomials u w
    let v := fun (x : Fin n → ℝ) (p : Fin m → ℝ) j => p j * ∏ i, x i ^ σ j i
    let e : Fin (k + 1) → ℝ := Pi.single 0 1
    (∀ x p i, ξ x p ⬝ᵥ ((Q i).val *ᵥ ξ x p) = (S *ᵥ v x p) i) →
    (∀ x ∈ Set.Icc xl xu, ∀ p ∈ Set.Icc pl pu, ∀ j, 0 ≤ (B *ᵥ ξ x p) j) →
    ∀ r T Z a c, QuadraticLiftDualFeasible (fun i => (Q i).val) B e r T Z a c → 0 < c →
      (¬ ∃ X, QuadraticLiftFeasible (fun i => (Q i).val) B e X) ∧
      ¬ ∃ x ∈ Set.Icc xl xu, ∃ p ∈ Set.Icc pl pu, S *ᵥ v x p = 0 := by
  intro ξ v e hQ hB r T Z a c hdual hc
  have hno : ¬ ∃ X, QuadraticLiftFeasible (fun i => (Q i).val) B e X := by
    rintro ⟨X, hX⟩
    exact hc.not_ge (hX.dualValue_nonpos hdual)
  refine ⟨hno, ?_⟩
  rintro ⟨x, hx, p, hp, hs⟩
  apply hno
  refine ⟨vecMulVec (ξ x p) (ξ x p), QuadraticLiftFeasible.of_vecMulVec ?_ ?_ (hB x hx p hp)⟩
  · exact (single_one_dotProduct 0 (ξ x p)).trans (show ξ x p 0 = 1 from rfl)
  · exact fun i => (hQ x p i).trans (congrFun hs i)

end ReactionNetwork
