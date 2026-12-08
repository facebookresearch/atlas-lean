/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.ExchangeEquilibriumExistence
public import Domains.Economics.Exchange.WalrasLaw
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace MathlibExt.Economics.ExcessDemandAxiomsWanted

open MathlibExt.Economics.ExchangeEquilibriumExistence

-- The strictly positive price vectors for `ℓ` goods, the coordinatewise-positive set of
-- `Fin ℓ → ℝ`, as local notation rather than a second public declaration of the open orthant.
set_option quotPrecheck false in
local notation "positivePrices" ℓ:max => ({p : Fin ℓ → ℝ | ∀ k, 0 < p k} : Set (Fin ℓ → ℝ))

/-- Given a strictly positive price vector p and a real number c > 0, the rescaled price vector
has coordinate c p_k at each good k. -/
def scalePrice {ℓ : ℕ} (p : positivePrices ℓ) (c : ℝ) (hc : 0 < c) :
    positivePrices ℓ :=
  ⟨c • p.val, fun k => mul_pos hc (p.property k)⟩

/-- Continuity, degree-zero homogeneity, and Walras' law on strictly positive prices. -/
def ExcessDemandAxioms {ℓ : ℕ} (f : positivePrices ℓ → Fin ℓ → ℝ) : Prop :=
  Continuous f ∧
    (∀ (p : positivePrices ℓ) (c : ℝ) (hc : 0 < c), f (scalePrice p c hc) = f p) ∧
    ∀ p : positivePrices ℓ, p.val ⬝ᵥ f p = 0

/-- The strictly positive Euclidean unit sphere, with its subspace topology. -/
def positivePriceSphere (ℓ : ℕ) : Set (positivePrices ℓ) :=
  {p | ‖(WithLp.toLp 2 p.val : EuclideanSpace ℝ (Fin ℓ))‖ = 1}

/-- For finitely many consumers and finitely many goods, suppose each demand is continuous on
strictly positive prices, is unchanged by positive price rescaling, and spends the value of its
endowment there. Then aggregate excess demand is continuous on that domain, homogeneous of degree
zero, and has zero value at every such price. -/
theorem aggregate_excess_demand_axioms {ℓ : ℕ} {I : Type*} [Fintype I]
    (E : ExchangeEconomy I (Fin ℓ))
    (hcont : ∀ i, Continuous (fun p : positivePrices ℓ => E.demand i p.val))
    (hhom : ∀ i (p : positivePrices ℓ) (c : ℝ), 0 < c →
      E.demand i (c • p.val) = E.demand i p.val)
    (hbudget : ∀ i (p : positivePrices ℓ),
      p.val ⬝ᵥ E.demand i p.val = p.val ⬝ᵥ E.endowment i) :
    ExcessDemandAxioms (fun p : positivePrices ℓ => E.excessDemand p.val) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · exact continuous_finsetSum Finset.univ (fun i _ => (hcont i).sub continuous_const)
  · intro p c hc
    unfold ExchangeEconomy.excessDemand
    apply Finset.sum_congr rfl
    intro i _
    change E.demand i (c • p.val) - E.endowment i = E.demand i p.val - E.endowment i
    rw [hhom i p c hc]
  · intro p
    exact E.dotProduct_excessDemand_eq_zero (fun i => hbudget i p)

/-- **Excess-demand axioms via the positive unit sphere.** For at least two commodities, the
excess-demand axioms are equivalent to a continuous restriction to the strictly positive
Euclidean unit sphere that is orthogonal to the radial vector and reconstructs the original
function by positive radial normalization. Thus this
restriction is a continuous tangent vector field and determines the function on all positive
prices.

Sources: G. Debreu, "Excess demand functions", Journal of Mathematical Economics 1(1):15–21
(1974), Section 1, doi:10.1016/0304-4068(74)90032-9; H. Sonnenschein, "Do Walras' identity and
continuity characterize the class of community excess demand functions?", Journal of Economic
Theory 6(4):345–354 (1973), Section 1, doi:10.1016/0022-0531(73)90066-5. -/
theorem_wanted excess_demand_axioms_iff_sphere_restriction (ℓ : ℕ) (_hℓ : 2 ≤ ℓ)
    (f : positivePrices ℓ → Fin ℓ → ℝ) :
    ExcessDemandAxioms f ↔
      Continuous (fun q : positivePriceSphere ℓ => f q.val) ∧
      (∀ q : positivePriceSphere ℓ, q.val.val ⬝ᵥ f q.val = 0) ∧
      ∀ p : positivePrices ℓ, ∃ q : positivePriceSphere ℓ,
        q.val.val = ‖(WithLp.toLp 2 p.val : EuclideanSpace ℝ (Fin ℓ))‖⁻¹ • p.val ∧
        f p = f q.val

end MathlibExt.Economics.ExcessDemandAxiomsWanted
