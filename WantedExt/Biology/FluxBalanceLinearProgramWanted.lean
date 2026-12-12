/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Flux balance analysis as a linear program

Flux balance analysis (FBA) of a metabolic network with `m` internal metabolites and `n`
reactions: for a stoichiometric matrix `S`, flux bounds `ℓ_j ∈ [-∞, ∞)`, `u_j ∈ (-∞, ∞]` and an
objective `c`, maximize `cᵀ v` subject to `S v = 0` and `ℓ ≤ v ≤ u`.

* `feasibleSet`, `optimalValue` and `optimalSet` give the feasible fluxes, the optimal value in
  `[-∞, ∞]` and the optimal fluxes, for a general right-hand side `S v = b`.
* `dualFeasible` and `dualValue` give the dual linear program.
* `knockoutLower`, `knockoutUpper` and `IsPredictedLethal` give the bounds of a gene knockout
  and the model's prediction of lethality.
* `exampleValue` is the optimal value of the page's one-metabolite example.
* `fluxBalance_linearProgram` states the page's five parts: the feasible polyhedron, attainment
  at a vertex and the optimal face, flux variability, monotonicity in the bounds, and duality
  with the optimal metabolite prices as supergradients of the optimal value, including the
  example of a value function that is not differentiable.

`Domains.Biology.Dynamics.SystemsBiology` (`fbaFeasible`, `fbaValue`) and
`Domains.Biology.Dynamics.FluxBalanceValue` treat the case of finite bounds.

Sources: J. D. Orth, I. Thiele and B. Ø. Palsson, "What is flux balance analysis?", Nature
Biotechnology 28 (2010), 245–248, doi:10.1038/nbt.1614; H. Wang et al., "RAVEN 2.0: A versatile
toolbox for metabolic network reconstruction and a case study on Streptomyces coelicolor", PLoS
Computational Biology 14 (2018), e1006541, doi:10.1371/journal.pcbi.1006541.
-/

@[expose] public section

namespace WantedExt.Biology.FluxBalanceLinearProgramWanted

open Matrix

variable {m n : ℕ}

/-- **Feasible fluxes** for a stoichiometric matrix `S`, extended-real flux bounds `ℓ`, `u` and
a right-hand side `b`: the flux vectors `v` with `S v = b` and `ℓ_j ≤ v_j ≤ u_j` for every
reaction `j`. Flux balance analysis takes `b = 0`, the steady state of `ẋ = S v`. -/
def feasibleSet (S : Matrix (Fin m) (Fin n) ℝ) (ℓ u : Fin n → EReal) (b : Fin m → ℝ) :
    Set (Fin n → ℝ) :=
  {v | S *ᵥ v = b ∧ ∀ j, ℓ j ≤ (v j : EReal) ∧ (v j : EReal) ≤ u j}

/-- **The optimal value** `z*(b) = sup {cᵀ v | S v = b, ℓ ≤ v ≤ u}` in `[-∞, ∞]`: it is `-∞` when
the problem is infeasible and `∞` when the objective is unbounded above. -/
noncomputable def optimalValue (S : Matrix (Fin m) (Fin n) ℝ) (ℓ u : Fin n → EReal)
    (c : Fin n → ℝ) (b : Fin m → ℝ) : EReal :=
  sSup ((fun v => ((c ⬝ᵥ v : ℝ) : EReal)) '' feasibleSet S ℓ u b)

/-- **The optimal fluxes** `𝓕* = 𝓕 ∩ {cᵀ v = z*}` of flux balance analysis (`b = 0`). -/
def optimalSet (S : Matrix (Fin m) (Fin n) ℝ) (ℓ u : Fin n → EReal) (c : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {v | v ∈ feasibleSet S ℓ u 0 ∧ ((c ⬝ᵥ v : ℝ) : EReal) = optimalValue S ℓ u c 0}

/-- **Dual feasibility.** The metabolite prices `y` are the multipliers of the rows of `S v = b`,
and `α, β ≥ 0` those of the upper and lower bounds, with `Sᵀ y + α - β = c`; a multiplier of an
infinite bound vanishes (`α_j = 0` when `u_j = ∞`, `β_j = 0` when `ℓ_j = -∞`). -/
def dualFeasible (S : Matrix (Fin m) (Fin n) ℝ) (ℓ u : Fin n → EReal) (c : Fin n → ℝ)
    (y : Fin m → ℝ) (α β : Fin n → ℝ) : Prop :=
  0 ≤ α ∧ 0 ≤ β ∧ Sᵀ *ᵥ y + α - β = c ∧ (∀ j, u j = ⊤ → α j = 0) ∧ (∀ j, ℓ j = ⊥ → β j = 0)

/-- **The dual objective** `bᵀ y + Σ_j (u_j α_j - ℓ_j β_j)`, to be minimized; for a dual
feasible point the terms with an infinite bound vanish, and `EReal.toReal` reads the others. -/
noncomputable def dualValue (ℓ u : Fin n → EReal) (b : Fin m → ℝ) (y : Fin m → ℝ)
    (α β : Fin n → ℝ) : ℝ :=
  b ⬝ᵥ y + ∑ j, ((u j).toReal * α j - (ℓ j).toReal * β j)

/-- Lower bounds of the knockout of the reactions in `K`: `ℓ_j = 0` for `j ∈ K`. -/
noncomputable def knockoutLower (ℓ : Fin n → EReal) (K : Finset (Fin n)) : Fin n → EReal :=
  fun j => if j ∈ K then 0 else ℓ j

/-- Upper bounds of the knockout of the reactions in `K`: `u_j = 0` for `j ∈ K`. -/
noncomputable def knockoutUpper (u : Fin n → EReal) (K : Finset (Fin n)) : Fin n → EReal :=
  fun j => if j ∈ K then 0 else u j

/-- **Predicted lethality of a gene knockout.** Deleting a gene blocks the reactions `K` that
require it; the knockout is predicted lethal under the model when the reduced problem is
infeasible or its optimal value, the optimal biomass flux for a biomass objective `c`, is zero. -/
def IsPredictedLethal (S : Matrix (Fin m) (Fin n) ℝ) (ℓ u : Fin n → EReal) (c : Fin n → ℝ)
    (K : Finset (Fin n)) : Prop :=
  feasibleSet S (knockoutLower ℓ K) (knockoutUpper u K) 0 = ∅ ∨
    optimalValue S (knockoutLower ℓ K) (knockoutUpper u K) c 0 = 0

/-- The optimal value `z*(b)` of the example, maximizing `v₁` subject to `v₁ - v₂ = b` and
`0 ≤ v₁, v₂ ≤ 1`: stoichiometric matrix `(1 -1)`, bounds `0` and `1`, objective `(1, 0)`. -/
noncomputable def exampleValue (b : Fin 1 → ℝ) : EReal :=
  optimalValue (Matrix.of ![![1, -1]]) 0 1 ![1, 0] b

/-- **Flux balance analysis as a linear program** (Orth, Thiele and Palsson 2010). For a
stoichiometric matrix `S ∈ ℝ^{m×n}`, bounds `ℓ_j ∈ [-∞, ∞)`, `u_j ∈ (-∞, ∞]` and an objective
`c`, with feasible set `𝓕` and optimal set `𝓕*` (right-hand side `0`):

1. `𝓕` is convex and a polyhedron, the solution set of finitely many linear inequalities, and it
   is bounded (a polytope) when all bounds are finite.
2. If `𝓕` is nonempty and bounded, the optimal value is attained, and attained at an extreme
   point (vertex) of `𝓕`; `𝓕*` is a face of `𝓕` (a convex extreme subset). For some networks
   `𝓕*` has more than one point.
3. *Flux variability.* If `𝓕*` is nonempty and bounded (for instance when `𝓕` is nonempty and
   bounded), for each reaction `j` the values of `v_j`
   on `𝓕*` form the interval from their least to their greatest value, the optima of the two
   linear programs `min v_j` and `max v_j` over `𝓕*`; `v_j` is the same at all optimal fluxes
   exactly when the two values coincide.
4. *Monotonicity in the bounds.* Tightening the bounds can only lower the optimal value. In
   particular, the knockout bounds `ℓ_j = u_j = 0` on a set `K` of reactions with
   `ℓ_j ≤ 0 ≤ u_j` give an optimal value at most the wild-type one.
5. *Duality.* When the optimal value is finite:
   * the dual linear program has an optimal solution with the same value;
   * the optimal value `b ↦ z*(b)` with `S v = b` is concave (and real) on the convex set of
     feasible right-hand sides;
   * a price vector `y` belongs to an optimal dual solution exactly when it is a supergradient of
     `b ↦ z*(b)` at `b = 0`;
   * if exactly one price vector belongs to an optimal dual solution and `0` is an interior
     point of the feasible right-hand sides, `b ↦ z*(b)` is differentiable at `0` with
     derivative `b ↦ yᵀ b`.

   Without uniqueness it need not be differentiable: for one metabolite with `v₁ - v₂ = b`,
   `0 ≤ v₁, v₂ ≤ 1`, maximizing `v₁`, `z*(b) = min (1, 1 + b)` for `|b| < 1`, every `y ∈ [0, 1]`
   is an optimal price, and `z*` is not differentiable at `0`.

The hypotheses `ℓ_j ≠ ∞` and `u_j ≠ -∞` record the page's domain of the bounds; the parts that
assume feasibility, or a finite optimal value, would hold without them.

Sources: Orth, Thiele and Palsson (2010); Wang et al., PLoS Comput. Biol. 14 (2018),
Introduction. -/
theorem_wanted fluxBalance_linearProgram :
    (∀ (S : Matrix (Fin m) (Fin n) ℝ) (ℓ u : Fin n → EReal),
      (∀ j, ℓ j ≠ ⊤) → (∀ j, u j ≠ ⊥) →
      Convex ℝ (feasibleSet S ℓ u 0) ∧
      (∃ (k : ℕ) (A : Matrix (Fin k) (Fin n) ℝ) (d : Fin k → ℝ),
        feasibleSet S ℓ u 0 = {v | ∀ i, (A *ᵥ v) i ≤ d i}) ∧
      ((∀ j, ℓ j ≠ ⊥ ∧ u j ≠ ⊤) → Bornology.IsBounded (feasibleSet S ℓ u 0))) ∧
    (∀ (S : Matrix (Fin m) (Fin n) ℝ) (ℓ u : Fin n → EReal) (c : Fin n → ℝ),
      (∀ j, ℓ j ≠ ⊤) → (∀ j, u j ≠ ⊥) → (feasibleSet S ℓ u 0).Nonempty →
      Bornology.IsBounded (feasibleSet S ℓ u 0) →
      (∃ v ∈ Set.extremePoints ℝ (feasibleSet S ℓ u 0),
        ((c ⬝ᵥ v : ℝ) : EReal) = optimalValue S ℓ u c 0) ∧
      Convex ℝ (optimalSet S ℓ u c) ∧
        IsExtreme ℝ (feasibleSet S ℓ u 0) (optimalSet S ℓ u c)) ∧
    (∀ (S : Matrix (Fin m) (Fin n) ℝ) (ℓ u : Fin n → EReal) (c : Fin n → ℝ),
      (∀ j, ℓ j ≠ ⊤) → (∀ j, u j ≠ ⊥) → (optimalSet S ℓ u c).Nonempty →
      Bornology.IsBounded (optimalSet S ℓ u c) →
      ∀ j, ∃ a b : ℝ, IsLeast ((fun v => v j) '' optimalSet S ℓ u c) a ∧
        IsGreatest ((fun v => v j) '' optimalSet S ℓ u c) b ∧
        (fun v => v j) '' optimalSet S ℓ u c = Set.Icc a b ∧
        ((∀ v ∈ optimalSet S ℓ u c, ∀ w ∈ optimalSet S ℓ u c, v j = w j) ↔ a = b)) ∧
    (∃ (m' n' : ℕ) (S : Matrix (Fin m') (Fin n') ℝ) (ℓ u : Fin n' → EReal) (c : Fin n' → ℝ),
      (feasibleSet S ℓ u 0).Nonempty ∧ Bornology.IsBounded (feasibleSet S ℓ u 0) ∧
      (optimalSet S ℓ u c).Nontrivial) ∧
    (∀ (S : Matrix (Fin m) (Fin n) ℝ) (ℓ u ℓ' u' : Fin n → EReal) (c : Fin n → ℝ),
      (∀ j, ℓ j ≤ ℓ' j ∧ u' j ≤ u j) → optimalValue S ℓ' u' c 0 ≤ optimalValue S ℓ u c 0) ∧
    (∀ (S : Matrix (Fin m) (Fin n) ℝ) (ℓ u : Fin n → EReal) (c : Fin n → ℝ)
      (K : Finset (Fin n)), (∀ j ∈ K, ℓ j ≤ 0 ∧ 0 ≤ u j) →
      optimalValue S (knockoutLower ℓ K) (knockoutUpper u K) c 0 ≤ optimalValue S ℓ u c 0) ∧
    (∀ (S : Matrix (Fin m) (Fin n) ℝ) (ℓ u : Fin n → EReal) (c : Fin n → ℝ),
      (∀ j, ℓ j ≠ ⊤) → (∀ j, u j ≠ ⊥) →
      optimalValue S ℓ u c 0 ≠ ⊥ → optimalValue S ℓ u c 0 ≠ ⊤ →
      (∃ y α β, dualFeasible S ℓ u c y α β ∧
        ((dualValue ℓ u 0 y α β : ℝ) : EReal) = optimalValue S ℓ u c 0 ∧
        ∀ y' α' β', dualFeasible S ℓ u c y' α' β' →
          dualValue ℓ u 0 y α β ≤ dualValue ℓ u 0 y' α' β') ∧
      ConcaveOn ℝ {b | (feasibleSet S ℓ u b).Nonempty}
        (fun b => (optimalValue S ℓ u c b).toReal) ∧
      (∀ b, (feasibleSet S ℓ u b).Nonempty →
        optimalValue S ℓ u c b ≠ ⊥ ∧ optimalValue S ℓ u c b ≠ ⊤) ∧
      (∀ y : Fin m → ℝ, (∃ α β, dualFeasible S ℓ u c y α β ∧
          ((dualValue ℓ u 0 y α β : ℝ) : EReal) = optimalValue S ℓ u c 0) ↔
        ∀ b, optimalValue S ℓ u c b ≤ optimalValue S ℓ u c 0 + ((y ⬝ᵥ b : ℝ) : EReal)) ∧
      ∀ y : Fin m → ℝ,
        (∀ y', (∃ α β, dualFeasible S ℓ u c y' α β ∧
          ((dualValue ℓ u 0 y' α β : ℝ) : EReal) = optimalValue S ℓ u c 0) ↔ y' = y) →
        (0 : Fin m → ℝ) ∈ interior {b | (feasibleSet S ℓ u b).Nonempty} →
        HasFDerivAt (fun b => (optimalValue S ℓ u c b).toReal)
          (∑ i, y i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) 0) ∧
    ((∀ b : Fin 1 → ℝ, |b 0| < 1 → exampleValue b = ((min 1 (1 + b 0) : ℝ) : EReal)) ∧
      (∀ y : ℝ, y ∈ Set.Icc (0 : ℝ) 1 → ∃ α β,
        dualFeasible (Matrix.of ![![1, -1]]) (0 : Fin 2 → EReal) 1 ![1, 0] ![y] α β ∧
          ((dualValue (0 : Fin 2 → EReal) 1 0 ![y] α β : ℝ) : EReal) = exampleValue 0) ∧
      ¬ DifferentiableAt ℝ (fun b : Fin 1 → ℝ => (exampleValue b).toReal) 0)

end WantedExt.Biology.FluxBalanceLinearProgramWanted
