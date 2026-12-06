/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.ElementaryModesWanted
public import Mathlib.Analysis.Convex.Extreme

/-! # Elementary flux modes under enzyme-pool constraints -/

@[expose] public section

namespace WantedExt.Biology.EnzymeConstraintsWanted

open WantedExt.Biology.ElementaryModesWanted
open scoped BigOperators

/-- A network of `m` metabolites and reactions `0, …, r` (reaction `r` the objective) with
stoichiometric matrix `N`, turnover numbers `k_cat,j > 0`, saturation functions
`f_j(x_E, x_I) > 0` of the external concentrations `x_E ∈ X_E` and the internal concentrations
`x_I ∈ X_I`, and `K` enzyme pools with weights `w_{kj} ≥ 0`. -/
structure EnzymeModel (m r K : ℕ) (X_E X_I : Type*) where
  /-- The stoichiometric matrix: entry `(i, j)` is the net amount of metabolite `i` made by
  reaction `j`. -/
  N : Matrix (Fin m) (Fin (r + 1)) ℝ
  /-- The turnover number `k_cat,j` of the enzyme of reaction `j`. -/
  kcat : Fin (r + 1) → ℝ
  /-- The saturation `f_j(x_E, x_I)` of reaction `j` at external concentrations `x_E` and internal
  concentrations `x_I`. -/
  saturation : X_E → X_I → Fin (r + 1) → ℝ
  /-- The weight `w_{kj}` of the enzyme of reaction `j` in pool `k`. -/
  weight : Fin K → Fin (r + 1) → ℝ
  /-- Every turnover number is positive. -/
  kcat_pos : ∀ j, 0 < kcat j
  /-- Every saturation is positive. -/
  saturation_pos : ∀ x_E x_I j, 0 < saturation x_E x_I j
  /-- Every pool weight is nonnegative. -/
  weight_nonneg : ∀ k j, 0 ≤ weight k j

/-- The enzyme levels `e_j = v_j / (k_cat,j f_j(x_E, x_I))` of a flux `v` at concentrations
`x_E`, `x_I`. -/
noncomputable def enzymeLevels {m r K : ℕ} {X_E X_I : Type*}
    (S : EnzymeModel m r K X_E X_I) (x_E : X_E) (x_I : X_I)
    (v : Fin (r + 1) → ℝ) : Fin (r + 1) → ℝ :=
  fun j => v j / (S.kcat j * S.saturation x_E x_I j)

/-- `(v, e)` is feasible at concentrations `x_E`, `x_I`: `v` lies in the flux cone of `N` with
every reaction irreversible (`N v = 0` and `v ≥ 0`), `e ≥ 0`, `v_j = e_j k_cat,j f_j(x_E, x_I)`
for every reaction `j`, and `∑_j w_{kj} e_j ≤ 1` for every pool `k`. -/
def IsFeasible {m r K : ℕ} {X_E X_I : Type*}
    (S : EnzymeModel m r K X_E X_I) (x_E : X_E) (x_I : X_I)
    (v e : Fin (r + 1) → ℝ) : Prop :=
  v ∈ fluxCone S.N Set.univ ∧ (∀ j, 0 ≤ e j) ∧
    (∀ j, v j = e j * S.kcat j * S.saturation x_E x_I j) ∧
    ∀ k, ∑ j, S.weight k j * e j ≤ 1

/-- `(v, e)` is feasible at `x_E`, `x_I`, and its objective flux `v_r` is at least `v'_r` for
every `(v', e')` feasible at the same `x_E` and any internal concentrations `x_I'`. -/
def IsOptimal {m r K : ℕ} {X_E X_I : Type*}
    (S : EnzymeModel m r K X_E X_I) (x_E : X_E) (x_I : X_I)
    (v e : Fin (r + 1) → ℝ) : Prop :=
  IsFeasible S x_E x_I v e ∧
    ∀ x_I' v' e', IsFeasible S x_E x_I' v' e' → v' (Fin.last r) ≤ v (Fin.last r)

/-- The linear combination `∑_i c_i V_i` of the vectors `V_i` with coefficients `c_i`. -/
noncomputable def modeCombination {a r : ℕ}
    (V : Fin a → Fin (r + 1) → ℝ) (c : Fin a → ℝ) : Fin (r + 1) → ℝ :=
  fun j => ∑ i, c i * V i j

/-- The costs `d_{ik} = ∑_j w_{kj} V_{ij} / (k_cat,j f_j(x_E, x_I))` of the vectors `V_i` in
the pools `k` at concentrations `x_E`, `x_I`. -/
noncomputable def modeCost {m r K a : ℕ} {X_E X_I : Type*}
    (S : EnzymeModel m r K X_E X_I) (x_E : X_E) (x_I : X_I)
    (V : Fin a → Fin (r + 1) → ℝ) : Fin a → Fin K → ℝ :=
  fun i k => ∑ j, S.weight k j * V i j / (S.kcat j * S.saturation x_E x_I j)

/-- The coefficient vectors `c` with `c_i ≥ 0` for every `i` and `∑_i d_{ik} c_i ≤ 1` for every
pool `k`. -/
def coefficientPolyhedron {a K : ℕ} (d : Fin a → Fin K → ℝ) : Set (Fin a → ℝ) :=
  {c | (∀ i, 0 ≤ c i) ∧ ∀ k, ∑ i, d i k * c i ≤ 1}

/-- `c` lies in the coefficient polyhedron of `d` (`coefficientPolyhedron`) and maximizes
`∑_i c_i` over it. -/
def IsLPOptimal {a K : ℕ} (d : Fin a → Fin K → ℝ) (c : Fin a → ℝ) : Prop :=
  c ∈ coefficientPolyhedron d ∧
    ∀ z ∈ coefficientPolyhedron d, ∑ i, z i ≤ ∑ i, c i

/-- The indices `i` with `c_i > 0`. -/
noncomputable def positiveSupport {a : ℕ} (c : Fin a → ℝ) : Finset (Fin a) :=
  Finset.univ.filter (fun i => 0 < c i)

/-- `p = (p₁, p₂)` has nonnegative entries and, for some internal concentrations `x_I`, the flux
`v = ∑_i p₁ᵢ V_i + ∑_i p₂ᵢ U_i` with its enzyme levels (`enzymeLevels`) is optimal (`IsOptimal`)
at `x_E`, `x_I`. -/
def IsOptimalCombination {m r K a b : ℕ} {X_E X_I : Type*}
    (S : EnzymeModel m r K X_E X_I) (x_E : X_E)
    (V : Fin a → Fin (r + 1) → ℝ) (U : Fin b → Fin (r + 1) → ℝ)
    (p : (Fin a → ℝ) × (Fin b → ℝ)) : Prop :=
  (∀ i, 0 ≤ p.1 i) ∧ (∀ i, 0 ≤ p.2 i) ∧
    ∃ x_I, let v := modeCombination V p.1 + modeCombination U p.2
      IsOptimal S x_E x_I v (enzymeLevels S x_E x_I v)

/-- At any globally optimal internal concentrations, the coefficient LP has a vertex optimum
with the same objective value and a globally optimal kinetic realization. Every vertex optimum
uses at most `K` elementary modes with pairwise distinct cost vectors. If it uses exactly `K`,
every pool inequality is an equality. If the globally optimal EFM coefficient combination is
unique, every globally optimal flux has such a sparse, non-equivalent representation.

`hV`, `hU`, and `hgenerate` specify a finite generating family of elementary rays of the
irreversible flux cone: objective-carrying modes are normalized to one, while objective-zero
modes are retained separately. The latter may be discarded for vertex attainment because
weights and fluxes are nonnegative; uniqueness concerns the full combination, including them.
`hattained` explicitly assumes a global maximum exists. Arbitrary positive saturation functions
do not imply its existence. No sparsity or pool-activation assertion is made for general
non-vertex optima. Equality of cost vectors at the chosen concentrations is EFM equivalence.

Sources: D. H. de Groot, C. van Boxtel, R. Planqué, F. J. Bruggeman, and B. Teusink,
"The number of active metabolic pathways is bounded by the number of cellular constraints at
maximal metabolic rates", PLoS Computational Biology 15 (2019), e1006858, Eqs. (1)–(9),
Definition 1, Theorem 1 and Corollary 2, https://doi.org/10.1371/journal.pcbi.1006858;
M. T. Wortel, H. Peters, J. Hulshof, B. Teusink, and F. J. Bruggeman, "Metabolic states with
maximal specific rate carry flux through an elementary flux mode", FEBS Journal 281 (2014),
1547–1555, https://doi.org/10.1111/febs.12722. -/
public theorem_wanted optimalFlux_uses_at_most_enzymeConstraints
    (m r K a b : ℕ) (X_E X_I : Type*) (S : EnzymeModel m r K X_E X_I) (x_E : X_E)
    (V : Fin a → Fin (r + 1) → ℝ) (U : Fin b → Fin (r + 1) → ℝ)
    (hV : ∀ i, IsElementaryMode (fluxCone S.N Set.univ) (V i) ∧ V i (Fin.last r) = 1)
    (hU : ∀ i, IsElementaryMode (fluxCone S.N Set.univ) (U i) ∧ U i (Fin.last r) = 0)
    (hgenerate : ∀ v ∈ fluxCone S.N Set.univ,
      ∃ c : Fin a → ℝ, ∃ z : Fin b → ℝ,
        (∀ i, 0 ≤ c i) ∧ (∀ i, 0 ≤ z i) ∧
          v = modeCombination V c + modeCombination U z)
    (hattained : ∃ x_I v e, IsOptimal S x_E x_I v e) :
    let d := fun x_I => modeCost S x_E x_I V
    (∀ x_I v e, IsOptimal S x_E x_I v e →
      ∃ c : Fin a → ℝ,
        IsLPOptimal (d x_I) c ∧
        c ∈ (coefficientPolyhedron (d x_I)).extremePoints ℝ ∧
        (∑ i, c i) = v (Fin.last r) ∧
        IsOptimal S x_E x_I (modeCombination V c)
          (enzymeLevels S x_E x_I (modeCombination V c))) ∧
    (∀ x_I c, IsLPOptimal (d x_I) c →
      c ∈ (coefficientPolyhedron (d x_I)).extremePoints ℝ →
      (positiveSupport c).card ≤ K ∧
      (positiveSupport c : Set (Fin a)).Pairwise (fun i j => d x_I i ≠ d x_I j) ∧
      ((positiveSupport c).card = K → ∀ k, ∑ i, d x_I i k * c i = 1)) ∧
    ((∃! p : (Fin a → ℝ) × (Fin b → ℝ), IsOptimalCombination S x_E V U p) →
      ∀ x_I v e, IsOptimal S x_E x_I v e →
      ∃ c : Fin a → ℝ,
        v = modeCombination V c ∧
        IsLPOptimal (d x_I) c ∧
        c ∈ (coefficientPolyhedron (d x_I)).extremePoints ℝ ∧
        (positiveSupport c).card ≤ K ∧
        (positiveSupport c : Set (Fin a)).Pairwise (fun i j => d x_I i ≠ d x_I j))

end WantedExt.Biology.EnzymeConstraintsWanted
