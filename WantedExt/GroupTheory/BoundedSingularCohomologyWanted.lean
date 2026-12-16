/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Normed.Group.Quotient

@[expose] public section

universe u

namespace MathlibExt.GroupTheory.BoundedSingularCohomology

open CategoryTheory Convexity

/-- Continuous singular simplices in degree `n`. -/
abbrev SingularSimplex (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  C(StdSimplex ℝ (Fin (n + 1)), X)

/-- All real singular cochains, with no continuity or finite support condition. -/
abbrev SingularCochain (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  SingularSimplex X n → ℝ

/-- Bounded real singular `n`-cochains on `X`: bounded real-valued functions on the singular
`n`-simplices of `X`, with the supremum norm `‖c‖ = sup_σ |c σ|`. The discrete topology on the
simplices imposes no continuity condition. -/
abbrev BoundedCochain (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  BoundedContinuousFunction (WithDiscreteTopology (SingularSimplex X n)) ℝ

noncomputable instance (X : Type u) [TopologicalSpace X] (n : ℕ) :
    NormedAddCommGroup (BoundedCochain X n) :=
  inferInstanceAs (NormedAddCommGroup
    (BoundedContinuousFunction (WithDiscreteTopology (SingularSimplex X n)) ℝ))

def cochain (X : Type u) [TopologicalSpace X] (n : ℕ)
    (c : BoundedCochain X n) : SingularCochain X n :=
  fun σ => c (WithTopology.toTopology ⊥ σ)

def IsBounded (X : Type u) [TopologicalSpace X] (n : ℕ)
    (c : SingularCochain X n) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ σ, |c σ| ≤ C

noncomputable def face (X : Type u) [TopologicalSpace X] (n : ℕ)
    (i : Fin (n + 2)) (σ : SingularSimplex X (n + 1)) : SingularSimplex X n :=
  σ.comp (SimplexCategory.toTop₀.map (SimplexCategory.δ i)).hom

noncomputable def coboundary (X : Type u) [TopologicalSpace X] (n : ℕ)
    (c : SingularCochain X n) : SingularCochain X (n + 1) :=
  fun σ => ∑ i : Fin (n + 2), (-1 : ℝ) ^ i.val * c (face X n i σ)

/-- The bounded subcomplex, with its differential fixed by the singular face formula. -/
structure BoundedSingularComplex (X : Type u) [TopologicalSpace X] where
  d : ∀ n : ℕ, BoundedCochain X n →L[ℝ] BoundedCochain X (n + 1)
  cochain_d : ∀ (n : ℕ) (c : BoundedCochain X n),
    cochain X (n + 1) (d n c) = coboundary X n (cochain X n c)
  d_squared : ∀ (n : ℕ) (c : BoundedCochain X n), d (n + 1) (d n c) = 0

abbrev cocycles (X : Type u) [TopologicalSpace X] (D : BoundedSingularComplex X)
    (n : ℕ) : Submodule ℝ (BoundedCochain X n) :=
  (D.d n).toLinearMap.ker

/-- In degree zero the incoming image is zero; in positive degrees it is the actual image. -/
def coboundaries (X : Type u) [TopologicalSpace X] (D : BoundedSingularComplex X) :
    (n : ℕ) → Submodule ℝ (cocycles X D n)
  | 0 => ⊥
  | n + 1 => (D.d n).toLinearMap.range.comap (cocycles X D (n + 1)).subtype

/-- Bounded cocycles modulo bounded coboundaries, with Mathlib's quotient seminorm. -/
abbrev Cohomology (X : Type u) [TopologicalSpace X] (D : BoundedSingularComplex X)
    (n : ℕ) :=
  cocycles X D n ⧸ coboundaries X D n

noncomputable def cochainPullback {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    BoundedCochain Y n →L[ℝ] BoundedCochain X n :=
  BoundedContinuousFunction.compContinuousCLM ℝ ℝ
    ⟨fun σ => WithTopology.toTopology ⊥ (f.comp σ.ofTopology),
      continuous_of_discreteTopology⟩

/-- Bounded real singular cohomology for all spaces `X : Type u`: for each `X`, a bounded singular
cochain complex `complex X`; the facts that a real singular cochain is bounded exactly when it comes
from a bounded cochain, that the norm of a bounded cochain is the infimum of its nonnegative uniform
bounds, and that the seminorm of a class in `Cohomology X (complex X) n` is the infimum of the norms
of its representing cocycles; and, for every continuous map `f : C(X, Y)` and degree `n`, a linear
map `pullback f n : Cohomology Y (complex Y) n →ₗ[ℝ] Cohomology X (complex X) n` sending the class
of a bounded cocycle `c` to the class of its pullback `σ ↦ c (f ∘ σ)` (again a cocycle), with
`‖pullback f n α‖ ≤ ‖α‖`. -/
structure BoundedSingularCohomologyTheory where
  complex : ∀ (X : Type u) [TopologicalSpace X], BoundedSingularComplex X
  bounded_iff : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ) (c : SingularCochain X n),
    IsBounded X n c ↔ ∃ b : BoundedCochain X n, cochain X n b = c
  cochain_norm : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ) (c : BoundedCochain X n),
    ‖c‖ = sInf {C : ℝ | 0 ≤ C ∧ ∀ σ, |cochain X n c σ| ≤ C}
  quotient_norm : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ)
      (α : Cohomology X (complex X) n),
    ‖α‖ = sInf {r : ℝ | ∃ c : cocycles X (complex X) n,
      (Submodule.Quotient.mk c : Cohomology X (complex X) n) = α ∧
        ‖(c : BoundedCochain X n)‖ = r}
  pullback_cocycles : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      (f : C(X, Y)) (n : ℕ) (c : cocycles Y (complex Y) n),
    cochainPullback f n (c : BoundedCochain Y n) ∈ cocycles X (complex X) n
  pullback : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      (_f : C(X, Y)) (n : ℕ),
    Cohomology Y (complex Y) n →ₗ[ℝ] Cohomology X (complex X) n
  pullback_mk : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      (f : C(X, Y)) (n : ℕ) (c : cocycles Y (complex Y) n),
    pullback f n (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk ⟨cochainPullback f n c, pullback_cocycles f n c⟩
  pullback_nonincreasing : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      (f : C(X, Y)) (n : ℕ) (α : Cohomology Y (complex Y) n),
    ‖pullback f n α‖ ≤ ‖α‖

/-- **Bounded singular cohomology of a topological space.** Construct the bounded subcomplex of
all real singular cochains, its cohomology with the quotient ℓ∞-seminorm, and the canonical
seminorm non-increasing pullback for every continuous map. Degrees are natural numbers; there
are no incoming coboundaries in degree zero. Empty spaces are allowed, with cochain sup norm
zero on an empty simplex set, expressed as the infimum of nonnegative uniform bounds.
Coboundaries are not replaced by their closure, so the quotient is only seminormed in general.

Sources: Roberto Frigerio, *Bounded Cohomology of Discrete Groups* (2017), Chapter 5, §5.1,
<https://doi.org/10.1090/surv/227>, <https://arxiv.org/abs/1610.08339v2>;
Mikhail Gromov, *Volume and bounded cohomology* (1982), §1.1,
<https://doi.org/10.5802/pmihes.3>. -/
def_wanted boundedSingularCohomology : BoundedSingularCohomologyTheory.{u}

end MathlibExt.GroupTheory.BoundedSingularCohomology
