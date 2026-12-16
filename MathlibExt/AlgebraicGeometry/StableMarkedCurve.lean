/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Normalization
public import MathlibExt.AlgebraicGeometry.GeometricChow
public import MathlibExt.AlgebraicGeometry.MarkedCurveStabilization

/-!
# Prestable and stable `n`-marked nodal curves

Over an algebraically closed field `k`, a prestable `n`-marked curve of arithmetic genus `g` is a
connected, reduced, proper `k`-scheme `C` of dimension one with at worst nodes
(`MarkedCurveStabilization.IsNodal`), with `h¹(C, 𝒪_C) = g`, together with `n` distinct smooth
`k`-points `p₁, …, pₙ`. Its normalization is the disjoint union of the normalizations `C_v` of
its irreducible components; here `C_v` is the relative normalization of `C` in the residue field
of the generic point of the component (`componentNormalization`). A point of `C_v` is special if
it lies over a marking or a node of `C`; `n_v` counts the special points of `C_v` and `g_v` is
`h¹(C_v, 𝒪_{C_v})`. The curve is stable if `2 g_v - 2 + n_v > 0` for every component.

A family of stable `n`-marked curves of genus `g` over a scheme `S` is a flat, proper, locally
finitely presented morphism with `n` sections whose geometric fibres are stable `n`-marked curves
of genus `g`.

## Main definitions

* `IsSmoothPoint`, `nodes`: the smooth points and the nodes of a curve over a field.
* `IsPrestableMarkedCurve`: prestable `n`-marked curves of genus `g`.
* `componentNormalization`, `componentGenus`, `specialPointCount`: the normalized components
  `C_v`, their genera `g_v` and their numbers `n_v` of special points.
* `IsStableMarkedCurve`: stable `n`-marked curves, by the inequalities `2 g_v - 2 + n_v > 0`.
* `StableMarkedFamily`: families of stable `n`-marked curves over a scheme.

## Main results

* `isStableMarkedCurve_iff`: stability says that every component of genus `0` has at least three
  special points and every component of genus `1` has at least one.

## References

* P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*,
  Publ. Math. IHÉS 36 (1969) 75–109, §1, Definition 1.1 (p. 76), the case `n = 0`,
  <https://doi.org/10.1007/BF02684599>.
* F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983) 161–199, §1, Definition 1.1 (p. 162),
  <https://doi.org/10.7146/math.scand.a-12001>.
* The Stacks Project, Section 29.55, Normalization: Definition 29.55.1 (Tag 035N) and
  Lemma 29.55.6 (Tag 0CDV), <https://stacks.math.columbia.edu/tag/035E>.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.StableMarkedCurve

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open _root_.MathlibExt.AlgebraicGeometry.MarkedCurveStabilization

universe u

variable {k : Type u} [Field k]

/-- **Smooth points of a curve.** For a scheme `C` over a field `k`, a point `x` of `C` is smooth
if some open neighbourhood `U` of `x` is smooth over `k`. -/
def IsSmoothPoint (C : Over (Spec (.of k))) (x : C.left) : Prop :=
  ∃ U : C.left.Opens, x ∈ U ∧ Smooth (U.ι ≫ C.hom)

/-- **Nodes of a curve.** For a scheme `C` over a field `k`, the nodes of `C` are its closed
points that are not smooth (`IsSmoothPoint`). On a nodal curve these are its ordinary double
points. -/
def nodes (C : Over (Spec (.of k))) : Set C.left :=
  {x | IsClosed ({x} : Set C.left) ∧ ¬ IsSmoothPoint C x}

/-- **Prestable `n`-marked curves of genus `g`.** Let `k` be a field, `C` a `k`-scheme and
`p₁, …, pₙ : Spec k ⟶ C` morphisms. Then `(C; p₁, …, pₙ)` is a prestable `n`-marked curve of
arithmetic genus `g` if `C` is proper over `k`, connected, reduced and of dimension one, has at
worst nodes (`MarkedCurveStabilization.IsNodal`: étale locally it maps étale to the standard
node `xy = 0`), and has `h¹(C, 𝒪_C) = g`, and if each `p_i` is a `k`-point of `C` (a section of
`C ⟶ Spec k`) at a smooth point (`IsSmoothPoint`), with the points of distinct markings
distinct. The sources take `k` algebraically closed; the hypothesis `IsAlgClosed k` is kept
although the definition does not use it.

Source: Knudsen (1983), §1, Definition 1.1, conditions (i)–(iii) and (v); Deligne and Mumford
(1969), §1, Definition 1.1, for `n = 0`. -/
def IsPrestableMarkedCurve [_hk : IsAlgClosed k] (C : Over (Spec (.of k))) (n g : ℕ)
    (p : Fin n → (Spec (.of k) ⟶ C.left)) : Prop :=
  IsProper C.hom ∧ ConnectedSpace C.left ∧ IsReduced C.left ∧
    topologicalKrullDim C.left = 1 ∧ IsNodal C ∧
    Module.finrank k (cohomology C.hom (structureModule C.left) 1) = g ∧
    (∀ i, p i ≫ C.hom = 𝟙 _) ∧
    Pairwise (fun i j ↦ Disjoint (Set.range (p i)) (Set.range (p j))) ∧
    ∀ i, ∀ x ∈ Set.range (p i), IsSmoothPoint C x

/-- **The generic point of an irreducible component.** For a scheme `X` and an irreducible
component `Z` of its underlying space, the generic point of `Z`. -/
def componentGenericPoint {X : Scheme.{u}} (Z : irreducibleComponents X) : X :=
  Z.2.prop.genericPoint

/-- `componentGenericPoint` agrees with `GeometricChow.componentPoint`. -/
theorem componentGenericPoint_eq_componentPoint {X : Scheme.{u}}
    (Z : irreducibleComponents X) :
    componentGenericPoint Z =
      _root_.MathlibExt.AlgebraicGeometry.GeometricChow.componentPoint X Z := rfl

/-- **Normalized components.** For a scheme `C` over a field `k` and an irreducible
component `Z` of `C` with generic point `η`, the normalized component `C_Z` is the relative
normalization of `C` in `Spec κ(η)`, the integral closure of `𝒪_C` in the residue field `κ(η)`.
The normalization of a scheme `C` whose quasi-compact opens have finitely many irreducible
components is its relative normalization in `∐_Z Spec κ(η_Z)`, and it is the disjoint union of the
normalizations of the components `Z` with their reduced structure (Stacks Project, Definition
29.55.1, Tag 035N, and Lemma 29.55.6, Tag 0CDV); `C_Z` is the piece over `Spec κ(η_Z)`. These
identifications are standard and are not proved here. -/
def componentNormalization (C : Over (Spec (.of k)))
    (Z : irreducibleComponents C.left) : Scheme.{u} :=
  (C.left.fromSpecResidueField (componentGenericPoint Z)).normalization

/-- **The normalization map of a component.** The morphism `C_Z ⟶ C` from the normalized
component `componentNormalization C Z` to `C`. -/
def componentNormalizationMap (C : Over (Spec (.of k)))
    (Z : irreducibleComponents C.left) : componentNormalization C Z ⟶ C.left :=
  (C.left.fromSpecResidueField (componentGenericPoint Z)).fromNormalization

/-- **Genus of a component.** For a scheme `C` over a field `k` and an irreducible
component `Z` of `C`, the genus `g_Z = h¹(C_Z, 𝒪_{C_Z})` of the normalized component
`C_Z = componentNormalization C Z`, a `k`-scheme through `C`: the `Module.finrank` over `k` of
`H¹(C_Z, 𝒪_{C_Z})`, which is `0` if `H¹` is infinite-dimensional. -/
def componentGenus (C : Over (Spec (.of k)))
    (Z : irreducibleComponents C.left) : ℕ :=
  Module.finrank k (cohomology (componentNormalizationMap C Z ≫ C.hom)
    (structureModule (componentNormalization C Z)) 1)

/-- **Number of special points of a component.** For a scheme `C` over a field `k`,
morphisms `p₁, …, pₙ : Spec k ⟶ C` and an irreducible component `Z` of `C`, the number `n_Z` of
closed points of the normalized component `C_Z` that map to a marking `p_i` or to a node of `C`
(`nodes`). Each closed point of `C_Z` over a node or a marking is counted once. For a prestable
curve over an algebraically closed field, a node at which `Z` meets itself contributes two
distinct points of `C_Z`. It is `Set.ncard`, which is `0` for an infinite set. -/
def specialPointCount (C : Over (Spec (.of k))) {n : ℕ}
    (p : Fin n → (Spec (.of k) ⟶ C.left)) (Z : irreducibleComponents C.left) : ℕ :=
  {y : componentNormalization C Z | IsClosed ({y} : Set (componentNormalization C Z)) ∧
    (componentNormalizationMap C Z y ∈ nodes C ∨
      ∃ i, componentNormalizationMap C Z y ∈ Set.range (p i))}.ncard

/-- **Stable `n`-marked curves of genus `g`.** Let `k` be an algebraically closed field, `C` a
`k`-scheme and `p₁, …, pₙ : Spec k ⟶ C` morphisms. Then `(C; p₁, …, pₙ)` is a stable `n`-marked
curve of genus `g` if it is a prestable `n`-marked curve of genus `g` (`IsPrestableMarkedCurve`)
and every irreducible component `Z` of `C` satisfies `2 g_Z - 2 + n_Z > 0`, where `g_Z` is the
genus of its normalization (`componentGenus`) and `n_Z` its number of special points
(`specialPointCount`).

Source: Knudsen (1983), §1, Definition 1.1; Deligne and Mumford (1969), §1, Definition 1.1, for
`n = 0`. Knudsen requires condition (iv), at least three special points, of the nonsingular
rational components only, under the standing hypothesis `2g - 2 + n > 0`; the inequality for
every component is the form of the planned page. -/
def IsStableMarkedCurve [IsAlgClosed k] (C : Over (Spec (.of k))) (n g : ℕ)
    (p : Fin n → (Spec (.of k) ⟶ C.left)) : Prop :=
  IsPrestableMarkedCurve C n g p ∧
    ∀ Z : irreducibleComponents C.left,
      0 < 2 * (componentGenus C Z : ℤ) - 2 + specialPointCount C p Z

/-- **Families of stable `n`-marked curves of genus `g`.** Over a scheme `S`, a flat, proper,
locally finitely presented morphism `π : X ⟶ S` with `n` sections `σ₁, …, σₙ` such that for every
algebraically closed field `Ω` and every `Ω`-point `s : Spec Ω ⟶ S`, the geometric fibre
`X_s` with the induced points `σ_i(s)` is a stable `n`-marked curve of genus `g`
(`IsStableMarkedCurve`).

Source: Knudsen (1983), §1, Definition 1.1; Deligne and Mumford (1969), §1, Definition 1.1, for
`n = 0`. Both ask for a proper flat morphism; local finite presentation follows the planned
page. `MarkedCurveStabilization.MarkedFamily` is a parallel model of marked nodal families, with
`H⁰ = k` and smoothness along the sections in place of reduced fibres and no per-component
condition, and `MarkedCurveStabilization.IsStable` is its stability test by finite automorphism
groups of the geometric fibres; neither is identified with this definition here. -/
structure StableMarkedFamily (S : Scheme.{u}) (n g : ℕ) where
  /-- The total space. -/
  X : Scheme.{u}
  /-- The structure morphism. -/
  π : X ⟶ S
  [proper : IsProper π]
  [flat : Flat π]
  [finitePresentation : LocallyOfFinitePresentation π]
  /-- The marking sections. -/
  marking : Fin n → (S ⟶ X)
  /-- The markings are sections of `π`. -/
  section_eq : ∀ i, marking i ≫ π = 𝟙 S
  /-- Every geometric fibre is a stable `n`-marked curve of genus `g`. -/
  fibers : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S),
    IsStableMarkedCurve (fiberCurve π s) n g (fun i ↦ fiberMark π (marking i) (section_eq i) s)

attribute [instance] StableMarkedFamily.proper StableMarkedFamily.flat
  StableMarkedFamily.finitePresentation

/-- **The stability inequality component by component.** For natural numbers `g_v` and `n_v`,
`2 g_v - 2 + n_v > 0` exactly when `n_v ≥ 3` if `g_v = 0` and `n_v ≥ 1` if `g_v = 1`. -/
theorem stability_inequality_iff (gv nv : ℕ) :
    0 < 2 * (gv : ℤ) - 2 + nv ↔ (gv = 0 → 3 ≤ nv) ∧ (gv = 1 → 1 ≤ nv) := by
  omega

/-- **Stability by rational and elliptic components.** Let `k` be an algebraically closed field,
`C` a `k`-scheme and `p₁, …, pₙ : Spec k ⟶ C` morphisms. Then `(C; p₁, …, pₙ)` is a stable
`n`-marked curve of genus `g` if and only if it is a prestable `n`-marked curve of genus `g` in
which every irreducible component of genus `0` carries at least three special points and every
irreducible component of genus `1` carries at least one.

Derived here from the inequality `2 g_Z - 2 + n_Z > 0`; the equivalent form is stated on the
planned page. -/
theorem isStableMarkedCurve_iff [IsAlgClosed k] (C : Over (Spec (.of k))) (n g : ℕ)
    (p : Fin n → (Spec (.of k) ⟶ C.left)) :
    IsStableMarkedCurve C n g p ↔ IsPrestableMarkedCurve C n g p ∧
      ∀ Z : irreducibleComponents C.left,
        (componentGenus C Z = 0 → 3 ≤ specialPointCount C p Z) ∧
        (componentGenus C Z = 1 → 1 ≤ specialPointCount C p Z) := by
  simp only [IsStableMarkedCurve, stability_inequality_iff]

end MathlibExt.AlgebraicGeometry.StableMarkedCurve
