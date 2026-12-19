/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.RegularProjection
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-! # Abelian meridian coordinates of a signed Wirtinger presentation -/

public noncomputable section
open MathlibExt.Topology.Knot.Euclidean
namespace MathlibExt.Topology.Knot.RegularProjection.DartDiagram.Wirtinger
variable (D : DartDiagram) (ε : D.Vertex → ℤˣ)

/- Use redundant dart generators: edge partners and the two over-darts have equal generators.
Each crossingless component contributes a generator with no relator. -/
private abbrev x (d : D.Dart) : FreeGroup (D.Dart ⊕ Fin D.isolated) := FreeGroup.of (.inl d)

@[expose] def relators : Set (FreeGroup (D.Dart ⊕ Fin D.isolated)) :=
  let gen (d : D.Dart) : FreeGroup (D.Dart ⊕ Fin D.isolated) := FreeGroup.of (.inl d)
  Set.range (fun d : D.Dart => gen d * (gen (D.pair d))⁻¹) ∪
  Set.range (fun v : D.Vertex => gen (v, 0) * (gen (v, 2))⁻¹) ∪
  Set.range (fun v : D.Vertex =>
    let a := gen (v, 0) ^ (ε v : ℤ)
    a * gen (v, 1) * a⁻¹ * (gen (v, 3))⁻¹)

/- A group coloring gives a homomorphism on the presented group, not yet its abelianization. -/
def lift {G : Type*} [Group G] (f : D.Dart ⊕ Fin D.isolated → G)
    (hp : ∀ d, f (.inl d) = f (.inl (D.pair d)))
    (ho : ∀ v, f (.inl (v, 0)) = f (.inl (v, 2)))
    (hc : ∀ v, let a := f (.inl (v, 0)) ^ (ε v : ℤ)
      a * f (.inl (v, 1)) * a⁻¹ = f (.inl (v, 3))) : PresentedGroup (relators D ε) →* G := by
  apply PresentedGroup.toGroup (f := f)
  rintro _ ((⟨d, rfl⟩ | ⟨v, rfl⟩) | ⟨v, rfl⟩)
  · simp [hp d]
  · simp [ho v]
  · simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of, hc v, mul_inv_cancel]

@[simp] lemma lift_meridian {G : Type*} [Group G] (f : D.Dart ⊕ Fin D.isolated → G)
    (hp ho hc) (i : D.Dart ⊕ Fin D.isolated) :
    lift D ε f hp ho hc (PresentedGroup.of i) = f i := by
  unfold lift; apply PresentedGroup.toGroup.of

/- The canonical labeling includes both components represented by darts and isolated circles. -/
@[expose] def label : D.Dart ⊕ Fin D.isolated → Quotient D.componentSetoid ⊕ Fin D.isolated :=
  Sum.map (Quotient.mk _) id

private lemma label_opp (d : D.Dart) : label D (.inl d) = label D (.inl (D.opposite d)) :=
  congrArg Sum.inl (Quotient.sound (D.sameComponent_opposite d))

private def toBasis : PresentedGroup (relators D ε) →*
    Multiplicative (FreeAbelianGroup (Quotient D.componentSetoid ⊕ Fin D.isolated)) := by
  let f (z : D.Dart ⊕ Fin D.isolated) := Multiplicative.ofAdd (FreeAbelianGroup.of (label D z))
  refine lift D ε f (fun d => ?_) (fun v => ?_) (fun v => ?_)
  · exact congrArg (fun q => Multiplicative.ofAdd (FreeAbelianGroup.of (Sum.inl q)))
      (Quotient.sound (D.sameComponent_pair d))
  · exact congrArg (Multiplicative.ofAdd ∘ FreeAbelianGroup.of) (label_opp D (v, 0))
  · dsimp only; rw [mul_comm _ (f (.inl (v, 1))), mul_assoc, mul_inv_cancel, mul_one]
    exact congrArg (Multiplicative.ofAdd ∘ FreeAbelianGroup.of) (label_opp D (v, 1))

private def value (i : D.Dart ⊕ Fin D.isolated) :
    Group.Abelianization (PresentedGroup (relators D ε)) :=
  Group.Abelianization.of (PresentedGroup.of i)

private lemma same (a b : D.Dart) (h : D.SameComponent a b) :
    value D ε (.inl a) = value D ε (.inl b) := by
  let φ := (Group.Abelianization.of (G := PresentedGroup (relators D ε))).comp (PresentedGroup.mk _)
  have kill (w) (hw : w ∈ relators D ε) : φ w = 1 :=
    (congrArg Group.Abelianization.of (PresentedGroup.one_of_mem hw)).trans (map_one _)
  have over (v : D.Vertex) : φ (x D (v, 0)) = φ (x D (v, 2)) := by
    apply eq_of_mul_inv_eq_one
    simpa only [map_mul, map_inv] using kill _ (Or.inl (Or.inr ⟨v, rfl⟩))
  have under (v : D.Vertex) : φ (x D (v, 1)) = φ (x D (v, 3)) := by
    have e := kill _ (Or.inr ⟨v, rfl⟩)
    simp only [map_mul, map_inv, map_zpow] at e
    rw [mul_comm _ (φ (x D (v, 1))), mul_assoc (φ (x D (v, 1))), mul_inv_cancel, mul_one] at e
    exact eq_of_mul_inv_eq_one e
  change φ (x D a) = φ (x D b)
  induction h with
  | rel d e he =>
    rcases he with rfl | rfl
    · apply eq_of_mul_inv_eq_one
      simpa only [map_mul, map_inv] using kill _ (Or.inl (Or.inl ⟨d, rfl⟩))
    · obtain ⟨v, i⟩ := d
      rw [DartDiagram.opposite_eq]
      fin_cases i
      · exact over v
      · exact under v
      · exact (over v).symm
      · exact (under v).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

private def fromLabel : Quotient D.componentSetoid ⊕ Fin D.isolated →
    Additive (Group.Abelianization (PresentedGroup (relators D ε))) :=
  Sum.elim (Quotient.lift (fun d => Additive.ofMul (value D ε (.inl d)))
    (fun a b h => congrArg Additive.ofMul (same D ε a b h)))
    (fun i => Additive.ofMul (value D ε (.inr i)))

private def forward := (Group.Abelianization.lift (toBasis D ε)).toAdditive
private def backward := FreeAbelianGroup.lift (fromLabel D ε)

private lemma on_gen (i : D.Dart ⊕ Fin D.isolated) :
    forward D ε (Additive.ofMul (value D ε i)) = FreeAbelianGroup.of (label D i) := by
  change Multiplicative.toAdd (toBasis D ε (PresentedGroup.of i)) = _
  unfold toBasis lift; rw [PresentedGroup.toGroup.of]; rfl

/-- **Meridians freely generate the abelianization, one per strand component.**
In a finite dart diagram, a crossing with over-meridian $o$, incoming and outgoing under-meridians
$u,v$, and sign $\epsilon=\pm1$ imposes $v=o^\epsilon u o^{-\epsilon}$. Its abelianization is the
free abelian group on the strand components: identify edge partners and opposite darts,
then include one basis label for each crossingless component. The meridian at each dart, or
at an isolated component, goes to its own basis vector. In particular the crossing signs
do not affect these coordinates. This computes the presentation; it does not identify an
arbitrary diagram with an embedded link complement.

Source: The one-component knot computation from its presentation is posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §1.2, Exercise 22(b), p. 55. The marked component formula for signed dart
diagrams, including crossingless components, is derived here from the relations in part (a). -/
def coordinates : Additive (Group.Abelianization (PresentedGroup (relators D ε))) ≃+
    FreeAbelianGroup (Quotient D.componentSetoid ⊕ Fin D.isolated) := by
  let f := forward D ε
  let g := backward D ε
  refine f.toAddEquiv g ?_ ?_
  · apply AddMonoidHom.toMultiplicative.injective
    apply Group.Abelianization.hom_ext; apply PresentedGroup.ext; intro i
    change g (f (Additive.ofMul (value D ε i))) = Additive.ofMul (value D ε i)
    rw [on_gen, show g = FreeAbelianGroup.lift (fromLabel D ε) from rfl,
      FreeAbelianGroup.lift_apply_of]
    cases i <;> rfl
  · apply FreeAbelianGroup.lift_ext; intro q
    change f (FreeAbelianGroup.lift (fromLabel D ε) (FreeAbelianGroup.of q)) = FreeAbelianGroup.of q
    rw [FreeAbelianGroup.lift_apply_of]
    rcases q with q | i
    · induction q using Quotient.inductionOn with | _ d => exact on_gen D ε (.inl d)
    · exact on_gen D ε (.inr i)

@[simp] lemma coordinates_meridian (i : D.Dart ⊕ Fin D.isolated) :
    coordinates D ε (Additive.ofMul (Group.Abelianization.of (PresentedGroup.of i))) =
      FreeAbelianGroup.of (label D i) := on_gen D ε i

lemma same_meridian_iff (i j : D.Dart ⊕ Fin D.isolated) :
    Group.Abelianization.of (PresentedGroup.of (rels := relators D ε) i) =
      Group.Abelianization.of (PresentedGroup.of j) ↔ label D i = label D j := by
  change Additive.ofMul (value D ε i) = Additive.ofMul (value D ε j) ↔ _
  unfold value
  rw [← (coordinates D ε).injective.eq_iff, coordinates_meridian, coordinates_meridian,
    FreeAbelianGroup.of_injective.eq_iff]

open scoped Classical in
/-- **A meridian word records one signed exponent sum per strand component.**
For a signed Wirtinger presentation of a finite dart diagram, write a word in the meridians
and their inverses. Its abelianized coordinate at a component is the sum of the exponents of
letters belonging to that component, counting $+1$ for a generator and $-1$ for its inverse.
This applies also to the meridians of crossingless components. The word need not be reduced.

Source: Derived here from the presentation in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.2, Exercise 22(a–b), p. 55. The exercise asks for the one-component abelianization. -/
theorem word_coordinate (w : List ((D.Dart ⊕ Fin D.isolated) × Bool))
    (c : Quotient D.componentSetoid ⊕ Fin D.isolated) :
    FreeAbelianGroup.coeff c (coordinates D ε (Additive.ofMul (Group.Abelianization.of
      (PresentedGroup.mk (relators D ε) (FreeGroup.mk w))))) =
      (w.map (fun t => if label D t.1 = c then (if t.2 then (1 : ℤ) else -1) else 0)).sum := by
  let F := (FreeAbelianGroup.coeff c).comp (coordinates D ε).toAddMonoidHom
  let T := (F.toMultiplicative.comp Group.Abelianization.of).comp (PresentedGroup.mk (relators D ε))
  let f (i : D.Dart ⊕ Fin D.isolated) : Multiplicative ℤ :=
    Multiplicative.ofAdd (if label D i = c then 1 else 0)
  have e : T = FreeGroup.lift f := by
    apply FreeGroup.ext_hom; intro i
    change Multiplicative.ofAdd (FreeAbelianGroup.coeff c (coordinates D ε
      (Additive.ofMul (Group.Abelianization.of (PresentedGroup.of i))))) = _
    simp [f, FreeAbelianGroup.coeff, Finsupp.single_apply, eq_comm]
  change Multiplicative.toAdd (T (FreeGroup.mk w)) = _
  rw [e, FreeGroup.lift_mk]
  induction w with
  | nil => rfl
  | cons t w ih =>
    obtain ⟨i, pos⟩ := t
    simp only [List.map_cons, List.prod_cons, List.sum_cons, toAdd_mul, ih]
    cases pos <;> by_cases hi : label D i = c <;> simp [f, hi]

private abbrev oneLabel (h : D.componentCount = 1) :
    Unique (Quotient D.componentSetoid ⊕ Fin D.isolated) := by
  have e : Nat.card (Quotient D.componentSetoid ⊕ Fin D.isolated) = 1 := by
    simpa [Nat.card_sum, DartDiagram.componentCount] using h
  obtain ⟨hs, hn⟩ := Nat.card_eq_one_iff_unique.mp e
  exact ⟨⟨hn.some⟩, fun _ => hs.elim _ _⟩

def integerCoordinate (h : D.componentCount = 1) :
    Additive (Group.Abelianization (PresentedGroup (relators D ε))) ≃+ ℤ := by
  letI := oneLabel D h
  exact (coordinates D ε).trans (FreeAbelianGroup.uniqueEquiv _)

@[simp] lemma integerCoordinate_meridian (h : D.componentCount = 1) (i : D.Dart ⊕ Fin D.isolated) :
    integerCoordinate D ε h
      (Additive.ofMul (Group.Abelianization.of (PresentedGroup.of i))) = 1 := by
  simp only [integerCoordinate, AddEquiv.trans_apply, coordinates_meridian]
  exact FreeAbelianGroup.lift_apply_of (fun _ => (1 : ℤ)) (label D i)

/-- **A one-component Wirtinger presentation gives an integral knot-group coordinate.**
Let $K$ be a parametrized knot in real three-space and choose a basepoint in its complement.
Suppose an isomorphism from its fundamental group to the signed Wirtinger group of a
one-component dart diagram is given. Then the abelianization of the fundamental group is
isomorphic to $\mathbb Z$, with every loop presented by a meridian generator sent to $+1$.
The geometric identification with the presentation is a hypothesis, not a conclusion.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.2, Exercise 22(b), p. 55, using the presentation of part (a). -/
def knotCoordinate (h : D.componentCount = 1) (K : ParametrizedKnot)
    (p : ↥((Set.range K.curve)ᶜ)) (e : FundamentalGroup _ p ≃* PresentedGroup (relators D ε)) :
    Additive (Group.Abelianization (FundamentalGroup _ p)) ≃+ ℤ :=
  e.abelianizationCongr.toAdditive.trans (integerCoordinate D ε h)

lemma knotCoordinate_meridian (h : D.componentCount = 1) (K : ParametrizedKnot)
    (p : ↥((Set.range K.curve)ᶜ)) (e : FundamentalGroup _ p ≃* PresentedGroup (relators D ε))
    (γ : FundamentalGroup _ p) (i : D.Dart ⊕ Fin D.isolated) (hi : e γ = PresentedGroup.of i) :
    knotCoordinate D ε h K p e (Additive.ofMul (Group.Abelianization.of γ)) = 1 := by
  change integerCoordinate D ε h (Additive.ofMul (Group.Abelianization.of (e γ))) = 1
  rw [hi, integerCoordinate_meridian]

end MathlibExt.Topology.Knot.RegularProjection.DartDiagram.Wirtinger
