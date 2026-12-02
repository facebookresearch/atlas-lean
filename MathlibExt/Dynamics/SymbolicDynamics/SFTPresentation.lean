/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.GroupTheory.Generators
public import Mathlib.Topology.Instances.Nat

/-!
# Finite-type subshift presentations on groups

A finite pattern can be specified on words in a finite symmetric generating alphabet rather than
on elements of the group. Words representing the same group element need not be distinct as
coordinates: incompatible colour assignments at that coordinate cannot occur. A finite list of
forbidden word patterns presents a closed, shift-invariant set, including the empty subshift.
When the alphabet is inhabited, these constraints give the same subshift as finitely many
Mathlib patterns on group elements, after discarding the incompatible patterns.

## References

* N. Carrasco-Vargas, *On a Rice theorem for dynamical properties of SFTs on groups*,
  Archiv der Mathematik 124 (2025), 591–603, §2, Definition 2.1.
  [arXiv:2401.10347v3](https://arxiv.org/abs/2401.10347v3).
-/

@[expose] public section

open Set
open SymbolicDynamics.FullShift

namespace SymbolicDynamics.GroupSubshift

variable {G S A B : Type*} [Group G]

/-- In the left shift by `g`, the colour at `h` is the original colour at `g⁻¹ * h`.
The inverse makes these shifts a left action, unlike the raw coordinate translations. -/
def leftShift (g : G) (x : G → A) : G → A := mulShift g⁻¹ x

/-- The colour at a coordinate after shifting is read at the inverse-translated coordinate. -/
@[simp] theorem leftShift_apply (g h : G) (x : G → A) : leftShift g x h = x (g⁻¹ * h) := rfl

/-- Shifting by the group identity fixes every configuration. -/
@[simp] theorem leftShift_one (x : G → A) : leftShift (1 : G) x = x := by
  simp [leftShift]

/-- Shifting first by `h` and then by `g` is the shift by `g * h`. -/
theorem leftShift_mul (g h : G) (x : G → A) :
    leftShift (g * h) x = leftShift g (leftShift h x) := by
  ext k
  simp [mul_assoc]

/-- Each group shift is continuous in the product topology on configurations. -/
theorem continuous_leftShift [TopologicalSpace A] (g : G) :
    Continuous (leftShift (A := A) g) := continuous_mulShift g⁻¹

section Morphisms

variable [TopologicalSpace A] [TopologicalSpace B]

/-- Restrict the ambient group shift to a closed shift-invariant set. -/
def MulSubshift.shift (X : MulSubshift A G) (g : G) (x : X.carrier) : X.carrier :=
  ⟨leftShift g x, X.mapsTo g⁻¹ x.property⟩

/-- A morphism of subshifts is a continuous map that commutes with every group shift. -/
def IsMorphism (X : MulSubshift A G) (Y : MulSubshift B G) (f : X.carrier → Y.carrier) : Prop :=
  Continuous f ∧ ∀ g x, f (MulSubshift.shift X g x) = MulSubshift.shift Y g (f x)

/-- A conjugacy of subshifts is a bijective morphism. -/
def IsConjugacy (X : MulSubshift A G) (Y : MulSubshift B G) (f : X.carrier → Y.carrier) : Prop :=
  IsMorphism X Y f ∧ Function.Bijective f

/-- A factor map of subshifts is a surjective morphism. -/
def IsFactorMap (X : MulSubshift A G) (Y : MulSubshift B G) (f : X.carrier → Y.carrier) : Prop :=
  IsMorphism X Y f ∧ Function.Surjective f

end Morphisms

/-- A finite symmetric generating alphabet is a generating family indexed by a finite type,
whose image is closed under taking inverses. -/
structure GeneratingAlphabet (G S : Type*) [Group G] [Finite S] extends Group.Generators G S where
  /-- The image contains the inverse of each of its elements. -/
  symmetric : ∀ s, (val s)⁻¹ ∈ Set.range val

variable [Finite S]

/-- Interpret a word by multiplying the group elements represented by its letters in order. -/
def GeneratingAlphabet.evalWord (Γ : GeneratingAlphabet G S) (w : List S) : G :=
  (w.map Γ.val).prod

/-- Invariance under the shifts of a finite symmetric generating alphabet is equivalent to
invariance under every group shift. For integer lattices the generators can be chosen as the
positive and negative coordinate steps. -/
theorem GeneratingAlphabet.mapsTo_leftShift_iff (Γ : GeneratingAlphabet G S) (X : Set (G → A)) :
    (∀ g : G, MapsTo (leftShift g) X X) ↔ ∀ s, MapsTo (leftShift (Γ.val s)) X X := by
  refine ⟨fun h s => h (Γ.val s), fun hs g => ?_⟩
  have hg : g ∈ Subgroup.closure (Set.range Γ.val) := by rw [Γ.closure_eq_top]; trivial
  refine (Subgroup.closure_induction (p := fun a _ =>
    MapsTo (leftShift a) X X ∧ MapsTo (leftShift a⁻¹) X X) ?_ ?_ ?_ ?_ hg).1
  · rintro _ ⟨s, rfl⟩
    obtain ⟨t, ht⟩ := Γ.symmetric s
    exact ⟨hs s, ht ▸ hs t⟩
  · constructor <;> intro x hx <;> simpa only [inv_one, leftShift_one] using hx
  · intro a b _ _ ha hb
    constructor
    · intro x hx
      rw [leftShift_mul]
      exact ha.1 (hb.1 hx)
    · intro x hx
      rw [mul_inv_rev, leftShift_mul]
      exact hb.2 (ha.2 hx)
  · intro a _ ha
    exact ⟨ha.2, by simpa only [inv_inv] using ha.1⟩

/-- A presented pattern assigns a colour to every word in a specified finite support. -/
structure WordPattern (S A : Type*) where
  /-- The finite set of words constrained by the pattern. -/
  support : Finset (List S)
  /-- The prescribed colour for each word in the support. -/
  colour : (↑support : Set (List S)) → A

namespace WordPattern

/-- A word pattern appears at `g` when the translated group element of every support word has
its prescribed colour. -/
def AppearsAt (p : WordPattern S A) (Γ : GeneratingAlphabet G S) (x : G → A) (g : G) : Prop :=
  ∀ w : (↑p.support : Set (List S)), x (g * Γ.evalWord w.val) = p.colour w

/-- Two words specifying different colours at the same group element prevent occurrence. -/
theorem not_appearsAt_of_conflict (p : WordPattern S A) (Γ : GeneratingAlphabet G S)
    (x : G → A) (g : G) {u v : (↑p.support : Set (List S))}
    (h : Γ.evalWord u.val = Γ.evalWord v.val) (hne : p.colour u ≠ p.colour v) :
    ¬ p.AppearsAt Γ x g := by
  intro hx
  exact hne ((hx u).symm.trans ((congrArg (fun k => x (g * k)) h).trans (hx v)))

/-- Occurrence sets are open in the product topology for a discrete alphabet. -/
theorem isOpen_appearsAt [TopologicalSpace A] [DiscreteTopology A] (p : WordPattern S A)
    (Γ : GeneratingAlphabet G S) (g : G) : IsOpen {x : G → A | p.AppearsAt Γ x g} := by
  change IsOpen {x : G → A | ∀ w : (↑p.support : Set (List S)),
    x (g * Γ.evalWord w.val) = p.colour w}
  rw [show {x : G → A | ∀ w : (↑p.support : Set (List S)),
    x (g * Γ.evalWord w.val) = p.colour w} =
    ⋂ w : (↑p.support : Set (List S)), {x : G → A | x (g * Γ.evalWord w.val) = p.colour w} by
      ext x; simp]
  refine isOpen_iInter_of_finite fun w => ?_
  have h : Continuous (fun x : G → A => x (g * Γ.evalWord w.val)) := continuous_apply _
  exact h.isOpen_preimage ({p.colour w} : Set A) (by simp)

/-- A word pattern with empty support places no constraints and appears at every position.
For the effect of forbidding it, see `SFTPresentation.forbidden_emptyPattern_carrier`. -/
def empty : WordPattern S A where
  support := ∅
  colour w := False.elim (by simpa using w.property)

/-- Over an inhabited alphabet, collapse a word pattern to a pattern on the finite image of its
word support in the group. If no configuration realises the pattern, return `none`. -/
noncomputable def toGroupPattern [Inhabited A] (p : WordPattern S A) (Γ : GeneratingAlphabet G S) :
    Option (Pattern A G) := by
  classical
  exact if h : ∃ x, p.AppearsAt Γ x 1 then
    some (Pattern.fromConfig (Classical.choose h) (p.support.image Γ.evalWord)) else none

/-- Over an inhabited alphabet, a word pattern occurs at a given position if and only if it
projects to a pattern on group elements that occurs there. The projected pattern has support
consisting of the group elements represented by the support words, each with its prescribed
colour. Incompatible word patterns are discarded because they never occur. -/
theorem appearsAt_iff_groupPattern [Inhabited A] (p : WordPattern S A) (Γ : GeneratingAlphabet G S)
    (x : G → A) (g : G) : p.AppearsAt Γ x g ↔
      ∃ q, p.toGroupPattern Γ = some q ∧ q.mulOccursInAt x g := by
  classical
  by_cases h : ∃ y, p.AppearsAt Γ y 1
  · let y := Classical.choose h
    have hy : p.AppearsAt Γ y 1 := Classical.choose_spec h
    let T := p.support.image Γ.evalWord
    have hq : p.toGroupPattern Γ = some (Pattern.fromConfig y T) := by
      simp only [toGroupPattern, dite_eq_left h, y, T]
    rw [hq]
    have he : (Pattern.fromConfig y T).mulOccursInAt x g ↔ p.AppearsAt Γ x g := by
      change (∀ k ∈ T, x (g * k) = if k ∈ T then y k else default) ↔ p.AppearsAt Γ x g
      constructor
      · intro hx w
        have hw : Γ.evalWord w.val ∈ T := Finset.mem_image_of_mem _ w.property
        exact (by simpa only [ite_eq_left hw] using hx _ hw :
          x (g * Γ.evalWord w.val) = y (Γ.evalWord w.val)).trans
          (by simpa only [one_mul] using hy w)
      · intro hx k hk
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
        rw [ite_eq_left hk]
        exact (hx ⟨w, hw⟩).trans (by simpa only [one_mul] using (hy ⟨w, hw⟩).symm)
    simpa only [Option.some.injEq, exists_eq_left'] using he.symm
  · have hq : p.toGroupPattern Γ = none := by simp only [toGroupPattern, dite_eq_right h]
    constructor
    · intro hx
      exact (h ⟨fun k => x (g * k), fun w => by simpa only [one_mul] using hx w⟩).elim
    · rintro ⟨q, hq', _⟩
      rw [hq] at hq'
      cases hq'

end WordPattern

/-- A finite-type subshift presentation is a finite alphabet of natural numbers together with
finitely many forbidden word patterns. The list order and repetitions have no effect on
avoidance. The interpretation uses the given generating alphabet of the group; it does not
assume a decision procedure for equality of represented elements. -/
structure SFTPresentation (S : Type*) where
  /-- The finite alphabet of allowed colours. -/
  alphabet : Finset ℕ
  /-- The finite list of word patterns that must not appear at any group element. -/
  forbidden : List (WordPattern S (↑alphabet : Set ℕ))

namespace SFTPresentation

/-- The subshift of configurations avoiding every forbidden word pattern at every group element,
with the product topology of the finite discrete alphabet. This construction also allows empty
alphabets and empty carriers. -/
def toSubshift (P : SFTPresentation S) (Γ : GeneratingAlphabet G S) :
    MulSubshift (↑P.alphabet : Set ℕ) G where
  carrier := {x | ∀ p ∈ P.forbidden, ∀ g, ¬ p.AppearsAt Γ x g}
  isClosed := by
    rw [show {x | ∀ p ∈ P.forbidden, ∀ g, ¬ p.AppearsAt Γ x g} =
      ⋂ (p) (_ : p ∈ P.forbidden) (g : G), {x | ¬ p.AppearsAt Γ x g} by
        ext x; simp]
    exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_iInter fun g =>
      (p.isOpen_appearsAt Γ g).isClosed_compl
  mapsTo := by
    intro a x hx p hp g hg
    exact hx p hp (a * g) (fun w => by simpa only [mulShift_apply, mul_assoc] using hg w)

/-- The finite-type subshifts are the subshifts presented by a finite list of forbidden word
patterns in the fixed generating alphabet. -/
def IsFiniteType (Γ : GeneratingAlphabet G S) (alphabet : Finset ℕ)
    (X : MulSubshift (↑alphabet : Set ℕ) G) : Prop :=
  ∃ F : List (WordPattern S (↑alphabet : Set ℕ)), X = (SFTPresentation.mk alphabet F).toSubshift Γ

/-- Forbidding the word pattern with empty support presents the empty subshift, even if
its alphabet is nonempty: every configuration vacuously agrees on all zero constrained words. -/
theorem forbidden_emptyPattern_carrier (Γ : GeneratingAlphabet G S) (alphabet : Finset ℕ) :
    ((SFTPresentation.mk alphabet [WordPattern.empty]).toSubshift Γ).carrier = ∅ := by
  ext x
  constructor
  · intro hx
    exact hx WordPattern.empty (List.mem_cons_self ..) 1 (fun w => by
      have hw : w.val ∈ (∅ : Finset (List S)) := w.property
      simp at hw)
  · exact False.elim

/-- Over an inhabited alphabet a finite word presentation agrees with a finite set of Mathlib
patterns on group elements. Incompatible word patterns contribute no group constraint. -/
theorem exists_finset_groupPatterns (P : SFTPresentation S) (Γ : GeneratingAlphabet G S)
    [Inhabited (↑P.alphabet : Set ℕ)] :
    ∃ F : Finset (Pattern (↑P.alphabet : Set ℕ) G),
      (P.toSubshift Γ).carrier = mulForbidden (↑F : Set (Pattern (↑P.alphabet : Set ℕ) G)) := by
  classical
  let F := (P.forbidden.filterMap fun p => p.toGroupPattern Γ).toFinset
  refine ⟨F, ?_⟩
  ext x
  change (∀ p ∈ P.forbidden, ∀ g, ¬ p.AppearsAt Γ x g) ↔
    ∀ q ∈ F, ∀ g, ¬ q.mulOccursInAt x g
  constructor
  · intro h q hq g hx
    obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hq)
    exact h p hp g ((p.appearsAt_iff_groupPattern Γ x g).2 ⟨q, he, hx⟩)
  · intro h p hp g hx
    obtain ⟨q, he, hq⟩ := (p.appearsAt_iff_groupPattern Γ x g).1 hx
    exact h q (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨p, hp, he⟩)) g hq

end SFTPresentation
end SymbolicDynamics.GroupSubshift
