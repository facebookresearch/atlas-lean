/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.PairedTriangleBranching
public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.AlternatingFaceMapComplex

/-! # Ordered face labels for triangles with a branching -/

public noncomputable section

open CategoryTheory

universe u

namespace PairedTriangles

-- Original cyclic parametrization of side i and the two affine endpoint permutations.
@[expose]
def side (i : Fin 3) (j : Fin 2) : Fin 3 := if j = 0 then i else i + 1

@[expose]
def turn (b : Bool) (j : Fin 2) : Fin 2 := if b then j.rev else j

lemma turn_twice (b : Bool) (j : Fin 2) : turn b (turn b j) = j := by
  cases b <;> simp [turn]

@[expose]
def orderedSide (p : Equiv.Perm (Fin 3)) (i : Fin 3) : Fin 2 ↪o Fin 3 :=
  OrderEmbedding.ofStrictMono (fun j ↦ p (side i (turn (!(Pairing.forward p i)) j)))
    ((show ∀ (q : Equiv.Perm (Fin 3)) (a : Fin 3),
      StrictMono (fun j ↦ q (side a (turn (!(Pairing.forward q a)) j))) by decide) p i)

lemma side_in_rank (p : Equiv.Perm (Fin 3)) (i : Fin 3) (j : Fin 2) :
    orderedSide p i (turn (!(Pairing.forward p i)) j) = p (side i j) := by
  change p (side i (turn _ (turn _ j))) = _; rw [turn_twice]

variable {T : Type u}
namespace Pairing

-- Reversal is enough data for an affine bijection of triangle sides: its two endpoints
-- either retain or exchange their parameters. This constructor accepts endpoint maps directly.
def ofEndpoints (m : T × Fin 3 → T × Fin 3) (inv : Function.Involutive m)
    (free : ∀ d, m d ≠ d) (g : T × Fin 3 → Equiv.Perm (Fin 2))
    (back : ∀ d, g (m d) = (g d).symm) : Pairing T where
  mate := m
  back := inv
  other := free
  flip d := decide (g d 0 ≠ 0)
  sameFlip d := by
    rw [back]
    exact (show ∀ p : Equiv.Perm (Fin 2), decide (p.symm 0 ≠ 0) = decide (p 0 ≠ 0) by decide) _

lemma ofEndpoints_parameter (m : T × Fin 3 → T × Fin 3) (inv : Function.Involutive m)
    (free : ∀ d, m d ≠ d) (g : T × Fin 3 → Equiv.Perm (Fin 2))
    (back : ∀ d, g (m d) = (g d).symm) (d : T × Fin 3) (j : Fin 2) :
    turn ((ofEndpoints m inv free g back).flip d) j = g d j :=
  (show ∀ (p : Equiv.Perm (Fin 2)) (i : Fin 2), turn (decide (p 0 ≠ 0)) i = p i by decide) _ _

variable (P : Pairing T) (r : T → Equiv.Perm (Fin 3))

/-- **The ordered side parameter agrees across every paired edge.**

Rank the three corners of each triangle by a compatible local order. At either endpoint
of a paired side, reading the common increasing parameter in the opposite occurrence
agrees with first reading it in this occurrence and then applying the prescribed endpoint
matching. This statement distinguishes a reversed gluing from an unreversed one.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 10(b), printed p. 131. -/
lemma matched_parameter (h : P.Compatible r) (d : T × Fin 3) (j : Fin 2) :
    turn (!(forward (r (P.mate d).1) (P.mate d).2)) j =
      turn (P.flip d) (turn (!(forward (r d.1) d.2)) j) := by
  rw [h d]
  exact (show ∀ a b : Bool, ∀ i : Fin 2, turn (!(a ^^ b)) i = turn b (turn (!a) i) by decide) _ _ _

local notation "Emb" k:arg => Fin (k + 1) ↪o Fin 3

inductive Incidence (k : ℕ) : (T × Emb k) → (T × Emb k) → Prop
  | pair (d : T × Fin 3) (f : Fin (k + 1) ↪o Fin 2) :
    Incidence k (d.1, f.trans (orderedSide (r d.1) d.2))
      ((P.mate d).1, f.trans (orderedSide (r (P.mate d).1) (P.mate d).2))

abbrev Cell (k : ℕ) := Quot (P.Incidence r k)

@[expose]
def label {k : ℕ} (t : T) (e : Emb k) : P.Cell r k := Quot.mk _ (t, e)

lemma seam {k : ℕ} (d : T × Fin 3) (f : Fin (k + 1) ↪o Fin 2) :
    P.label r d.1 (f.trans (orderedSide (r d.1) d.2)) =
      P.label r (P.mate d).1 (f.trans (orderedSide (r (P.mate d).1) (P.mate d).2)) :=
  Quot.sound (.pair d f)

lemma reps {k : ℕ} (c : P.Cell r k) : ∃ t e, P.label r t e = c := by
  obtain ⟨⟨t, e⟩, h⟩ := Quot.exists_rep c; exact ⟨t, e, h⟩

def restrict {k l : ℕ} (g : Fin (k + 1) ↪o Fin (l + 1)) : P.Cell r l → P.Cell r k :=
  Quot.lift (fun v : T × Emb l ↦ P.label r v.1 (g.trans v.2)) (by
    rintro _ _ ⟨d, f⟩; exact P.seam r d (g.trans f))

lemma restrict_label {k l : ℕ} (g : Fin (k + 1) ↪o Fin (l + 1)) (t : T) (e : Emb l) :
    P.restrict r g (P.label r t e) = P.label r t (g.trans e) := by unfold restrict label; rfl

lemma restrict_id {k : ℕ} (c : P.Cell r k) : P.restrict r (.refl _) c = c := by
  obtain ⟨t, e, rfl⟩ := P.reps r c
  rw [restrict_label]; rfl

lemma restrict_trans {i j k : ℕ} (f : Fin (i + 1) ↪o Fin (j + 1))
    (g : Fin (j + 1) ↪o Fin (k + 1)) (c : P.Cell r k) :
    P.restrict r (f.trans g) c = P.restrict r f (P.restrict r g c) := by
  obtain ⟨t, e, rfl⟩ := P.reps r c
  rw [restrict_label, restrict_label, restrict_label]; rfl

@[expose]
def diagram : SemiSimplicialObject (Type u) where
  obj a := P.Cell r a.unop.len
  map f := ↾(P.restrict r (SemiSimplexCategory.homEquiv f.unop))
  map_id _ := by
    apply ConcreteCategory.hom_ext; intro c; obtain ⟨t, e, rfl⟩ := P.reps r c
    change P.restrict r (.refl _) (P.label r t e) = P.label r t e; rw [restrict_label]; rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro c; obtain ⟨t, e, rfl⟩ := P.reps r c
    change P.restrict r (SemiSimplexCategory.homEquiv (f ≫ g).unop) (P.label r t e) =
      P.restrict r (SemiSimplexCategory.homEquiv g.unop)
        (P.restrict r (SemiSimplexCategory.homEquiv f.unop) (P.label r t e))
    rw [unop_comp, SemiSimplexCategory.homEquiv_comp, restrict_label, restrict_label,
      restrict_label]
    rfl

@[expose]
def triangle (t : T) : P.Cell r 2 := P.label r t (.refl _)

lemma triangle_subface {k : ℕ} (t : T) (e : Emb k) :
    P.restrict r e (P.triangle r t) = P.label r t e := by unfold triangle; rw [restrict_label]; rfl

lemma paired_edges (d : T × Fin 3) : P.label r d.1 (orderedSide (r d.1) d.2) =
    P.label r (P.mate d).1 (orderedSide (r (P.mate d).1) (P.mate d).2) := P.seam r d (.refl _)

private def topIndex : P.Cell r 2 → T := Quot.lift (fun v : T × Emb 2 ↦ v.1) (by
  rintro _ _ ⟨d, f⟩; have card := Fintype.card_le_of_injective _ f.injective; simp at card)

/-- **The ordered face quotient retains exactly one 2-simplex per original triangle.**

In the face-label quotient, pair each side and all its subfaces with its partner, using
increasing vertex order. The full triangle labels are in bijection with the original
triangle indices; forming these labels does not require a subdivision.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 10(b), printed p. 131. -/
def topEquiv : T ≃ P.Cell r 2 where
  toFun := P.triangle r
  invFun := P.topIndex r
  left_inv _ := rfl
  right_inv c := by
    obtain ⟨t, e, rfl⟩ := P.reps r c
    have he : e = .refl _ := RelEmbedding.ext (congrFun e.strictMono.eq_id)
    rw [he]; rfl

@[simp]
lemma topEquiv_apply (t : T) : P.topEquiv r t = P.triangle r t := by rfl

instance high (k : ℕ) : IsEmpty (P.Cell r (k + 3)) := ⟨fun c ↦ by
  obtain ⟨t, e, _⟩ := P.reps r c
  have card := Fintype.card_le_of_injective _ e.injective
  simp only [Fintype.card_fin] at card; omega⟩

end Pairing
end PairedTriangles
