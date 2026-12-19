/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.KleinDiagonalFaces

/-! # Presentation by the three edge identifications in the diagonal square -/

public section

namespace KleinDiagonal

local notation "Emb" k:arg => Fin (k + 1) ↪o Fin 3
local notation "skip" j:arg => Fin.succAboveOrderEmb j

def oppositeSide : Fin 3 → Fin 3 := ![1, 2, 0]

lemma oppositeSide_eq : oppositeSide = ![1, 2, 0] := by
  funext j; fin_cases j <;> decide

inductive Seam (k : ℕ) : (Triangle × Emb k) → (Triangle × Emb k) → Prop
  | glue (j : Fin 3) (f : Fin (k + 1) ↪o Fin 2) :
    Seam k (.upper, f.trans (skip j)) (.lower, f.trans (skip (oppositeSide j)))

def raw {k : ℕ} (t : Triangle) (e : Emb k) : Quot (Seam k) := Quot.mk _ (t, e)

lemma raw_eq {k : ℕ} (t : Triangle) (e : Emb k) : raw t e = Quot.mk (Seam k) (t, e) := by
  unfold raw; rfl

lemma seam {k : ℕ} (j : Fin 3) (f : Fin (k + 1) ↪o Fin 2) :
    raw .upper (f.trans (skip j)) = raw .lower (f.trans (skip (oppositeSide j))) :=
  Quot.sound (.glue j f)

private lemma faceTag (t : Triangle) (j : Fin 3) : restrict (skip j) t = sides t j :=
  triangle_face t j

def foldCell {k : ℕ} : Quot (Seam k) → Cell k := Quot.lift (fun (t, e) ↦ restrict e t) (by
  rintro _ _ ⟨j, f⟩
  change restrict (f.trans (skip j)) Triangle.upper =
    restrict (f.trans (skip (oppositeSide j))) Triangle.lower
  erw [restrict_comp f (skip j) Triangle.upper,
    restrict_comp f (skip (oppositeSide j)) Triangle.lower, faceTag, faceTag]
  apply congrArg (restrict f); fin_cases j <;> rfl)

lemma fold_raw {k : ℕ} (t : Triangle) (e : Emb k) : foldCell (raw t e) = restrict e t := by
  unfold foldCell raw; rfl

private def corner {k : ℕ} (i : Fin (k + 1)) : Fin 1 ↪o Fin (k + 1) :=
  OrderEmbedding.ofStrictMono (fun _ ↦ i) (by
    intro a b h; exact (h.ne (Subsingleton.elim a b)).elim)

private lemma vertex_equal (t : Triangle) (i : Fin 3) :
    raw t (corner i) = raw .upper (corner 0) := by
  have s (j : Fin 3) (v : Fin 2) : raw .upper (corner (j.succAbove v)) =
      raw .lower (corner ((oppositeSide j).succAbove v)) := seam j (corner v)
  have a : raw .upper (corner 0) = raw .lower (corner 1) := s 2 0
  have b : raw .upper (corner 1) = raw .lower (corner 2) := s 2 1
  have c : raw .upper (corner 1) = raw .lower (corner 0) := s 0 0
  have d : raw .upper (corner 2) = raw .lower (corner 2) := s 0 1
  have e : raw .upper (corner 0) = raw .lower (corner 0) := s 1 0
  cases t <;> fin_cases i
  · rfl
  · exact c.trans e.symm
  · exact d.trans (b.symm.trans (c.trans e.symm))
  · exact e.symm
  · exact a.symm
  · exact b.symm.trans (c.trans e.symm)

private def upperSide : Edge → Fin 3 | .a => 2 | .b => 0 | .c => 1

private def representative : {k : ℕ} → Cell k → Quot (Seam k)
  | 0, _ => raw .upper (corner 0)
  | 1, e => raw .upper (skip (upperSide e))
  | 2, t => raw t (.refl _)
  | _ + 3, x => nomatch x

private lemma rep_raw {k : ℕ} (t : Triangle) (e : Emb k) :
    representative (restrict e t) = raw t e := by
  match k with
  | 0 =>
    have he : e = corner (e 0) := RelEmbedding.ext (fun i ↦ by fin_cases i; rfl)
    rw [he]; exact (vertex_equal t _).symm
  | 1 =>
    have enum : ∀ f : Fin 2 → Fin 3, f 0 < f 1 → ∃ j : Fin 3, f = j.succAbove := by decide
    obtain ⟨j, h⟩ := enum e (e.strictMono (by decide))
    have he : e = skip j := RelEmbedding.ext (congrFun h); rw [he, faceTag]
    cases t <;> fin_cases j
    · rfl
    · rfl
    · rfl
    · exact seam 2 (.refl _)
    · exact seam 0 (.refl _)
    · exact seam 1 (.refl _)
  | 2 =>
    have he : e = .refl _ := RelEmbedding.ext (congrFun e.strictMono.eq_id)
    rw [he]; rfl
  | k + 3 =>
    have h := Fintype.card_le_of_injective _ e.injective
    simp only [Fintype.card_fin] at h; omega

private lemma fold_rep {k : ℕ} (x : Cell k) : foldCell (representative x) = x := by
  match k with
  | 0 => cases x; rfl
  | 1 => change restrict (skip (upperSide x)) Triangle.upper = x; rw [faceTag]; cases x <;> rfl
  | 2 => exact restrict_id x
  | _ + 3 => exact nomatch x

/-- **The three ordered edge identifications give exactly the diagonal Klein labels.**

Take one copy of each ordered subface of each triangle. Identify the vertical edges,
the horizontal edges and the two copies of the diagonal in their marked directions,
including all restrictions of these identifications. The model has one vertex, the three
edges $a, b, c$, the two triangles, and no simplices above dimension two. In each degree
this is the bijection from the quotient to the simplices of the model that sends the class
of an ordered subface of a triangle to the simplex of the model that this face of the
triangle is: the single vertex, the edge given by the face lists $(b,c,a)$ (upper
triangle) and $(a,b,c)$ (lower triangle), where the $j$-th entry is the face opposite
vertex $j$, or the triangle itself.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 5, printed p. 131, with the diagram on printed p. 102. -/
def gluingEquiv (k : ℕ) : Quot (Seam k) ≃ Cell k where
  toFun := foldCell
  invFun := representative
  left_inv q := Quot.inductionOn q (fun ⟨t, e⟩ ↦ rep_raw t e)
  right_inv := fold_rep

lemma gluing_raw {k : ℕ} (t : Triangle) (e : Emb k) :
    gluingEquiv k (raw t e) = restrict e t := fold_raw t e

lemma gluing_face {k l : ℕ} (t : Triangle) (e : Emb l) (f : Fin (k + 1) ↪o Fin (l + 1)) :
    gluingEquiv k (raw t (f.trans e)) = restrict f (gluingEquiv l (raw t e)) :=
  restrict_comp f e t

end KleinDiagonal
