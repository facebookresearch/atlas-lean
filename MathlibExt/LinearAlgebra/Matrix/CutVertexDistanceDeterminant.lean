/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import Mathlib.Tactic.Ring

/-!
# Gluing directed distance matrices at a cut vertex

Subtracting the shared row and then the shared column annihilates both cross blocks. The
cofactor sum becomes the determinant of the remaining block, while the original determinant
splits into two terms by linearity in the shared row. No matrix is inverted.
-/

open Matrix Finset

namespace Matrix.CutVertexDistance

variable {R a b : Type*}

/-- **Sum of all cofactors of a finite square matrix.**

For a square matrix $M$ over a commutative ring, sum every entry of its adjugate. The
adjugate is the transpose of the cofactor matrix, so this is also the sum of every cofactor.
No invertibility assumption is made.

Source: P. N. Choudhury and A. Khare, *Distance matrices of a tree: two more invariants,
and in a unified framework*, European Journal of Combinatorics 115 (2024), article 103787,
[DOI](https://doi.org/10.1016/j.ejc.2023.103787), read in
[arXiv:1903.11566v5](https://arxiv.org/pdf/1903.11566v5#page=4), Definition 1.7 and Lemma 1.8,
p. 4. The authors recall the cofactor sum from Graham, Hoffman and Hosoya [13], whose work was
not consulted. -/
@[expose] public noncomputable def cofactorSum {n : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (M : Matrix n n R) : R := ∑ i, ∑ j, M.adjugate i j

/-- **Glue two directed distance matrices by adding distances through their common vertex.**

The left and right matrices each have a distinguished vertex $o$. Identify those vertices,
put zero at $(o,o)$, and keep all other entries within each side. For vertices $i,j$ on
different sides, put $D(i,j)=D(i,o)+D(o,j)$, using the distances in the indicated directions.
The reverse entry is computed separately. The two inputs need not be symmetric.

Source: P. N. Choudhury and A. Khare, *Distance matrices of a tree: two more invariants,
and in a unified framework*, European Journal of Combinatorics 115 (2024), article 103787,
[DOI](https://doi.org/10.1016/j.ejc.2023.103787), read in
[arXiv:1903.11566v5](https://arxiv.org/pdf/1903.11566v5#page=7), the additive directed
distance setting of (1.11), p. 7, attributed there to Graham, Hoffman and Hosoya [13]
(not consulted). This matrix construction uses only zero and addition. -/
@[expose] public def glueAtVertex [Zero R] [Add R]
    (A : Matrix (Unit ⊕ a) (Unit ⊕ a) R) (B : Matrix (Unit ⊕ b) (Unit ⊕ b) R) :
    Matrix (Unit ⊕ (a ⊕ b)) (Unit ⊕ (a ⊕ b)) R := Matrix.of fun i j ↦
  match i, j with
  | .inl _, .inl _ => 0
  | .inl _, .inr (.inl v) => A (.inl ()) (.inr v)
  | .inl _, .inr (.inr v) => B (.inl ()) (.inr v)
  | .inr (.inl u), .inl _ => A (.inr u) (.inl ())
  | .inr (.inr u), .inl _ => B (.inr u) (.inl ())
  | .inr (.inl u), .inr (.inl v) => A (.inr u) (.inr v)
  | .inr (.inr u), .inr (.inr v) => B (.inr u) (.inr v)
  | .inr (.inl u), .inr (.inr v) => A (.inr u) (.inl ()) + B (.inl ()) (.inr v)
  | .inr (.inr u), .inr (.inl v) => B (.inr u) (.inl ()) + A (.inl ()) (.inr v)

variable [CommRing R]

private abbrev Point (a : Type*) := Unit ⊕ a

private def border (t : R) (r c : a → R) (A : Matrix a a R) : Matrix (Point a) (Point a) R :=
  fromBlocks (Matrix.of fun _ _ ↦ t) (Matrix.of fun _ j ↦ r j) (Matrix.of fun i _ ↦ c i) A

private def centered (r c : a → R) (A : Matrix a a R) : Matrix a a R :=
  Matrix.of fun i j ↦ A i j - c i - r j

private def wing (r c : a → R) (s d : b → R) (A : Matrix a a R) (B : Matrix b b R) :
    Matrix (a ⊕ b) (a ⊕ b) R :=
  fromBlocks A (Matrix.of fun i j ↦ c i + s j) (Matrix.of fun i j ↦ d i + r j) B

private def assembled (r c : a → R) (s d : b → R) (A : Matrix a a R) (B : Matrix b b R) :=
  border 0 (Sum.elim r s) (Sum.elim c d) (wing r c s d A B)

private def rowHub (A : Matrix (Point a) (Point a) R) (j : a) : R := A (.inl ()) (.inr j)
private def colHub (A : Matrix (Point a) (Point a) R) (i : a) : R := A (.inr i) (.inl ())

section

variable {R a : Type*} [CommRing R] [Fintype a] [DecidableEq a]

/- Subtracting the hub row and then the hub column turns a constant shift into
an update at the hub, without changing the determinant. -/
private theorem det_shift_center (t : R) (r c : a → R) (A : Matrix a a R) :
    (border 0 r c A + Matrix.of (fun _ _ ↦ t)).det = (border t r c (centered r c A)).det := by
  let k : Point a := .inl ()
  let w : Point a → R := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  -- After subtracting the hub row from every other row, only the top row still carries `t`.
  let M := border t (fun j ↦ r j + t) c (Matrix.of fun i j ↦ A i j - r j)
  calc
    _ = M.det := by
      apply Matrix.det_eq_of_forall_row_eq_smul_add_const w k rfl
      intro i j
      cases i <;> cases j <;> simp [M, k, w, border]
      ring
    _ = _ := by
      rw [← Matrix.det_transpose M, ← Matrix.det_transpose (border t r c (centered r c A))]
      apply Matrix.det_eq_of_forall_row_eq_smul_add_const w k rfl
      intro i j
      cases i <;> cases j <;> simp [M, k, w, border, centered]
      ring

end

section

variable {R n a : Type*} [CommRing R]

/- Adding one to every entry increases the determinant by the sum of all cofactors. -/
private theorem det_add_ones [Fintype n] [DecidableEq n] (M : Matrix n n R) :
    (M + Matrix.of (fun _ _ ↦ (1 : R))).det = M.det + cofactorSum M := by
  simpa [vecMulVec, mulVec, dotProduct, cofactorSum] using
    M.det_add_vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)

/- Changing only the hub entry from zero to one adds the determinant of the interior. -/
private theorem border_shift [Fintype a] [DecidableEq a] (r c : a → R) (A : Matrix a a R) :
    (border 1 r c A).det = (border 0 r c A).det + A.det := by
  let B := border 0 r c A
  let hub : Point a := .inl ()
  let e : Point a → R := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  have hrow : border 1 r c A = B.updateRow hub (B hub + e) := by
    ext i j
    rcases i with ⟨⟩ | i <;> cases j <;> simp [hub, e, B, border]
  have htri : B.updateRow hub e =
      fromBlocks (Matrix.of fun (_ _ : Unit) ↦ (1 : R)) 0 (Matrix.of fun i _ ↦ c i) A := by
    ext i j
    rcases i with ⟨⟩ | i <;> cases j <;> simp [hub, e, B, border]
  rw [hrow, det_updateRow_add, updateRow_eq_self, htri, det_fromBlocks_zero₁₂]
  simp [B]

end

section

variable {R a b : Type*} [CommRing R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/- If the border row vanishes on the right wing, that wing factors out. -/
private theorem left_arm_det (r c : a → R) (d : b → R) (A : Matrix a a R) (B : Matrix b b R) :
    (border 0 (Sum.elim r (fun _ : b ↦ 0)) (Sum.elim c d) (fromBlocks A 0 0 B)).det =
      (border 0 r c A).det * B.det := by
  let e := Equiv.sumAssoc Unit a b
  let C : Matrix b (Point a) R := of fun i ↦ Sum.elim (fun _ ↦ d i) (fun _ ↦ 0)
  rw [← det_submatrix_equiv_self e]
  convert det_fromBlocks_zero₁₂ (border 0 r c A) C B using 2
  ext i j
  rcases i with (u | i) | i <;> rcases j with (v | j) | j <;> rfl

/- If the border row vanishes on the left wing, that wing factors out. -/
private theorem right_arm_det (c : a → R) (s d : b → R) (A : Matrix a a R) (B : Matrix b b R) :
    (border 0 (Sum.elim (fun _ : a ↦ 0) s) (Sum.elim c d) (fromBlocks A 0 0 B)).det =
      A.det * (border 0 s d B).det := by
  let e := (Equiv.sumAssoc Unit b a).trans ((Equiv.refl Unit).sumCongr (Equiv.sumComm b a))
  let C : Matrix a (Point b) R := of fun i ↦ Sum.elim (fun _ ↦ c i) (fun _ ↦ 0)
  rw [← det_submatrix_equiv_self e, mul_comm]
  convert det_fromBlocks_zero₁₂ (border 0 s d B) C A using 2
  ext i j
  rcases i with (u | i) | i <;> rcases j with (v | j) | j <;> rfl

end

section

variable {R a b : Type*} [CommRing R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/- Splitting the hub row separates the two arm determinants, even when an arm is empty. -/
private theorem arrow_sum_det (r c : a → R) (s d : b → R) (A : Matrix a a R) (B : Matrix b b R) :
    (border 0 (Sum.elim r s) (Sum.elim c d) (fromBlocks A 0 0 B)).det =
      (border 0 r c A).det * B.det + A.det * (border 0 s d B).det := by
  let M (f : a ⊕ b → R) := border 0 f (Sum.elim c d) (fromBlocks A 0 0 B)
  let hub (f : a ⊕ b → R) : Point (a ⊕ b) → R := Sum.elim (fun _ ↦ 0) f
  have update (f : a ⊕ b → R) : (M 0).updateRow (.inl ()) (hub f) = M f := by
    ext i j
    cases i with
    | inl u => cases u; rw [updateRow_self]; cases j <;> rfl
    | inr i => rw [updateRow_ne (by simp)]; cases j <;> rfl
  let leftArm : a ⊕ b → R := Sum.elim r 0
  let rightArm : a ⊕ b → R := Sum.elim 0 s
  have splitRow : hub leftArm + hub rightArm = hub (Sum.elim r s) := by
    funext j
    rcases j with u | (i | j) <;> simp [hub, leftArm, rightArm]
  calc
    (M (Sum.elim r s)).det = (M leftArm).det + (M rightArm).det := by
      simpa only [splitRow, update] using
        det_updateRow_add (M 0) (.inl ()) (hub leftArm) (hub rightArm)
    _ = _ := congrArg₂ (· + ·) (left_arm_det r c d A B) (right_arm_det c s d A B)

end

section

variable {R a b : Type*} [CommRing R]

/- Subtracting the distances to and from the hub annihilates both cross blocks. -/
private theorem centered_wing (r c : a → R) (s d : b → R) (A : Matrix a a R) (B : Matrix b b R) :
    centered (Sum.elim r s) (Sum.elim c d) (wing r c s d A B) =
      fromBlocks (centered r c A) 0 0 (centered s d B) := by
  ext (i | i) (j | j) <;> simp [centered, wing, sub_sub]

/- A pointed block with zero root entry is recovered from the root row, root column and wing. -/
private theorem recover (A : Matrix (Point a) (Point a) R) (h : A (.inl ()) (.inl ()) = 0) :
    border 0 (rowHub A) (colHub A) A.toBlocks₂₂ = A := by
  ext (i | i) (j | j) <;> simp [border, rowHub, colHub, h, Matrix.toBlocks₂₂]

end

private theorem glue_eq_assembled (A : Matrix (Point a) (Point a) R)
    (B : Matrix (Point b) (Point b) R) : glueAtVertex A B =
      assembled (rowHub A) (colHub A) (rowHub B) (colHub B) A.toBlocks₂₂ B.toBlocks₂₂ := by
  ext (u | (i | j)) (v | (k | l)) <;> rfl

variable [Fintype a] [DecidableEq a]

private theorem det_border_centered (r c : a → R) (A : Matrix a a R) :
    (border 0 r c A).det = (border 0 r c (centered r c A)).det := by
  have h := det_shift_center (0 : R) r c A
  change (border 0 r c A + 0).det = _ at h
  simpa only [add_zero] using h

/- Adding one to every entry before centering changes only the distinguished diagonal entry. -/
private theorem cof_border (r c : a → R) (A : Matrix a a R) :
    cofactorSum (border 0 r c A) = (centered r c A).det := by
  have h := det_shift_center (1 : R) r c A
  rw [det_add_ones, border_shift, ← det_border_centered] at h
  exact add_left_cancel h

variable [Fintype b] [DecidableEq b]

private theorem det_cof_assembled (r c : a → R) (s d : b → R) (A : Matrix a a R)
    (B : Matrix b b R) :
    cofactorSum (assembled r c s d A B) = cofactorSum (border 0 r c A) *
        cofactorSum (border 0 s d B) ∧
      (assembled r c s d A B).det = (border 0 r c A).det * cofactorSum (border 0 s d B) +
        cofactorSum (border 0 r c A) * (border 0 s d B).det := by
  constructor
  · simp only [assembled, cof_border, centered_wing, det_fromBlocks_zero₁₂]
  · dsimp only [assembled]
    rw [det_border_centered, centered_wing, arrow_sum_det r c s d _ _, ← det_border_centered,
      ← det_border_centered, cof_border, cof_border]

/-- **Graham–Hoffman–Hosoya determinant and cofactor identities for a two-block gluing.**

Let $A,B$ be finite square matrices over a commutative ring, each with zero diagonal entry
at a distinguished vertex $o$. Form $D$ by identifying the two copies of $o$ and adding
directed distances through $o$ between the two sides. Write $c(M)$ for the sum of the
cofactors of $M$. Then $c(D)=c(A)c(B)$ and $\det D=\det(A)c(B)+c(A)\det(B)$. Neither
matrix need be invertible, and no symmetry is required.

Source: P. N. Choudhury and A. Khare, *Distance matrices of a tree: two more invariants,
and in a unified framework*, European Journal of Combinatorics 115 (2024), article 103787,
[DOI](https://doi.org/10.1016/j.ejc.2023.103787), read in
[arXiv:1903.11566v5, (1.11), p. 7](https://arxiv.org/pdf/1903.11566v5#page=7).
The authors attribute the strong-block formulas for additive distances on finite strongly
connected directed graphs to Graham, Hoffman and Hosoya [13], whose work was not consulted.
The two-block identity under only the stated matrix assumptions, including empty wings, is
proved here. -/
public theorem cofactorSum_and_det_glueAtVertex
    (A : Matrix (Unit ⊕ a) (Unit ⊕ a) R) (B : Matrix (Unit ⊕ b) (Unit ⊕ b) R)
    (hA : A (.inl ()) (.inl ()) = 0) (hB : B (.inl ()) (.inl ()) = 0) :
    cofactorSum (glueAtVertex A B) = cofactorSum A * cofactorSum B ∧
      (glueAtVertex A B).det = A.det * cofactorSum B + cofactorSum A * B.det := by
  rw [glue_eq_assembled]
  simpa only [recover A hA, recover B hB] using
    det_cof_assembled (rowHub A) (colHub A) (rowHub B) (colHub B) A.toBlocks₂₂ B.toBlocks₂₂

end Matrix.CutVertexDistance
