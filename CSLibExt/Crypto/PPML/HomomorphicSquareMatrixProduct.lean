/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Matrix multiplication by permuted entrywise products

For positive `d`, read a `d × d` matrix as one row-major vector of `d * d` slots.
Two shears align the inner indices of the factors. Cyclic shifts then select the `d`
terms of every dot product in parallel. No commutativity of the entries is needed for
this identity. The displacement of a slot is its source minus its destination, modulo
`d * d`; distinct displacements are the occupied cyclic diagonals of the permutation.
For `d ≥ 2` the two shears occupy `2*d-1` and `d` diagonals, and each nonzero column
and row shift occupies two and one respectively. The packed algorithm shares the shears
and has linear gate count, with two mask levels and one slot-product level. Its decoding
theorem assumes exact slot operations; it does not model the error of an approximate scheme.

Source: X. Jiang, M. Kim, K. Lauter and Y. Song, *Secure Outsourced Matrix Computation
and Application to Neural Networks*, CCS 2018, §3.1, Eq. (2), and §3.3, Algorithm 2,
[doi:10.1145/3243734.3243837](https://doi.org/10.1145/3243734.3243837).
-/

@[expose] public section

namespace Cslib.Crypto.PPML.HomomorphicSquareMatrixProduct

variable {d : ℕ} [NeZero d] {R : Type*} [Semiring R]

/-- For positive `d`, the source of output position `(i,j)` under the row shear is `(i,i+j)`.
Both indices are taken modulo `d`. -/
def sigmaIndex : Equiv.Perm (Fin d × Fin d) := (Equiv.refl _).prodShear Equiv.addLeft

/-- For positive `d`, the column shear reads `(i+j,j)` at `(i,j)`, modulo `d`. -/
def tauIndex : Equiv.Perm (Fin d × Fin d) :=
  (Equiv.prodComm _ _).trans (((Equiv.refl _).prodShear Equiv.addRight).trans (Equiv.prodComm _ _))

/-- For positive `d`, shift the column read at each position by `k` modulo `d`. -/
def phiIndex (k : Fin d) : Equiv.Perm (Fin d × Fin d) :=
  (Equiv.refl _).prodCongr (Equiv.addRight k)

/-- For positive `d`, shift the row read at each position by `k` modulo `d`. -/
def psiIndex (k : Fin d) : Equiv.Perm (Fin d × Fin d) :=
  (Equiv.addRight k).prodCongr (Equiv.refl _)

/-- Pulling a square matrix over a semiring back along a permutation of its positions is a
linear equivalence. Its inverse reads along the inverse permutation. -/
def permuteMatrix (p : Equiv.Perm (Fin d × Fin d)) :
    Matrix (Fin d) (Fin d) R ≃ₗ[R] Matrix (Fin d) (Fin d) R where
  toFun A := Matrix.of fun i j => A (p (i, j)).1 (p (i, j)).2
  invFun A := Matrix.of fun i j => A (p.symm (i, j)).1 (p.symm (i, j)).2
  left_inv A := by ext i j; simp
  right_inv A := by ext i j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On `d × d` matrices over a semiring, `d > 0`, the linear bijection `σ` reads `A i (i+j)`. -/
def sigmaPerm := permuteMatrix (R := R) (sigmaIndex (d := d))

/-- On `d × d` matrices over a semiring, `d > 0`, the linear bijection `τ` reads `A (i+j) j`. -/
def tauPerm := permuteMatrix (R := R) (tauIndex (d := d))

/-- On `d × d` matrices over a semiring, `d > 0`, `φ` is the linear bijection reading `A i (j+1)`.
-/
def phiShift := permuteMatrix (R := R) (phiIndex (1 : Fin d))

/-- On `d × d` matrices over a semiring, `d > 0`, `ψ` is the linear bijection reading `A (i+1) j`.
-/
def psiShift := permuteMatrix (R := R) (psiIndex (1 : Fin d))

open scoped Fin.NatCast

local notation "Sq" => Matrix (Fin d) (Fin d) R

/-- For `d > 0` and a matrix over a semiring, `σ` adds the row index to the column. -/
@[simp] theorem sigmaPerm_apply (A : Sq) (i j : Fin d) : sigmaPerm A i j = A i (i + j) := rfl

/-- For `d > 0` and a matrix over a semiring, `τ` adds the column index to the row. -/
@[simp] theorem tauPerm_apply (A : Sq) (i j : Fin d) : tauPerm A i j = A (i + j) j := rfl

/-- For `d > 0` and a matrix over a semiring, `φ` reads the next column cyclically. -/
@[simp] theorem phiShift_apply (A : Sq) (i j : Fin d) : phiShift A i j = A i (j + 1) := rfl

/-- For `d > 0` and a matrix over a semiring, `ψ` reads the next row cyclically. -/
@[simp] theorem psiShift_apply (A : Sq) (i j : Fin d) : psiShift A i j = A (i + 1) j := rfl

/-- For positive `d`, iterating `φ` on a matrix over a semiring reads `k` columns ahead. -/
@[simp] theorem phiShift_iterate_apply (k : ℕ) (A : Sq) (i j : Fin d) :
    (phiShift^[k] A) i j = A i (j + (k : Fin d)) := by
  induction k generalizing A with
  | zero => simp
  | succ k ih => simp [Function.iterate_succ_apply, ih, add_assoc]

/-- For positive `d`, iterating `ψ` on a matrix over a semiring reads `k` rows ahead. -/
@[simp] theorem psiShift_iterate_apply (k : ℕ) (A : Sq) (i j : Fin d) :
    (psiShift^[k] A) i j = A (i + (k : Fin d)) j := by
  induction k generalizing A with
  | zero => simp
  | succ k ih => simp [Function.iterate_succ_apply, ih, add_assoc]

/-- On `d × d` matrices over a semiring with `d > 0`, `d` column shifts give the identity. -/
theorem phiShift_period : (phiShift (R := R) (d := d))^[d] = id := by
  funext A i j
  simp

/-- On `d × d` matrices over a semiring with `d > 0`, `d` row shifts give the identity. -/
theorem psiShift_period : (psiShift (R := R) (d := d))^[d] = id := by
  funext A i j
  simp

/-- For matrices over a semiring and positive `d`, entry `(i,j)` of term `k` uses the common
inner index `i+j+k` modulo `d`, with the factor from `A` on the left. -/
theorem summand_apply (k : ℕ) (A B : Sq) (i j : Fin d) :
    ((phiShift^[k] (sigmaPerm A)).hadamard (psiShift^[k] (tauPerm B))) i j =
      A i (i + j + (k : Fin d)) * B (i + j + (k : Fin d)) j := by
  simp [Matrix.hadamard_apply, add_assoc, add_comm, add_left_comm]

/-- For positive `d` and square matrices over a semiring, ordinary multiplication is the sum of
`d` entrywise products of permuted inputs (Jiang–Kim–Lauter–Song, Eq. (2)). -/
theorem mul_eq_sum_hadamard (A B : Sq) : A * B = ∑ k : Fin d,
    (phiShift^[k.val] (sigmaPerm A)).hadamard (psiShift^[k.val] (tauPerm B)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sum_apply, summand_apply, Fin.cast_val_eq_self]
  exact (Equiv.sum_comp (Equiv.addLeft (i + j)) (fun m => A i m * B m j)).symm

/-- For positive `d` over a commutative semiring, the `k`-th shifted Hadamard product is linear
in each input separately. Applying this bilinear map computes that very summand. -/
def summandBilinear {S : Type*} [CommSemiring S] (k : ℕ) :
    Matrix (Fin d) (Fin d) S →ₗ[S] Matrix (Fin d) (Fin d) S →ₗ[S] Matrix (Fin d) (Fin d) S where
  toFun A :=
    { toFun := fun B => (phiShift^[k] (sigmaPerm A)).hadamard (psiShift^[k] (tauPerm B))
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp [mul_left_comm] }
  map_add' := by intros; ext; simp [add_mul]
  map_smul' := by intros; ext; simp [mul_assoc]

/-- Packing a square matrix by rows reads position `(i,j)` at slot `d*i+j`, using the standard
product equivalence on `Fin`. No operations on the entries are needed. -/
def rowMajor {V : Type*} (A : Matrix (Fin d) (Fin d) V) (s : Fin (d * d)) : V :=
  A (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2

omit [NeZero d] in
/-- For any square matrix, row-major slot `d*i+j` contains entry `(i,j)`. -/
@[simp] theorem rowMajor_apply {V : Type*} (A : Matrix (Fin d) (Fin d) V) (i j : Fin d) :
    rowMajor A (finProdFinEquiv (i, j)) = A i j := by simp [rowMajor]

omit [NeZero d] in
/-- For matrices over a semiring, packing after any permutation of positions reads the packed
input along its conjugate by the row-major equivalence. In particular it permutes slots. -/
theorem rowMajor_permuteMatrix (p : Equiv.Perm (Fin d × Fin d)) (A : Sq) (s : Fin (d * d)) :
    rowMajor (permuteMatrix p A) s = rowMajor A (finProdFinEquiv.permCongr p s) := by
  simp only [rowMajor, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

/-- For `d > 0`, the `k`-fold column shift on matrices over a semiring pulls back by the
position permutation adding `k` to the column. -/
theorem phiShift_iterate_eq_permuteMatrix (k : ℕ) (A : Sq) :
    phiShift^[k] A = permuteMatrix (phiIndex (k : Fin d)) A := by
  ext i j
  exact phiShift_iterate_apply k A i j

/-- For `d > 0`, the `k`-fold row shift on matrices over a semiring pulls back by the
position permutation adding `k` to the row. -/
theorem psiShift_iterate_eq_permuteMatrix (k : ℕ) (A : Sq) :
    psiShift^[k] A = permuteMatrix (psiIndex (k : Fin d)) A := by
  ext i j
  exact psiShift_iterate_apply k A i j

/-- Cyclic diagonals occupied by a row-major position permutation: take the difference of
source and output slots in `Fin (d*d)` and keep its least nonnegative representative. -/
def diagonalOffsets (p : Equiv.Perm (Fin d × Fin d)) : Finset ℕ :=
  Finset.univ.image fun x => (finProdFinEquiv (p x) - finProdFinEquiv x).val

section
omit [NeZero d]

private theorem mem_offsets {p : Equiv.Perm (Fin d × Fin d)} {a : ℕ} :
    a ∈ diagonalOffsets p ↔ ∃ i j : Fin d,
      (finProdFinEquiv (p (i, j)) - finProdFinEquiv (i, j)).val = a := by
  simp [diagonalOffsets]

private theorem horizontal (i j k : Fin d) :
    (finProdFinEquiv (i, j + k) - finProdFinEquiv (i, j)).val =
      if d ≤ j.val + k.val then d * d + k.val - d else k.val := by
  split_ifs with h
  · rw [Fin.coe_sub_iff_lt.mpr, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
    · simp only [Fin.val_add_eq_ite, ite_eq_left h]
      omega
    · simp only [Fin.lt_def, finProdFinEquiv_apply_val, Fin.val_add_eq_ite, ite_eq_left h]
      omega
  · rw [Fin.coe_sub_iff_le.mpr, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
    · simp only [Fin.val_add_eq_ite, ite_eq_right h]
      omega
    · simp only [Fin.le_def, finProdFinEquiv_apply_val, Fin.val_add_eq_ite, ite_eq_right h]
      omega

end

private theorem vertical (i j k : Fin d) :
    (finProdFinEquiv (i + k, j) - finProdFinEquiv (i, j)).val = d * k.val := by
  have hk := Nat.mul_lt_mul_of_pos_left k.isLt (NeZero.pos d)
  by_cases h : d ≤ i.val + k.val
  · have hd := Nat.mul_le_mul_left d h
    rw [Nat.mul_add] at hd
    rw [Fin.coe_sub_iff_lt.mpr, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
    · simp only [Fin.val_add_eq_ite, ite_eq_left h, Nat.mul_sub, Nat.mul_add]
      omega
    · simp only [Fin.lt_def, finProdFinEquiv_apply_val, Fin.val_add_eq_ite, ite_eq_left h,
        Nat.mul_sub, Nat.mul_add]
      omega
  · rw [Fin.coe_sub_iff_le.mpr, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
    · simp only [Fin.val_add_eq_ite, ite_eq_right h, Nat.mul_add]
      omega
    · simp only [Fin.le_def, finProdFinEquiv_apply_val, Fin.val_add_eq_ite, ite_eq_right h,
        Nat.mul_add]
      omega

private theorem sigma_offset (i j : Fin d) :
    (finProdFinEquiv (sigmaIndex (i, j)) - finProdFinEquiv (i, j)).val =
      if d ≤ j.val + i.val then d * d + i.val - d else i.val := by
  change (finProdFinEquiv (i, i + j) - _).val = _
  rw [add_comm i j]
  exact horizontal i j i

/-- For `d ≥ 2`, the row shear occupies exactly `2*d-1` cyclic diagonals: the nonnegative
shifts `0,…,d-1` and the negative shifts `1-d,…,-1` modulo `d*d`. -/
theorem card_diagonalOffsets_sigma (hd : 2 ≤ d) :
    (diagonalOffsets (sigmaIndex (d := d))).card = 2 * d - 1 := by
  have hdd := Nat.mul_le_mul_left d hd
  rw [Nat.mul_two] at hdd
  have offsets : diagonalOffsets (sigmaIndex (d := d)) =
      Finset.range d ∪ Finset.Ico (d * d + 1 - d) (d * d) := by
    ext a
    simp only [mem_offsets, sigma_offset, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨i, j, rfl⟩
      split <;> omega
    · rintro (h | ⟨lo, hi⟩)
      · refine ⟨⟨a, h⟩, 0, ?_⟩
        simp [Nat.not_le_of_lt h]
      · let i : Fin d := ⟨a + d - d * d, by omega⟩
        refine ⟨i, ⟨d - i.val, by dsimp [i]; omega⟩, ?_⟩
        dsimp [i]
        split <;> omega
  rw [offsets, Finset.card_union_of_disjoint, Finset.card_range, Nat.card_Ico]
  · omega
  · apply Finset.disjoint_left.mpr
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega

/-- For positive `d`, the column shear occupies `d` cyclic diagonals, one per column. -/
theorem card_diagonalOffsets_tau : (diagonalOffsets (tauIndex (d := d))).card = d := by
  have offsets : diagonalOffsets (tauIndex (d := d)) =
      Finset.univ.image (fun j : Fin d => d * j.val) := by
    ext a
    simp only [mem_offsets, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, j, rfl⟩
      exact ⟨j, (vertical i j j).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨0, j, vertical 0 j j⟩
  rw [offsets, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  exact fun _ _ h => Fin.ext (Nat.eq_of_mul_eq_mul_left (NeZero.pos d) h)

/-- For `0 < k < d`, shifting columns by `k` occupies two cyclic diagonals, for the parts
of each row before and after wraparound. -/
theorem card_diagonalOffsets_phi (k : Fin d) (hk : 0 < k.val) :
    (diagonalOffsets (phiIndex k)).card = 2 := by
  have hdd := Nat.mul_le_mul_left d (show 2 ≤ d by omega)
  rw [Nat.mul_two] at hdd
  have offsets : diagonalOffsets (phiIndex k) = {k.val, d * d + k.val - d} := by
    ext a
    simp only [mem_offsets, Finset.mem_insert, Finset.mem_singleton]
    change (∃ i j : Fin d, (finProdFinEquiv (i, j + k) - finProdFinEquiv (i, j)).val = a) ↔ _
    simp only [horizontal]
    constructor
    · rintro ⟨i, j, rfl⟩
      split <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, 0, by simp [Nat.not_le_of_lt k.isLt]⟩
      · exact ⟨0, ⟨d - k.val, by omega⟩, by dsimp; split <;> omega⟩
  rw [offsets, Finset.card_pair (by omega)]

/-- For positive `d`, shifting rows by `k` is the single row-major rotation by `d*k`,
including the identity rotation when `k = 0`. -/
theorem diagonalOffsets_psi (k : Fin d) : diagonalOffsets (psiIndex k) = {d * k.val} := by
  ext a
  simp only [mem_offsets, Finset.mem_singleton]
  change (∃ i j : Fin d, (finProdFinEquiv (i + k, j) - finProdFinEquiv (i, j)).val = a) ↔ _
  simp [vertical, eq_comm]

/-- In a nonempty square over a semiring, a packed position permutation is a sum of masked
rotations. At output slot `s` the coefficient is `1` if the displacement matches and `0`
otherwise; no offset outside `diagonalOffsets p` is needed. -/
theorem rowMajor_permuteMatrix_eq_sum_rotations (p : Equiv.Perm (Fin d × Fin d)) (A : Sq)
    (s : Fin (d * d)) :
    rowMajor (permuteMatrix p A) s = ∑ a ∈ diagonalOffsets p,
      (if (finProdFinEquiv.permCongr p s - s).val = a then (1 : R) else 0) *
        rowMajor A (s + (a : Fin (d * d))) := by
  let t := finProdFinEquiv.permCongr p s
  have hm : (t - s).val ∈ diagonalOffsets p := by
    refine Finset.mem_image.mpr ⟨finProdFinEquiv.symm s, Finset.mem_univ _, ?_⟩
    simp only [t, Equiv.permCongr_apply, Equiv.apply_symm_apply]
  rw [rowMajor_permuteMatrix]
  change rowMajor A t = ∑ a ∈ _, (if (t - s).val = a then (1 : R) else 0) * _
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, ite_eq_left hm, Fin.cast_val_eq_self,
    add_sub_cancel]

/-- A row shift of a `d × d` matrix over a semiring with `d > 0` needs just one unmasked
rotation of its packed vector, by `d*k` slots. -/
theorem rowMajor_psiIndex (k : Fin d) (A : Sq) (s : Fin (d * d)) :
    rowMajor (permuteMatrix (psiIndex k) A) s = rowMajor A (s + (↑(d * k.val) : Fin (d * d))) := by
  rw [rowMajor_permuteMatrix]
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective s
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  congr 1
  rw [← vertical i j k, Fin.cast_val_eq_self, add_sub_cancel]
  rfl

/-- For `d ≥ 2`, count one rotation for every occupied diagonal of the two initial shears and
of both shifts for `0 < k < d`. Even charging for the identity rotation, the total is `6*d-4`.
The two shears are computed once and shared by all `d` entrywise products. -/
theorem diagonal_rotation_count (hd : 2 ≤ d) :
    (diagonalOffsets (sigmaIndex (d := d))).card + (diagonalOffsets (tauIndex (d := d))).card +
      ∑ k ∈ (Finset.univ.erase (0 : Fin d)),
        ((diagonalOffsets (phiIndex k)).card + (diagonalOffsets (psiIndex k)).card) =
      6 * d - 4 := by
  rw [card_diagonalOffsets_sigma hd, card_diagonalOffsets_tau,
    Finset.sum_const_nat (m := 3) (fun k hk => ?_), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  · omega
  · have h : k ≠ 0 := (Finset.mem_erase.mp hk).1
    rw [card_diagonalOffsets_phi k (by by_contra! hn; apply h; apply Fin.ext; simpa using hn),
      diagonalOffsets_psi, Finset.card_singleton]

/-- Gates for a packed square product in `d*d` slots. `rotate a` reads `a` slots ahead,
`mask` is multiplication by a public zero–one vector, `sum` aggregates a finite family,
and `mul` multiplies slots. The correctness theorem states the required decoding laws;
this interface by itself makes no assumption about a cryptosystem. -/
structure PackedOps (d : ℕ) (C : Type*) where
  /-- Rotate a single packed input to the left by a natural number of slots. -/
  rotate : ℕ → C → C
  /-- Multiply a packed input by the public mask indexed by output slot. -/
  mask : (Fin (d * d) → Bool) → C → C
  /-- Aggregate a finite family of packed values by addition. -/
  sum : {ι : Type} → Finset ι → (ι → C) → C
  /-- Multiply two packed inputs slot by slot. -/
  mul : C → C → C

/-- A packed gate schedule with two input wires and explicit two-wire sharing. A `share`
node computes its two child values once; its body can read either value any number of times
through `left` and `right`. Only members of a sum's index set are scheduled. -/
inductive Schedule (d : ℕ) where
  /-- Read the current left input wire. -/
  | left
  /-- Read the current right input wire. -/
  | right
  /-- Rotate a child value by the given cyclic displacement. -/
  | rotate (a : ℕ) (x : Schedule d)
  /-- Apply a public slot mask to a child value. -/
  | mask (m : Fin (d * d) → Bool) (x : Schedule d)
  /-- Add the child values indexed by a finite set. -/
  | sum {ι : Type} (t : Finset ι) (f : ι → Schedule d)
  /-- Multiply two child values slotwise. -/
  | mul (x y : Schedule d)
  /-- Compute `x` and `y` in the current context, then run `body` on those two wires. -/
  | share (x y body : Schedule d)

/-- Evaluate a two-input schedule using `ops`; sharing evaluates both producers before
passing their results to the body. -/
def Schedule.eval {C : Type*} (ops : PackedOps d C) : Schedule d → C → C → C
  | .left, a, _ => a
  | .right, _, b => b
  | .rotate k x, a, b => ops.rotate k (x.eval ops a b)
  | .mask m x, a, b => ops.mask m (x.eval ops a b)
  | .sum t f, a, b => ops.sum t fun k => (f k).eval ops a b
  | .mul x y, a, b => ops.mul (x.eval ops a b) (y.eval ops a b)
  | .share x y body, a, b => body.eval ops (x.eval ops a b) (y.eval ops a b)

/-- Count gates of a schedule, charging one per rotation (even by zero), mask, and product,
and `t.card - 1` binary additions for a sum. Wire reads are free; a shared producer is
charged once, not once per wire read. -/
def Schedule.gateCount : Schedule d → ℕ
  | .left | .right => 0
  | .rotate _ x | .mask _ x => x.gateCount + 1
  | .sum t f => (∑ k ∈ t, (f k).gateCount) + (t.card - 1)
  | .mul x y => x.gateCount + y.gateCount + 1
  | .share x y body => x.gateCount + y.gateCount + body.gateCount

/-- Schedule a masked rotation of `x` for each occupied diagonal of `p`, then add the results.
Each mask selects the destinations with the specified displacement. -/
def Schedule.permute (p : Equiv.Perm (Fin d × Fin d)) (x : Schedule d) : Schedule d :=
  .sum (diagonalOffsets p) fun a =>
    .mask (fun s => decide ((finProdFinEquiv.permCongr p s - s).val = a)) (.rotate a x)

/-- Evaluate the masked-rotation schedule for `p` on a packed input `c`. -/
def PackedOps.permute {C : Type*} (ops : PackedOps d C) (p : Equiv.Perm (Fin d × Fin d))
    (c : C) : C := (Schedule.permute p .left).eval ops c c

/-- Algorithm 2 as a shared schedule for positive `d`: compute the two shears once, then
sum `d` products of their shifted wires. The zero-shift term uses the wires directly. -/
def productSchedule : Schedule d :=
  .share (.permute sigmaIndex .left) (.permute tauIndex .right) <|
    .sum (Finset.univ : Finset (Fin d)) fun k =>
      if k = 0 then .mul .left .right
      else .mul (.permute (phiIndex k) .left) (.rotate (d * k.val) .right)

/-- For `d > 0`, evaluate the shared Algorithm 2 schedule on two packed inputs to obtain
one packed output. -/
def PackedOps.product {C : Type*} (ops : PackedOps d C) (a b : C) : C :=
  productSchedule.eval ops a b

private theorem eval_product {C : Type*} (ops : PackedOps d C) (a b : C) :
    ops.product a b =
      let x := ops.permute sigmaIndex a
      let y := ops.permute tauIndex b
      ops.sum (Finset.univ : Finset (Fin d)) fun k =>
        if k = 0 then ops.mul x y
        else ops.mul (ops.permute (phiIndex k) x) (ops.rotate (d * k.val) y) := by
  unfold PackedOps.product productSchedule
  simp only [Schedule.eval]
  congr 1
  funext k
  split_ifs <;> rfl

omit [NeZero d] in
private theorem permutation_cost (p : Equiv.Perm (Fin d × Fin d)) (x : Schedule d) :
    (Schedule.permute p x).gateCount =
      (diagonalOffsets p).card * (x.gateCount + 2) + ((diagonalOffsets p).card - 1) := by
  simp [Schedule.permute, Schedule.gateCount, Nat.add_assoc]

/-- For `d ≥ 2`, the very schedule evaluated by `PackedOps.product` costs `17*d-12` primitive
gates, charging identity rotations and binary additions. Both shears are shared. This is a
linear upper bound when identity rotations are skipped, not a statement of optimality. -/
theorem product_gate_count (hd : 2 ≤ d) : (productSchedule (d := d)).gateCount = 17 * d - 12 := by
  simp only [productSchedule, Schedule.gateCount, permutation_cost, card_diagonalOffsets_sigma hd,
    card_diagonalOffsets_tau, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)),
    Finset.sum_const_nat (m := 7) (fun k hk => ?_), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  · simp only [ite_true, Schedule.gateCount]
    omega
  · have h : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hk' : 0 < k.val := by by_contra! hn; apply h; apply Fin.ext; simpa using hn
    simp [h, Schedule.gateCount, permutation_cost, card_diagonalOffsets_phi k hk']

/-- Exact slot semantics of the four packed gates in `d*d` slots over a semiring for `d > 0`.
These are hypotheses on a decoder, not a construction of an encryption scheme or a bound
on approximation error. -/
structure PackedOps.Decodes {C : Type*} (ops : PackedOps d C)
    (read : C → Fin (d * d) → R) : Prop where
  /-- Rotations read the source slot at the indicated cyclic displacement. -/
  rotate (a : ℕ) (c : C) (s : Fin (d * d)) : read (ops.rotate a c) s = read c (s + (a : Fin _))
  /-- A mask preserves selected entries and replaces all others by zero. -/
  mask (m : Fin (d * d) → Bool) (c : C) (s : Fin (d * d)) :
    read (ops.mask m c) s = if m s then read c s else 0
  /-- Finite aggregation decodes to the finite sum in each slot. -/
  sum {ι : Type} (t : Finset ι) (f : ι → C) (s : Fin (d * d)) :
    read (ops.sum t f) s = ∑ a ∈ t, read (f a) s
  /-- Packed multiplication decodes to multiplication in each slot in input order. -/
  mul (a b : C) (s : Fin (d * d)) : read (ops.mul a b) s = read a s * read b s

private theorem decode_permute {C : Type*} {ops : PackedOps d C} {read : C → Fin (d * d) → R}
    (h : ops.Decodes read) (p : Equiv.Perm (Fin d × Fin d)) {a : C} {A : Sq}
    (ha : read a = rowMajor A) : read (ops.permute p a) = rowMajor (permuteMatrix p A) := by
  funext s
  rw [rowMajor_permuteMatrix_eq_sum_rotations]
  simp [PackedOps.permute, Schedule.permute, Schedule.eval, h.sum, h.mask, h.rotate, ha, ite_mul]

/-- Given positive dimension, semiring slots, and the exact decoding laws for the four gates,
Algorithm 2 maps one packed input for each matrix to one packed output decoding to `A * B`.
This is conditional functional correctness, not a precision or security theorem for HEAAN. -/
theorem PackedOps.Decodes.product {C : Type*} {ops : PackedOps d C} {read : C → Fin (d * d) → R}
    (h : ops.Decodes read) {a b : C} {A B : Sq} (ha : read a = rowMajor A)
    (hb : read b = rowMajor B) : read (ops.product a b) = rowMajor (A * B) := by
  have hx : read (ops.permute sigmaIndex a) = rowMajor (sigmaPerm A) := decode_permute h _ ha
  have hy : read (ops.permute tauIndex b) = rowMajor (tauPerm B) := decode_permute h _ hb
  funext s
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective s
  rw [eval_product, h.sum, rowMajor_apply, mul_eq_sum_hadamard, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs with hk
  · subst k
    simp [h.mul, hx, hy]
  · rw [h.mul, decode_permute h _ hx, h.rotate, hy, ← rowMajor_psiIndex k]
    simp only [rowMajor_apply, Matrix.hadamard_apply, phiShift_iterate_eq_permuteMatrix,
      psiShift_iterate_eq_permuteMatrix, Fin.cast_val_eq_self]

/-- Interpret the packed gates on pairs `(number of masks, number of ciphertext products)`
along a longest path of each kind. A mask increments the first coordinate. Multiplication
takes the coordinatewise maximum of its inputs and then increments the second coordinate.
Rotations preserve both depths; additions take the coordinatewise maximum. -/
def depthGates (d : ℕ) : PackedOps d (ℕ × ℕ) where
  rotate _ x := x
  mask _ x := (x.1 + 1, x.2)
  sum t f := t.sup f
  mul x y := (max x.1 y.1, max x.2 y.2 + 1)

private theorem depth_permute (p : Equiv.Perm (Fin d × Fin d)) (x : ℕ × ℕ) :
    (depthGates d).permute p x = (x.1 + 1, x.2) := by
  change (diagonalOffsets p).sup (fun _ => (x.1 + 1, x.2)) = _
  exact Finset.sup_const (Finset.univ_nonempty.image _) _

/-- For `d ≥ 2`, Algorithm 2 on two inputs of depth zero has constant-multiplication depth
two and ciphertext-multiplication depth one. This counts the gates of the packed algorithm,
not bit complexity, rescaling, noise growth, or security of a particular encryption scheme. -/
theorem product_depth (hd : 2 ≤ d) : (depthGates d).product (0, 0) (0, 0) = (2, 1) := by
  simp only [eval_product, depth_permute]
  change (Finset.univ : Finset (Fin d)).sup (fun k => if k = 0 then (1, 1) else (2, 1)) = (2, 1)
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    split <;> decide
  · let k : Fin d := ⟨1, hd⟩
    have hk : k ≠ 0 := by intro h; have := congrArg Fin.val h; simp [k] at this
    simpa only [ite_eq_right hk] using
      (Finset.le_sup (f := fun j : Fin d => if j = 0 then (1, 1) else (2, 1)) (Finset.mem_univ k))

end Cslib.Crypto.PPML.HomomorphicSquareMatrixProduct
