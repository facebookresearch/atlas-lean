/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Finite-time correlation of square tests modulo five and seven -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def ok (p : ℕ) (A : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  A.det = 1

private def sq (p : ℕ) (A : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ∃ X : Matrix (Fin 2) (Fin 2) (ZMod p), X.det = 1 ∧ X * X = A

private def roots (p : ℕ) [NeZero p] (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Finset (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
  univ.filter (fun X ↦ X.det = 1 ∧ X * X = A)

private def crit (p : ℕ) [NeZero p] (A : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  A = -1 ∨ ∃ s : ZMod p, s ≠ 0 ∧ s ^ 2 = A 0 0 + A 1 1 + 2

private def gen (p : ℕ) : Fin 5 → Matrix (Fin 2) (Fin 2) (ZMod p) :=
  ![1, !![1, 3; 0, 1], !![1, -3; 0, 1], !![1, 0; 3, 1], !![1, 0; -3, 1]]

private def walk (p : ℕ) (w : List (Fin 5)) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  w.foldl (fun A s ↦ A * gen p s) 1

private def words : ℕ → List (List (Fin 5)) :=
  Nat.rec [[]] (fun _ prev ↦ prev.flatMap (fun l ↦ (List.finRange 5).map (fun s ↦ l ++ [s])))

private def joint : Fin 7 → ℕ :=
  ![1, 5, 17, 77, 313, 1365, 5921]

private abbrev M (p : ℕ) :=
  Matrix (Fin 2) (Fin 2) (ZMod p)

private instance p5 : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private instance p7 : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

private def tr {p : ℕ} (A : M p) :=
  A 0 0 + A 1 1

private def test (p : ℕ) [NeZero p] (A : M p) : Bool :=
  decide (A = -1 ∨ ∃ s : ZMod p, s ≠ 0 ∧ s ^ 2 = tr A + 2)

private def cand {p : ℕ} [Fact (Nat.Prime p)] (A : M p) : Finset (M p) :=
  (univ.filter (fun s : ZMod p ↦ s ≠ 0 ∧ s ^ 2 = tr A + 2)).image (fun s ↦ s⁻¹ • (A + 1))

private theorem traceEq {p : ℕ} (X : M p) (h : X.det = 1) : tr X • X = X * X + 1 := by
  rw [Matrix.det_fin_two] at h
  ext i j
  simp only [tr, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.one_apply]
  fin_cases i <;> fin_cases j
  · change (X 0 0 + X 1 1) * X 0 0 = X 0 0 * X 0 0 + X 0 1 * X 1 0 + 1
    linear_combination h
  · change (X 0 0 + X 1 1) * X 0 1 = X 0 0 * X 0 1 + X 0 1 * X 1 1 + 0
    ring
  · change (X 0 0 + X 1 1) * X 1 0 = X 1 0 * X 0 0 + X 1 1 * X 1 0 + 0
    ring
  · change (X 0 0 + X 1 1) * X 1 1 = X 1 0 * X 0 1 + X 1 1 * X 1 1 + 1
    linear_combination h

private theorem traceSq {p : ℕ} (X : M p) (h : X.det = 1) : (tr X) ^ 2 = tr (X * X) + 2 := by
  rw [Matrix.det_fin_two] at h; simp [tr, Matrix.mul_apply, Fin.sum_univ_two];
  linear_combination 2 * h

private theorem rootsC {p : ℕ} [Fact (Nat.Prime p)] (A : M p) (ha : A.det = 1) (hn : A ≠ -1) :
    roots p A = cand A := by
  ext X; simp only [roots, cand, mem_filter, mem_univ, true_and, mem_image]; constructor
  · rintro ⟨h, e⟩; have t := traceEq X h; rw [e] at t;
    have nz : tr X ≠ 0 := by
      intro z; rw [z, zero_smul] at t; apply hn
      exact eq_neg_of_add_eq_zero_left t.symm
    refine ⟨tr X, ⟨nz, e ▸ traceSq X h⟩, ?_⟩;
    rw [← t, smul_smul, inv_mul_cancel₀ nz, one_smul]
  · rintro ⟨s, ⟨nz, hs⟩, rfl⟩; have e := traceEq A ha;
    have mul : (A + 1) * (A + 1) = (tr A + 2) • A := by
      rw [add_mul, mul_add, one_mul, mul_one, add_smul, two_smul, e]; abel
    have det : (A + 1).det = tr A + 2 := by
      rw [Matrix.det_fin_two] at ha
      simp [Matrix.det_fin_two, tr]; linear_combination ha
    constructor
    · rw [Matrix.det_smul, det, ← hs]; simp [nz]
    · rw [Matrix.smul_mul, Matrix.mul_smul, mul, ← hs, smul_smul, smul_smul]; field_simp [nz];
      simp

private theorem atNeg (p : ℕ) [Fact (Nat.Prime p)] :
    roots p (-1) = univ.filter (fun X : M p ↦ X.det = 1 ∧ tr X = 0) := by
  ext X; simp only [roots, mem_filter, mem_univ, true_and]; constructor
  · rintro ⟨h, e⟩; refine ⟨h, ?_⟩; have z := traceEq X h; rw [e, neg_add_cancel] at z;
    rcases smul_eq_zero.mp z with t | t
    · exact t
    · rw [t] at h; simp at h
  · rintro ⟨h, z⟩; refine ⟨h, ?_⟩; have e := traceEq X h; rw [z, zero_smul] at e;
    exact eq_neg_of_add_eq_zero_left e.symm

private def fiber (p : ℕ) [NeZero p] (m : ℕ) :=
  ((univ : Finset (M p)).filter (fun A ↦ A.det = 1 ∧ (roots p A).card = m)).card

private def tally (p : ℕ) [Fact (Nat.Prime p)] (A : M p) : ℕ :=
  if A = -1 then (univ.filter (fun X : M p ↦ X.det = 1 ∧ tr X = 0)).card else (cand A).card

private theorem tallyOK {p : ℕ} [Fact (Nat.Prime p)] (A : M p) (h : A.det = 1) :
    (roots p A).card = tally p A := by
  by_cases n : A = -1
  · subst A; simp [tally, atNeg]
  · simp [tally, n, rootsC A h n]

private theorem fiberOK {p : ℕ} [Fact (Nat.Prime p)] (m : ℕ) :
    fiber p m = ((univ : Finset (M p)).filter (fun A ↦ A.det = 1 ∧ tally p A = m)).card := by
  unfold fiber; congr 1; ext A; simp only [mem_filter, mem_univ, true_and];
  exact and_congr_right (fun h ↦ by rw [tallyOK _ h])

private theorem existsOK {p : ℕ} [NeZero p] (A : M p) : sq p A ↔ (roots p A).Nonempty := by
  unfold sq; simp [roots, Finset.Nonempty]

private theorem spec5 (A : M 5) (h : A.det = 1) : sq 5 A ↔ crit 5 A := by
  rw [existsOK, ← Finset.card_pos, tallyOK _ h];
  exact
    (by unfold crit; decide +kernel : ∀ A : M 5, A.det = 1 → (0 < tally 5 A ↔ crit 5 A)) A h

private theorem tab5 :
    fiber 5 0 = 74 ∧ fiber 5 2 = 45 ∧ fiber 5 30 = 1 ∧ (roots 5 (-1)).card = 30 := by
  simp_rw [fiberOK, atNeg]; decide +kernel

set_option maxHeartbeats 2000000 in
-- Check the square criterion on all determinant-one matrices over the field of seven elements.
private theorem spec7 (A : M 7) (h : A.det = 1) : sq 7 A ↔ crit 7 A := by
  rw [existsOK, ← Finset.card_pos, tallyOK _ h];
  exact
    (by unfold crit; decide +kernel : ∀ A : M 7, A.det = 1 → (0 < tally 7 A ↔ crit 7 A)) A h

set_option maxHeartbeats 2000000 in
-- Count the square-root fibers over the field of seven elements.
private theorem tab7 :
    fiber 7 0 = 188 ∧ fiber 7 2 = 147 ∧ fiber 7 42 = 1 ∧ (roots 7 (-1)).card = 42 := by
  simp_rw [fiberOK, atNeg]; decide +kernel

private def code {p : ℕ} [NeZero p] (w : List (Fin 5)) :=
  test p (walk p w)

private theorem detW {p : ℕ} [Fact (Nat.Prime p)] (w : List (Fin 5)) : (walk p w).det = 1 := by
  have aux (w : List (Fin 5)) (A : M p) (h : A.det = 1) :
    (w.foldl (fun A s ↦ A * gen p s) A).det = 1 := by
    induction w generalizing A with
    | nil => exact h
    | cons i l ih =>
      apply ih; rw [Matrix.det_mul, h, one_mul]
      fin_cases i <;> simp [gen, Matrix.det_fin_two]
  exact aux w _ Matrix.det_one

private def both (n : ℕ) (a b : Bool) :=
  ((words n).countP (fun w ↦ (code (p := 5) w == a) && (code (p := 7) w == b)))

private abbrev C :=
  ℕ × ℕ × ℕ × ℕ

private def step (p : ℕ) (v : C) (i : Fin 5) : C :=
  let (a, b, c, d) := v;
  ![v, (a, (b + 3 * a) % p, c, (d + 3 * c) % p),
      (a, (b + (p - 3) * a) % p, c, (d + (p - 3) * c) % p),
      ((a + 3 * b) % p, b, (c + 3 * d) % p, d),
      ((a + (p - 3) * b) % p, b, (c + (p - 3) * d) % p, d)]
    i

private def coords {p : ℕ} [NeZero p] (A : M p) : C :=
  ((A 0 0).val, (A 0 1).val, (A 1 0).val, (A 1 1).val)

private def quick (p : ℕ) (v : C) : Bool :=
  let (a, b, c, d) := v;
  ((a == p - 1) && (b == 0) && (c == 0) && (d == p - 1)) ||
    (List.range p).any (fun s ↦ (s != 0) && ((s * s) % p == (a + d + 2) % p))

private theorem fast5 (w : List (Fin 5)) :
    code (p := 5) w = quick 5 (w.foldl (step 5) (1, 0, 0, 1)) := by
  have mov : ∀ (A : M 5) (i : Fin 5), coords (A * gen 5 i) = step 5 (coords A) i := by
    decide +kernel
  have testQ : ∀ A : M 5, test 5 A = quick 5 (coords A) := by decide +kernel
  have aux (l : List (Fin 5)) (A : M 5) :
    coords (l.foldl (fun A i ↦ A * gen 5 i) A) = l.foldl (step 5) (coords A) := by
    induction l generalizing A with
    | nil => rfl
    | cons i l ih => exact (ih (A * gen 5 i)).trans (by rw [mov]; rfl)
  exact (testQ _).trans (congrArg (quick 5) (aux w 1))

set_option maxHeartbeats 2000000 in
-- Check each generator on the four entries of every matrix modulo seven.
private theorem fast7 (w : List (Fin 5)) :
    code (p := 7) w = quick 7 (w.foldl (step 7) (1, 0, 0, 1)) := by
  have mov : ∀ (A : M 7) (i : Fin 5), coords (A * gen 7 i) = step 7 (coords A) i := by
    decide +kernel
  have testQ : ∀ A : M 7, test 7 A = quick 7 (coords A) := by decide +kernel
  have aux (l : List (Fin 5)) (A : M 7) :
    coords (l.foldl (fun A i ↦ A * gen 7 i) A) = l.foldl (step 7) (coords A) := by
    induction l generalizing A with
    | nil => rfl
    | cons i l ih => exact (ih (A * gen 7 i)).trans (by rw [mov]; rfl)
  exact (testQ _).trans (congrArg (quick 7) (aux w 1))

private def F (n : ℕ) (a b : Bool) :=
  (words n).countP
    (fun w ↦
      (quick 5 (w.foldl (step 5) (1, 0, 0, 1)) == a) &&
        (quick 7 (w.foldl (step 7) (1, 0, 0, 1)) == b))

private theorem fast (n : ℕ) (a b : Bool) : both n a b = F n a b := by
  unfold both F
  simp_rw [fast5, fast7]

private def digits : Fin 7 → ℕ × ℕ × ℕ × ℕ :=
  ![(0, 0, 0, 1), (0, 0, 0, 5), (4, 0, 4, 17), (12, 12, 24, 77), (120, 64, 128, 313),
    (680, 440, 640, 1365), (4032, 2368, 3304, 5921)]

private def actual (n : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (both n false false, both n true false, both n false true, both n true true)

private theorem data0 : actual 0 = digits 0 := by
  unfold actual; simp_rw [fast]
  decide +kernel

private theorem data1 : actual 1 = digits 1 := by
  unfold actual; simp_rw [fast]
  decide +kernel

private theorem data2 : actual 2 = digits 2 := by
  unfold actual; simp_rw [fast]
  decide +kernel

private theorem data3 : actual 3 = digits 3 := by
  unfold actual; simp_rw [fast]
  decide +kernel

private theorem data4 : actual 4 = digits 4 := by
  unfold actual; simp_rw [fast]
  decide +kernel

private theorem data5 : actual 5 = digits 5 := by
  unfold actual; simp_rw [fast]
  decide +kernel

set_option maxHeartbeats 2000000 in
-- Count all 15,625 words of length six in the two finite quotients.
private theorem data6 : actual 6 = digits 6 := by
  unfold actual; simp_rw [fast]
  decide +kernel

private theorem dataW (i : Fin 7) : actual i.val = digits i := by
  fin_cases i
  · exact data0
  · exact data1
  · exact data2
  · exact data3
  · exact data4
  · exact data5
  · exact data6

private theorem vals (i : Fin 7) :
    both i.val true true = joint i ∧
      (2 ≤ i.val →
        both i.val true true * 5 ^ i.val >
          (both i.val true false + both i.val true true) *
            (both i.val false true + both i.val true true)) := by
  have check :
    ∀ i : Fin 7,
      (digits i).2.2.2 = joint i ∧
        (2 ≤ i.val →
          (digits i).2.2.2 * 5 ^ i.val >
            ((digits i).2.1 + (digits i).2.2.2) * ((digits i).2.2.1 + (digits i).2.2.2)) :=
    by decide +kernel
  have h := check i; rw [← dataW] at h; exact h

/-- **Finite-time correlation of square tests modulo five and seven**

In $\mathrm{SL}_2(\mathbb F_p)$ for $p=5,7$, a matrix $A$ is a square exactly when $A=-I$ or
$s^2=\mathrm{tr}(A)+2$ for some nonzero $s$. In the latter case the roots are $\pm(A+I)/s$.
At five the numbers with zero, two and thirty roots are $74,45,1$; at seven the numbers
with zero, two and forty-two roots are $188,147,1$. In each case the exceptional matrix is $-I$.

Let $U=\begin{pmatrix}1&3\\0&1\end{pmatrix}$ and $L=\begin{pmatrix}1&0\\3&1\end{pmatrix}$.
For words of lengths zero through six in $I,U,U^{-1},L,L^{-1}$ the numbers of squares at
both primes are $1,5,17,77,313,1365,5921$. At length six the counts for neither, only five,
only seven, and both are $4032,2368,3304,5921$. With uniform independent letters the two
square indicators have positive covariance at lengths two through six, and covariance
$16049600/5^{12}$ at six. This calculation makes no claim about the limiting walk.

Source: Emmanuel Kowalski, [An introduction to expander graphs](https://people.math.ethz.ch/~kowalski/expander-graphs.pdf#page=130),
§5.3, Theorem 5.3.1, Remark 5.3.2 and the power test on pp. 126–129; Example 6.4.7, p. 171.
The square-root fibers and the finite-time correlations are derived here. -/
public theorem finite_time_correlation_of_square_tests_modulo_five_and_seven :
    let ok (p : ℕ) (A : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop := A.det = 1
    let sq (p : ℕ) (A : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
      ∃ X : Matrix (Fin 2) (Fin 2) (ZMod p), X.det = 1 ∧ X * X = A
    let roots (p : ℕ) [NeZero p] (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
      Finset (Matrix (Fin 2) (Fin 2) (ZMod p)) := univ.filter (fun X ↦ X.det = 1 ∧ X * X = A)
    let gen (p : ℕ) : Fin 5 → Matrix (Fin 2) (Fin 2) (ZMod p) :=
      ![1, !![1, 3; 0, 1], !![1, -3; 0, 1], !![1, 0; 3, 1], !![1, 0; -3, 1]]
    let walk (p : ℕ) (w : List (Fin 5)) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
      w.foldl (fun A s ↦ A * gen p s) 1
    let words : ℕ → List (List (Fin 5)) :=
      Nat.rec [[]]
        (fun _ prev ↦ prev.flatMap (fun l ↦ (List.finRange 5).map (fun s ↦ l ++ [s])))
    let joint : Fin 7 → ℕ := ![1, 5, 17, 77, 313, 1365, 5921]
    (∀ p : ℕ,
        p = 5 ∨ p = 7 →
          ∀ A : Matrix (Fin 2) (Fin 2) (ZMod p),
            ok p A → (sq p A ↔ (A = -1 ∨ ∃ s : ZMod p, s ≠ 0 ∧ s ^ 2 = A 0 0 + A 1 1 + 2))) ∧
      (∀ p : ℕ,
          ∀ hp : Fact (Nat.Prime p),
            ∀ A : Matrix (Fin 2) (Fin 2) (ZMod p),
              A.det = 1 →
                A ≠ -1 →
                  roots p A =
                    (univ.filter (fun s : ZMod p ↦ s ≠ 0 ∧ s ^ 2 = A 0 0 + A 1 1 + 2)).image
                      (fun s ↦ s⁻¹ • (A + 1))) ∧
        (∀ p : Fin 2,
            let m := (![5, 7] : Fin 2 → ℕ) p;
            letI : NeZero m := ⟨by fin_cases p <;> decide⟩;
            let count : ℕ → ℕ := fun n ↦
              ((univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod m))).filter
                  (fun A ↦ A.det = 1 ∧ (roots m A).card = n)).card;
            count 0 = (![74, 188] : Fin 2 → ℕ) p ∧
              count 2 = (![45, 147] : Fin 2 → ℕ) p ∧
                count ((![30, 42] : Fin 2 → ℕ) p) = 1 ∧
                  (roots m (-1)).card = (![30, 42] : Fin 2 → ℕ) p) ∧
          ∃ f g : List (Fin 5) → Bool,
            (∀ w, f w = true ↔ sq 5 (walk 5 w)) ∧
              (∀ w, g w = true ↔ sq 7 (walk 7 w)) ∧
                let nAB (n : ℕ) (a b : Bool) :=
                  (words n).countP (fun w ↦ (f w == a) && (g w == b));
                (∀ i : Fin 7,
                    nAB i.val true true = joint i ∧
                      (2 ≤ i.val →
                        nAB i.val true true * 5 ^ i.val >
                          (nAB i.val true false + nAB i.val true true) *
                            (nAB i.val false true + nAB i.val true true))) ∧
                  (nAB 6 false false, nAB 6 true false, nAB 6 false true, nAB 6 true true) =
                    (4032, 2368, 3304, 5921) := by
  intro ok sq roots gen walk words joint
  refine ⟨?_, ?_, ?_, code (p := 5), code (p := 7), ?_, ?_, vals, ?_⟩
  · rintro _ (rfl | rfl) A h
    · exact spec5 _ h
    · exact spec7 _ h
  · intro p hp A h n; exact rootsC A h n
  · intro i; fin_cases i
    · exact tab5
    · exact tab7
  · intro w; exact decide_eq_true_iff.trans (spec5 _ (detW w)).symm
  · intro w; exact decide_eq_true_iff.trans (spec7 _ (detW w)).symm
  · exact data6

end MetaMathlibExt
