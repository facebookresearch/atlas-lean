/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.Hochschild.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public meta import Lean.Elab.Tactic.Omega

/-!
# Endpoint multiplication and adjacent word multiplication

For a type A with multiplication, outerWord multiplies the first entry of a word on the left and
the last entry on the right, leaving every internal entry unchanged. If multiplication is
associative, this operation commutes with each adjacent multiplication in the bar differential.
-/
@[expose] public section

namespace ModuleCat.Algebra.Hochschild
universe v w

/-- For a type B with a multiplication and a tuple a : Fin(n+1) → B,
prepend m ∈ B and merge the first pair. The resulting tuple is
cons(m a_0, dropFirst(a)), with the ordered product m a_0. -/
theorem mulAdjacent_cons_zero {B : Type w} [Mul B] (n : ℕ) (m : B)
    (a : Fin (n + 1) → B) :
    hochschildMulAdjacent (0 : Fin (n + 1)) (Fin.cons m a) =
      Fin.cons (m * a 0) (hochschildDropFirst a) := by
  funext j
  cases j using Fin.cases <;>
    simp [hochschildMulAdjacent, hochschildDropFirst, Fin.succ_succAbove_succ]

/-- For a type B with multiplication, m ∈ B and a : Fin(n+1) → B,
merging the pair at position i+1 after prepending m equals
cons(m, merge_i(a)), for i ∈ Fin n. -/
theorem mulAdjacent_cons_succ {B : Type w} [Mul B] {n : ℕ} (i : Fin n) (m : B)
    (a : Fin (n + 1) → B) :
    hochschildMulAdjacent i.succ (Fin.cons m a) = Fin.cons m (hochschildMulAdjacent i a) := by
  funext j
  cases j using Fin.cases with
  | zero =>
    have h : (0 : Fin (n + 1)) ≠ i.succ := by
      intro hh
      have hv := congrArg (fun j : Fin (n + 1) => j.val) hh
      change (0 : ℕ) = i.val + 1 at hv
      omega
    unfold hochschildMulAdjacent
    rw [Fin.cons_zero, ite_eq_right h, Fin.succ_succAbove_zero, Fin.cons_zero]
  | succ j =>
    rw [Fin.cons_succ]
    unfold hochschildMulAdjacent
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl]
      change a i.castSucc * a i.succ = a i.castSucc * a i.succ
      rfl
    · have h' : j.succ ≠ i.succ := by
        intro hji
        exact h ((Fin.succ_injective _) hji)
      rw [ite_eq_right h', ite_eq_right h, Fin.succ_succAbove_succ, Fin.cons_succ]

/-- For any type B, appending b to a : Fin n → B and then rotating
the last position to the first gives cons(b,a). The index action
is the inverse of finRotate(n+1). -/
theorem rotate_snoc {B : Type w} (n : ℕ) (a : Fin n → B) (b : B) :
    (fun i : Fin (n + 1) => (Fin.snoc (α := fun _ : Fin (n + 1) => B) a b)
      ((finRotate (n + 1)).symm i)) =
      Fin.cons (α := fun _ : Fin (n + 1) => B) b a := by
  funext i
  let t : Fin (n + 1) → B := Fin.cons (α := fun _ : Fin (n + 1) => B) b a
  have h : (Fin.snoc (α := fun _ : Fin (n + 1) => B) a b)
      ((finRotate (n + 1)).symm i) =
      t (finRotate (n + 1) ((finRotate (n + 1)).symm i)) :=
    congrFun (Fin.snoc_eq_cons_rotate (α := B) a b) ((finRotate (n + 1)).symm i)
  exact h.trans (congrArg t ((finRotate (n + 1)).apply_symm_apply i))

variable {A : Type v}

/-- For a type A with multiplication, n : ℕ, l,r ∈ A and a word a = (a₀,…,aₙ₊₁), outerWord n l r a
is (l·a₀,a₁,…,aₙ,aₙ₊₁·r). Its length remains n+2 and its n internal entries are unchanged. -/
def outerWord [Mul A] (n : ℕ) (l r : A) (a : Fin (n + 2) → A) : Fin (n + 2) → A :=
  Fin.cons (l * a 0) (Fin.snoc (Fin.init (Fin.tail a)) (a (Fin.last (n + 1)) * r))

/-- For any multiplication on A, n : ℕ, endpoints a₀,aLast and an internal word a of length n,
outerWord n l r (a₀,a,aLast) = (l·a₀,a,aLast·r). No associativity hypothesis is needed for this
formula. -/
theorem outerWord_cons_snoc [Mul A] (n : ℕ) (l r a₀ aLast : A) (a : Fin n → A) :
    outerWord n l r (Fin.cons a₀ (Fin.snoc a aLast)) =
      Fin.cons (l * a₀) (Fin.snoc a (aLast * r)) := by
  simp only [outerWord, Fin.cons_zero, Fin.tail_cons, Fin.cons_last,
    Fin.init_snoc, Fin.snoc_last]

private theorem tail_snoc (n : ℕ) (a : Fin (n + 1) → A) (b : A) :
    Fin.tail (Fin.snoc (α := fun _ : Fin (n + 2) => A) a b) =
      Fin.snoc (α := fun _ : Fin (n + 1) => A) (Fin.tail a) b := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change (Fin.snoc (α := fun _ : Fin (n + 2) => A) a b) (Fin.last (n + 1)) =
      (Fin.snoc (α := fun _ : Fin (n + 1) => A) (Fin.tail a) b) (Fin.last n)
    simp only [Fin.snoc_last]
  · change (Fin.snoc (α := fun _ : Fin (n + 2) => A) a b) j.succ.castSucc =
      (Fin.snoc (α := fun _ : Fin (n + 1) => A) (Fin.tail a) b) j.castSucc
    simp only [Fin.snoc_castSucc]
    rfl

private theorem snoc_zero_value (n : ℕ) (a : Fin (n + 1) → A) (b : A) :
    (Fin.snoc (α := fun _ : Fin (n + 2) => A) a b) 0 = a 0 := by
  change (Fin.snoc (α := fun _ : Fin (n + 2) => A) a b) (0 : Fin (n + 1)).castSucc = a 0
  simp only [Fin.snoc_castSucc]

private theorem merge_outerWord_cons_snoc [Semigroup A] (n : ℕ) (i : Fin (n + 2))
    (l r a₀ aLast : A) (a : Fin (n + 1) → A) :
    hochschildMulAdjacent i (outerWord (n + 1) l r (Fin.cons a₀ (Fin.snoc a aLast))) =
      outerWord n l r (hochschildMulAdjacent i (Fin.cons a₀ (Fin.snoc a aLast))) := by
  rw [outerWord_cons_snoc]
  cases i using Fin.cases with
  | zero =>
      rw [mulAdjacent_cons_zero, mulAdjacent_cons_zero]
      change Fin.cons ((l * a₀) *
          (Fin.snoc (α := fun _ : Fin (n + 2) => A) a (aLast * r)) 0)
          (Fin.tail (Fin.snoc (α := fun _ : Fin (n + 2) => A) a (aLast * r))) =
        outerWord n l r (Fin.cons
          (a₀ * (Fin.snoc (α := fun _ : Fin (n + 2) => A) a aLast) 0)
          (Fin.tail (Fin.snoc (α := fun _ : Fin (n + 2) => A) a aLast)))
      rw [snoc_zero_value, snoc_zero_value, tail_snoc, tail_snoc, outerWord_cons_snoc]
      simp only [mul_assoc]
  | succ i =>
      rw [mulAdjacent_cons_succ, mulAdjacent_cons_succ]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hochschildMulAdjacent_last_snoc, hochschildMulAdjacent_last_snoc]
        have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
        simp only [Fin.init_snoc, Fin.snoc_castSucc, hlast, Fin.snoc_last,
          outerWord_cons_snoc, mul_assoc]
      · rw [hochschildMulAdjacent_castSucc_snoc, hochschildMulAdjacent_castSucc_snoc]
        simp only [Fin.init_snoc, Fin.snoc_last, outerWord_cons_snoc]

/-- Let A be a semigroup. For n : ℕ, an adjacent position i ∈ Fin(n+2), l,r ∈ A and a word a of
length n+3, multiplying entries i and i+1 after outerWord (n+1) l r gives the same word as
applying outerWord n l r after that adjacent multiplication. -/
theorem mulAdjacent_outerWord [Semigroup A] (n : ℕ) (i : Fin (n + 2)) (l r : A)
    (a : Fin (n + 3) → A) :
    hochschildMulAdjacent i (outerWord (n + 1) l r a) =
      outerWord n l r (hochschildMulAdjacent i a) := by
  simpa only [Fin.snoc_init_self, Fin.cons_self_tail] using
    merge_outerWord_cons_snoc n i l r (a 0) ((Fin.tail a) (Fin.last (n + 1)))
      (Fin.init (Fin.tail a))

end ModuleCat.Algebra.Hochschild
