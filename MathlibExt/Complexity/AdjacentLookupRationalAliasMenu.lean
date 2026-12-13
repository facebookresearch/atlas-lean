/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Prescribed equality rates for ordered lookup costs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan considers retrieval from a table. The stopping rule here independently
exposes each successive position and charges the cost at the first active one.
-/

@[expose] public section
namespace MathlibExt.Complexity.AdjacentLookupRationalAliasMenu
open Finset Polynomial

/-- **Expected first-active cost in a directory of adjacent pairs.**
In block $i$ the first position costs $l_i$ and the second $h_i$. Each
position independently fails with probability $q$. If every position fails
no charge is made. Reversing the positions inside every block retains all
costs, though it may change this expectation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan gives a static table for lookup. Here a directory is scanned in order and
each position can independently decline the lookup. -/
noncomputable def scan (n : ℕ) (l h : ℕ → ℕ) (q : ℝ) :=
  (1-q)*∑ i∈range n,(q^2)^i*((l i:ℝ)+q*h i)

private noncomputable def poly (a b : ℕ → ℕ) : ℕ → ℕ[X]
  | 0 => 1
  | n+1 => C (a n)^2*poly a b n+X*(C (b n)^2*poly a b n)

private theorem coeffs (a b : ℕ → ℕ) (n : ℕ) (pos : ∀ i < n, 0 < a i ∧ 0 < b i) :
    (poly a b n).natDegree≤n ∧ ∀ j≤n,0<(poly a b n).coeff j := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    obtain ⟨deg,live⟩ := ih (fun i hi ↦ pos i (by omega)); have p := pos n (by omega)
    rw [poly,←map_pow,←map_pow]; refine ⟨?_,?_⟩
    · apply natDegree_add_le_of_degree_le
      · exact (natDegree_C_mul_le _ _).trans (by omega)
      · apply natDegree_mul_le.trans
        rw [natDegree_X]; have h := (natDegree_C_mul_le (b n^2) (poly a b n)).trans deg
        omega
    · intro j hj; cases j with
      | zero =>
        simp only [coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero]
        exact Nat.mul_pos (pow_pos p.1 _) (live 0 (by omega))
      | succ j =>
        simp only [coeff_add,coeff_C_mul,coeff_X_mul]
        have h := Nat.mul_pos (pow_pos p.2 2) (live j (by omega))
        omega

private theorem zeros (a b : ℕ → ℕ) (n : ℕ) (q : ℝ) (pq : 0 < q) (pos : ∀ i < n, 0 < a i ∧ 0 <
    b i) :
    (poly a b n).eval₂ (Nat.castRingHom ℝ) (-q^2)=0 ↔ ∃ i<n,q=(a i:ℝ)/b i := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    rw [poly]; simp only [eval₂_add,eval₂_mul,eval₂_C,eval₂_X,eval₂_pow]
    have p := pos n (by omega); have pa : (0:ℝ)<a n := by exact_mod_cast p.1
    have pb : (0:ℝ)<b n := by exact_mod_cast p.2
    change (a n:ℝ)^2*_+ -q^2*((b n:ℝ)^2*_) = 0 ↔ _
    have factor (z : ℝ) : (a n:ℝ)^2*z+ -q^2*((b n:ℝ)^2*z)=((a n:ℝ)^2-(q*b n)^2)*z := by ring
    rw [factor,mul_eq_zero,ih (fun i hi ↦ pos _ (by omega))]
    have eq : (a n:ℝ)^2-(q*b n)^2=0 ↔ q=(a n:ℝ)/b n := by
      rw [eq_div_iff pb.ne']
      constructor <;> intro h <;> nlinarith only [h,mul_pos pq pb,pa]
    rw [eq]; constructor
    · rintro (e|⟨i,hi,e⟩)
      · exact ⟨n,by omega,e⟩
      · exact ⟨i,by omega,e⟩
    · rintro ⟨i,hi,e⟩; by_cases h : i=n
      · left; simpa [h] using e
      · right; exact ⟨i,by omega,e⟩

private theorem gap (n : ℕ) (l h : ℕ → ℕ) (q : ℝ) :
    scan n l h q-scan n h l q=(1-q)^2*∑ i∈range n,((l i:ℝ)-h i)*(q^2)^i := by
  simp only [scan]
  rw [←mul_sub,←sum_sub_distrib,show (1-q)^2=(1-q)*(1-q) by ring,mul_assoc]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl; intro i _; ring

/-- **Each rational test costs precisely one extra swapped pair in a sharp alias construction.**
Take $m$ positive proper fractions, given by natural numerators and positive
denominators. There are two layouts with $m+1$ blocks, obtained by reversing
each adjacent pair of distinct positive integer costs. All costs of an
earlier block are smaller than both in a later block. For every real failure
rate strictly between zero and one their expected costs agree precisely at
the specified fractions. Conversely, for any $k$ blocks, agreement at $k$
distinct interior rates forces equality at every rate. The lower bound of
$m+1$ blocks therefore applies when the $m$ prescribed fractions are distinct.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan motivates table lookups. The exact menu and block bound concern a
pairwise-reversed scan with independent failures. -/
theorem prescribe (m : ℕ) (a b : ℕ → ℕ) (fractions : ∀ i < m, 0 < a i ∧ a i < b i) :
    (∃ l h : ℕ → ℕ,(∀ i≤m,0<l i ∧ 0<h i ∧ l i≠h i) ∧
      (∀ i j,i<j → j≤m → max (l i) (h i)<min (l j) (h j)) ∧ ∀ q∈Set.Ioo (0:ℝ) 1,
      (scan (m+1) l h q=scan (m+1) h l q ↔ ∃ i<m,q=(a i:ℝ)/b i)) ∧
      ∀ k : ℕ,0<k → ∀ l h : ℕ → ℕ,∀ t : Fin k → ℝ,Function.Injective t →
        (∀ i,t i∈Set.Ioo (0:ℝ) 1) → (∀ i,scan k l h (t i)=scan k h l (t i)) →
        ∀ q : ℝ,scan k l h q=scan k h l q := by
  classical
  constructor
  · let P := poly a b m
    let c := P.coeff
    have pos i (hi : i<m) : 0<a i ∧ 0<b i := ⟨(fractions i hi).1,(fractions i hi).1.trans
        (fractions i hi).2⟩
    obtain ⟨deg,live⟩ := coeffs a b m pos
    let W := 1+∑ i∈range (m+1),c i; let base := fun i ↦ 1+W*i
    let l := fun i ↦ base i+(if Even i then c i else 0)
    let h := fun i ↦ base i+(if Even i then 0 else c i)
    have sub i : (l i:ℝ)-h i=(-1:ℝ)^i*c i := by
      dsimp [l,h]
      by_cases e : Even i <;> simp [e,Odd.neg_one_pow,Nat.not_even_iff_odd.mp]
    refine ⟨l,h,?_,?_,?_⟩
    · intro i hi
      have c0 := live i hi
      change 0<c i at c0
      dsimp [l,h,base]
      split <;> simp_all <;> omega
    · intro i j ij jm
      have cw : c i<W := by
        have z := single_le_sum (s:=range (m+1)) (f:=c) (fun _ _ ↦ Nat.zero_le _)
            (mem_range.mpr (show i<m+1 by omega))
        dsimp [W]
        omega
      have sep : base i+c i<base j := by
        dsimp [base]
        nlinarith only [Nat.mul_le_mul_left W (show i+1≤j by omega),cw]
      dsimp [l,h]; split <;> split <;> omega
    · intro q pq
      have ev := eval_eq_sum_range' (p:=P.map (Nat.castRingHom ℝ)) (n:=m+1) (lt_of_le_of_lt
          (natDegree_map_le.trans deg) (Nat.lt_succ_self _)) (-q^2)
      simp only [eval_map,coeff_map] at ev
      have id : scan (m+1) l h q-scan (m+1) h l q=(1-q)^2*P.eval₂ (Nat.castRingHom ℝ) (-q^2) := by
        rw [gap,ev]
        congr 1
        apply sum_congr rfl
        intro i _
        rw [sub,show -(q^2)=(-1)*(q^2) by ring,mul_pow]
        dsimp [c]
        ring
      rw [←sub_eq_zero,id,mul_eq_zero]
      exact (or_iff_right (pow_ne_zero _ (sub_pos.mpr pq.2).ne')).trans (zeros _ _ _ _ pq.1 pos)
  · intro k pk l h t inj valid obs
    let P : ℝ[X] := ∑ i∈range k,C ((l i:ℝ)-h i)*X^i
    have degree : P.natDegree≤k-1 := by
      apply natDegree_sum_le_of_forall_le; intro i hi
      exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hi; omega)
    have id q : scan k l h q-scan k h l q=(1-q)^2*P.eval (q^2) := by simp [P,gap,eval_finsetSum]
    have distinct : Function.Injective (fun i ↦ (t i)^2) := by
      intro i j e; exact inj (by nlinarith only [e,(valid i).1,(valid j).1])
    have vanish i : P.eval ((t i)^2)=0 := by
      have h := (id (t i)).symm.trans (sub_eq_zero.mpr (obs i))
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (sub_pos.mpr (valid i).2).ne')
    have eq := P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero distinct vanish
      (by rw [Fintype.card_fin]; omega)
    intro q; exact sub_eq_zero.mp (by rw [id,eq,eval_zero,mul_zero])

end MathlibExt.Complexity.AdjacentLookupRationalAliasMenu
