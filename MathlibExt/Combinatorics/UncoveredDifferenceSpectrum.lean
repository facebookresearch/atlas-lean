/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

/-!
# Difference histograms from uncovered counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, Theorem 3.14 and its translate-cover argument, pp. 56–58. Vadhan covers a Boolean cube by
translations. The finite-group second-moment experiment and its inverse histogram are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.UncoveredDifferenceSpectrum
open Finset Polynomial
variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- **Uncovered count for a common complement.** Translate a footprint by each
of the given offsets. A point remains uncovered if subtracting every offset puts it in
the footprint complement $B$. With zero translations every point remains uncovered.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, Theorem 3.14 and its translate-cover argument, pp. 56–58. Vadhan takes unions of random
translates. This count records all missed points, rather than only whether the union is full. -/
def missed (B : Finset G) {t : ℕ} (s : Fin t → G) := #{x | ∀ j,x-s j ∈ B}

/-- **Difference counts of the uncovered footprint.** For each group displacement
count the positions that lie in the complement both originally and after the displacement.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, Theorem 3.14 and its translate-cover argument, pp. 56–58. Vadhan studies coverage by
translations on the Boolean cube. These ordered overlap counts are defined for finite additive
commutative groups. -/
def overlap (B : Finset G) (d : G) := #{z ∈ B | z+d ∈ B}

/-- **Inverse difference histogram from uncovered second moments.** On a finite
additive commutative group of size $N$, sum the squared uncovered count over all ordered
$t$-tuples of offsets. The sum equals $N$ times the sum of the $t$th powers of the
complement overlap counts. Two complements yield the same sums at every length zero
through $N$ exactly when their overlap histograms agree. Thus these finitely many
experiments determine the multiset of overlap counts, without claiming to identify
which displacement has each count or which original footprint was used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, Theorem 3.14 and its translate-cover argument, pp. 56–58. Vadhan uses random translates to
cover a cube. The second-moment identity and finite histogram inversion are proved here. -/
theorem identify (B C : Finset G) :
    let N := Fintype.card G; let M := fun (S : Finset G) t ↦ ∑ s : Fin t → G,(missed S s)^2
    (∀ S t,M S t=N*(∑ d,(overlap S d)^t)) ∧
      ((∀ t≤N,M B t=M C t) ↔ ∀ k : ℕ,#{d | overlap B d=k}=#{d | overlap C d=k}) := by
  classical
  intro N M
  have formula (S : Finset G) t : M S t=N*(∑ d,(overlap S d)^t) := by
    let f := fun (x u : G) ↦ if x-u ∈ S then (1:ℕ) else 0
    let hit := fun (x : G) (s : Fin t → G) ↦ ∏ j,f x (s j)
    have obs s : missed S s=∑ x,hit x s := by
      dsimp [missed]; rw [card_filter]; apply sum_congr rfl; intro x _
      dsimp [hit]; split_ifs with ok
      · symm; apply prod_eq_one; intro j _; exact ite_eq_left (ok j)
      · obtain ⟨j,neg⟩ := not_forall.mp ok; symm; exact prod_eq_zero (mem_univ j) (ite_eq_right neg)
    have one x y : (∑ u,f x u*f y u)=overlap S (y-x) := by
      let e : G ≃ G := ⟨fun u ↦ x-u,fun u ↦ x-u,fun u ↦ by dsimp; abel,fun u ↦ by dsimp; abel⟩
      rw [← Equiv.sum_comp e]; dsimp [e,f,overlap]; rw [card_filter]
      have p u : (if x-(x-u) ∈ S then (1:ℕ) else 0)*(if y-(x-u) ∈ S then 1 else 0)=
          if u ∈ S then (if u+(y-x) ∈ S then 1 else 0) else 0 := by
        rw [show x-(x-u)=u by abel,show y-(x-u)=u+(y-x) by abel]; split_ifs <;> rfl
      simp_rw [p,← sum_filter]; simp
    have both x y : (∑ s : Fin t → G,hit x s*hit y s)=(overlap S (y-x))^t := by
      dsimp [hit]; simp_rw [← prod_mul_distrib]
      rw [← Fintype.prod_sum (fun _ : Fin t ↦ fun u ↦ f x u*f y u)]
      simp [one]
    have per s : (missed S s)^2=∑ x,∑ y,hit x s*hit y s := by rw [obs,sq,sum_mul]; simp_rw [mul_sum]
    dsimp only [M]; simp_rw [per]; rw [sum_comm]
    apply Eq.trans (sum_congr rfl (fun x _ ↦ sum_comm))
    simp_rw [both]; have shift x : (∑ y,(overlap S (y-x))^t)=∑ z,(overlap S z)^t := by
      exact Equiv.sum_comp (Equiv.subRight x) (fun z ↦ (overlap S z)^t)
    simp [shift,N]
  let cap := range (N+1)
  have bounded (S : Finset G) x : overlap S x ∈ cap := mem_range.mpr (by
    have le := (card_filter_le S (fun z ↦ z+x ∈ S)).trans (card_le_univ S)
    change overlap S x≤N at le; omega)
  have group (S : Finset G) (f : ℕ → ℕ) :
      (∑ x,f (overlap S x))=∑ j ∈ cap,#{x | overlap S x=j}*f j := by
    have pt x : f (overlap S x)=∑ j ∈ cap,if overlap S x=j then f j else 0 := by simp [bounded S x]
    rw [sum_congr rfl (fun x _ ↦ pt x),sum_comm]; apply sum_congr rfl; intro j _
    rw [← sum_filter]; simp
  refine ⟨formula,⟨?_,?_⟩⟩
  · intro same k; by_cases hk : k ∈ cap
    · let Q : ℚ[X] := ∏ j ∈ cap.erase k,(X-Polynomial.C (j:ℚ))
      have deg : Q.natDegree<N+1 := by
        dsimp [Q]; rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
        simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,card_erase_of_mem hk]
        dsimp [cap]; simp
      have val j (hj : j ∈ cap) : Q.eval (j:ℚ)=if j=k then Q.eval (k:ℚ) else 0 := by
        by_cases eq : j=k; · simp [eq]
        rw [ite_eq_right eq]; dsimp [Q]; rw [eval_prod]
        exact prod_eq_zero (mem_erase.mpr ⟨eq,hj⟩) (by simp)
      have nz : Q.eval (k:ℚ)≠0 := by
        dsimp [Q]; rw [eval_prod]; apply prod_ne_zero_iff.mpr; intro j hj
        have ne := (mem_erase.mp hj).1
        simp [sub_ne_zero.mpr (show (k:ℚ)≠j by exact_mod_cast ne.symm)]
      have evalSum (S : Finset G) :
          (∑ x,Q.eval (overlap S x:ℚ))=(#{x | overlap S x=k}:ℕ)*Q.eval (k:ℚ) := by
        simp_rw [val _ (bounded S _),← sum_filter]; simp
      have mom j (hj : j ∈ cap) : (∑ x,(overlap B x:ℚ)^j)=∑ x,(overlap C x:ℚ)^j := by
        have eq := same j (by have := mem_range.mp hj; omega); rw [formula,formula] at eq
        exact_mod_cast Nat.eq_of_mul_eq_mul_left (Fintype.card_pos : 0<N) eq
      have evalEq : (∑ x,Q.eval (overlap B x:ℚ))=∑ x,Q.eval (overlap C x:ℚ) := by
        simp_rw [eval_eq_sum_range' deg]; rw [sum_comm,sum_comm (s := univ) (t := range (N+1))]
        apply sum_congr rfl; intro j hj; simp_rw [← mul_sum,mom j hj]
      rw [evalSum,evalSum] at evalEq; exact_mod_cast (mul_right_cancel₀ nz evalEq)
    · have empty (S : Finset G) : univ.filter (fun d ↦ overlap S d=k)=∅ :=
        filter_false_of_mem (fun x _ eq ↦ hk (eq ▸ bounded S x))
      rw [empty,empty]
  · intro hist t _; rw [formula,formula,group B (·^t),group C (·^t)]; simp_rw [hist]

end MathlibExt.Combinatorics.UncoveredDifferenceSpectrum
