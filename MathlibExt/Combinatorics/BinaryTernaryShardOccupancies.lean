/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-!
# Load recovery from distinct shard counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan describes collisions in static hashing. The joint
binary and ternary refinement observations and their inverse are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BinaryTernaryShardOccupancies
open Polynomial

/-- **Two occupancy polynomials for splitting every bucket into children.** The
load polynomial $P$ counts buckets by population and $N$ counts all buckets. At
bias $x$ the binary probabilities are $x,1-x$ and the ternary probabilities are
$x,x,1-2x$. Each resident chooses independently. Subtracting the respective empty
child expectations from the number of child slots gives these two observables.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan uses an address table. The expected occupied-child
polynomials for the two refinements are defined here. -/
noncomputable def curves (N : ℝ) (P : ℝ[X]) : ℝ[X] × ℝ[X] :=
  (C (2*N)-(P+P.comp (1-X)),C (3*N)-(C 2*P.comp (1-X)+P.comp (C 2*X)))

/-- **Binary and ternary occupancies jointly identify the whole load profile.** Assume
two load polynomials agree on the known bucket total at one. A common finite set
of biases larger than the maximum degree suffices to compare both curves. Agreement
of these expected counts at every supplied bias is equivalent to equality of load
polynomials, including the empty-bucket coefficient. Biases in the sampling model
are between zero and one half; the algebraic result does not need that restriction.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan considers static hashing into buckets. Recovery by
joint biased two-child and three-child splits is proved here. -/
theorem identify (P Q : ℝ[X]) (N : ℝ) (S : Finset ℝ) (same : P.eval 1 = Q.eval 1)
    (many : max P.natDegree Q.natDegree < S.card) :
    (∀ x∈S,(curves N P).1.eval x=(curves N Q).1.eval x ∧
      (curves N P).2.eval x=(curves N Q).2.eval x) ↔ P=Q := by
  classical
  let d := max P.natDegree Q.natDegree
  have da (F : ℝ[X]) (h : F.natDegree≤d) : (F.comp (1-X)).natDegree≤d := by
    have t : (1-X : ℝ[X]).natDegree≤1 := (natDegree_sub_le ..).trans (by simp)
    exact natDegree_comp_le.trans ((Nat.mul_le_mul h t).trans (by simp))
  have db (F : ℝ[X]) (h : F.natDegree≤d) : (F.comp (C 2*X)).natDegree≤d := by
    have t : (C 2*X : ℝ[X]).natDegree≤1 := (natDegree_C_mul_le ..).trans (by simp)
    exact natDegree_comp_le.trans ((Nat.mul_le_mul h t).trans (by simp))
  have bound (F : ℝ[X]) (h : F.natDegree≤d) :
      (curves N F).1.natDegree≤d ∧ (curves N F).2.natDegree≤d := by
    dsimp only [curves]; constructor
    · exact (natDegree_sub_le ..).trans (max_le (by simp only [natDegree_C,Nat.zero_le])
        ((natDegree_add_le ..).trans (max_le h (da F h))))
    · apply (natDegree_sub_le ..).trans; apply max_le (by simp only [natDegree_C,Nat.zero_le])
      apply (natDegree_add_le ..).trans
      exact max_le ((natDegree_C_mul_le ..).trans (da F h)) (db F h)
  constructor
  · intro obs; have eq (A B : ℝ[X]) (h : A.natDegree≤d) (k : B.natDegree≤d)
        (v : ∀ x∈S,A.eval x=B.eval x) : A=B := by
      apply eq_of_natDegree_lt_card_of_eval_eq A B (f := fun x : S ↦ (x:ℝ)) Subtype.val_injective
      · exact fun i ↦ v _ i.2
      · simpa only [Fintype.card_coe] using lt_of_le_of_lt (max_le h k) many
    have hp := bound P (le_max_left ..); have hq := bound Q (le_max_right ..)
    have a := eq _ _ hp.1 hq.1 (fun x hx ↦ (obs x hx).1)
    have b := eq _ _ hp.2 hq.2 (fun x hx ↦ (obs x hx).2)
    let D := P-Q
    have scale : D.comp (C 2*X)=C 2*D := by
      dsimp only [D]; rw [sub_comp]; dsimp only [curves] at a b; linear_combination C 2*a-b
    have deg : D.natDegree≤1 := by
      by_contra! lt; let k := D.natDegree; have coeff := congrArg (fun f : ℝ[X] ↦ f.coeff k) scale
      simp only [comp_C_mul_X_coeff,coeff_C_mul] at coeff
      have pos : (2:ℝ)^k>2 := by simpa using (pow_lt_pow_right₀ (by norm_num : 1<(2:ℝ)) lt)
      have nz : D.coeff k≠0 := by
        change D.leadingCoeff≠0; apply leadingCoeff_ne_zero.mpr; intro z; simp [z] at lt
      exact (mul_ne_zero nz (sub_ne_zero.mpr pos.ne')) (by linear_combination coeff)
    have c0 : D.coeff 0=0 := by
      have k := congrArg (fun f : ℝ[X] ↦ f.coeff 0) scale
      simp only [comp_C_mul_X_coeff,coeff_C_mul,pow_zero,mul_one] at k; linarith
    have rep := eq_X_add_C_of_natDegree_le_one deg
    rw [c0,C_0,add_zero] at rep
    have zero : D.eval 1=0 := by simpa only [D,eval_sub,sub_eq_zero] using same
    rw [rep] at zero; simp only [eval_mul,eval_C,eval_X,mul_one] at zero
    apply sub_eq_zero.mp; change D=0; simpa [zero] using rep
  · rintro rfl x _; exact ⟨rfl,rfl⟩

end MathlibExt.Combinatorics.BinaryTernaryShardOccupancies
