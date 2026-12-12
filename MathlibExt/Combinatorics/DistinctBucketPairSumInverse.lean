/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic

/-!
# Distinct-bucket pair-sum observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing, p. 67. Vadhan stores keys in a hash directory. The aggregated pair-load
experiment and recovery obstruction are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.DistinctBucketPairSumInverse
open Polynomial

/-- **Pair-sum inventory of different bucket labels.** A coefficient of the input
polynomial counts the buckets of that load. Squaring includes all ordered pairs and
substitution of the squared indeterminate counts each same-label pair once. The
difference therefore records sums of loads over ordered pairs of distinct labels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing, p. 67. Vadhan uses a static directory of buckets. This aggregate load
measurement is defined here. -/
noncomputable def deck (p : ℚ[X]) := p^2-p.comp (X^2)

/-- **A non-power-of-two directory size separates pair-sum inventories.** Consider two
rational load polynomials with the same value $n$ at one, an integer bucket count.
Outside power-of-two sizes, equal distinct-pair decks force equal coefficients even for
signed entries. At size four the directories with loads $0,2,2,2$ and $1,1,1,3$ give
identical pair sums. Empty loads and repeated load values are permitted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing, p. 67. Vadhan analyzes directory collisions. The pair-sum recovery
theorem and the four-bucket ambiguity are proved here. -/
theorem reconstruct (p q : ℚ[X]) (n : ℕ) (sz : p.eval 1 = n) (tz : q.eval 1 = n) :
    (deck p=deck q → p=q ∨ ∃ k : ℕ, n=2^k) ∧
    (let A : ℚ[X] := 1+3*X^2; let B : ℚ[X] := 3*X+X^3
     A.eval 1=4 ∧ B.eval 1=4 ∧ A≠B ∧ deck A=deck B) := by
  constructor
  · intro obs; by_cases same : p=q
    · exact Or.inl same
    right; let H := p-q; have hn : H≠0 := sub_ne_zero.mpr same
    let r := rootMultiplicity 1 H; let R := H /ₘ (X-C 1)^r
    have fac : (X-1)^r*R=H := by
      simpa only [R,r,C_1] using pow_mul_divByMonic_rootMultiplicity_eq H 1
    have rn : R.eval 1 ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero 1 hn
    have id : H*(p+q)=H.comp (X^2) := by
      dsimp only [H]; rw [sub_comp]; dsimp only [deck] at obs; linear_combination obs
    have h := congrArg (fun A : ℚ[X] ↦ A.comp (X^2)) fac
    simp only [mul_comp,pow_comp,sub_comp,X_comp,one_comp] at h
    rw [← h,← fac,show (X : ℚ[X])^2-1=(X-1)*(X+1) by ring,mul_pow] at id
    have cancel : R*(p+q)=(X+1)^r*R.comp (X^2) := by
      apply mul_left_cancel₀ (pow_ne_zero r (by simpa using (X_sub_C_ne_zero (1:ℚ))))
      linear_combination id
    have e := congrArg (Polynomial.eval 1) cancel
    simp only [eval_add,eval_mul,eval_X,eval_one,eval_pow,eval_comp,one_pow,sz,tz] at e
    have factor : (n:ℚ)+(n:ℚ)=2^r := by apply mul_left_cancel₀ rn; linear_combination e
    cases rr : r with
    | zero => rw [rr,pow_zero] at factor; norm_cast at factor; omega
    | succ k =>
      refine ⟨k,?_⟩; rw [rr,pow_succ] at factor
      exact_mod_cast (show (n:ℚ)=2^k by linarith)
  · dsimp only; refine ⟨by norm_num,by norm_num,?_,?_⟩
    · intro e; have h := congrArg (Polynomial.eval 0) e; norm_num at h
    · simp only [deck,add_comp,one_comp,mul_comp,ofNat_comp,pow_comp,X_comp]; ring

end MathlibExt.Combinatorics.DistinctBucketPairSumInverse
