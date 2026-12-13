/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# All rivals of a word split across two mirror centers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14, p. 139. Vadhan evaluates a polynomial codeword. The reader here
measures squared reflected differences at two fixed real centers.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.EvenTwoMirrorFiber
open Polynomial

/-- **Squared contrast of two reflected polynomial symbols.**
The mirror with parameter $a$ compares the symbol at $x$ with the one at
$a-x$, so its geometric center is $a/2$. The reader keeps the square of
the difference. Equality of these polynomials means equality of the entire
channels, not just a match at a single address.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14, p. 139. Vadhan uses evaluation words. This reader combines two
reflected real evaluations before discarding the sign. -/
noncomputable def channel (p : ℝ[X]) (a : ℝ) := (p - p.comp (C a - X)) ^ 2

private theorem fixed (p : ℝ[X]) (a b : ℝ) (ne : a ≠ b)
    (ha : ∀ x, p.eval (a - x) = p.eval x) (hb : ∀ x, p.eval (b - x) = p.eval x) :
    p = C (p.eval 0) := by
  let d := b-a
  have nz : d ≠ 0 := sub_ne_zero.mpr ne.symm
  have shift (x : ℝ) : p.eval (x+d) = p.eval x := by
    rw [show x+d=b-(a-x) by dsimp [d]; ring, hb, ha]
  have equal (k : ℕ) : p.eval ((k:ℝ)*d) = p.eval 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, shift, ih]
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin (p.natDegree+1) ↦ (i.val:ℝ)*d)
  · intro i j h; exact Fin.ext (by exact_mod_cast mul_right_cancel₀ nz h)
  · intro i; simpa only [eval_C] using equal i
  · simp

private theorem align (a : ℝ) (p q : ℝ[X]) (h : channel q a = channel p a) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ x : ℝ,
      q.eval x - q.eval (a-x) = e * (p.eval x - p.eval (a-x)) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with pos|neg
  · refine ⟨1, Or.inl rfl, ?_⟩; intro x
    simpa using congrArg (Polynomial.eval x) pos
  · refine ⟨-1, Or.inr rfl, ?_⟩; intro x
    simpa using congrArg (Polynomial.eval x) neg

/-- **Every rival under two mirror channels is a constant plus independently signed components.**
Let $U,V$ be real polynomials fixed by reflection about $a/2,b/2$, respectively,
where the real parameters $a,b$ differ. If a real polynomial $Q$ has the same
squared reflected differences as $U+V$ at both mirrors, then it is a constant
plus $eU+fV$ for signs $e,f$ in $\{-1,1\}$. No decomposition of $Q$ is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14, p. 139. Vadhan evaluates polynomial messages at keys. The
classification here accounts for every rival of a split word under two unsigned reflection
readings. -/
theorem fiber (U V Q : ℝ[X]) (a b : ℝ) (ne : a ≠ b)
    (hu : U.comp (C a - X) = U) (hv : V.comp (C b - X) = V)
    (ha : channel Q a = channel (U + V) a) (hb : channel Q b = channel (U + V) b) :
    ∃ c e f : ℝ, (e = 1 ∨ e = -1) ∧ (f = 1 ∨ f = -1) ∧ Q = C c + C e * U + C f * V := by
  have u x : U.eval (a-x)=U.eval x := by simpa using congrArg (Polynomial.eval x) hu
  have v x : V.eval (b-x)=V.eval x := by simpa using congrArg (Polynomial.eval x) hv
  obtain ⟨f,sf,ef⟩ := align _ _ _ ha
  obtain ⟨e,se,ee⟩ := align _ _ _ hb
  let R := Q-C e*U-C f*V
  have eq := fixed R a b ne (by
    intro x; have s := ef x
    simp only [eval_add,u] at s; dsimp [R]; simp only [eval_sub,eval_mul,eval_C,u]
    linarith only [s]) (by
    intro x; have s := ee x
    simp only [eval_add,v] at s; dsimp [R]; simp only [eval_sub,eval_mul,eval_C,v]
    linarith only [s])
  refine ⟨R.eval 0,e,f,se,sf,?_⟩; linear_combination eq

end MathlibExt.InformationTheory.EvenTwoMirrorFiber
