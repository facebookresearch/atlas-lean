/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Controlled phase factors in one Fourier recursion stage -/

@[expose] public section
namespace TwiddleBits

/-- **Accumulate conditional phase factors from low to high binary digits.**
Starting with a multiplier $z$, use it only if both the control and the current digit are
one, then square it for the next bit. The empty digit list has unit multiplier. No assumption
on $z$ is needed for the algebra; in the Fourier stage it is a complex unit root.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §20.7.1, proof of Lemma 20.20, pp. 424–425,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the bitwise diagonal
transformation in the Fourier algorithm. -/
def factor (control : Bool) : ℂ → List Bool → ℂ
  | _,[] => 1
  | z,b::bs => (if control && b then z else 1)*factor control (z*z) bs

private def value : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat+2*value bs
private theorem phase (ctl : Bool) (z : ℂ) (s : List Bool) :
    factor ctl z s = if ctl then z^value s else 1 := by
  induction s generalizing z with
  | nil => cases ctl <;> simp [factor,value]
  | cons b s ih => cases ctl <;> cases b <;> simp [factor,value,ih,pow_add,pow_mul,pow_two]

/-- **One normalized butterfly on the two parity branches.**
For arbitrary complex amplitudes on the two low-bit branches, apply the conditional phase
then mix the two branches by the Hadamard map. A false result bit selects their sum, a true
result bit their difference. Both are divided by the square root of two.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §20.7.1, proof of Lemma 20.20, pp. 424–425,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This describes just the
controlled-phase and Hadamard portion of the recursion. -/
noncomputable def stage (z : ℂ) (s : List Bool) (even odd : ℂ) (high : Bool) : ℂ :=
  let u := factor false z s * even
  let v := factor true z s * odd
  (u + if high then -v else v) / (Real.sqrt 2 : ℂ)

/-- **Repeated squaring gives the Fourier phase indexed by the whole register.**
For a low-first address, the composed phase equals $z^x$ on the controlled branch and one
on the other branch. Thus the butterfly produces the claimed sum and difference at every
address. A recursive layout on $m$ qubits has exactly $m(m-1)/2$ controlled digit slots,
counting one such slot per lower-register bit at each stage and not counting Hadamards.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §20.7.1, proof of Lemma 20.20, pp. 424–425,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives the phase
decomposition; the triangular count is for this layout. -/
theorem butterfly (z : ℂ) (s : List Bool) (a b : ℂ) (high : Bool) (m : Nat) :
    let x := s.foldr (fun u n => u.toNat+2*n) 0
    factor false z s = 1 ∧ factor true z s = z^x ∧
    stage z s a b high = (a + if high then -(z^x*b) else z^x*b)/(Real.sqrt 2 : ℂ) ∧
    2*((List.range m).sum) = m*(m-1) := by
  intro x; have v (w : List Bool) : w.foldr (fun u n => u.toNat+2*n) 0 = value w := by
    induction w with | nil => rfl | cons b w ih => simp [value,ih]
  have eq : x = value s := v s
  refine ⟨by simp [phase],by simp [eq,phase],by simp [eq,stage,phase],?_⟩
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ,List.sum_append]; simp only [List.sum_singleton,Nat.add_sub_cancel]
    cases m with | zero => rfl | succ m => simp at ih ⊢; nlinarith

end TwiddleBits
