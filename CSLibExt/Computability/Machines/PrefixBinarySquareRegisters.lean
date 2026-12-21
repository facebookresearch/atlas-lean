/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # A digit-register recurrence for binary squaring -/

@[expose] public section
namespace PrefixSquare

/-- **Interpret a register of binary digits in low-first order.**
High zero padding is allowed. The empty register represents zero; inserting a low zero
therefore implements doubling even for an empty register.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 2(f), p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This representation
supplies the arithmetic semantics for the squaring routine. -/
def value : List Bool → Nat
  | [] => 0
  | b::s => b.toNat+2*value s

/-- **Carry addition of equal-width binary digit registers.**
The input carry is a bit. Run through the first list and read missing positions of the
second as zero. Discard carry above the supplied width. The exactness proof below uses
equal-width inputs and proves separately that the particular square result fits.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.5.2 "Binary Addition", pp. 8–9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, gives a Turing
machine that adds two binary numbers of the same length bit by bit with a carry. Unlike that
machine, `add` keeps only as many output bits as its first argument has and drops the final
carry. -/
def add : List Bool → List Bool → Bool → List Bool
  | [],_,_ => []
  | b::x,y,c =>
    let t := b.toNat+(y.headD false).toNat+c.toNat
    decide (t%2=1)::add x y.tail (decide (2≤t))

private theorem addSpec (x y : List Bool) (c : Bool) (h : x.length = y.length) :
    (add x y c).length=x.length ∧ ∃ d : Bool,
    value (add x y c)+2^x.length*d.toNat=value x+value y+c.toNat := by
  induction x generalizing y c with
  | nil =>
    have e : y=[] := List.length_eq_zero_iff.mp h.symm; subst y; exact ⟨rfl,c,by simp [add,value]⟩
  | cons b x ih => cases y with
    | nil => simp at h
    | cons a y =>
      have len : x.length = y.length := by simpa using h
      let carry := decide (2 ≤ b.toNat+a.toNat+c.toNat)
      obtain ⟨l,d,v⟩ := ih y carry len
      refine ⟨by simpa [add,carry] using l,d,?_⟩
      cases b <;> cases a <;> cases c <;> cases d <;>
        simp [add,value,pow_succ,carry] at v ⊢ <;> omega

/-- **Update the prefix and its square after reading the next high-to-low input bit.**
The low-first prefix register grows by one cell and the square register by two. Appending
one to a prefix of value $x$ uses $(2x+1)^2=4x^2+4x+1$: the second summand comes from the
old prefix, not from squaring or multiplying large numbers as a primitive. Appending zero
just shifts the square. High padding is retained to keep the widths fixed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 2(f), p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text requests a
standard machine; this digit routine is its arithmetic part, not a formalization of head
movement on one tape. -/
def push (r : List Bool × List Bool) (b : Bool) : List Bool × List Bool :=
  let x := r.1; let y := r.2; let base := false::false::y
  let cross := true::false::(x++List.replicate (y.length-x.length) false)
  (b::x,if b then add base cross false else base)

private theorem fits (s : List Bool) : value s < 2^s.length := by
  induction s with | nil => decide | cons b s ih => cases b <;> simp [value,pow_succ] <;> omega
private theorem padded (s : List Bool) (n : Nat) : value (s++List.replicate n false)=value s := by
  induction s with
  | nil => induction n with | zero => rfl | succ n ih => simpa [List.replicate_succ,value] using ih
  | cons b s ih => simp [value,ih]

/-- **After every input prefix, the second register contains its exact square.**
Starting from two empty registers, consume any list of bits from most to least significant.
The first output is the reversed input and represents its usual binary value. The second
has exactly twice its length in bits and represents its square, with no discarded nonzero
carry, including on inputs with leading zeros and on the empty input.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 2(f), p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks
for a standard Turing machine computing $\langle n\rangle_2\mapsto\langle n^2\rangle_2$; this
theorem concerns the register update `push`, not a Turing machine. The prefix invariant and the
fixed-width bound are proved here. -/
theorem square (w : List Bool) :
    let r := w.foldl push ([],[])
    r.1=w.reverse ∧ r.2.length=2*w.length ∧ value r.2=(value w.reverse)^2 := by
  have invariant (s x y : List Bool) (len : y.length=2*x.length) (ok : value y=(value x)^2) :
      let r := s.foldl push (x,y)
      r.1=s.reverse++x ∧ r.2.length=2*r.1.length ∧ value r.2=(value r.1)^2 := by
    induction s generalizing x y with
    | nil => exact ⟨rfl,len,ok⟩
    | cons b s ih =>
      have next : (push (x,y) b).2.length=2*(b::x).length ∧
          value (push (x,y) b).2=(value (b::x))^2 := by
        cases b with
        | false => simp [push,value,len,ok]; constructor <;> ring
        | true =>
          let base := false::false::y
          let cross := true::false::(x++List.replicate (y.length-x.length) false)
          have eq : base.length=cross.length := by simp [base,cross,len]; omega
          obtain ⟨hl,d,hd⟩ := addSpec base cross false eq
          have cnt : base.length=2*(x.length+1) := by simp [base,len]; omega
          have mag := fits (true::x)
          have small : (value (true::x))^2 < 2^base.length := by
            rw [cnt, Nat.mul_comm 2 _,pow_mul]; exact Nat.pow_lt_pow_left mag (by decide)
          have val : value base+value cross+false.toNat=(value (true::x))^2 := by
            simp [base,cross,value,padded,ok]; ring
          rw [val] at hd; cases d <;> simp at hd
          all_goals exact ⟨by simpa [push,base,cross,cnt] using hl,
            by change value (add base cross false)=_; omega⟩
      have go := ih (b::x) (push (x,y) b).2 next.1 next.2
      simpa [List.reverse_cons,List.append_assoc,push] using go
  obtain ⟨h,l,v⟩ := invariant w [] [] rfl rfl
  simp only [List.append_nil] at h; exact ⟨h,by simpa [h] using l,by simpa [h] using v⟩

end PrefixSquare
