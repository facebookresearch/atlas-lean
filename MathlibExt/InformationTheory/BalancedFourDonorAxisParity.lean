/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic

/-!
# Pair projections of balanced binary donor words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan measures relative Hamming distance via disagreement at a
coordinate. The four-donor balanced projection model and orbit classification are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.BalancedFourDonorAxisParity

/-- **A balanced binary column on four donors in a named split coordinate system.**
Index the donors by bit pairs. The three axes read the first bit, the second bit,
or their parity. Complementing any axis gives the opposite column. These six
columns exhaust the choices having two positive donors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan measures relative Hamming distance by coordinate
disagreement. This four-donor parametrization of balanced columns is used here. -/
def bit (a : Fin 3) (s : Bool) (r : Bool × Bool) :=
  (if a=0 then r.1 else if a=1 then r.2 else r.1 ^^ r.2) ^^ s

/-- **Disagreements in a two-site projection, counted across the four donors.**
This integer is four times the fraction of donors whose bits at the two sites
are unequal. The observations do not supply donor names.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan normalizes Hamming distance by the number of coordinates.
The four-row projection count for two sites is defined here. -/
def pairCount (a b : Fin 3) (s t : Bool) : ℕ :=
  [(false,false),(false,true),(true,false),(true,true)].countP (fun r ↦ bit a s r != bit b t r)

private theorem count_eq (a b : Fin 3) (s t : Bool) :
    pairCount a b s t = if a=b then (if s=t then 0 else 4) else 2 := by
  fin_cases a <;> fin_cases b <;> cases s <;> cases t <;> decide

private theorem transfer (a : Fin 3) (s d e : Bool) (r : Bool × Bool) :
    bit a (s ^^ (if a=0 then d else if a=1 then e else d ^^ e)) r =
      bit a s (r.1 ^^ d,r.2 ^^ e) := by
  obtain ⟨x,y⟩ := r; fin_cases a <;> cases s <;> cases d <;> cases e <;>
    cases x <;> cases y <;> decide

private theorem parity (s t u : Bool) (r : Bool × Bool) :
    ((bit 0 s r ^^ bit 1 t r) ^^ bit 2 u r) = ((s ^^ t) ^^ u) := by
  obtain ⟨x,y⟩ := r; cases x <;> cases y <;> cases s <;> cases t <;> cases u <;> decide

/-- **One cross-axis parity resolves the entire row ambiguity of balanced pair reports.**
Fix one named anchor for each axis, with the same axis convention in both fits.
The full pair table fixes every column axis. Relative to those axes the only
freedom is one common complement per axis. Under equal pair data, a single global
permutation of the four donors relates the fits exactly when the anchor triple
parities agree. In particular an odd number of axis flips changes the row orbit
without changing any pair reading.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan compares binary words by their disagreements. The anchored
pair-table fiber and the third-order test for a global donor relabeling are derived here. -/
theorem classify {I : Type*} (a b : I → Fin 3) (s t : I → Bool) (o : Fin 3 → I)
    (anchors : ∀ k, a (o k) = k ∧ b (o k) = k) :
    let reads := ∀ i j,pairCount (a i) (a j) (s i) (s j)=pairCount (b i) (b j) (t i) (t j)
    let delta := fun k ↦ s (o k) ^^ t (o k)
    let stamp := fun v : I → Bool ↦ (v (o 0) ^^ v (o 1)) ^^ v (o 2)
    (reads ↔ a=b ∧ ∀ i,t i=(s i ^^ delta (a i))) ∧
      (reads → ((∃ p : Equiv.Perm (Bool × Bool),∀ i r,bit (b i) (t i) r=bit (a i) (s i) (p r)) ↔
        stamp s=stamp t)) := by
  intro reads delta stamp
  have eqv : reads ↔ a=b ∧ ∀ i,t i=(s i ^^ delta (a i)) := by
    constructor
    · intro same
      have axis i : a i=b i := by
        have e := same i (o (a i)); rw [count_eq,count_eq,(anchors _).1,(anchors _).2] at e
        by_contra ne; simp only [Ne.symm ne,ite_false,ite_true] at e; split at e <;> contradiction
      refine ⟨funext axis,?_⟩; intro i
      have e := same i (o (a i)); rw [count_eq,count_eq,(anchors _).1,(anchors _).2,←axis i] at e
      have lift : ∀ x y X Y : Bool,
          (if x=y then 0 else 4:ℕ)=(if X=Y then 0 else 4) → X=(x ^^ (y ^^ Y)) := by decide
      exact lift _ _ _ _ (by simpa only [ite_true] using e)
    · rintro ⟨rfl,h⟩ i j; rw [count_eq,count_eq,h i,h j]; by_cases ax : a i=a j
      · simp only [ax,ite_true]; cases s i <;> cases s j <;> cases delta (a j) <;> decide
      · simp only [ax,ite_false]
  refine ⟨eqv,?_⟩; intro same; obtain ⟨rfl,flip⟩ := eqv.mp same; constructor
  · rintro ⟨p,h⟩; let r := (false,false); have e k := h (o k) r
    simp only [(anchors _).1] at e; dsimp only [stamp]
    calc _ = ((bit 0 (s (o 0)) (p r) ^^ bit 1 (s (o 1)) (p r)) ^^ bit 2 (s (o 2)) (p r)) :=
                (parity _ _ _ _).symm
         _ = _ := by rw [←e 0,←e 1,←e 2]; exact parity _ _ _ _
  · intro eq
    have rule : ∀ s t u S T U : Bool,((s ^^ t) ^^ u)=((S ^^ T) ^^ U) →
        (u ^^ U)=((s ^^ S) ^^ (t ^^ T)) := by decide
    have even : delta 2=(delta 0 ^^ delta 1) := rule _ _ _ _ _ _ eq
    let move := fun r : Bool × Bool ↦ (r.1 ^^ delta 0,r.2 ^^ delta 1)
    have invol : Function.Involutive move := by
      rintro ⟨x,y⟩; cases x <;> cases y <;> simp only [move] <;>
        cases delta 0 <;> cases delta 1 <;> decide
    refine ⟨⟨move,move,invol,invol⟩,?_⟩; intro i r; rw [flip i]
    have select k : delta k=
        (if k=0 then delta 0 else if k=1 then delta 1 else delta 0 ^^ delta 1) := by
      fin_cases k <;> simp [even]
    rw [select (a i)]; exact transfer _ _ _ _ _

end MathlibExt.InformationTheory.BalancedFourDonorAxisParity
