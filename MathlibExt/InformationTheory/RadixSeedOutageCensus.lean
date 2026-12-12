/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Witness-mask census under nonuniform seed failures

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Definition 6.19, p. 182. Vadhan measures disperser output support. The calibrated
seed-outage experiment and bounded-multiplicity reconstruction are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.RadixSeedOutageCensus

/-- **Exponent code of the seed columns witnessing an output.** The first mask bit
belongs to the lowest-weight column. All masks in the experiment have the same width.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Definition 6.19, p. 182. Vadhan defines dispersers by their output support. Coding the
witness columns of a label as an exponent is part of the outage experiment defined here. -/
def code : List Bool → ℕ
  | [] => 0
  | b::s => b.toNat+2*code s

/-- **Loss probability of a witness mask under independent calibrated outages.** The
first column fails with probability $p$, the next with its square, and the remaining
rates continue squaring. A label is lost if every column witnessing it is lost.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Definition 6.19, p. 182. Vadhan measures output support. This nonuniform column-outage
probability is defined here. -/
def lost (p : ℚ) : List Bool → ℚ
  | [] => 1
  | b::s => (if b then p else 1)*lost (p*p) s

/-- **Missing-output readout from the exponent histogram.** In order from exponent
zero upward, each integer entry counts labels with that witness code. Sum their loss
probabilities when the first outage rate is the reciprocal of the positive radix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Definition 6.19, p. 182. Vadhan counts the outputs in a disperser support. The calibrated
expected loss from a histogram is defined here. -/
def reading (B : ℕ) : List ℕ → ℚ
  | [] => 0
  | n::L => n+reading B L/(B:ℚ)

/-- **One readout distinguishes bounded witness multiplicities.** Equal-width masks
have distinct exponent codes, and each loss probability is the corresponding power
of the first rate. At an integer radix at least two, fixed-length histograms with
all multiplicities strictly smaller than the radix are determined by the single
readout. Allowing multiplicity equal to the radix admits distinct length-four
histograms with the same label count and the same readout.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Definition 6.19, p. 182. Vadhan measures support rather than the outage experiment. Its
exact radix identification criterion and the boundary ambiguity are proved here. -/
theorem census (B : ℕ) (big : 2 ≤ B) :
    (∀ p s,lost p s=p^(code s)) ∧ (∀ s t : List Bool,s.length=t.length → code s=code t → s=t) ∧
    (∀ L M : List ℕ,L.length=M.length → (∀ n∈L,n<B) → (∀ n∈M,n<B) →
      (reading B L=reading B M ↔ L=M)) ∧
    (let L := [1,0,0,B]; let M := [0,B,1,0]
     L≠M ∧ L.sum=M.sum ∧ reading B L=reading B M) := by
  have prob (p : ℚ) (s : List Bool) : lost p s=p^(code s) := by
    induction s generalizing p with
    | nil => simp [lost,code]
    | cons b s ih => cases b <;> simp [lost,code,ih,pow_add,pow_mul,pow_two]
  have key (s t : List Bool) (len : s.length=t.length) (eq : code s=code t) : s=t := by
    induction s generalizing t with
    | nil => simpa using len.symm
    | cons b s ih =>
      cases t with
      | nil => simp at len
      | cons c t =>
        simp only [code] at eq
        have tail : code s=code t := by cases b <;> cases c <;> simp_all <;> omega
        have head : b=c := by cases b <;> cases c <;> simp_all
        exact List.cons.injEq .. |>.mpr ⟨head,ih _ (by simpa using len) tail⟩
  have pos : 0<(B:ℚ) := by exact_mod_cast (show 0<B by omega)
  have bounds (L : List ℕ) (ok : ∀ n∈L,n<B) : 0≤reading B L ∧ reading B L<B := by
    induction L with
    | nil => simp [reading,pos]
    | cons n L ih =>
      obtain ⟨h,k⟩ := ih (fun i hi ↦ ok _ (by simp [hi])); have nt := ok n (by simp)
      have nB : (n:ℚ)+1≤B := by exact_mod_cast nt
      have small := (div_lt_one pos).mpr k; dsimp [reading]; constructor
      · exact add_nonneg (by positivity) (div_nonneg h pos.le)
      · linarith
  refine ⟨prob,key,?_,?_⟩
  · intro L M len ok good; constructor
    · intro eq; induction L generalizing M with
      | nil => simpa using len.symm
      | cons n L ih =>
        cases M with
        | nil => simp at len
        | cons m M =>
          have x := bounds L (fun i hi ↦ ok _ (by simp [hi]))
          have y := bounds M (fun i hi ↦ good _ (by simp [hi]))
          have xl := div_nonneg x.1 pos.le; have yl := div_nonneg y.1 pos.le
          have xh := (div_lt_one pos).mpr x.2; have yh := (div_lt_one pos).mpr y.2
          simp only [reading] at eq; have nm : n=m := by
            rcases lt_trichotomy n m with h|h|h
            · have h' : (n:ℚ)+1≤m := by exact_mod_cast h
              linarith
            · exact h
            · have h' : (m:ℚ)+1≤n := by exact_mod_cast h
              linarith
          subst m; have h := add_left_cancel eq
          congr 1; apply ih M (by simpa using len) (fun i hi ↦ ok _ (by simp [hi]))
            (fun i hi ↦ good _ (by simp [hi]))
          exact (div_left_inj₀ pos.ne').mp h
    · rintro rfl; rfl
  · dsimp only; refine ⟨by simp,by simp [Nat.add_comm],?_⟩; simp [reading]; field_simp

end MathlibExt.InformationTheory.RadixSeedOutageCensus
