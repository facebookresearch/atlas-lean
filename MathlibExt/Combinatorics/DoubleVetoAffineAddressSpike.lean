/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# The distinguished address after two vetoed evaluations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, pp. 64–65. Vadhan constructs pairwise-independent
affine maps. The two vetoes, conditional spike counts and reconstruction are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.DoubleVetoAffineAddressSpike
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Affine seeds reaching an output while avoiding two named evaluations.**
At query $z$ with output $y$, each slope $s$ has exactly one candidate intercept $y-sz$.
Count those slopes for which neither of the vetoed key-output events occurs; this counts
seeds without weighting any one affine function more heavily than another.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, pp. 64–65. Vadhan labels a hash by its slope and
intercept. The two-veto output histogram is defined here. -/
def survivors (a b u v z y : F) :=
  (univ.filter (fun s : F ↦ s*(a-z)+y≠u ∧ s*(b-z)+y≠v)).card

/-- **Two vetoes leave a single high cell on the affine line joining their values.**
Over a finite field veto one output at each of two different keys. At a third, distinct key
the extrapolated ordinate has one fewer surviving seed than the field size, and every
other ordinate has two fewer. The histograms at any two different additional keys identify
both veto values. No ordering of the surviving seeds needs to be observed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, pp. 64–65. Vadhan proves pairwise independence of
the affine family. The exact histogram after the exclusions and its two-probe inverse are proved
here. -/
theorem spike (a b : F) (ab : a ≠ b) :
    let line := fun u v z ↦ (u*(b-z)-v*(a-z))/(b-a)
    (∀ u v z y,z≠a → z≠b → survivors a b u v z y=
      if y=line u v z then Fintype.card F-1 else Fintype.card F-2) ∧
      ∀ u v U V z w,z≠a → z≠b → w≠a → w≠b → z≠w →
        ((survivors a b u v z=survivors a b U V z ∧ survivors a b u v w=survivors a b U V w) ↔
          u=U ∧ v=V) := by
  classical
  intro line
  have ba := sub_ne_zero.mpr (Ne.symm ab)
  have count (u v z y : F) (za : z≠a) (zb : z≠b) : survivors a b u v z y=
      if y=line u v z then Fintype.card F-1 else Fintype.card F-2 := by
    let A := (u-y)/(a-z); let B := (v-y)/(b-z)
    have az := sub_ne_zero.mpr (Ne.symm za); have bz := sub_ne_zero.mpr (Ne.symm zb)
    have bad (s m k : F) (nz : k≠0) : s*k+y=m ↔ s=(m-y)/k := by
      rw [eq_div_iff nz]; constructor <;> intro eq <;> linear_combination eq
    have setEq : univ.filter (fun s : F ↦ s*(a-z)+y≠u ∧ s*(b-z)+y≠v)=({A,B} : Finset F)ᶜ := by
      ext s; simp [bad _ _ _ az,bad _ _ _ bz,A,B]
    have coincide : A=B ↔ y=line u v z := by
      dsimp only [A,B,line]; rw [div_eq_div_iff az bz,eq_div_iff ba]
      constructor <;> intro eq <;> linear_combination -eq
    dsimp only [survivors]; rw [setEq,card_compl]; by_cases eq : A=B
    · simp [eq,coincide.mp eq]
    · have no : y≠line u v z := fun e ↦ eq (coincide.mpr e)
      rw [card_pair eq,ite_eq_right no]
  refine ⟨count,?_⟩
  intro u v U V z w za zb wa wb zw; constructor
  · rintro ⟨one,two⟩
    have twoLe : 2 ≤ Fintype.card F := by
      have h := card_le_univ ({a,b} : Finset F); rwa [card_pair ab] at h
    have peak k (ka : k≠a) (kb : k≠b) (same : survivors a b u v k=survivors a b U V k) :
        line u v k=line U V k := by
      have h := congrFun same (line u v k); rw [count _ _ _ _ ka kb,count _ _ _ _ ka kb] at h
      by_contra no; simp [no] at h; omega
    have x := peak z za zb one; have y := peak w wa wb two
    dsimp [line] at x y; field_simp [ba] at x y
    have slope : u-U=v-V := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr zw); linear_combination y-x
    have val : u=U := by
      apply sub_eq_zero.mp; apply mul_right_cancel₀ ba; linear_combination x-(a-z)*slope
    exact ⟨val,sub_eq_zero.mp (by rw [← slope,val,sub_self])⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

end MathlibExt.Combinatorics.DoubleVetoAffineAddressSpike
