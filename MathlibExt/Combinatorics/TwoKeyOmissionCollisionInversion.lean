/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Recovering collisions from leave-two-key totals

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pair collisions in a hash table, pp. 66–67; §6.2.1, collision probabilities, pp. 179–181.
Vadhan uses pair collisions in hashing and extraction. Inversion from aggregate omission
measurements for a nonregular table is proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.TwoKeyOmissionCollisionInversion
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Ordered collision weight after omitting two keys.** Sum all remaining ordered
pair weights. The diagonal is reserved for bookkeeping and is set to zero even though
removing just one key could also be observed in a different protocol.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pair collisions in a hash table, pp. 66–67; §6.2.1, collision probabilities, pp. 179–181.
Vadhan counts collisions of distinct keys. This audit reveals the aggregate only after a pair of
omitted keys is specified. -/
noncomputable def omitTwo (w : I → I → ℝ) (a b : I) :=
  if a=b then 0 else let S := (univ.erase a).erase b; ∑ i ∈ S,∑ j ∈ S,w i j

/-- **Leave-two-key totals determine all pair weights.** For at least four keys let
the collision-weight table be symmetric with zero diagonal. The sum of all reported totals
determines its total weight, row sums of the reports determine the original degrees, and each
individual report then yields its omitted pair weight. This recovers also an average over
random hash functions without any regularity assumption on bucket sizes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pair collisions in a hash table, pp. 66–67; §6.2.1, collision probabilities, pp. 179–181.
Vadhan counts collisions in hashing and in the leftover hash analysis. The three-stage inverse
for omission totals is proved here. -/
theorem recover (w : I → I → ℝ) (symm : ∀ i j, w i j = w j i) (diag : ∀ i, w i i = 0)
    (size : 4 ≤ Fintype.card I) :
    let n : ℝ := Fintype.card I; let g := omitTwo w; let row := fun i ↦ ∑ j,g i j
    let total := (∑ i,row i)/((n-2)*(n-3)); let deg := fun i ↦ (total-row i/(n-3))/2
    total=(∑ i,∑ j,w i j) ∧ (∀ i,deg i=∑ j,w i j) ∧
      ∀ i j,i≠j → w i j=(g i j-total+2*deg i+2*deg j)/2 := by
  classical
  intro n g row total deg; let d := fun i ↦ ∑ j,w i j; let T := ∑ i,d i
  have eqsum (f : I → ℝ) (a b : I) (ne : a≠b) :
      (∑ i ∈ (univ.erase a).erase b,f i)=(∑ i,f i)-f a-f b := by
    have ha := sum_erase_add univ (f) (mem_univ a)
    have hb := sum_erase_add (univ.erase a) f (mem_erase.mpr ⟨ne.symm,mem_univ b⟩); linarith
  have single a b (ne : a≠b) : g a b=T-2*d a-2*d b+2*w a b := by
    dsimp only [g,omitTwo]; rw [ite_eq_right ne]; simp_rw [eqsum (w _) a b ne,sum_sub_distrib]
    rw [eqsum d a b ne,eqsum (fun i ↦ w i a) a b ne,eqsum (fun i ↦ w i b) a b ne]
    have column j : (∑ i,w i j)=d j := sum_congr rfl (fun i _ ↦ symm i j)
    rw [column,column,diag,diag,symm b a]; dsimp only [T]; ring
  have sums i : row i=(n-3)*(T-2*d i) := by
    have diagonal : g i i=0 := by simp [g,omitTwo]
    have trimmed := sum_erase_add univ (g i) (mem_univ i)
    have rest : (∑ j ∈ univ.erase i,g i j)=∑ j ∈ univ.erase i,(T-2*d i-2*d j+2*w i j) :=
      sum_congr rfl (fun j hj ↦ single i j (mem_erase.mp hj).1.symm)
    rw [rest,diagonal,add_zero,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at trimmed
    have degrees := sum_erase_add univ (d) (mem_univ i)
    have weights := sum_erase_add univ (w i) (mem_univ i)
    change (∑ j ∈ univ.erase i,d j)+d i=T at degrees
    rw [diag,add_zero] at weights; change _=d i at weights
    have card : ((univ.erase i).card:ℝ)=n-1 := by
      rw [card_erase_of_mem (mem_univ i),card_univ,Nat.cast_sub (by omega : 1≤Fintype.card I)]
      simp [n]
    simp only [sum_const,nsmul_eq_mul,card] at trimmed; dsimp only [row]
    linarith only [trimmed,degrees,weights]
  have allRows : (∑ i,row i)=(n-2)*(n-3)*T := by
    simp_rw [sums,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    change (n-3)*(n*T-2*T)=_; ring
  have hn : (4:ℝ)≤n := by dsimp [n]; exact_mod_cast size
  have scale : (n-2)*(n-3)≠0 := mul_ne_zero (by linarith) (by linarith)
  have tv : total=T := (div_eq_iff scale).mpr (by rw [allRows]; ring)
  have dv i : deg i=d i := by
    dsimp only [deg]; rw [tv,sums,mul_div_cancel_left₀ _ (by linarith : n-3≠0)]; ring
  exact ⟨tv,dv,fun i j ne ↦ by rw [single i j ne,tv,dv,dv]; ring⟩

end MathlibExt.Combinatorics.TwoKeyOmissionCollisionInversion
