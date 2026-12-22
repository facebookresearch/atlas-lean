/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Least guessing success after honest bounded-list disclosure

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, finite sources and atom bounds, pp. 172–174; §6.4, Problem 6.7, p. 206. Vadhan asks about
guessing a source with side information. The honest-list restriction, integer optimum and
disclosure construction are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.HonestListTicketConcealment
open Finset
variable {I : Type*} [Fintype I]

/-- **A transcript of honest list reports.** A column contains the ticket counts of
all labels producing that public report. Its positive coordinates are its honest list. An
optimal observer guesses a most frequent label in each column. Zero columns are harmless.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, finite sources and atom bounds, pp. 172–174; §6.4, Problem 6.7, p. 206. Vadhan considers
guessing given auxiliary information. These finite ticket counts and their disclosure cost are
defined here. -/
def hides (n : I → ℕ) (k M : ℕ) := ∃ cols : List (I → ℕ),
  (∀ v ∈ cols,(univ.filter (fun i ↦ 0 < v i)).card ≤ k) ∧
  (∀ i,(cols.map (fun v ↦ v i)).sum=n i) ∧ (cols.map (fun v ↦ univ.sup v)).sum ≤ M

/-- **Optimal honest-list concealment for integer tickets.** A uniform finite ticket
has label counts $n_i$. A public report may list at most $k$ labels and must include its
true one. The best observer's number of successes can be kept at most $M$ exactly when each
individual count is at most $M$ and the total count is at most $kM$. The construction uses
at most $M$ nonempty lists, each receiving at most one ticket per label. Naming otherwise
identical lists separately cannot improve concealment: merging them preserves honesty and
cannot increase the observer's score. No divisibility condition on the total is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, finite sources and atom bounds, pp. 172–174; §6.4, Problem 6.7, p. 206. Vadhan asks how
side information affects the best guess. The honest-list constraint and the exact integer
thresholds are proved here. -/
theorem threshold (n : I → ℕ) (k M : ℕ) : hides n k M ↔
    (∀ i,n i ≤ M) ∧ (∑ i,n i) ≤ k*M := by
  classical
  constructor
  · rintro ⟨cols,cap,marg,loss⟩
    have single (l : List (I → ℕ)) (i : I) : (l.map (fun v ↦ v i)).sum ≤
        (l.map (fun v ↦ univ.sup v)).sum := by
      induction l with
      | nil => exact le_rfl
      | cons v l ih => exact Nat.add_le_add (le_sup (f := v) (mem_univ i)) ih
    have total (l : List (I → ℕ)) (small : ∀ v∈l,(univ.filter (fun i ↦ 0 < v i)).card ≤ k) :
        (∑ i,(l.map (fun v ↦ v i)).sum) ≤ k*(l.map (fun v ↦ univ.sup v)).sum := by
      induction l with
      | nil => simp
      | cons v l ih =>
        let S := univ.filter (fun i ↦ 0 < v i)
        have eq : (∑ i ∈ S,v i)=∑ i,v i :=
          sum_subset (subset_univ _) (fun i _ no ↦ by simpa [S] using no)
        have bound := sum_le_sum (s := S) (fun i _ ↦ le_sup (f := v) (mem_univ i))
        rw [eq,sum_const,nsmul_eq_mul] at bound
        have len := small v (by simp); change S.card ≤ k at len
        have rest := ih (fun x hx ↦ small x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons,List.sum_cons,sum_add_distrib,Nat.mul_add]
        exact Nat.add_le_add (bound.trans (Nat.mul_le_mul_right _ len)) rest
    refine ⟨fun i ↦ (marg i ▸ single cols i).trans loss,?_⟩
    simp_rw [← marg]; exact (total cols cap).trans (Nat.mul_le_mul_left _ loss)
  · rintro ⟨per,sum⟩; induction M generalizing n with
    | zero =>
      have eq i : n i=0 := Nat.eq_zero_of_le_zero (per i)
      exact ⟨[],by simp,by simp [eq],by simp⟩
    | succ M ih =>
      let S := univ.filter (fun i ↦ 0 < n i); let F := univ.filter (fun i ↦ n i=M+1)
      have fs : F⊆S := by
        intro i hi; have h := (mem_filter.mp hi).2
        exact mem_filter.mpr ⟨mem_univ _,by omega⟩
      have full : F.card*(M+1)≤∑ i,n i := by
        have eq : (∑ i ∈ F,n i)=F.card*(M+1) := by
          calc _ = ∑ _i ∈ F,(M+1) := sum_congr rfl (fun i hi ↦ (mem_filter.mp hi).2)
               _ = _ := by simp
        rw [← eq]; exact sum_le_sum_of_subset (subset_univ _)
      have fk := Nat.le_of_mul_le_mul_right (full.trans sum) (Nat.succ_pos M)
      obtain ⟨T,ft,ts,sz⟩ := exists_subsuperset_card_eq fs (le_min fk (card_le_card fs))
        (min_le_right k S.card)
      let v := fun i ↦ if i∈T then 1 else 0
      let r := fun i ↦ n i-v i
      have decomp i : v i+r i=n i := by
        by_cases e : i∈T <;> simp [v,r,e]; have p := (mem_filter.mp (ts e)).2; omega
      have rem i : r i ≤ M := by
        have l := per i; by_cases e : i∈T
        · simp [r,v,e]; omega
        · have miss : n i≠M+1 := fun h ↦ e (ft (mem_filter.mpr ⟨mem_univ _,h⟩))
          simp [r,v,e]; omega
      have vs : (∑ i,v i)=T.card := by dsimp [v]; rw [← sum_filter]; simp
      have mass := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ ↦ decomp i)
      rw [sum_add_distrib,vs] at mass
      have budget : (∑ i,r i) ≤ k*M := by
        rcases le_total k S.card with l|l
        · rw [min_eq_left l] at sz; rw [Nat.mul_succ] at sum
          change T.card+(∑ i,r i)=(∑ i,n i) at mass
          rw [sz] at mass
          exact Nat.le_of_add_le_add_left (show k+(∑ i,r i)≤k+k*M by
            rw [mass,Nat.add_comm k]; exact sum)
        · have only : (∑ i ∈ S,r i)=∑ i,r i := sum_subset (subset_univ _) (fun i _ no ↦ by
            have z : n i=0 := by simpa [S] using no
            simp [r,z])
          have b := sum_le_sum (s := S) (fun i _ ↦ rem i); rw [only,sum_const,nsmul_eq_mul] at b
          exact b.trans (Nat.mul_le_mul_right M l)
      obtain ⟨cols,small,counts,price⟩ := ih r rem budget
      refine ⟨v::cols,?_,?_,?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl|h
        · have eq : univ.filter (fun i ↦ 0 < v i)=T := by ext i; by_cases e : i∈T <;> simp [v,e]
          rw [eq,sz]; exact min_le_left ..
        · exact small x h
      · intro i; simpa only [List.map_cons,List.sum_cons,counts] using decomp i
      · have cheap : univ.sup v ≤ 1 := Finset.sup_le (fun i _ ↦ by dsimp [v]; split_ifs <;> decide)
        change univ.sup v+(cols.map (fun v ↦ univ.sup v)).sum ≤ M+1; omega

end MathlibExt.Probability.HonestListTicketConcealment
