/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Synchronized meeting support and common row mass

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions and powers, pp. 35–37; §4.2, finite walk mixing, pp. 92–93. Vadhan
studies finite walks using their transition matrices. This support-only finite deadline and
quantitative overlap certificate are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.SynchronizedSupportMixingHorizon
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Meeting within a synchronized number of steps.** The two starts may already
agree. Otherwise both paths take one allowed transition and try to meet in the remaining
steps. This cumulative test is equivalent to meeting at exactly the deadline for a stochastic
kernel, because a merged pair can continue together.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions and powers, pp. 35–37; §4.2, finite walk mixing, pp. 92–93. Vadhan
describes paths of a finite directed walk. This coupled support test is defined here. -/
def meet (P : I → I → ℝ) : ℕ → I → I → Prop
  | 0,i,j => i=j
  | n+1,i,j => i=j ∨ ∃ a b,0 < P i a ∧ 0 < P j b ∧ meet P n a b

/-- **A state-pair deadline for positive row overlap.** In a finite
stochastic table with nonnegative entries, the $n$-step endpoint rows share a positive atom
exactly when the two starts can meet by $n$ synchronized steps. If all pairs can eventually
meet then the square of the state count is a common deadline. If every supported transition
is at least $s>0$, every pair then has a common atom of mass at least $s$ to that deadline's
power in each row. This allows self-loops but does not require them.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions and powers, pp. 35–37; §4.2, finite walk mixing, pp. 92–93. Vadhan
studies finite walks and their transition powers. The pair-reachability deadline and uniform
common-atom estimate are proved here. -/
theorem deadline (P : I → I → ℝ) (nn : ∀ i j, 0 ≤ P i j)
    (row : ∀ i, (∑ j, P i j) = 1) :
    let K : ℕ → I → I → ℝ := Nat.rec (fun i j ↦ if i=j then 1 else 0)
      (fun _ f i j ↦ ∑ a,P i a*f a j)
    let D := (Fintype.card I)^2
    (∀ n i j,meet P n i j ↔ ∃ a,0 < K n i a ∧ 0 < K n j a) ∧
      ((∀ i j,∃ n,meet P n i j) ↔ ∀ i j,meet P D i j) ∧
      (∀ s : ℝ,0 < s → (∀ i j,0 < P i j → s ≤ P i j) → (∀ i j,∃ n,meet P n i j) →
        ∀ i j,∃ a,s^D ≤ K D i a ∧ s^D ≤ K D j a) := by
  classical
  intro K D
  have nk n i j : 0 ≤ K n i j := by
    induction n generalizing i with
    | zero => change 0 ≤ if i=j then (1:ℝ) else 0; split_ifs <;> norm_num
    | succ n ih => exact sum_nonneg (fun a _ ↦ mul_nonneg (nn _ _) (ih _))
  have move i : ∃ j,0 < P i j := by
    by_contra! no; have z := sum_nonpos (s := univ) (fun j _ ↦ no j); rw [row] at z; norm_num at z
  have step n i j : 0 < K (n+1) i j ↔ ∃ a,0 < P i a ∧ 0 < K n a j := by
    change 0 < (∑ a,P i a*K n a j) ↔ _
    rw [sum_pos_iff_of_nonneg (fun a _ ↦ mul_nonneg (nn i a) (nk _ _ _))]
    simp only [mem_univ,true_and]; constructor
    · rintro ⟨a,h⟩; exact ⟨a,pos_of_mul_pos_left h (nk _ _ _),pos_of_mul_pos_right h (nn _ _)⟩
    · rintro ⟨a,x,y⟩; exact ⟨a,mul_pos x y⟩
  have live n i : ∃ j,0 < K n i j := by
    induction n generalizing i with
    | zero => exact ⟨i,by simp [K]⟩
    | succ n ih =>
      obtain ⟨a,h⟩ := move i; obtain ⟨b,hb⟩ := ih a
      exact ⟨b,(step _ _ _).mpr ⟨a,h,hb⟩⟩
  have obs n i j : meet P n i j ↔ ∃ a,0 < K n i a ∧ 0 < K n j a := by
    induction n generalizing i j with
    | zero => dsimp [meet,K]; constructor; · rintro rfl; exact ⟨i,by simp,by simp⟩
              rintro ⟨a,ha,hb⟩; split_ifs at ha hb <;> simp_all
    | succ n ih =>
      constructor
      · rintro (rfl|⟨a,b,pa,pb,h⟩)
        · obtain ⟨a,ha⟩ := live (n+1) i; exact ⟨a,ha,ha⟩
        · obtain ⟨k,ak,bk⟩ := (ih a b).mp h
          exact ⟨k,(step _ _ _).mpr ⟨a,pa,ak⟩,(step _ _ _).mpr ⟨b,pb,bk⟩⟩
      · rintro ⟨k,ik,jk⟩; obtain ⟨a,pa,ak⟩ := (step _ _ _).mp ik
        obtain ⟨b,pb,bk⟩ := (step _ _ _).mp jk
        exact Or.inr ⟨a,b,pa,pb,(ih _ _).mpr ⟨k,ak,bk⟩⟩
  let B := fun n ↦ univ.filter (fun t : I × I ↦ meet P n t.1 t.2)
  have mono n i j (h : meet P n i j) : meet P (n+1) i j := by
    induction n generalizing i j with
    | zero => exact Or.inl h
    | succ n ih => rcases h with e|⟨a,b,u,v,h⟩; · exact Or.inl e
                   exact Or.inr ⟨a,b,u,v,ih _ _ h⟩
  have sub n : B n⊆B (n+1) := fun ij h ↦ mem_filter.mpr ⟨mem_univ _,mono _ _ _ (mem_filter.mp h).2⟩
  have stable n (eq : B n=B (n+1)) : ∀ k, B (n+k)=B n := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      ext ij; change ij∈B ((n+k)+1) ↔ _; conv_rhs => rw [eq]
      simp only [B,mem_filter,mem_univ,true_and]
      simp only [meet]; apply or_congr_right
      have iff i j : meet P (n+k) i j ↔ meet P n i j := by
        have a : ((i,j)∈B (n+k)) ↔ (i,j)∈B n := by rw [ih]
        simpa only [B,mem_filter,mem_univ,true_and] using a
      simp_rw [iff]
  have all (eventual : ∀ i j,∃ n,meet P n i j) : ∀ i j,meet P D i j := by
    by_contra! missing; obtain ⟨i,j,miss⟩ := missing
    have stuck : ∃ n ≤ D,B n=B (n+1) := by
      by_contra! strict
      have grow k (le : k ≤ D+1) : k ≤ (B k).card := by
        induction k with
        | zero => omega
        | succ k ih =>
          have less := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub k,strict k (by omega)⟩)
          have prev := ih (by omega); omega
      have lim := card_le_univ (B (D+1)); rw [Fintype.card_prod] at lim; dsimp [D] at *
      have v := grow ((Fintype.card I)^2+1) (by omega); nlinarith
    obtain ⟨n,le,eq⟩ := stuck; obtain ⟨k,hk⟩ := eventual i j
    have Smono : Monotone B := monotone_nat_of_le_succ sub
    have mem : (i,j)∈B k := mem_filter.mpr ⟨mem_univ _,hk⟩
    have toD : (i,j)∈B D := by
      have high := Smono (show k ≤ D+k by omega) mem
      rw [show D+k=n+(D+k-n) by omega,stable n eq] at high
      exact Smono le high
    exact miss (mem_filter.mp toD).2
  refine ⟨obs,⟨all,fun h i j ↦ ⟨D,h _ _⟩⟩,?_⟩
  intro s ps supported eventually i j; obtain ⟨k,ik,jk⟩ := (obs _ _ _).mp (all eventually i j)
  have floor n a b (pos : 0 < K n a b) : s^n ≤ K n a b := by
    induction n generalizing a with
    | zero => dsimp [K] at *; split_ifs at pos ⊢ <;> norm_num at *
    | succ n ih => obtain ⟨z,g,h⟩ := (step _ _ _).mp pos; rw [pow_succ']
                   exact (mul_le_mul (supported _ _ g) (ih _ h) (pow_nonneg ps.le _) (nn _ _)).trans
                     (single_le_sum (fun z _ ↦ mul_nonneg (nn a z) (nk n z b)) (mem_univ z))
  exact ⟨k,floor _ _ _ ik,floor _ _ _ jk⟩

end MathlibExt.Probability.SynchronizedSupportMixingHorizon
