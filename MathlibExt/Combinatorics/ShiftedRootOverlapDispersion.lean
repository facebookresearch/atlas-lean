/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Shift dispersion of joint polynomial root hits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial identity testing and Lemma 2.4, pp. 13–14. Vadhan bounds the roots hit in a
polynomial identity test. The translated two-polynomial coupling and discrete dispersion
certificate are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ShiftedRootOverlapDispersion
open Polynomial Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Joint miss count for a translated test site.** At a common base site test the
first polynomial there and the second after adding the prescribed field shift. Count
sites at which neither evaluation detects nonvanishing.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial identity testing and Lemma 2.4, pp. 13–14. Vadhan bounds the probability of
hitting polynomial roots. The paired-site observable with additive translation is defined here.
-/
noncomputable def hits (f g : F[X]) (s : F) := #{x | f.eval x=0 ∧ g.eval (x+s)=0}

/-- **Unavoidable dispersion of translated joint root hits.** Let $Q$ be the field
size, $M$ the product of the two numbers of root sites, and $r$ the remainder on dividing
$M$ by $Q$. The hit counts across shifts sum to $M$. Their squared deviations after
scaling by $Q$ sum to at least $Qr(Q-r)$, with equality exactly when all counts are the
floor or ceiling neighbors of $M/Q$. Over a prime-size field, nonempty proper root sets
cannot give identical joint hit counts at every shift. The bound concerns integer
readouts and does not assert attainability for every prescribed pair of root sets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial identity testing and Lemma 2.4, pp. 13–14. Vadhan gives the univariate root
bound for identity tests. The translated joint counts and their discrete dispersion certificate
are proved here. -/
theorem disperse (f g : F[X]) :
    let Q := Fintype.card F; let A := #{x | f.eval x=0}; let B := #{x | g.eval x=0}
    let M := A*B; let r := M%Q; let k := M/Q
    let V := ∑ s : F,((Q:ℤ)*hits f g s-M)^2
    (∑ s,hits f g s)=M ∧ (Q:ℤ)*r*(Q-r)≤V ∧
      (V=(Q:ℤ)*r*(Q-r) ↔ ∀ s,hits f g s=k ∨ hits f g s=k+1) ∧
      (Q.Prime → 0<A → A<Q → 0<B → B<Q → ¬∃ c,∀ s,hits f g s=c) := by
  classical
  intro Q A B M r k V
  have sumHits : (∑ s,hits f g s)=M := by
    dsimp only [hits]; simp_rw [card_filter]; rw [sum_comm]
    have row x : (∑ s : F,if f.eval x=0 ∧ g.eval (x+s)=0 then 1 else 0)=
        if f.eval x=0 then B else 0 := by
      by_cases z : f.eval x=0
      · simp only [z,true_and,ite_true]
        have tr := Equiv.sum_comp (Equiv.addLeft x) (fun y ↦ if g.eval y=0 then (1:ℕ) else 0)
        change (∑ s,if g.eval (x+s)=0 then (1:ℕ) else 0)=_ at tr; rw [tr]
        dsimp [B]; rw [card_filter]
      · simp [z]
    simp_rw [row]; dsimp [M,A]; rw [← sum_filter]; simp
  have qpos : 0<Q := Fintype.card_pos
  have mform : (M:ℤ)=Q*k+r := by exact_mod_cast (Nat.div_add_mod M Q).symm
  let t := fun s ↦ (hits f g s:ℤ)-k
  have st : (∑ s,t s)=r := by
    dsimp [t]; rw [sum_sub_distrib,← Nat.cast_sum,sumHits,sum_const,nsmul_eq_mul]
    change (M:ℤ)-Q*k=r; linarith
  have pos s : 0≤t s*(t s-1) := by
    rcases le_total (t s) 0 with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · by_cases z : t s=0; · simp [z]
      exact mul_nonneg h (by omega)
  have energy : V=(Q:ℤ)*r*(Q-r)+(Q:ℤ)^2*(∑ s,t s*(t s-1)) := by
    have cell s : ((Q:ℤ)*hits f g s-M)^2=(Q:ℤ)^2*(t s*(t s-1))+((Q:ℤ)^2-2*Q*r)*t s+(r:ℤ)^2 := by
      rw [mform]; dsimp [t]; ring
    dsimp [V]; simp_rw [cell,sum_add_distrib,← mul_sum,st,sum_const,nsmul_eq_mul]
    change _+Q*(r:ℤ)^2=_; ring
  have non := sum_nonneg (s := univ) (fun s _ ↦ pos s)
  have zp : 0<(Q:ℤ)^2 := sq_pos_of_pos (by exact_mod_cast qpos)
  refine ⟨sumHits,by nlinarith [mul_nonneg zp.le non],⟨?_,?_⟩,?_⟩
  · intro eq s; have zero : (∑ s,t s*(t s-1))=0 := by
      rcases mul_eq_zero.mp (show (Q:ℤ)^2*(∑ s,t s*(t s-1))=0 by linarith) with h|h
      exacts [False.elim (zp.ne' h),h]
    have z := (sum_eq_zero_iff_of_nonneg (fun s _ ↦ pos s)).mp zero s (mem_univ _)
    rcases mul_eq_zero.mp z with h|h <;> dsimp [t] at h <;> omega
  · intro small; have cell s : t s*(t s-1)=0 := by rcases small s with h|h <;> simp [t,h]
    simp_rw [cell,sum_const_zero,mul_zero,add_zero] at energy; exact energy
  · rintro prime pa ua pb ub ⟨c,constant⟩; simp_rw [constant,sum_const,nsmul_eq_mul] at sumHits
    have div : Q ∣ A*B := ⟨c,sumHits.symm⟩
    rcases prime.dvd_mul.mp div with ha|hb
    · exact (Nat.le_of_dvd pa ha).not_gt ua
    · exact (Nat.le_of_dvd pb hb).not_gt ub

end MathlibExt.Combinatorics.ShiftedRootOverlapDispersion
