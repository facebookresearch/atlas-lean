/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Int.GCD
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Turntable address pairs with hidden orientation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan uses lookup addresses determined by sampled hashes. This observation model
records unordered pairs of addresses on two tracks.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.BlindCrossbankTurntablePeriod
open Function Finset

/-- **Unoriented address-pair counts before and after advancing the second endpoint.**
The two tables indexed by integer positions carry opposite directions; both
are stored with the left track coordinate first. Use periodic tables for
cyclic tracks. At an observed pair $(i,j)$ the right-going traffic arrives
from $(i,j-1)$ on the rotated scan, and left-going traffic from $(i-1,j)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan treats lookup addresses sampled by a hash. Here two address tracks are read
without retaining which bank supplied the first address. -/
noncomputable def view (F G : ℤ → ℤ → ℝ) (i j : ℤ) :=
  (F i j+G i j,F i (j-1)+G (i-1) j)

private def wraps (m n : ℕ) (F : ℤ → ℤ → ℝ) :=
  (∀ i j,F (i+m) j=F i j) ∧ ∀ i j,F i (j+n)=F i j

private theorem telescope (b : ℤ → ℝ) (i : ℤ) (n : ℕ) :
    ∑ k∈range n,(b (i+k+1)-b (i+k))=b (i+n)-b i := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring_nf

/-- **Two rotated scans leave only a common-period profile, even before comparing row totals.**
Let the track lengths be positive integers. For four real tables with those
two periods, equal scans are equivalent to adding a single profile of the
coordinate sum to one direction and subtracting it from the other. Its period
is the greatest common divisor of the lengths. If that divisor is one, even
one known left-origin total fixes the fit. Otherwise two strictly positive
fits can agree on both scans and on all origin totals in both directions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan uses address tables to represent a set. The rotation, hidden direction and
preservation of origin totals are additional constraints here. -/
theorem fibers (m n : ℕ) (pm : 0 < m) (pn : 0 < n) :
    let W := fun F : ℤ → ℤ → ℝ ↦ (∀ i j,F (i+m) j=F i j) ∧ ∀ i j,F i (j+n)=F i j
    let d : ℤ := m.gcd n
    (∀ F G A B : ℤ → ℤ → ℝ,W F → W A → W G → W B →
      let same := ∀ i j,view F G i j=view A B i j
      (same ↔ ∃ f : ℤ → ℝ,Periodic f d ∧ ∀ i j,A i j=F i j+f (i+j) ∧ B i j=G i j-f (i+j)) ∧
        (d=1 → same → (∑ k∈range n,F 0 k)=(∑ k∈range n,A 0 k) → F=A ∧ G=B)) ∧
    (d≠1 → ∃ A B : ℤ → ℤ → ℝ,W A ∧ W B ∧ (∀ i j,0<A i j ∧ 0<B i j) ∧ A 0 0≠2 ∧
      (∀ i j,view A B i j=view (fun _ _ ↦ 2) (fun _ _ ↦ 2) i j) ∧
      (∀ i,(∑ k∈range n,A i k)=2*n) ∧ ∀ j,(∑ k∈range m,B k j)=2*m) := by
  intro W d
  constructor
  · intro F G A B wf wa _ _ same
    have char : same ↔ ∃ f : ℤ → ℝ,Periodic f d ∧ ∀ i j,A i j=F i j+f (i+j) ∧ B i j=G i j-f
        (i+j) := by
      constructor
      · intro obs; let E := fun i j ↦ A i j-F i j
        have direct i j := congrArg Prod.fst (obs i j)
        have shift i j := congrArg Prod.snd (obs i j)
        dsimp only [view] at direct shift
        have step i j : E (i+1) j=E i (j+1) := by
          have s := shift (i+1) (j+1)
          simp only [add_sub_cancel_right] at s
          dsimp [E]
          linarith only [s,direct i (j+1)]
        let f := fun s ↦ E 0 s
        have shape i j : E i j=f (i+j) := by
          let H := fun t : ℤ ↦ E t (i+j-t)
          have p : Periodic H 1 := by intro t; dsimp [H]; rw [step]; congr 1; ring
          have eq := p.int_mul_eq i; simpa [H,f] using eq
        have u : Periodic f (m:ℤ) := by
          intro t; have h := shape (m:ℤ) t; dsimp only [E] at h
          have l := wf.1 0 t; have r := wa.1 0 t; simp only [zero_add] at l r
          rw [l,r] at h; rw [add_comm]; exact h.symm
        have v : Periodic f (n:ℤ) := by intro t; dsimp only [f,E]; rw [wf.2,wa.2]
        have gcd : Periodic f d := by
          dsimp only [d]; rw [Nat.gcd_eq_gcd_ab,mul_comm (m:ℤ),mul_comm (n:ℤ)]
          exact (u.int_mul _).add_period (v.int_mul _)
        refine ⟨f,gcd,fun i j ↦ ?_⟩
        have h := shape i j
        dsimp [E] at h
        constructor <;> linarith only [h,direct i j]
      · rintro ⟨f,_,h⟩ i j; apply Prod.ext
        · dsimp [view]; rw [(h i j).1,(h i j).2]; ring
        · dsimp [view]; rw [(h i (j-1)).1,(h (i-1) j).2,show i+(j-1)=i-1+j by omega]; ring
    refine ⟨char,?_⟩; intro cop obs sum; obtain ⟨f,per,e⟩ := char.mp obs; rw [cop] at per
    have all k : f k=f 0 := by simpa using per.int_mul_eq k
    have z := sum_congr (s₁:=range n) rfl (fun k _ ↦ (e 0 k).1)
    simp_rw [all] at z; rw [sum_add_distrib,←sum] at z
    simp only [sum_const, card_range, nsmul_eq_mul] at z
    have zero : f 0=0 := by
      have e : (n:ℝ)*f 0=0 := by linear_combination -z
      exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast pn.ne')
    have eqF : F=A := funext fun i ↦ funext fun j ↦ by simpa [all,zero] using (e i j).1.symm
    exact ⟨eqF,funext fun i ↦ funext fun j ↦ by simpa [all,zero] using (e i j).2.symm⟩
  · intro ne; let b := fun s : ℤ ↦ if d∣s then (1:ℝ) else 0
    have divm : d∣(m:ℤ) := by dsimp [d]; exact_mod_cast Nat.gcd_dvd_left m n
    have divn : d∣(n:ℤ) := by dsimp [d]; exact_mod_cast Nat.gcd_dvd_right m n
    have per k (h : d∣k) s : b (s+k)=b s := by dsimp only [b]; simp only [dvd_add_left h]
    let f := fun s ↦ b (s+1)-b s
    let A := fun i j ↦ 2+f (i+j); let B := fun i j ↦ 2-f (i+j)
    have period k (h : d∣k) s : f (s+k)=f s := by
      dsimp only [f]
      rw [show s+k+1=s+1+k by omega,per k h,per k h]
    have wa : W A := by
      constructor <;> intro i j <;> dsimp only [A]
      · rw [add_right_comm,period _ divm]
      · rw [←add_assoc,period _ divn]
    have wb : W B := by
      constructor <;> intro i j <;> dsimp only [B]
      · rw [add_right_comm,period _ divm]
      · rw [←add_assoc,period _ divn]
    have dp : 0<d := by dsimp [d]; exact_mod_cast Nat.gcd_pos_of_pos_left n pm
    have one : ¬d∣1 := fun h ↦ ne (by have t := Int.le_of_dvd (by decide : (0:ℤ)<1) h; omega)
    refine ⟨A,B,wa,wb,?_,?_,?_,?_,?_⟩
    · intro i j; dsimp [A,B,f,b]; split_ifs <;> norm_num
    · simp [A,f,b,one]
    · intro i j; apply Prod.ext
      · dsimp [view,A,B]; ring
      · dsimp [view,A,B]; rw [show i+(j-1)=i-1+j by omega]; ring
    · intro i; dsimp only [A,f]; rw [sum_add_distrib,telescope,per _ divn]; simp; ring
    · intro j
      dsimp only [B,f]
      simp_rw [add_comm (↑_ : ℤ) j]
      rw [sum_sub_distrib,telescope,per _ divm]
      simp
      ring

end MathlibExt.InformationTheory.BlindCrossbankTurntablePeriod
