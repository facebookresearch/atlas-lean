/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Minimal hidden changes of a three-bank incidence table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan asks about unique neighbors in a bipartite expander. The
three-bank marginal experiment and its minimum invisible perturbations are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SmallestTripartiteShadowTrades
open Finset

/-- **Pair invisibility of a three-bank incidence change.** Each right site is
indexed by its one neighbor in each bank. The real entry change is the signed change
of weight for that signature. No two-bank inventory changes precisely when all
axis-parallel line sums vanish. Banks use a common finite label type, permitting
unused labels in any bank.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan asks about unique neighbors in bipartite expanders. The
three-bank pair inventories and invisible weight changes are defined here. -/
def silent {I : Type*} [Fintype I] (x : I → I → I → ℝ) :=
  (∀ j k,(∑ i,x i j k)=0) ∧ (∀ i k,(∑ j,x i j k)=0) ∧ ∀ i j,(∑ k,x i j k)=0

/-- **Eight changed signatures are necessary, with equality only on an alternating box.**
A pair-invisible table on a finite label set is nonzero at a named pivot. Count distinct nonzero
entries, not their multiplicities. At least eight signatures change. When just eight do, there
are three other labels, one per bank, and the full table is the signed box on these label pairs
with amplitude equal to the pivot. Conversely each such signed box is invisible and has exactly
eight changed signatures for any nonzero amplitude.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan studies counts of unique neighbors. The sharp minimum
support and rigidity of its equality case for two-bank shadows are derived here. -/
theorem box {I : Type*} [Fintype I] [DecidableEq I] (x : I → I → I → ℝ) (a b c : I)
    (quiet : silent x) (live : x a b c ≠ 0) :
    let tick := fun v : ℝ ↦ if v=0 then (0:ℕ) else 1
    let size := fun (f : I → I → I → ℝ) ↦ ∑ i,∑ j,∑ k,tick (f i j k)
    let sg := fun (s t i : I) ↦ (if i=s then (1:ℝ) else 0)-(if i=t then 1 else 0)
    let block := fun A B C i j k ↦ x a b c*sg a A i*sg b B j*sg c C k
    8≤size x ∧ (size x=8 ↔ ∃ A B C,a≠A ∧ b≠B ∧ c≠C ∧ x=block A B C) ∧
      ∀ A B C,a≠A → b≠B → c≠C → silent (block A B C) ∧ size (block A B C)=8 := by
  classical
  intro tick size sg block; obtain ⟨ri,rj,rk⟩ := quiet
  have partner (f : I → ℝ) s (z : (∑ i,f i)=0) (p : f s≠0) : ∃ t,t≠s ∧ f t≠0 := by
    by_contra! no
    have e : (∑ i,f i)=f s := sum_eq_single_of_mem s (mem_univ s) (fun j _ h ↦ no j h)
    exact p (e.symm.trans z)
  have pair (f : I → ℕ) s t (neq : s≠t) : f s+f t≤∑ i,f i := by
    have z := sum_le_sum_of_subset_of_nonneg (subset_univ ({s,t} : Finset I))
      (fun i _ _ ↦ Nat.zero_le (f i))
    simpa [neq] using z
  have layer (v : I → I → ℝ) j k (row : ∀ l,(∑ s,v l s)=0) (col : ∀ l,(∑ s,v s l)=0)
      (nz : v j k≠0) : 4≤∑ s,∑ t,tick (v s t) := by
    have two s (ne : v s k≠0) : 2≤∑ t,tick (v s t) := by
      obtain ⟨t,nt,p⟩ := partner (v s) k (row s) ne
      simpa [tick,ne,p] using pair (fun l ↦ tick (v s l)) k t nt.symm
    obtain ⟨s,neq,p⟩ := partner (fun l ↦ v l k) j (col k) nz
    exact le_trans (by have h := two j nz; have k := two s p; omega) (pair _ j s neq.symm)
  have axes (v : I → I → I → ℝ) (s t u : I) (H : silent v) (nz : v s t u≠0) :
      8≤size v ∧ (size v≤8 → ∃ S,S≠s ∧ ∀ i,i≠s → i≠S → ∀ j k,v i j k=0) := by
    let N := fun i ↦ ∑ j,∑ k,tick (v i j k)
    have big i j k (n : v i j k≠0) : 4≤N i := layer _ j k (H.2.2 i) (H.2.1 i) n
    obtain ⟨S,ne,p⟩ := partner (fun i ↦ v i t u) s (H.1 t u) nz
    have bs := big s t u nz; have bS := big S t u p
    have ab := pair N s S ne.symm; change N s+N S≤size v at ab
    refine ⟨by omega,?_⟩; intro small; refine ⟨S,ne,?_⟩; intro i ni ns j k; by_contra z
    have bound := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,s,S} : Finset I))
      (fun l _ _ ↦ Nat.zero_le (N l))
    have b3 : N i+(N s+N S)≤size v := by simpa [ni,ns,ne.symm,add_assoc] using bound
    have bi := big i j k z; omega
  have all := axes x a b c ⟨ri,rj,rk⟩ live
  have norm (s t : I) : (∑ i,sg s t i)=0 := by simp [sg,sum_sub_distrib]
  have valid A B C (na : a≠A) (nb : b≠B) (nc : c≠C) :
      silent (block A B C) ∧ size (block A B C)=8 := by
    have card s t (ne : s≠t) : (∑ i,tick (sg s t i))=2 := by
      have e i : tick (sg s t i)=(if i=s then 1 else 0)+(if i=t then 1 else 0) := by
        by_cases u : i=s <;> by_cases v : i=t <;> simp_all [tick,sg]
      simp [e,sum_add_distrib]
    have mult (v w : ℝ) : tick (v*w)=tick v*tick w := by
      by_cases p : v=0 <;> by_cases q : w=0 <;> simp [tick,p,q]
    constructor
    · dsimp only [silent,block]
      simp only [←sum_mul,←mul_sum,norm,mul_zero,zero_mul,implies_true,and_self]
    · dsimp only [size,block]
      simp only [mult,←mul_sum,←sum_mul,card _ _ na,card _ _ nb,card _ _ nc]
      simp [tick,live]
  refine ⟨all.1,?_,valid⟩; constructor
  · intro cap; obtain ⟨A,na,sa⟩ := all.2 cap.le
    let y := fun j i k ↦ x i j k; let z := fun k j i ↦ x i j k
    have cy : size y=size x := sum_comm
    have cz : size z=size x := by
      dsimp only [size,z]; rw [sum_comm]
      simp_rw [sum_comm (s:=univ) (t:=univ) (f:=fun k i ↦ tick (x i _ k))]; rw [sum_comm]
    obtain ⟨B,nb,sb⟩ := (axes y b a c ⟨rj,ri,fun j i ↦ rk i j⟩ live).2 (cy.trans cap).le
    obtain ⟨C,nc,sc⟩ := (axes z c b a ⟨fun j i ↦ rk i j,fun k i ↦ rj i k,fun k j ↦ ri j k⟩
      live).2 (cz.trans cap).le
    have factor (f : I → ℝ) s t (ne : t≠s) (eq : (∑ i,f i)=0) (outside : ∀ i,i≠s → i≠t → f i=0) i :
        f i=f s*sg s t i := by
      have h := sum_subset (subset_univ ({s,t} : Finset I)) (fun i _ h ↦ outside i
        (fun eq ↦ h (mem_insert.mpr (.inl eq)))
        (fun eq ↦ h (mem_insert.mpr (.inr (mem_singleton.mpr eq)))))
      have sum : f s+f t=0 := by simpa [ne.symm,eq] using h
      by_cases u : i=s
      · subst i; simp [sg,Ne.symm ne]
      · by_cases v : i=t
        · subst i; simp [sg,ne]; linarith only [sum]
        · simp [sg,u,v,outside i u v]
    refine ⟨A,B,C,na.symm,nb.symm,nc.symm,?_⟩; funext i j k
    rw [factor (fun i ↦ x i j k) a A na (ri j k) (fun i h g ↦ sa i h g j k) i,
      factor (fun j ↦ x a j k) b B nb (rj a k) (fun j h g ↦ sb j h g a k) j,
      factor (fun k ↦ x a b k) c C nc (rk a b) (fun k h g ↦ sc k h g b a) k]
    dsimp only [block]; ring
  · rintro ⟨A,B,C,na,nb,nc,e⟩; exact (congrArg size e).trans (valid A B C na nb nc).2

end MathlibExt.Combinatorics.SmallestTripartiteShadowTrades
