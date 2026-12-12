/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic

/-! # Anonymous agreement totals against a random permutation -/

@[expose] public section
namespace AgreementLoads
open Finset Equiv Polynomial

/-- **A label matches when its permutation-assigned position actually carries that label.**
The permutation is written from labels to positions, so two named matches can never
use the same position.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives finite probabilistic
choices. The matching experiment is local. Defined here. -/
def hits {I : Type*} [DecidableEq I] [Fintype I] (f : I → I) (p : Perm I) : Finset I :=
  univ.filter (fun b => f (p b)=b)

/-- **The binomial agreement reading counts a permutation together with selected matching labels.**
It is available from the histogram of total matches without identifying any permutation.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies finite sampling
paths. The marked match count is local. Defined here. -/
def reading {I : Type*} [DecidableEq I] [Fintype I] (f : I → I) (k : Nat) : Nat :=
  ∑ p : Perm I,(hits f p).card.choose k

/-- **Anonymous agreement moments determine precisely the multiset of all output loads.**
For a specified set of matching labels choose one preimage of each and extend the
partial assignment to a permutation. The factorial number of extensions depends only
on the number chosen. Summing gives each elementary symmetric polynomial of the load
multiset, including the zero-load labels in its known cardinality. No individually
indexed permutation response is used.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives finite random choices.
The marked-permutation inversion is local. Proved here. -/
theorem identify {I : Type*} [Fintype I] [DecidableEq I] (f g : I → I) :
    let n := Fintype.card I; let load := fun (u : I → I) b => (univ.filter (fun i => u i=b)).card
    let mass := fun u => (univ : Finset I).val.map (fun i => (load u i : Int))
    (∀ u k,reading u k=(n-k).factorial*∑ B ∈ (univ : Finset I).powersetCard k,∏ b ∈ B,load u b) ∧
      ((∀ k ≤ n,reading f k=reading g k) ↔ mass f=mass g) := by
  classical
  intro n load mass
  have named (u : I → I) (B : Finset I) :
      (univ.filter (fun p : Perm I => B ⊆ hits u p)).card=
        (n-B.card).factorial*∏ b ∈ B,load u b := by
    let F := fun b : B => univ.filter (fun i => u i=b.val)
    let W := univ.filter (fun p : Perm I => B ⊆ hits u p)
    let restrict := fun (p : Perm I) (b : B) => p b
    have maps : ∀ p ∈ W,restrict p ∈ Fintype.piFinset F := by
      intro p m; apply Fintype.mem_piFinset.mpr; intro b
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ((mem_filter.mp m).2 b.property)).2⟩
    have fiber (a : B → I) (am : a ∈ Fintype.piFinset F) :
        (W.filter (fun p => restrict p=a)).card=(n-B.card).factorial := by
      have right (b : B) : u (a b)=b.val := (mem_filter.mp (Fintype.mem_piFinset.mp am b)).2
      have inj : Function.Injective a := by intro b c e; apply Subtype.ext; rw [←right b,←right c,e]
      obtain ⟨base,eq⟩ :=
        Perm.exists_extending_pair (fun b : B => b.val) a Subtype.val_injective inj
      rw [←show (Bᶜ : Finset I).card=n-B.card by exact card_compl B,←card_perms_of_finset]
      apply card_bij' (fun p _ => base⁻¹*p) (fun t _ => base*t)
      · intro p pm; apply mem_perms_of_finset_iff.mpr; intro i diff
        by_contra miss; have m : i ∈ B := by simpa using miss
        have v := congrFun (mem_filter.mp pm).2 (⟨i,m⟩ : B)
        apply diff; change base.symm (p i)=i; apply base.injective
        simpa [restrict,eq ⟨i,m⟩] using v
      · intro t tm; have fix (b : B) : t b=b.val := by
          by_contra ne; exact (mem_compl.mp (mem_perms_of_finset_iff.mp tm ne)) b.property
        have r : restrict (base*t)=a :=
          funext (fun b => by simp [restrict,Perm.mul_apply,fix b,eq b])
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,r⟩; intro b bm
        apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
        have z := congrFun r (⟨b,bm⟩ : B); exact (congrArg u z).trans (right ⟨b,bm⟩)
      · intro p _; simp
      · intro t _; simp
    rw [show (univ.filter (fun p : Perm I => B ⊆ hits u p))=W from rfl,
      card_eq_sum_card_fiberwise maps,sum_congr rfl fiber,sum_const,
      nsmul_eq_mul,Fintype.card_piFinset]
    rw [mul_comm]; congr 1; exact prod_attach B (load u)
  have formula (u : I → I) (k : Nat) : reading u k=
      (n-k).factorial*∑ B ∈ (univ : Finset I).powersetCard k,∏ b ∈ B,load u b := by
    let subsets := (univ : Finset I).powersetCard k
    have one (p : Perm I) : (hits u p).card.choose k=
        ∑ B ∈ subsets,if B ⊆ hits u p then 1 else 0 := by
      rw [←card_powersetCard,←card_filter]; congr 1; ext B; simp [subsets,and_comm]
    dsimp only [reading]; simp_rw [one]; rw [sum_comm,mul_sum]; apply sum_congr rfl; intro B bm
    rw [←card_filter,named,(mem_powersetCard.mp bm).2]
  refine ⟨formula,?_⟩
  have symmEq (u : I → I) (k : Nat) : (mass u).esymm k=
      (↑(∑ B ∈ (univ : Finset I).powersetCard k,∏ b ∈ B,load u b) : Int) := by
    simp [mass,Finset.esymm_map_val]
  have cardMass (u : I → I) : (mass u).card=n := by simp [mass,n]
  constructor
  · intro obs; have same (k) (le : k ≤ n) : (mass f).esymm k=(mass g).esymm k := by
      have o := obs k le; rw [formula,formula] at o
      rw [symmEq,symmEq,Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) o]
    let poly := fun (s : Multiset Int) => (s.map (fun a => (X : Int[X])-C a)).prod
    have pol : poly (mass f)=poly (mass g) := by
      dsimp only [poly]; rw [Multiset.prod_X_sub_X_eq_sum_esymm,Multiset.prod_X_sub_X_eq_sum_esymm,
        cardMass,cardMass]; apply sum_congr rfl; intro j jm
      rw [same j (by have := mem_range.mp jm; omega)]
    have eq := congrArg Polynomial.roots pol
    simpa only [poly,Polynomial.roots_multiset_prod_X_sub_C] using eq
  · intro eq k _; have e := congrArg (fun s : Multiset Int => s.esymm k) eq
    simp only [symmEq,Int.ofNat_inj] at e; rw [formula,formula,e]

/-- **The unlabeled histogram itself contains exactly the information in the match moments.**
Group permutations by their match total. The moment of order $k$ has coefficient one
at a total of $k$ and zero below $k$. Descending through the totals therefore recovers
each histogram entry, including the zero-match count.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives finite uniform choices.
The histogram equivalence is local. Proved here. -/
theorem histogram {I : Type*} [Fintype I] [DecidableEq I] (f g : I → I) :
    let n := Fintype.card I
    let H := fun (u : I → I) (j : Nat) => (univ.filter (fun p : Perm I => (hits u p).card=j)).card
    (∀ j ≤ n,H f j=H g j) ↔ ∀ k ≤ n,reading f k=reading g k := by
  classical
  intro n H
  have expand (u : I → I) (k) : reading u k=∑ j ∈ range (n+1),H u j*j.choose k := by
    have grp := sum_fiberwise_of_maps_to (s:=(univ : Finset (Perm I))) (t:=range (n+1))
      (g:=fun p => (hits u p).card) (fun p _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)))
      (fun p => (hits u p).card.choose k)
    rw [reading,←grp]; apply sum_congr rfl; intro j _
    let S := univ.filter (fun p : Perm I => (hits u p).card=j)
    change (∑ p ∈ S,(hits u p).card.choose k)=S.card*j.choose k
    calc _ = ∑ _ ∈ S,j.choose k := sum_congr rfl (fun p m => by rw [(mem_filter.mp m).2])
         _ = _ := by simp
  constructor
  · intro h k _; rw [expand,expand]; apply sum_congr rfl; intro j m
    rw [h j (by have := mem_range.mp m; omega)]
  · intro obs
    have descend (d j : Nat) (at' : n-j=d) (le : j ≤ n) : H f j=H g j := by
      induction d using Nat.strong_induction_on generalizing j with | ind d rec =>
        have e := obs j le; rw [expand,expand] at e
        have jm : j ∈ range (n+1) := mem_range.mpr (by omega)
        rw [←sum_erase_add _ _ jm,←sum_erase_add _ _ jm] at e
        have tailEq : (∑ i ∈ (range (n+1)).erase j,H f i*i.choose j)=
            ∑ i ∈ (range (n+1)).erase j,H g i*i.choose j := by
          apply sum_congr rfl; intro i im; obtain ⟨ne,sm⟩ := mem_erase.mp im
          have l := mem_range.mp sm; by_cases lt : i < j
          · simp [Nat.choose_eq_zero_of_lt lt]
          · rw [rec (n-i) (by omega) i rfl (by omega)]
        simp only [Nat.choose_self,mul_one] at e; omega
    exact fun j le => descend _ j rfl le

end AgreementLoads
