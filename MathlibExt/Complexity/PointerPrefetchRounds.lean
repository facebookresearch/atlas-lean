/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

private lemma miss {K : Type*} [Fintype K] [DecidableEq K] (S : Finset K) (m : ℕ) :
    (𝔼 s : Fin m → K, if ∀ i, s i ∉ S then (1:ℝ) else 0) =
      ((Sᶜ.card:ℝ) / Fintype.card K)^m := by
  classical
  have eq : univ.filter (fun s : Fin m → K => ∀ i, s i ∉ S) =
      Fintype.piFinset (fun _ : Fin m => Sᶜ) := by ext; simp
  rw [Fintype.expect_eq_sum_div_card,sum_boole,eq,Fintype.card_piFinset_const,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,div_pow]

/-- **Online rounds saved by prefetching pointer entries.**
Two players hold arbitrary pointer tables from a nonempty $n$-element address space to itself.
Starting at a fixed address, alternate the two lookups for $k$ steps. Tag an address by the
table read, and let $D$ be the set of distinct tagged addresses on this fixed input path.
A public cache preannounces $m$ independent uniform tagged entries, with replacement. Each
uncached entry on the path need be announced only on its first visit; these values together
with the cache determine the path's endpoint. The mean number of online messages is
$|D|(1-1/(2n))^m$. Moreover if $D$ is nonempty, the probability that at most one distinct
path entry was prefetched is $|D|(1-(|D|-1)/(2n))^m-(|D|-1)(1-|D|/(2n))^m$. Repeated
visits also save messages. Setup is not counted in the online rounds.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 6, upper-bound protocol and footnote 11 preceding Theorem
6.16, p. 88.
The source preannounces a fixed prefix of both tables and skips values already announced.
It does not state the two formulas here for a fixed input and sampling with replacement. -/
theorem pointer_prefetch_rounds {n : ℕ} [NeZero n] (k m : ℕ) (start : Fin n)
    (table : Bool × Fin n → Fin n) :
    let path := fun (T : Bool × Fin n → Fin n) =>
      Nat.rec (motive := fun _ => Fin n) start (fun i v => T (decide (Even i),v))
    let D := univ.image (fun i : Fin k => (decide (Even i.val),path table i.val))
    let cache := fun s : Fin m → Bool × Fin n => univ.image s
    (∀ s (T : Bool × Fin n → Fin n), (∀ v ∈ cache s, T v = table v) →
      (∀ v ∈ D \ cache s, T v = table v) →
      path T k = path table k) ∧
    (𝔼 s, ((D \ cache s).card:ℝ)) = D.card * (1 - 1/(2*n))^m ∧
    (D.Nonempty → (𝔼 s, if (D ∩ cache s).card ≤ 1 then (1:ℝ) else 0) =
      D.card * (1-((D.card:ℝ)-1)/(2*n))^m - ((D.card:ℝ)-1)*(1-D.card/(2*n))^m) := by
  classical
  intro path D cache
  have hsize : Fintype.card (Bool × Fin n) = 2*n := by simp
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have avoid (S : Finset (Bool × Fin n)) : (𝔼 s, if Disjoint S (cache s) then (1:ℝ) else 0) =
      (1-(S.card:ℝ)/(2*n))^m := by
    have eq s : Disjoint S (cache s) ↔ ∀ i, s i ∉ S := by
      constructor
      · intro d i hi; exact disjoint_left.mp d hi (mem_image_of_mem _ (mem_univ i))
      · intro ok; apply disjoint_left.mpr; intro v hv hm
        obtain ⟨i,_,rfl⟩ := mem_image.mp hm; exact ok i hv
    simp_rw [eq]; rw [miss,hsize,card_compl,Nat.cast_sub (card_le_univ _)]; push_cast
    congr 1; field_simp; simp [hsize]
  refine ⟨?_,?_,?_⟩
  · intro s T pref online; have run (i) (hi : i ≤ k) : path T i = path table i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        change T (decide (Even i),path T i) = table (decide (Even i),path table i)
        rw [ih (by omega)]; by_cases seen : (decide (Even i),path table i) ∈ cache s
        · exact pref _ seen
        · exact online _ (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ (⟨i,by omega⟩ : Fin k)),seen⟩)
    exact run _ le_rfl
  · have count s : ((D \ cache s).card:ℝ) = ∑ v ∈ D, if Disjoint {v} (cache s) then 1 else 0 := by
      rw [sum_boole]; exact_mod_cast congrArg Finset.card
        (show D \ cache s = D.filter (fun v => Disjoint {v} (cache s)) by ext; simp)
    simp_rw [count]; rw [expect_sum_comm]; simp_rw [avoid]; simp
  · intro non; have dpos : 1 ≤ D.card := non.card_pos
    have count (s) : (if (D ∩ cache s).card ≤ 1 then (1:ℝ) else 0) =
        (∑ v ∈ D, if Disjoint (D.erase v) (cache s) then 1 else 0) -
          ((D.card:ℝ)-1)*(if Disjoint D (cache s) then 1 else 0) := by
      by_cases dis : Disjoint D (cache s)
      · have all v : Disjoint (D.erase v) (cache s) := dis.mono_left (erase_subset ..)
        simp [dis,disjoint_iff_inter_eq_empty.mp dis,all]
      · obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr
          (fun e => dis (disjoint_iff_inter_eq_empty.mpr e))
        by_cases eq : D ∩ cache s = {v}
        · have iff u : Disjoint (D.erase u) (cache s) ↔ u=v := by
            have rem : D.erase u ∩ cache s = (D ∩ cache s).erase u := by
              ext; simp [and_comm]
            rw [disjoint_iff_inter_eq_empty,rem,eq]; by_cases e : u=v
            · subst u; simp
            · rw [erase_eq_of_notMem (by simpa using e)]; simp [e]
          simp [eq,iff,dis,(mem_inter.mp hv).1]
        · have large : 1 < (D ∩ cache s).card := by
            by_contra! h; have one : (D ∩ cache s).card = 1 := by have := card_pos.mpr ⟨v,hv⟩; omega
            obtain ⟨u,e⟩ := card_eq_one.mp one; rw [e] at hv
            exact eq (by simpa [mem_singleton.mp hv] using e)
          have notdis u : ¬Disjoint (D.erase u) (cache s) := by
            intro h; have sub : D ∩ cache s ⊆ {u} := by
              intro a ha; apply mem_singleton.mpr; by_contra ne
              exact disjoint_left.mp h (mem_erase.mpr ⟨ne,(mem_inter.mp ha).1⟩) (mem_inter.mp ha).2
            have := card_le_card sub; simp at this; omega
          simp [large.not_ge,notdis,dis]
    simp_rw [count]; rw [expect_sub_distrib,expect_sum_comm, ← mul_expect,avoid]
    simp_rw [avoid]; have card v (hv : v ∈ D) : ((D.erase v).card:ℝ) = D.card-1 := by
      rw [card_erase_of_mem hv,Nat.cast_sub dpos]; norm_num
    simp [sum_congr rfl (fun v hv => congrArg (fun x : ℝ => (1-x/(2*n))^m) (card v hv))]

end MathlibExt.Computability.CommunicationComplexity
