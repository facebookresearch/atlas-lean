/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Sym.Card

/-!
# Uncolored Schreier multiset counts

A Schreier multiset of the pool contains its top value and has no part smaller
than the size multiplied by the prescribed positive parameter.

## References

* Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
  Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
  [Article A53](https://math.colgate.edu/~integers/aa53/aa53.pdf), Theorem 1 and Section 2.
-/

namespace MetaMathlibExt

open Finset

@[expose] public section

/-- **Ground multiset for Schreier-type multisets.** For natural numbers $s$ and $n$, this is the
multiset $\{1^s, \dots, (n - 1)^s, n\}$, in which each of $1, \dots, n - 1$ has multiplicity $s$
and $n$ appears once.

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Section 1 (definition of `A^{(s)}_{p,n}`). -/
def schreierMultisetPool (s n : ℕ) : Multiset ℕ :=
  (∑ k ∈ Finset.Icc 1 (n - 1), Multiset.replicate s k) + {n}

/-- **Number of Schreier-type multisets.** For natural numbers $s$, $p$ and $n$, $|A^{(s)}_{p,n}|$
is the number of distinct sub-multisets $F$ of $\{1^s, \dots, (n - 1)^s, n\}$ (each of
$1, \dots, n - 1$ with multiplicity $s$, and $n$ once) such that $n \in F$ and every element of $F$
is at least $p|F|$, where $|F|$ counts multiplicity.

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Section 1 (definition of `A^{(s)}_{p,n}`). -/
def schreierMultisetCount (s p n : ℕ) : ℕ :=
  ((schreierMultisetPool s n).powerset.toFinset.filter fun F =>
    n ∈ F ∧ ∀ x ∈ F, p * Multiset.card F ≤ x).card

/-- **Small values of the Schreier multiset count.** Let $|A^{(s)}_{p,n}|$ be the number of
distinct sub-multisets $F$ of $\{1^s, \dots, (n - 1)^s, n\}$ with $n \in F$ and every element of
$F$ at least $p|F|$, where $|F|$ counts multiplicity. Then $|A^{(2)}_{1,4}| = 4$ and
$|A^{(2)}_{2,5}| = 2$.

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Table 1. -/
theorem schreierMultisetCount_small :
    schreierMultisetCount 2 1 4 = 4 ∧ schreierMultisetCount 2 2 5 = 2 := by
  decide +kernel

end

-- A pool with the same multiplicity at each member of an alphabet.
private def repeatedPool (s : ℕ) (I : Finset ℕ) : Multiset ℕ :=
  ∑ a ∈ I, Multiset.replicate s a

private theorem count_repeatedPool (s a : ℕ) (I : Finset ℕ) :
    (repeatedPool s I).count a = if a ∈ I then s else 0 := by
  induction I using Finset.induction_on with
  | empty => simp [repeatedPool]
  | @insert b I hb ih =>
    simp only [repeatedPool, Finset.sum_insert hb, Multiset.count_add, Multiset.count_replicate]
    rw [show (∑ x ∈ I, Multiset.replicate s x).count a = if a ∈ I then s else 0 from ih]
    by_cases hab : a = b
    · subst b
      simp [hb]
    · simp [hab, Ne.symm hab]

private theorem card_repeatedPool (s : ℕ) (I : Finset ℕ) :
    (repeatedPool s I).card = s * I.card := by
  induction I using Finset.induction_on with
  | empty => simp [repeatedPool]
  | @insert b I hb ih =>
    simp only [repeatedPool, Finset.sum_insert hb, Multiset.card_add, Multiset.card_replicate,
      Finset.card_insert_of_notMem hb]
    rw [show (∑ x ∈ I, Multiset.replicate s x).card = s * I.card from ih, Nat.mul_succ, add_comm]

private theorem sub_repeatedPool {s : ℕ} {I : Finset ℕ} {G : Multiset ℕ} :
    G ≤ repeatedPool s I ↔ ∀ x ∈ G, x ∈ I ∧ G.count x ≤ s := by
  rw [Multiset.le_iff_count]
  constructor
  · intro h x hx
    have hpos := Multiset.count_pos.mpr hx
    have hle := h x
    rw [count_repeatedPool] at hle
    by_cases hi : x ∈ I
    · exact ⟨hi, by simpa only [ite_eq_left hi] using hle⟩
    · simp only [ite_eq_right hi, Nat.le_zero] at hle
      exact (Nat.ne_of_gt hpos hle).elim
  · intro h x
    rw [count_repeatedPool]
    by_cases hx : x ∈ G
    · obtain ⟨hi, hle⟩ := h x hx
      simpa only [ite_eq_left hi] using hle
    · rw [Multiset.count_eq_zero_of_notMem hx]
      exact Nat.zero_le _

-- The unique required top value is implicit. Only optional parts remain in this family.
private def optionalParts (s p n : ℕ) : Finset (Multiset ℕ) :=
  (repeatedPool s (Ico 1 n)).powerset.toFinset.filter fun G =>
    p * (G.card + 1) ≤ n ∧ ∀ x ∈ G, p * (G.card + 1) ≤ x

private theorem mem_optionalParts {s p n : ℕ} {G : Multiset ℕ} (hp : 1 ≤ p) :
    G ∈ optionalParts s p n ↔
      p * (G.card + 1) ≤ n ∧ ∀ x ∈ G, p * (G.card + 1) ≤ x ∧ x < n ∧ G.count x ≤ s := by
  simp only [optionalParts, Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset,
    sub_repeatedPool, Finset.mem_Ico]
  constructor
  · rintro ⟨h, htop, hb⟩
    exact ⟨htop, fun x hx => ⟨hb x hx, (h x hx).1.2, (h x hx).2⟩⟩
  · rintro ⟨htop, h⟩
    have hpos : 0 < p * (G.card + 1) := Nat.mul_pos hp (Nat.succ_pos _)
    refine ⟨fun x hx => ?_, htop, fun x hx => (h x hx).1⟩
    obtain ⟨hl, hu, hs⟩ := h x hx
    exact ⟨⟨by omega, hu⟩, hs⟩

private theorem pool_cons_top (s n : ℕ) (hn : 1 ≤ n) :
    schreierMultisetPool s n = n ::ₘ repeatedPool s (Ico 1 n) := by
  have hI : Icc 1 (n - 1) = Ico 1 n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [schreierMultisetPool, hI, repeatedPool, Multiset.add_comm, Multiset.singleton_add]

private theorem count_eq_card_optionalParts (s p n : ℕ) (hn : 1 ≤ n) :
    schreierMultisetCount s p n = (optionalParts s p n).card := by
  unfold schreierMultisetCount
  rw [pool_cons_top s n hn]
  refine Finset.card_nbij' (fun F => F.erase n) (fun G => n ::ₘ G) ?_ ?_ ?_ ?_
  · intro F hF
    simp only [Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset,
      Multiset.mem_powerset] at hF
    obtain ⟨hsub, htop, hl⟩ := hF
    have hr : n ::ₘ F.erase n = F := Multiset.cons_erase htop
    have hsub' : F.erase n ≤ repeatedPool s (Ico 1 n) := by
      simpa only [Multiset.erase_cons_head] using Multiset.erase_le_erase n hsub
    have hc : (F.erase n).card + 1 = F.card := by
      simpa only [Multiset.card_cons] using congrArg Multiset.card hr
    simp only [Finset.mem_coe, optionalParts, Finset.mem_filter, Multiset.mem_toFinset,
      Multiset.mem_powerset, hc]
    exact ⟨hsub', hl n htop, fun x hx => hl x (Multiset.mem_of_le (Multiset.erase_le _ _) hx)⟩
  · intro G hG
    simp only [Finset.mem_coe, optionalParts, Finset.mem_filter, Multiset.mem_toFinset,
      Multiset.mem_powerset] at hG
    obtain ⟨hsub, htop, hl⟩ := hG
    simp only [Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset,
      Multiset.card_cons]
    refine ⟨Multiset.cons_le_cons _ hsub, Multiset.mem_cons_self _ _, fun x hx => ?_⟩
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact htop
    · exact hl x hx
  · intro F hF
    exact Multiset.cons_erase (Finset.mem_filter.mp hF).2.1
  · intro G _
    exact Multiset.erase_cons_head _ _

private theorem card_sym_alphabet (I : Finset ℕ) (r : ℕ) :
    (I.sym r).card = (I.card + r - 1).choose r := by
  classical
  let e : (I : Type) ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hI : Finset.univ.map e = I := by
    ext x
    simp [e]
  calc
    (I.sym r).card = ((Finset.univ : Finset (I : Type)).sym r).card := by
      calc
        (I.sym r).card = ((Finset.univ.map e).sym r).card :=
          congrArg (fun S : Finset ℕ => (S.sym r).card) hI.symm
        _ = ((Finset.univ : Finset (I : Type)).sym r).card := by
          rw [Finset.sym_map, Finset.card_map]
    _ = (I.card + r - 1).choose r := by
      rw [Finset.sym_univ]
      change Fintype.card (Sym (I : Type) r) = _
      rw [Sym.card_sym_eq_choose, Fintype.card_coe]

private theorem initial_size_fiber (s p n k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k)
    (ht : p * k ≤ n) (hcap : k - 1 ≤ s) :
    ((optionalParts s p n).filter fun G => G.card + 1 = k).card =
      (n - p * k + k - 2).choose (k - 1) := by
  classical
  let A := (optionalParts s p n).filter fun G => G.card + 1 = k
  let I := Ico (p * k) n
  have hsize (G : Multiset ℕ) (hG : G ∈ A) : G.card = k - 1 := by
    have h := (Finset.mem_filter.mp hG).2
    omega
  have hC : A.card = (I.sym (k - 1)).card := by
    refine Finset.card_bij (fun G hG => (⟨G, hsize G hG⟩ : Sym ℕ (k - 1))) ?_ ?_ ?_
    · intro G hG
      obtain ⟨h, hcard⟩ := Finset.mem_filter.mp hG
      refine Finset.mem_sym_iff.mpr fun x hx => ?_
      change x ∈ G at hx
      obtain ⟨hl, hu, _⟩ := ((mem_optionalParts hp).mp h).2 x hx
      rw [hcard] at hl
      exact Finset.mem_Ico.mpr ⟨hl, hu⟩
    · intro G _ J _ h
      exact congrArg Subtype.val h
    · intro M hM
      have hsize' : (M : Multiset ℕ).card + 1 = k := by
        rw [Sym.card_coe]
        omega
      refine ⟨(M : Multiset ℕ), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨(mem_optionalParts hp).mpr ⟨?_, ?_⟩, hsize'⟩
        · simpa only [hsize'] using ht
        · intro x hx
          obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp (Finset.mem_sym_iff.mp hM x hx)
          exact ⟨by simpa only [hsize'] using hl, hu,
            (Multiset.count_le_card x _).trans ((Sym.card_coe (s := M)).symm ▸ hcap)⟩
      · exact Subtype.ext rfl
  change A.card = _
  rw [hC, card_sym_alphabet]
  have ht' : I.card = n - p * k := Nat.card_Ico _ _
  rw [ht', show n - p * k + (k - 1) - 1 = n - p * k + k - 2 by omega]

private theorem count_initial (s p n : ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p)
    (hn : 1 ≤ n) (hw : n ≤ s * p + 1) :
    schreierMultisetCount s p n =
      ∑ k ∈ Icc 1 ((s * n + 1) / (s * p + 1)), (n - p * k + k - 2).choose (k - 1) := by
  rw [count_eq_card_optionalParts s p n hn]
  let d := s * p + 1
  have hd : 0 < d := Nat.succ_pos _
  rw [Finset.card_eq_sum_card_fiberwise (f := fun G : Multiset ℕ => G.card + 1)
    (t := Icc 1 ((s * n + 1) / d))]
  · refine sum_congr rfl fun k hk => ?_
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    have hb : k * d ≤ s * n + 1 := (Nat.le_div_iff_mul_le hd).mp hk₂
    have hd_expr (j : ℕ) : j * d = s * (p * j) + j := by
      dsimp only [d]
      rw [Nat.mul_add, Nat.mul_one]
      ac_rfl
    have hkn : p * k ≤ n := by
      by_contra! hh
      have hg := Nat.mul_le_mul_left s (Nat.succ_le_iff.mpr hh)
      rw [Nat.mul_succ] at hg
      rw [hd_expr] at hb
      omega
    have hcap : k - 1 ≤ s := by
      by_contra! hh
      have hsd := Nat.mul_le_mul_left s hw
      change s * n ≤ s * d at hsd
      have hd₂ : 2 ≤ d := by
        have := Nat.mul_pos hs hp
        omega
      have hkbig : (s + 1) * d ≤ k * d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hkbig
      omega
    exact initial_size_fiber s p n k hp hk₁ hkn hcap
  · intro G hG
    obtain ⟨ht, h⟩ := (mem_optionalParts hp).mp hG
    let k := G.card + 1
    have hsub : G ≤ repeatedPool s (Ico (p * k) n) := by
      apply sub_repeatedPool.mpr
      intro x hx
      obtain ⟨hl, hu, hm⟩ := h x hx
      exact ⟨Finset.mem_Ico.mpr ⟨hl, hu⟩, hm⟩
    have hc := Multiset.card_le_card hsub
    rw [card_repeatedPool, Nat.card_Ico] at hc
    have hs' : s * (n - p * k) + s * (p * k) = s * n := by
      rw [← Nat.mul_add, Nat.sub_add_cancel ht]
    apply Finset.mem_Icc.mpr
    refine ⟨by dsimp only [k]; omega, (Nat.le_div_iff_mul_le hd).mpr ?_⟩
    have hprod : k * d = s * (p * k) + k := by
      dsimp only [d]
      rw [Nat.mul_add, Nat.mul_one]
      ac_rfl
    rw [hprod]
    dsimp only [k] at *
    omega

private def strip (b : ℕ) (F : Multiset ℕ) : Multiset ℕ := F.filter (· ≠ b)

private theorem strip_add_copies (b : ℕ) (F : Multiset ℕ) :
    strip b F + Multiset.replicate (F.count b) b = F := by
  apply Multiset.ext.mpr
  intro x
  rw [Multiset.count_add, strip, Multiset.count_filter, Multiset.count_replicate]
  by_cases h : b = x
  · subst x
    simp
  · simp [h, Ne.symm h]

-- A fiber is indexed by the number of copies of the old penultimate value.
private def slice (s p n i : ℕ) : Finset (Multiset ℕ) :=
  (optionalParts s p n).filter fun F => F.count (n - 1) = i

private def lower (b t : ℕ) (F : Multiset ℕ) : Multiset ℕ := (strip b F).map (· - t)

private def raise (b t i : ℕ) (G : Multiset ℕ) : Multiset ℕ :=
  G.map (· + t) + Multiset.replicate i b

private theorem le_shift_top {s p n i : ℕ} (hn : s * p + 2 ≤ n) (hi : i ≤ s) :
    i * p + 1 ≤ n - 1 := by
  have h := Nat.mul_le_mul_right p hi
  omega

private theorem lower_mem {s p n i : ℕ} (hs : 1 ≤ s) (hp : 1 ≤ p)
    (hn : s * p + 2 ≤ n) (hi : i ≤ s) {F : Multiset ℕ} (hF : F ∈ slice s p n i) :
    lower (n - 1) (i * p) F ∈ optionalParts s p (n - 1 - i * p) := by
  obtain ⟨hm, hcount⟩ := Finset.mem_filter.mp hF
  have h := ((mem_optionalParts hp).mp hm).2
  let b := n - 1
  let t := i * p
  let U := strip b F
  change F.count b = i at hcount
  have hxU (x : ℕ) (hx : x ∈ U) : x ∈ F ∧ x ≠ b := Multiset.mem_filter.mp hx
  have hspl : U + Multiset.replicate i b = F := by
    simpa only [hcount] using strip_add_copies b F
  have hc : U.card + i = F.card := by
    simpa only [Multiset.card_add, Multiset.card_replicate] using congrArg Multiset.card hspl
  have hshift : p * (F.card + 1) = p * (U.card + 1) + t := by
    rw [show F.card + 1 = (U.card + 1) + i by omega, Nat.mul_add, Nat.mul_comm p i]
  have ht : t + 1 ≤ b := le_shift_top hn hi
  have hbound : p * (F.card + 1) ≤ b := by
    by_cases hz : F = 0
    · have hps : p ≤ s * p := Nat.le_mul_of_pos_left p hs
      rw [hz, Multiset.card_zero, zero_add, mul_one]
      omega
    · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hz
      have hx' := h x hx
      omega
  have hlower (x : ℕ) (hx : x ∈ U) : t ≤ x := by
    have h0 := (h x (hxU x hx).1).1
    rw [hshift] at h0
    omega
  have hinj : Set.InjOn (fun x : ℕ => x - t) {x | x ∈ U} := by
    intro x hx y hy heq
    have h1 := hlower x hx
    have h2 := hlower y hy
    change x - t = y - t at heq
    omega
  change U.map (· - t) ∈ optionalParts s p (b - t)
  apply (mem_optionalParts hp).mpr
  rw [Multiset.card_map]
  refine ⟨by omega, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
  obtain ⟨hxF, _⟩ := hxU x hx
  obtain ⟨hl, hu, hcF⟩ := h x hxF
  refine ⟨by omega, by omega, ?_⟩
  rw [Multiset.count_map_eq_count (fun a : ℕ => a - t) U hinj x hx]
  change (F.filter (· ≠ b)).count x ≤ s
  exact (Multiset.count_le_of_le x (Multiset.filter_le (· ≠ b) F)).trans hcF

private theorem raise_mem {s p n i : ℕ} (hp : 1 ≤ p) (hn : s * p + 2 ≤ n)
    (hi : i ≤ s) {G : Multiset ℕ} (hG : G ∈ optionalParts s p (n - 1 - i * p)) :
    raise (n - 1) (i * p) i G ∈ slice s p n i := by
  let b := n - 1
  let t := i * p
  let F := G.map (· + t) + Multiset.replicate i b
  obtain ⟨htop, h⟩ := (mem_optionalParts hp).mp hG
  have ht : t + 1 ≤ b := le_shift_top hn hi
  have hshift : p * (F.card + 1) = p * (G.card + 1) + t := by
    dsimp only [F]
    rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate,
      show G.card + i + 1 = (G.card + 1) + i by omega, Nat.mul_add, Nat.mul_comm p i]
  have hlt (x : ℕ) (hx : x ∈ G.map (· + t)) : x < b := by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    have hu := (h y hy).2.1
    omega
  have hcount : F.count b = i := by
    dsimp only [F]
    rw [Multiset.count_add, Multiset.count_eq_zero_of_notMem (fun h => (lt_irrefl b) (hlt b h)),
      Multiset.count_replicate_self, zero_add]
  change F ∈ (optionalParts s p n).filter (fun F => F.count b = i)
  refine Finset.mem_filter.mpr ⟨(mem_optionalParts hp).mpr ⟨by omega, ?_⟩, hcount⟩
  intro x hx
  have hx' : x ∈ G.map (· + t) ∨ x ∈ Multiset.replicate i b := Multiset.mem_add.mp hx
  rcases hx' with hx | hx
  · have hb := hlt x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨hl, _, hs⟩ := h y hy
    refine ⟨by omega, by omega, ?_⟩
    dsimp only [F]
    have hadd : Function.Injective (fun x : ℕ => x + t) := by
      intro a c heq
      change a + t = c + t at heq
      omega
    rw [Multiset.count_add, Multiset.count_map_eq_count' (fun x : ℕ => x + t) G hadd y,
      Multiset.count_replicate, ite_eq_right (by omega : b ≠ y + t), add_zero]
    exact hs
  · obtain rfl := Multiset.eq_of_mem_replicate hx
    exact ⟨by omega, by omega, hcount.trans_le hi⟩

private theorem raise_lower {s p n i : ℕ} (hp : 1 ≤ p) {F : Multiset ℕ}
    (hF : F ∈ slice s p n i) :
    raise (n - 1) (i * p) i (lower (n - 1) (i * p) F) = F := by
  let b := n - 1
  let t := i * p
  obtain ⟨hm, hi⟩ := Finset.mem_filter.mp hF
  change F.count b = i at hi
  have hspl : (strip b F).card + i = F.card := by
    simpa only [hi, Multiset.card_add, Multiset.card_replicate] using
      congrArg Multiset.card (strip_add_copies b F)
  have hle (x : ℕ) (hx : x ∈ strip b F) : t ≤ x := by
    have hm' := ((mem_optionalParts hp).mp hm).2 x (Multiset.mem_filter.mp hx).1 |>.1
    rw [← hspl, show (strip b F).card + i + 1 = (strip b F).card + 1 + i by omega,
      Nat.mul_add, Nat.mul_comm p i] at hm'
    omega
  change ((strip b F).map (· - t)).map (· + t) + Multiset.replicate i b = F
  have him : ((strip b F).map (· - t)).map (· + t) = strip b F := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl (fun x hx => Nat.sub_add_cancel (hle x hx))).trans
      (Multiset.map_id _)
  simpa only [him, hi] using strip_add_copies b F

private theorem lower_raise {s p n i : ℕ} (hp : 1 ≤ p) (hn : s * p + 2 ≤ n)
    (hi : i ≤ s) {G : Multiset ℕ} (hG : G ∈ optionalParts s p (n - 1 - i * p)) :
    lower (n - 1) (i * p) (raise (n - 1) (i * p) i G) = G := by
  let b := n - 1
  let t := i * p
  have ht : t + 1 ≤ b := le_shift_top hn hi
  change ((G.map (· + t) + Multiset.replicate i b).filter (· ≠ b)).map (· - t) = G
  rw [Multiset.filter_add]
  have h₁ : (G.map (· + t)).filter (· ≠ b) = G.map (· + t) := by
    refine Multiset.filter_eq_self.mpr fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    have hu := ((mem_optionalParts hp).mp hG).2 y hy |>.2.1
    omega
  have h₂ : (Multiset.replicate i b).filter (· ≠ b) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro x hx
    obtain rfl := Multiset.eq_of_mem_replicate hx
    exact not_ne_iff.mpr rfl
  rw [h₁, h₂, add_zero, Multiset.map_map]
  exact (Multiset.map_congr rfl (fun x _ => Nat.add_sub_cancel x t)).trans (Multiset.map_id _)

private theorem count_recurrence (s p n : ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p)
    (hn : s * p + 2 ≤ n) :
    schreierMultisetCount s p n =
      ∑ i ∈ range (s + 1), schreierMultisetCount s p (n - 1 - i * p) := by
  rw [count_eq_card_optionalParts s p n (by omega),
    Finset.card_eq_sum_card_fiberwise (f := fun F : Multiset ℕ => F.count (n - 1))
      (t := range (s + 1))]
  · refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ s := by have := Finset.mem_range.mp hi; omega
    have ht := le_shift_top hn hi'
    rw [count_eq_card_optionalParts s p (n - 1 - i * p) (by omega)]
    change (slice s p n i).card = _
    exact Finset.card_nbij' (lower (n - 1) (i * p)) (raise (n - 1) (i * p) i)
      (fun _ h => lower_mem hs hp hn hi' h) (fun _ h => raise_mem hp hn hi' h)
      (fun _ h => raise_lower hp h) (fun _ h => lower_raise hp hn hi' h)
  · intro F hF
    apply Finset.mem_range.mpr
    change F.count (n - 1) < s + 1
    by_cases h : n - 1 ∈ F
    · have hb := ((mem_optionalParts hp).mp hF).2 (n - 1) h |>.2.2
      omega
    · rw [Multiset.count_eq_zero_of_notMem h]
      omega

/-- **Formula and recurrence for Schreier-type multisets.** Let $s, p \ge 1$, and for $n \ge 1$
let $|A^{(s)}_{p,n}|$ be the number of distinct sub-multisets $F$ of
$\{1^s, \dots, (n - 1)^s, n\}$ with $n \in F$ and $\min F \ge p|F|$, where $|F|$ counts
multiplicity. For $1 \le n \le sp + 1$,

$$|A^{(s)}_{p,n}| = \sum_{k=1}^{\lfloor (sn+1)/(sp+1) \rfloor} \binom{n - pk + k - 2}{k - 1},$$

and for $n \ge sp + 2$,

$$|A^{(s)}_{p,n}| = \sum_{i=0}^{s} |A^{(s)}_{p,n-1-ip}|.$$

In the first sum $pk \le n$, so the top $n - pk + k - 2$ is negative only for $k = 1$ and $n = p$,
where the coefficient is $\binom{-1}{0} = 1$; the natural-number subtraction gives
$\binom{0}{0} = 1$ there as well.

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Theorem 1 (`integers-2026-A53-thm-1`). -/
public theorem schreierMultisetCount_formula_and_recurrence {s p : ℕ} (hs : 1 ≤ s)
    (hp : 1 ≤ p) :
    (∀ n, 1 ≤ n → n ≤ s * p + 1 →
      schreierMultisetCount s p n =
        ∑ k ∈ Finset.Icc 1 ((s * n + 1) / (s * p + 1)), (n - p * k + k - 2).choose (k - 1)) ∧
    ∀ n, s * p + 2 ≤ n →
      schreierMultisetCount s p n =
        ∑ i ∈ Finset.range (s + 1), schreierMultisetCount s p (n - 1 - i * p) := by
  exact ⟨fun n hn hw => count_initial s p n hs hp hn hw,
    fun n hn => count_recurrence s p n hs hp hn⟩

end MetaMathlibExt
