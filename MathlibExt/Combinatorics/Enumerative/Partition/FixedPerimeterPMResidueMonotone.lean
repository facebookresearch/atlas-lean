/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterAlder
import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterPMResidueRemainders
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Replicate

/-!
# Shift inequalities for fixed-perimeter counts in two residue classes

For positive $d$, $a$ and $n$ with $2a < d+3$, the number of partitions of perimeter $n$ with
parts congruent to $\pm a$ modulo $d+3$ does not decrease when $n$ increases by one, and does
not increase when $d$ increases by one. Adding a part of size $a$ proves the perimeter shift.
For the modulus shift, we replace each part by the part of the same rank in the smaller modulus,
then add copies of $a$ to offset the decrease in the largest part.

## References

- Ling Chen, Isabelle Hernandez, Zain Shields, and Holly Swisher, *Analogues of Alder-Type
  Partition Inequalities for Fixed Perimeter Partitions*, INTEGERS 24 (2024), Article A102,
  Proposition 1 (p. 5; proof in Section 5, pp. 14–15). https://doi.org/10.5281/zenodo.14339765
  The perimeter injection is the one in the paper; the modulus injection replaces its
  termwise comparison of binomial coefficients.
-/

namespace MetaMathlibExt

open Multiset

/-- Replace a part of residue $a$ or $-a$ modulo $M+1$ by the part of the same rank modulo $M$. -/
private def shrinkPart (M a x : ℕ) : ℕ :=
  M * (x / (M + 1)) + if x % (M + 1) = a then a else M - a

private theorem shrinkPart_strictMonoOn {M a : ℕ} (hMpos : 0 < M) (ha : 0 < a)
    (hM : 2 * a < M) :
    StrictMonoOn (shrinkPart M a) {x | x % (M + 1) = a ∨ x % (M + 1) = M + 1 - a} := by
  intro x hx y hy hxy
  change x % (M + 1) = a ∨ x % (M + 1) = M + 1 - a at hx
  change y % (M + 1) = a ∨ y % (M + 1) = M + 1 - a at hy
  rcases (Nat.div_le_div_right hxy.le (c := M + 1)).eq_or_lt with hq | hq
  · have hxr := Nat.div_add_mod x (M + 1)
    have hyr := Nat.div_add_mod y (M + 1)
    rw [hq] at hxr
    have hx' : x % (M + 1) = a := by rcases hx with h | h <;> omega
    have hy' : y % (M + 1) ≠ a := by omega
    simp only [shrinkPart, hq, ite_eq_left hx', ite_eq_right hy']
    omega
  · have hdiv (z : ℕ) : shrinkPart M a z / M = z / (M + 1) := by
      rw [shrinkPart, Nat.add_comm, Nat.add_mul_div_left _ _ hMpos,
        Nat.div_eq_of_lt (by split <;> omega), Nat.zero_add]
    by_contra! h
    exact hq.not_ge (by simpa only [hdiv] using Nat.div_le_div_right (c := M) h)

private theorem shrinkPart_bounds {M a x : ℕ} (ha : 0 < a) (hM : 2 * a < M)
    (hx : x % (M + 1) = a ∨ x % (M + 1) = M + 1 - a) :
    a ≤ shrinkPart M a x ∧ shrinkPart M a x ≤ x ∧
      (shrinkPart M a x % M = a ∨ shrinkPart M a x % M = M - a) := by
  have hrecon := Nat.div_add_mod x (M + 1)
  rw [Nat.add_mul, Nat.one_mul] at hrecon
  rcases hx with hx | hx
  · rw [hx] at hrecon
    rw [shrinkPart, ite_eq_left hx, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt (show a < M by omega)]
    exact ⟨Nat.le_add_left _ _, (Nat.add_le_add_right (Nat.le_add_right _ _) _).trans_eq hrecon,
      Or.inl rfl⟩
  · rw [hx] at hrecon
    rw [shrinkPart, ite_eq_right (show x % (M + 1) ≠ a by omega), Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt (show M - a < M by omega)]
    exact ⟨(show a ≤ M - a by omega).trans (Nat.le_add_left _ _),
      (Nat.add_le_add (Nat.le_add_right _ _) (show M - a ≤ M + 1 - a by omega)).trans_eq hrecon,
      Or.inr rfl⟩

private theorem largest_mem {n : ℕ} {s : Multiset ℕ} (hn : 0 < n)
    (hs : s ∈ fixedPerimeterPartitions n) : s.sup ∈ s := by
  have hper := (mem_fixedPerimeterPartitions.mp hs).2
  have hpos : 0 < s.sup + s.card := hper ▸ hn.trans (Nat.lt_succ_self n)
  have hne : s ≠ 0 := by rintro rfl; simp at hpos
  have hm := s.toFinset.sup_mem_of_nonempty (f := id) (toFinset_nonempty.mpr hne)
  simpa [Finset.sup_def] using hm

private theorem perimeter_step {d a n : ℕ} (hn : 0 < n) (ha : 0 < a) (had : 2 * a < d + 3) :
    perimeterPMResidueCount d a n ≤ perimeterPMResidueCount d a (n + 1) := by
  rw [perimeterPMResidueCount_eq_card_filter_mod ha had,
    perimeterPMResidueCount_eq_card_filter_mod ha had]
  refine Finset.card_le_card_of_injOn (a ::ₘ ·) ?_ (fun _ _ _ _ h => (cons_inj_right a).mp h)
  intro s hs
  obtain ⟨hp, hr⟩ := Finset.mem_filter.mp hs
  obtain ⟨hpos, hper⟩ := mem_fixedPerimeterPartitions.mp hp
  have hmin := Nat.mod_le s.sup (d + 3)
  have hsup : a ≤ s.sup := by rcases hr _ (largest_mem hn hp) with h | h <;> omega
  refine Finset.mem_filter.mpr ⟨mem_fixedPerimeterPartitions.mpr ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rcases mem_cons.mp hx with rfl | hx
    · exact ha
    · exact hpos x hx
  · rw [sup_cons, sup_eq_right.mpr hsup, card_cons]
    omega
  · intro x hx
    rcases mem_cons.mp hx with rfl | hx
    · exact Or.inl (Nat.mod_eq_of_lt (by omega))
    · exact hr x hx

private theorem modulus_step {d a n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (ha : 0 < a) (had : 2 * a < d + 3) :
    perimeterPMResidueCount (d + 1) a n ≤ perimeterPMResidueCount d a n := by
  rw [perimeterPMResidueCount_eq_card_filter_mod ha (show 2 * a < d + 1 + 3 by omega),
    perimeterPMResidueCount_eq_card_filter_mod ha had, Nat.add_right_comm d 1 3]
  let M := d + 3
  let f := shrinkPart M a
  let P : Set ℕ := {x | x % (M + 1) = a ∨ x % (M + 1) = M + 1 - a}
  let pad (s : Multiset ℕ) := replicate (s.sup - f s.sup) a + s.map f
  have hf : StrictMonoOn f P := shrinkPart_strictMonoOn (hd.trans_le (Nat.le_add_right d 3)) ha had
  have hsup (s : Multiset ℕ) (hs : s ∈ fixedPerimeterPartitions n)
      (hr : ∀ x ∈ s, x ∈ P) : (pad s).sup = f s.sup := by
    refine le_antisymm (sup_le.mpr ?_) (le_sup ?_)
    · intro x hx
      rcases mem_add.mp hx with hx | hx
      · rw [eq_of_mem_replicate hx]
        exact (shrinkPart_bounds ha had (hr _ (largest_mem hn hs))).1
      · obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
        exact hf.monotoneOn (hr _ hy) (hr _ (largest_mem hn hs)) (le_sup hy)
    · exact mem_add.mpr (Or.inr (mem_map_of_mem f (largest_mem hn hs)))
  have leftInv (s : Multiset ℕ) (hs : ∀ x ∈ s, x ∈ P) :
      (s.map f).map (Function.invFunOn f P) = s := by
    rw [map_map]
    exact (map_congr rfl (fun x hx => hf.injOn.leftInvOn_invFunOn (hs x hx))).trans (map_id' s)
  refine Finset.card_le_card_of_injOn pad ?_ ?_
  · intro s hs
    obtain ⟨hp, hr⟩ := Finset.mem_filter.mp hs
    have hper := (mem_fixedPerimeterPartitions.mp hp).2
    have hle : f s.sup ≤ s.sup := (shrinkPart_bounds ha had (hr _ (largest_mem hn hp))).2.1
    have hparts (x : ℕ) (hx : x ∈ pad s) : a ≤ x ∧ (x % M = a ∨ x % M = M - a) := by
      rcases mem_add.mp hx with hx | hx
      · rw [eq_of_mem_replicate hx]
        exact ⟨le_rfl, Or.inl (Nat.mod_eq_of_lt (by omega))⟩
      · obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
        exact ⟨(shrinkPart_bounds ha had (hr y hy)).1, (shrinkPart_bounds ha had (hr y hy)).2.2⟩
    refine Finset.mem_filter.mpr ⟨mem_fixedPerimeterPartitions.mpr ⟨?_, ?_⟩,
      fun x hx => (hparts x hx).2⟩
    · exact fun x hx => ha.trans_le (hparts x hx).1
    · rw [hsup s hp hr]
      simp only [pad, card_add, card_replicate, card_map]
      omega
  · intro s hs t ht heq
    obtain ⟨hsp, hsr⟩ := Finset.mem_filter.mp hs
    obtain ⟨htp, htr⟩ := Finset.mem_filter.mp ht
    have h := congrArg Multiset.sup heq
    rw [hsup s hsp hsr, hsup t htp htr] at h
    have hmax : s.sup = t.sup :=
      hf.injOn (hsr _ (largest_mem hn hsp)) (htr _ (largest_mem hn htp)) h
    change replicate (s.sup - f s.sup) a + s.map f = replicate (t.sup - f t.sup) a + t.map f at heq
    rw [hmax] at heq
    have hmap := add_left_cancel heq
    exact (leftInv s hsr).symm.trans ((congrArg (map (Function.invFunOn f P)) hmap).trans
      (leftInv t htr))

/-- **Monotonicity of fixed perimeter counts with parts $\equiv \pm a \pmod{d+3}$.** For natural
numbers $d$, $a$ and $n$, let $\ell_d^{(a)}(n)$ be the number of partitions of perimeter $n$
(largest part plus number of parts minus $1$) into parts congruent to $a$ or $-a$ modulo $d + 3$.
If $d$, $n$ and $a$ are positive with $a < (d + 3)/2$, then
$\ell_d^{(a)}(n) \le \ell_d^{(a)}(n + 1)$ and $\ell_{d+1}^{(a)}(n) \le \ell_d^{(a)}(n)$.

Source: Ling Chen, Isabelle Hernandez, Zain Shields, and Holly Swisher, *Analogues of Alder-Type
Partition Inequalities for Fixed Perimeter Partitions*, INTEGERS 24 (2024), Article A102,
Proposition 1. -/
public theorem perimeterPMResidueCount_shift_inequalities {d a n : ℕ} (hd : 0 < d)
    (hn : 0 < n) (ha : 0 < a) (had : 2 * a < d + 3) :
    perimeterPMResidueCount d a n ≤ perimeterPMResidueCount d a (n + 1) ∧
      perimeterPMResidueCount (d + 1) a n ≤ perimeterPMResidueCount d a n := by
  exact ⟨perimeter_step hn ha had, modulus_step hd hn ha had⟩

end MetaMathlibExt
