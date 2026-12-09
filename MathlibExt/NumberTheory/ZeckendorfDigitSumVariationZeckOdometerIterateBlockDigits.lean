/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZeckendorfOdometer
import MathlibExt.NumberTheory.ZeckendorfNewInformationZone
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Adding `r` across a window of four zero digits

The theorem `zeckOdometer_iterate_block_digits` describes the digits $\ell + 1, \dots, \ell + 4$
of $x + r = T^r(x)$, where $T$ is the Zeckendorf odometer, $x$ is a Zeckendorf-adic integer with
zeros at these four indices, $\ell \ge 2$, and $r < F_{\ell+3}$ has the digit $r_{\ell+2} = 1$.
Either these digits of $x + r$ are those of $r$, or $(x + r)_{\ell+1} = 0$ and
$(x + r)_{\ell+3} = 1$.

The proof writes $r = (F_{\ell+2} - 1) + (r' + 1)$ with $r' = r - F_{\ell+2} < F_{\ell+1}$.
Let $v < F_{\ell+1}$ be the value of the digits of $x$ up to index $\ell$. Adding first $r' + 1$
and then $F_{\ell+2} - 1$ with `zeckOdometer_iterate_eq_of_two_zeros` at level $\ell + 1$, both
steps see zeros at $\ell + 3$ and $\ell + 4$: after the first step the digits up to $\ell + 3$
are those of $v + r' + 1 < F_{\ell+3}$, and the odometer maps $\mathbb{X}$ to itself. Hence the
digits up to $\ell + 3$ of $x + r$ are those of the natural number $v + r$, and its digit
$\ell + 4$ is $x_{\ell+4} = 0$. Finally $v + r$ is $F_{\ell+2} + w$ or $F_{\ell+3} + w$ with
$w < F_{\ell+1}$, which gives the two cases.

## References

* Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
  An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
  (2024), Article 24.3.2, Lemma 11.
-/

namespace MetaMathlibExt

namespace zeckOdometer_iterate_block_digits

/-- The odometer maps Zeckendorf-adic integers to Zeckendorf-adic integers. -/
private theorem zeckOdometer_mem {x : ℕ → Bool} (hx : x ∈ zeckAdic) :
    zeckOdometer x ∈ zeckAdic := by
  obtain ⟨h0, h1, hc⟩ := hx
  refine ⟨Bool.eq_false_iff.mpr fun h => ?_, Bool.eq_false_iff.mpr fun h => ?_, fun k => ?_⟩
  · rw [zeckOdometer_apply_eq_true_iff] at h
    grind
  · rw [zeckOdometer_apply_eq_true_iff] at h
    grind
  · cases ha : zeckOdometer x k
    · exact Or.inl rfl
    · refine Or.inr (Bool.eq_false_iff.mpr fun hb => ?_)
      rw [zeckOdometer_apply_eq_true_iff] at ha hb
      have := hc k
      grind

end zeckOdometer_iterate_block_digits

open zeckOdometer_iterate_block_digits in
/-- **Adding $r$ across a window of four zero digits.** Write $F_j$ for the Fibonacci numbers
($F_1 = F_2 = 1$). For $r \in \mathbb{N}$ let $Z(r)$ be the set of indices in the Zeckendorf
representation $r = \sum_{j \in Z(r)} F_j$ (all indices $\ge 2$, no two consecutive), and let
$r_j = 1$ if $j \in Z(r)$ and $r_j = 0$ otherwise. Let $\mathbb{X} \subseteq \{0,1\}^{\mathbb{N}}$
be the set of Zeckendorf-adic integers (sequences with $x_0 = x_1 = 0$ and no two consecutive
ones), and write $x + n = T^n(x)$ for the $n$-th iterate of the Zeckendorf odometer $T$. Let
$x \in \mathbb{X}$ and $\ell \ge 2$ with $x_{\ell+1} = x_{\ell+2} = x_{\ell+3} = x_{\ell+4} = 0$,
and let $r < F_{\ell+3}$ with $r_{\ell+2} = 1$. Then either $(x + r)_{\ell+k} = r_{\ell+k}$ for
$k = 1, 2, 3, 4$, or $(x + r)_{\ell+1} = 0$ and $(x + r)_{\ell+3} = 1$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Lemma 11 (`jis-2024-24.3.2-lem-11`). -/
public theorem zeckOdometer_iterate_block_digits {x : ℕ → Bool} (hx : x ∈ zeckAdic)
    {ℓ r : ℕ} (hℓ : 2 ≤ ℓ) (hx0 : ∀ k, 1 ≤ k → k ≤ 4 → x (ℓ + k) = false)
    (hr : ℓ + 2 ∈ Nat.zeckendorf r) (hrlt : r < Nat.fib (ℓ + 3)) :
    (∀ k, 1 ≤ k → k ≤ 4 → zeckOdometer^[r] x (ℓ + k) = decide (ℓ + k ∈ Nat.zeckendorf r)) ∨
      (zeckOdometer^[r] x (ℓ + 1) = false ∧ zeckOdometer^[r] x (ℓ + 3) = true) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + 2 := ⟨ℓ - 2, by omega⟩
  replace hrlt : r < Nat.fib (j + 5) := hrlt
  replace hr : j + 4 ∈ Nat.zeckendorf r := hr
  have f4 : Nat.fib (j + 4) = Nat.fib (j + 2) + Nat.fib (j + 3) := Nat.fib_add_two
  have f5 : Nat.fib (j + 5) = Nat.fib (j + 3) + Nat.fib (j + 4) := Nat.fib_add_two
  have hpos : 0 < Nat.fib (j + 2) := Nat.fib_pos.2 (by omega)
  have x1 : x (j + 3) = false := hx0 1 le_rfl (by omega)
  have x2 : x (j + 4) = false := hx0 2 (by omega) (by omega)
  have x3 : x (j + 5) = false := hx0 3 (by omega) (by omega)
  have x4 : x (j + 6) = false := hx0 4 (by omega) le_rfl
  have hrge : Nat.fib (j + 4) ≤ r := by
    simpa only [Nat.sum_zeckendorf_fib] using
      List.le_sum_of_mem (List.mem_map_of_mem (f := Nat.fib) hr)
  obtain ⟨r', rfl⟩ : ∃ r', r = Nat.fib (j + 4) + r' := ⟨r - Nat.fib (j + 4), by omega⟩
  have hr' : r' < Nat.fib (j + 3) := by omega
  have hrz : Nat.zeckendorf (Nat.fib (j + 4) + r') = (j + 4) :: Nat.zeckendorf r' := by
    have hg : Nat.greatestFib (Nat.fib (j + 4) + r') = j + 4 := by
      apply Nat.le_antisymm
      · apply Nat.lt_add_one_iff.mp
        apply Nat.greatestFib_lt.mpr
        change Nat.fib (j + 4) + r' < Nat.fib (j + 5)
        omega
      · exact Nat.le_greatestFib.mpr (by omega)
    rw [Nat.zeckendorf_of_pos (by omega), hg, Nat.add_sub_cancel_left]
  have hV : zeckAdicPrefixValue (j + 3) x < Nat.fib (j + 3) := by
    have e1 : zeckAdicPrefixValue (j + 3) x = zeckAdicPrefixValue (j + 2) x +
        if x (j + 4) = true then Nat.fib (j + 4) else 0 := zeckAdicPrefixValue_succ (j + 2) x
    have e0 : zeckAdicPrefixValue (j + 2) x = zeckAdicPrefixValue (j + 1) x +
        if x (j + 3) = true then Nat.fib (j + 3) else 0 := zeckAdicPrefixValue_succ (j + 1) x
    let s := (Finset.Icc 2 (j + 2)).filter (fun i => x i = true)
    let l := s.sort (· ≥ ·)
    have hmem (i : ℕ) : i ∈ l ↔ 2 ≤ i ∧ i ≤ j + 2 ∧ x i = true := by
      simp only [l, Finset.mem_sort, s, Finset.mem_filter, Finset.mem_Icc]
      tauto
    have hp : l.Pairwise (fun a b => b + 2 ≤ a) :=
      (s.sortedGT_sort.pairwise).imp_of_mem fun {a b} ha hb hab => by
        obtain ⟨-, -, hxa⟩ := (hmem a).mp ha
        obtain ⟨-, -, hxb⟩ := (hmem b).mp hb
        have hnext := (hx.2.2 b).resolve_left (by simp [hxb])
        have hne : a ≠ b + 1 := fun h => by rw [← h, hxa] at hnext; contradiction
        omega
    have hrep : l.IsZeckendorfRep := by
      apply List.Pairwise.isChain
      refine List.pairwise_append.mpr ⟨hp, by simp, ?_⟩
      intro a ha b hb
      have := (hmem a).mp ha
      simp only [List.mem_singleton] at hb
      omega
    have hval : (l.map Nat.fib).sum = zeckAdicPrefixValue (j + 1) x := by
      rw [← List.sum_toFinset _ (s.sort_nodup (· ≥ ·)), Finset.sort_toFinset]
      simp only [s, Finset.sum_filter, zeckAdicPrefixValue]
    have : zeckAdicPrefixValue (j + 1) x < Nat.fib (j + 3) := by
      rw [← hval]
      apply hrep.sum_fib_lt
      intro i hi
      have := List.mem_of_mem_head? hi
      simp only [List.mem_append, List.mem_singleton] at this
      rcases this with hi | rfl
      · have := (hmem i).mp hi
        omega
      · omega
    simp only [x1, x2, Bool.false_eq_true, ite_false, add_zero] at e0 e1
    omega
  have hy := zeckOdometer_iterate_eq_of_two_zeros hx (ℓ := j + 3) (r := r' + 1) (by omega)
    (show r' + 1 < Nat.fib (j + 4) by omega) x3 x4
  change ∀ k, zeckOdometer^[r' + 1] x k = if k ≤ j + 5 then
    zeckAdicOfNat (zeckAdicPrefixValue (j + 3) x + (r' + 1)) k else x k at hy
  have hn : zeckAdicPrefixValue (j + 3) x + (r' + 1) < Nat.fib (j + 5) := by omega
  have hy5 : zeckOdometer^[r' + 1] x (j + 5) = false := by
    rw [hy, ite_eq_left le_rfl]
    apply decide_eq_false
    intro h
    have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := Nat.fib) h)
    simp only [Nat.sum_zeckendorf_fib] at hle
    omega
  have hy6 : zeckOdometer^[r' + 1] x (j + 6) = false := by
    rw [hy, ite_eq_right (by omega), x4]
  have hmaps : Set.MapsTo zeckOdometer zeckAdic zeckAdic := fun _ hy => zeckOdometer_mem hy
  have hz := zeckOdometer_iterate_eq_of_two_zeros (hmaps.iterate (r' + 1) hx) (ℓ := j + 3)
    (r := Nat.fib (j + 4) - 1) (by omega)
    (show Nat.fib (j + 4) - 1 < Nat.fib (j + 4) by omega) hy5 hy6
  change ∀ k, zeckOdometer^[Nat.fib (j + 4) - 1] (zeckOdometer^[r' + 1] x) k =
    if k ≤ j + 5 then zeckAdicOfNat (zeckAdicPrefixValue (j + 3) (zeckOdometer^[r' + 1] x) +
      (Nat.fib (j + 4) - 1)) k else zeckOdometer^[r' + 1] x k at hz
  have hW : zeckAdicPrefixValue (j + 3) (zeckOdometer^[r' + 1] x) =
      zeckAdicPrefixValue (j + 3) x + (r' + 1) := by
    let n := zeckAdicPrefixValue (j + 3) x + (r' + 1)
    have hp := Nat.isZeckendorfRep_zeckendorf n
    have : IsTrans ℕ (fun a b => b + 2 ≤ a) := ⟨fun _ _ _ h₁ h₂ => by omega⟩
    have hpair := hp.pairwise
    have hnd : (Nat.zeckendorf n).Nodup :=
      (List.pairwise_append.mp hpair).1.imp fun h => by omega
    have hsub : (Nat.zeckendorf n).toFinset ⊆ Finset.Icc 2 (j + 4) := by
      intro i hi
      have himem := List.mem_toFinset.mp hi
      have h2 := (List.pairwise_append.mp hpair).2.2 i himem 0 (by simp)
      have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := Nat.fib) himem)
      simp only [Nat.sum_zeckendorf_fib] at hle
      have hlt : i < j + 5 := by
        by_contra h
        have := Nat.fib_mono (show j + 5 ≤ i by omega)
        change n < Nat.fib (j + 5) at hn
        omega
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    change (∑ i ∈ Finset.Icc 2 (j + 4),
      if zeckOdometer^[r' + 1] x i = true then Nat.fib i else 0) = n
    calc
      _ = ∑ i ∈ Finset.Icc 2 (j + 4),
          if i ∈ (Nat.zeckendorf n).toFinset then Nat.fib i else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hy, ite_eq_left (show i ≤ j + 5 by simp only [Finset.mem_Icc] at hi; omega)]
        simp [zeckAdicOfNat, n]
      _ = n := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub,
          List.sum_toFinset _ hnd, Nat.sum_zeckendorf_fib]
  rw [hW] at hz
  have hit : zeckOdometer^[Nat.fib (j + 4) + r'] x =
      zeckOdometer^[Nat.fib (j + 4) - 1] (zeckOdometer^[r' + 1] x) := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  have hlow (k : ℕ) (hk : k ≤ j + 5) : zeckOdometer^[Nat.fib (j + 4) + r'] x k =
      zeckAdicOfNat (Nat.fib (j + 4) + (zeckAdicPrefixValue (j + 3) x + r')) k := by
    rw [hit, hz, ite_eq_left hk, show zeckAdicPrefixValue (j + 3) x + (r' + 1) +
      (Nat.fib (j + 4) - 1) = Nat.fib (j + 4) + (zeckAdicPrefixValue (j + 3) x + r') by omega]
  have h6 : zeckOdometer^[Nat.fib (j + 4) + r'] x (j + 6) = false := by
    rw [hit, hz, ite_eq_right (by omega), hy6]
  rw [hrz]
  by_cases hs : zeckAdicPrefixValue (j + 3) x + r' < Nat.fib (j + 3)
  · left
    have hN : Nat.zeckendorf (Nat.fib (j + 4) +
        (zeckAdicPrefixValue (j + 3) x + r')) =
        (j + 4) :: Nat.zeckendorf (zeckAdicPrefixValue (j + 3) x + r') := by
      have hg : Nat.greatestFib (Nat.fib (j + 4) +
          (zeckAdicPrefixValue (j + 3) x + r')) = j + 4 := by
        apply Nat.le_antisymm
        · apply Nat.lt_add_one_iff.mp
          apply Nat.greatestFib_lt.mpr
          change Nat.fib (j + 4) + (zeckAdicPrefixValue (j + 3) x + r') < Nat.fib (j + 5)
          omega
        · exact Nat.le_greatestFib.mpr (by omega)
      rw [Nat.zeckendorf_of_pos (by omega), hg, Nat.add_sub_cancel_left]
    intro k hk1 hk4
    obtain rfl | rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    · rw [hlow _ (by omega), zeckAdicOfNat, hN]
      have h1 : j + 2 + 1 ∉ Nat.zeckendorf (zeckAdicPrefixValue (j + 3) x + r') :=
        fun h => by
          have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := Nat.fib) h)
          simp only [Nat.sum_zeckendorf_fib, Nat.add_assoc, Nat.reduceAdd] at hle
          omega
      have h2 : j + 2 + 1 ∉ Nat.zeckendorf r' := fun h => by
        have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := Nat.fib) h)
        simp only [Nat.sum_zeckendorf_fib, Nat.add_assoc, Nat.reduceAdd] at hle
        omega
      simp [h1, h2]
    · rw [hlow _ (by omega), zeckAdicOfNat, hN]
      simp
    · rw [hlow _ (by omega), zeckAdicOfNat, hN]
      have h1 : j + 2 + 3 ∉ Nat.zeckendorf (zeckAdicPrefixValue (j + 3) x + r') :=
        fun h => by
          have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := Nat.fib) h)
          simp only [Nat.sum_zeckendorf_fib, Nat.add_assoc, Nat.reduceAdd] at hle
          have := Nat.fib_mono (show j + 3 ≤ j + 2 + 3 by omega)
          omega
      have h2 : j + 2 + 3 ∉ Nat.zeckendorf r' := fun h => by
        have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := Nat.fib) h)
        simp only [Nat.sum_zeckendorf_fib, Nat.add_assoc, Nat.reduceAdd] at hle
        have := Nat.fib_mono (show j + 3 ≤ j + 2 + 3 by omega)
        omega
      simp [h1, h2]
    · rw [show j + 2 + 4 = j + 6 by omega, h6]
      have h2 : j + 6 ∉ Nat.zeckendorf r' := fun h => by
        have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := Nat.fib) h)
        simp only [Nat.sum_zeckendorf_fib] at hle
        have := Nat.fib_mono (show j + 3 ≤ j + 6 by omega)
        omega
      simp [h2]
  · right
    have hw : zeckAdicPrefixValue (j + 3) x + r' - Nat.fib (j + 3) < Nat.fib (j + 3) := by
      omega
    have hN : Nat.zeckendorf (Nat.fib (j + 4 + 1) +
        (zeckAdicPrefixValue (j + 3) x + r' - Nat.fib (j + 3))) =
        (j + 4 + 1) :: Nat.zeckendorf
          (zeckAdicPrefixValue (j + 3) x + r' - Nat.fib (j + 3)) := by
      have hf6 : Nat.fib (j + 6) = Nat.fib (j + 4) + Nat.fib (j + 5) := Nat.fib_add_two
      have hf : Nat.fib (j + 3) ≤ Nat.fib (j + 4) := Nat.fib_mono (by omega)
      have hg : Nat.greatestFib (Nat.fib (j + 4 + 1) +
          (zeckAdicPrefixValue (j + 3) x + r' - Nat.fib (j + 3))) = j + 4 + 1 := by
        apply Nat.le_antisymm
        · apply Nat.lt_add_one_iff.mp
          apply Nat.greatestFib_lt.mpr
          change Nat.fib (j + 5) +
            (zeckAdicPrefixValue (j + 3) x + r' - Nat.fib (j + 3)) < Nat.fib (j + 6)
          omega
        · apply Nat.le_greatestFib.mpr
          omega
      have hpositive : 0 < Nat.fib (j + 4 + 1) +
          (zeckAdicPrefixValue (j + 3) x + r' - Nat.fib (j + 3)) := by
        have := Nat.fib_pos.mpr (show 0 < j + 4 + 1 by omega)
        omega
      rw [Nat.zeckendorf_of_pos hpositive, hg, Nat.add_sub_cancel_left]
    have he : Nat.fib (j + 4) + (zeckAdicPrefixValue (j + 3) x + r') =
        Nat.fib (j + 4 + 1) + (zeckAdicPrefixValue (j + 3) x + r' - Nat.fib (j + 3)) := by
      rw [show j + 4 + 1 = j + 5 by rfl]
      omega
    constructor
    · rw [hlow _ (by omega), zeckAdicOfNat, he, hN]
      have h1 : j + 2 + 1 ∉ Nat.zeckendorf (zeckAdicPrefixValue (j + 3) x + r' - Nat.fib (j + 3)) :=
        fun h => by
          have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := Nat.fib) h)
          simp only [Nat.sum_zeckendorf_fib, Nat.add_assoc, Nat.reduceAdd] at hle
          omega
      simp [h1]
    · rw [hlow _ (by omega), zeckAdicOfNat, he, hN]
      simp

end MetaMathlibExt
