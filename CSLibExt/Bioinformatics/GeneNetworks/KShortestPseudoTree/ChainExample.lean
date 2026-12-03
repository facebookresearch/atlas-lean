/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.GeneNetworks.KShortestPseudoTree.Basic

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graphs whose k-shortest-paths pseudo trees have quadratically many nodes

For `q ≥ 2` the graph `ChainExample.graph q` on `Fin (2 * q + 1)` has a source `0`, a chain
`0 → q → q - 1 → ⋯ → 1` of vertices `A_i = i`, a chain `q + 1 → q + 2 → ⋯ → 2q` of vertices
`B_j = q + j`, an edge `i → q + 1` of length `(q + 1) i` from every `A_i` to `B_1`, and an edge
`2q → i` of length `i` from `B_q` to every `A_i`; all other edges have length `0`. Distinct simple
paths from `0` to the same vertex have distinct lengths, and for `1 ≤ i < q` the second shortest
simple path to `A_i` leaves the first chain at `A_{i+1}` and runs through all of the second chain,
so the pseudo tree for any `k ≥ 2` has at least `(q - 1) q` nodes. This is a variant of the
construction of Shih and Parthasarathy (2012, Fig. 3), with one path per vertex instead of `k - 1`
and distinct path lengths.

The simple paths from `0` are classified first as lists of natural numbers (`isForm_of_chain`).
-/

namespace Cslib.Bioinformatics.GeneNetworks.KShortestPseudoTree.ChainExample

/-! ### The graph on the natural numbers -/

-- The edges: the source to `A_q`, the first chain, the exits to `B_1`, the second chain and the
-- returns from `B_q`.
private def adjN (q u v : ℕ) : Prop :=
  (u = 0 ∧ v = q) ∨ (2 ≤ u ∧ u ≤ q ∧ v + 1 = u) ∨ (1 ≤ u ∧ u ≤ q ∧ v = q + 1) ∨
    (q + 1 ≤ u ∧ u < 2 * q ∧ v = u + 1) ∨ (u = 2 * q ∧ 1 ≤ v ∧ v ≤ q)

-- The edge lengths: `(q + 1) u` for the exit from `A_u`, `v` for the return to `A_v`, else `0`.
private def lenN (q u v : ℕ) : ℕ :=
  if 1 ≤ u ∧ u ≤ q ∧ v = q + 1 then (q + 1) * u else if u = 2 * q ∧ 1 ≤ v ∧ v ≤ q then v else 0

-- The descending run `hi, hi - 1, …, lo`.
private def desc (hi lo : ℕ) : List ℕ := (List.range' lo (hi + 1 - lo)).reverse

-- The path `0, q, q - 1, …, m` along the first chain (just `[0]` for `m = q + 1`).
private def C (q m : ℕ) : List ℕ := 0 :: desc q m

-- The path along the first chain to `A_m`, then to `B_1` and along the second chain to `B_l`.
private def D (q m l : ℕ) : List ℕ := C q m ++ List.range' (q + 1) l

-- The path along the first chain to `A_m`, through all of the second chain, back to `A_j` and down
-- the first chain to `A_i`.
private def E (q m j i : ℕ) : List ℕ := C q m ++ List.range' (q + 1) q ++ desc j i

-- The lists of these three shapes, with their parameters in range.
private def IsForm (q : ℕ) (p : List ℕ) : Prop :=
  (∃ m, 1 ≤ m ∧ m ≤ q + 1 ∧ p = C q m) ∨
  (∃ m l, 1 ≤ m ∧ m ≤ q ∧ 1 ≤ l ∧ l ≤ q ∧ p = D q m l) ∨
  (∃ m j i, 1 ≤ i ∧ i ≤ j ∧ j < m ∧ m ≤ q ∧ p = E q m j i)

private theorem mem_desc {hi lo x : ℕ} : x ∈ desc hi lo ↔ lo ≤ x ∧ x ≤ hi := by
  simp only [desc, List.mem_reverse, List.mem_range'_1]
  omega

private theorem desc_self (i : ℕ) : desc i i = [i] := by
  simp [desc]

private theorem desc_eq_nil {hi lo : ℕ} (h : hi < lo) : desc hi lo = [] := by
  simp only [desc, List.reverse_eq_nil_iff, List.range'_eq_nil_iff]
  omega

private theorem desc_append {hi lo : ℕ} (h1 : 1 ≤ lo) (h2 : lo ≤ hi + 1) :
    desc hi lo ++ [lo - 1] = desc hi (lo - 1) := by
  have : hi + 1 - (lo - 1) = (hi + 1 - lo) + 1 := by omega
  rw [desc, desc, this, List.range'_succ, Nat.sub_add_cancel h1, List.reverse_cons]

private theorem getLast?_desc {hi lo : ℕ} (h : lo ≤ hi) : (desc hi lo).getLast? = some lo := by
  have : hi + 1 - lo = (hi - lo) + 1 := by omega
  rw [desc, this, List.range'_succ, List.reverse_cons, List.getLast?_append,
    List.getLast?_singleton]
  rfl

private theorem head?_desc {hi lo : ℕ} (h : lo ≤ hi) : (desc hi lo).head? = some hi := by
  rw [desc, List.head?_reverse, List.getLast?_range']
  split_ifs with h'
  · omega
  · congr 1
    omega

private theorem mem_range'_iff {s l x : ℕ} : x ∈ List.range' s l ↔ s ≤ x ∧ x < s + l := by
  simp only [List.mem_range'_1]

private theorem getLast?_range'_of_pos {s l : ℕ} (h : 1 ≤ l) :
    (List.range' s l).getLast? = some (s + l - 1) := by
  rw [List.getLast?_range']
  split_ifs with h'
  · omega
  · rfl

private theorem range'_append_one (s l : ℕ) :
    List.range' s l ++ [s + l] = List.range' s (l + 1) := by
  rw [List.range'_concat, Nat.one_mul]

private theorem mem_C {q m x : ℕ} : x ∈ C q m ↔ x = 0 ∨ (m ≤ x ∧ x ≤ q) := by
  simp [C, mem_desc]

private theorem getLast?_C {q m : ℕ} (h2 : m ≤ q) : (C q m).getLast? = some m := by
  rw [C, List.getLast?_cons, getLast?_desc h2]
  rfl

private theorem C_succ (q : ℕ) : C q (q + 1) = [0] := by
  rw [C, desc_eq_nil (Nat.lt_succ_self q)]

private theorem getLast?_D {q m l : ℕ} (hl : 1 ≤ l) : (D q m l).getLast? = some (q + l) := by
  have hne : List.range' (q + 1) l ≠ [] := by
    rw [Ne, List.range'_eq_nil_iff]
    omega
  rw [D, List.getLast?_append_of_ne_nil _ hne, getLast?_range'_of_pos hl]
  congr 1
  omega

private theorem getLast?_E {q m j i : ℕ} (h : i ≤ j) : (E q m j i).getLast? = some i := by
  have hne : desc j i ≠ [] := by
    intro h'
    have := (mem_desc (hi := j) (lo := i) (x := i)).mpr ⟨le_rfl, h⟩
    rw [h'] at this
    simp at this
  rw [E, List.getLast?_append_of_ne_nil _ hne, getLast?_desc h]

private theorem mem_D {q m l x : ℕ} :
    x ∈ D q m l ↔ x ∈ C q m ∨ (q + 1 ≤ x ∧ x < q + 1 + l) := by
  rw [D, List.mem_append, mem_range'_iff]

private theorem mem_E {q m j i x : ℕ} :
    x ∈ E q m j i ↔ x ∈ C q m ∨ (q + 1 ≤ x ∧ x < q + 1 + q) ∨ (i ≤ x ∧ x ≤ j) := by
  rw [E, List.mem_append, List.mem_append, mem_range'_iff, mem_desc, or_assoc]

-- Every simple path from `0` in the graph on the natural numbers has one of the three shapes.
private theorem isForm_of_chain {q : ℕ} (hq : 1 ≤ q) (p : List ℕ) :
    p.head? = some 0 → p.IsChain (adjN q) → p.Nodup → IsForm q p := by
  induction p using List.reverseRecOn with
  | nil => intro h; simp at h
  | append_singleton p v ih =>
    intro hhead hchain hnodup
    by_cases hp : p = []
    · subst hp
      have hv : v = 0 := by simpa using hhead
      subst v
      exact Or.inl ⟨q + 1, by omega, le_rfl, (C_succ q).symm⟩
    have hhead' : p.head? = some 0 := by
      rwa [List.head?_append_of_ne_nil _ hp] at hhead
    obtain ⟨hchain', -, hadj⟩ := List.isChain_append.mp hchain
    have hnodup' : p.Nodup := (List.nodup_append.mp hnodup).1
    have hvp : v ∉ p := fun h => (List.nodup_append.mp hnodup).2.2 v h v (by simp) rfl
    have hadj' : ∀ u, p.getLast? = some u → adjN q u v := fun u hu =>
      hadj u (by rw [hu]; rfl) v (by simp)
    rcases ih hhead' hchain' hnodup' with ⟨m, hm1, hm2, rfl⟩ | ⟨m, l, hm1, hm2, hl1, hl2, rfl⟩ |
      ⟨m, j, i, hi1, hij, hjm, hm2, rfl⟩
    · rcases Nat.lt_or_ge q m with hmq | hmq
      · -- the path `[0]`
        have hm : m = q + 1 := by omega
        subst m
        rw [C_succ] at hadj' ⊢
        have h0 := hadj' 0 rfl
        unfold adjN at h0
        have hv : v = q := by omega
        subst v
        refine Or.inl ⟨q, hq, by omega, ?_⟩
        rw [C, desc_self]
        rfl
      · have h0 := hadj' m (getLast?_C hmq)
        unfold adjN at h0
        rcases h0 with h0 | h0 | h0 | h0 | h0
        · omega
        · refine Or.inl ⟨m - 1, by omega, by omega, ?_⟩
          have hv : v = m - 1 := by omega
          rw [hv, C, C, List.cons_append, desc_append hm1 (by omega)]
        · refine Or.inr (Or.inl ⟨m, 1, hm1, hmq, le_rfl, hq, ?_⟩)
          rw [D, h0.2.2, List.range'_one]
        · omega
        · omega
    · have h0 := hadj' (q + l) (getLast?_D hl1)
      unfold adjN at h0
      rcases h0 with h0 | h0 | h0 | h0 | h0
      · omega
      · omega
      · omega
      · refine Or.inr (Or.inl ⟨m, l + 1, hm1, hm2, by omega, by omega, ?_⟩)
        have hv : v = q + 1 + l := by omega
        rw [hv, D, D, List.append_assoc, range'_append_one]
      · have hlq : l = q := by omega
        subst l
        have hvm : v < m := by
          by_contra hvm
          exact hvp (mem_D.mpr (Or.inl (mem_C.mpr (Or.inr ⟨by omega, h0.2.2⟩))))
        refine Or.inr (Or.inr ⟨m, v, v, h0.2.1, le_rfl, hvm, hm2, ?_⟩)
        rw [E, D, desc_self]
    · have h0 := hadj' i (getLast?_E hij)
      unfold adjN at h0
      rcases h0 with h0 | h0 | h0 | h0 | h0
      · omega
      · refine Or.inr (Or.inr ⟨m, j, i - 1, by omega, by omega, hjm, hm2, ?_⟩)
        have hv : v = i - 1 := by omega
        rw [hv, E, E, List.append_assoc, desc_append hi1 (by omega)]
      · exact absurd (mem_E.mpr (Or.inr (Or.inl ⟨by omega, by omega⟩))) (h0.2.2 ▸ hvp)
      · omega
      · omega

/-! ### The forms are simple paths, and their lengths -/

private theorem isChain_desc (hi lo : ℕ) : (desc hi lo).IsChain (fun a b => a = b + 1) := by
  rw [desc, List.isChain_reverse]
  exact List.isChain_range' lo _ 1

private theorem nodup_desc (hi lo : ℕ) : (desc hi lo).Nodup := by
  rw [desc, List.nodup_reverse]
  exact List.nodup_range'

private theorem isChain_C {q m : ℕ} (hm1 : 1 ≤ m) : (C q m).IsChain (adjN q) := by
  rw [C, List.isChain_cons]
  refine ⟨fun y hy => ?_, ?_⟩
  · have hmq : m ≤ q := by
      by_contra h
      rw [desc_eq_nil (by omega)] at hy
      simp at hy
    rw [head?_desc hmq] at hy
    cases hy
    exact Or.inl ⟨rfl, rfl⟩
  · refine (isChain_desc q m).imp_of_mem_imp fun a b ha hb hab => ?_
    have := mem_desc.mp ha
    have := mem_desc.mp hb
    exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)

private theorem isChain_range' {q l : ℕ} (hl : l ≤ q) :
    (List.range' (q + 1) l).IsChain (adjN q) := by
  refine (List.isChain_range' (q + 1) l 1).imp_of_mem_imp fun a b ha hb hab => ?_
  have := mem_range'_iff.mp ha
  have := mem_range'_iff.mp hb
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))

private theorem isChain_D {q m l : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ q) (hl2 : l ≤ q) :
    (D q m l).IsChain (adjN q) := by
  refine (isChain_C hm1).append (isChain_range' hl2) fun x hx y hy => ?_
  rw [getLast?_C hm2] at hx
  cases hx
  cases l with
  | zero => simp at hy
  | succ l =>
    rw [List.range'_succ] at hy
    cases hy
    exact Or.inr (Or.inr (Or.inl ⟨hm1, hm2, rfl⟩))

private theorem isChain_E {q m j i : ℕ} (hq : 1 ≤ q) (hi1 : 1 ≤ i) (hij : i ≤ j) (hjm : j < m)
    (hm2 : m ≤ q) : (E q m j i).IsChain (adjN q) := by
  refine (isChain_D (by omega) hm2 le_rfl).append ?_ fun x hx y hy => ?_
  · refine (isChain_desc j i).imp_of_mem_imp fun a b ha hb hab => ?_
    have := mem_desc.mp ha
    have := mem_desc.mp hb
    exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
  · rw [getLast?_D hq] at hx
    rw [head?_desc hij] at hy
    cases hx
    cases hy
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))

private theorem nodup_C {q m : ℕ} (hm1 : 1 ≤ m) : (C q m).Nodup := by
  rw [C, List.nodup_cons]
  exact ⟨fun h => by have := mem_desc.mp h; omega, nodup_desc q m⟩

private theorem nodup_D {q m l : ℕ} (hm1 : 1 ≤ m) : (D q m l).Nodup := by
  rw [D, List.nodup_append]
  refine ⟨nodup_C hm1, List.nodup_range', fun x hx y hy hxy => ?_⟩
  subst hxy
  have := mem_C.mp hx
  have := mem_range'_iff.mp hy
  omega

private theorem nodup_E {q m j i : ℕ} (hi1 : 1 ≤ i) (hjm : j < m) (hm2 : m ≤ q) :
    (E q m j i).Nodup := by
  rw [E, List.nodup_append]
  refine ⟨nodup_D (by omega), nodup_desc j i, fun x hx y hy hxy => ?_⟩
  subst hxy
  have := mem_desc.mp hy
  rcases mem_D.mp hx with hx | hx
  · have := mem_C.mp hx
    omega
  · omega

-- The edge lengths as real numbers.
private def dR (q u v : ℕ) : ℝ := (lenN q u v : ℝ)

private theorem pathLength_eq_zero {d : ℕ → ℕ → ℝ} :
    ∀ {l : List ℕ}, l.IsChain (fun a b => d a b = 0) → pathLength d l = 0
  | [], _ => rfl
  | [_], _ => rfl
  | u :: v :: l, h => by
    rw [List.isChain_cons_cons] at h
    rw [pathLength_cons_cons, h.1, pathLength_eq_zero h.2, add_zero]

private theorem pathLength_append {d : ℕ → ℕ → ℝ} {l₁ l₂ : List ℕ} {x y : ℕ}
    (hx : l₁.getLast? = some x) (hy : l₂.head? = some y) :
    pathLength d (l₁ ++ l₂) = pathLength d l₁ + d x y + pathLength d l₂ := by
  obtain ⟨l₁', rfl⟩ : ∃ l₁', l₁ = l₁' ++ [x] :=
    ⟨l₁.dropLast, (List.dropLast_append_getLast? (a := x) hx).symm⟩
  obtain ⟨t, rfl⟩ : ∃ t, l₂ = y :: t := by
    cases l₂ with
    | nil => simp at hy
    | cons a t => exact ⟨t, by rw [Option.some.inj hy]⟩
  rw [List.append_assoc, List.singleton_append, pathLength_append_cons, pathLength_cons_cons]
  ring

private theorem pathLength_desc {q hi lo : ℕ} (hhi : hi ≤ q) :
    pathLength (dR q) (desc hi lo) = 0 := by
  refine pathLength_eq_zero ((isChain_desc hi lo).imp_of_mem_imp fun a b ha hb hab => ?_)
  have := mem_desc.mp ha
  have := mem_desc.mp hb
  simp only [dR, lenN]
  split_ifs with h1 h2
  · exact absurd h1 (by omega)
  · exact absurd h2 (by omega)
  · simp

private theorem pathLength_range' (q l : ℕ) :
    pathLength (dR q) (List.range' (q + 1) l) = 0 := by
  refine pathLength_eq_zero ((List.isChain_range' (q + 1) l 1).imp_of_mem_imp
    fun a b ha hb hab => ?_)
  have := mem_range'_iff.mp ha
  have := mem_range'_iff.mp hb
  simp only [dR, lenN]
  split_ifs with h1 h2
  · exact absurd h1 (by omega)
  · exact absurd h2 (by omega)
  · simp

private theorem pathLength_C {q m : ℕ} (hq : 1 ≤ q) : pathLength (dR q) (C q m) = 0 := by
  by_cases hmq : m ≤ q
  · rw [C, show (0 :: desc q m) = [0] ++ desc q m from rfl,
      pathLength_append (x := 0) (y := q) rfl (head?_desc hmq), pathLength_desc le_rfl]
    simp only [pathLength_singleton, dR, lenN]
    split_ifs with h1 h2
    · exact absurd h1 (by omega)
    · exact absurd h2 (by omega)
    · simp
  · rw [C, desc_eq_nil (by omega)]
    rfl

private theorem pathLength_D {q m l : ℕ} (hq : 1 ≤ q) (hm1 : 1 ≤ m) (hm2 : m ≤ q) (hl1 : 1 ≤ l)
    (hl2 : l ≤ q) : pathLength (dR q) (D q m l) = ((q + 1) * m : ℕ) := by
  have hy : (List.range' (q + 1) l).head? = some (q + 1) := by
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    rw [List.range'_succ]
    rfl
  rw [D, pathLength_append (getLast?_C hm2) hy, pathLength_C hq, pathLength_range']
  unfold dR lenN
  split_ifs with h1 h2
  · push_cast
    ring
  · exact absurd h2.2.2 (by omega)
  · exact absurd ⟨hm1, hm2, rfl⟩ h1

private theorem pathLength_E {q m j i : ℕ} (hq : 1 ≤ q) (hi1 : 1 ≤ i) (hij : i ≤ j) (hjm : j < m)
    (hm2 : m ≤ q) : pathLength (dR q) (E q m j i) = ((q + 1) * m + j : ℕ) := by
  rw [E, show C q m ++ List.range' (q + 1) q = D q m q from rfl,
    pathLength_append (getLast?_D hq) (head?_desc hij), pathLength_D hq (by omega) hm2 hq le_rfl,
    pathLength_desc (by omega)]
  unfold dR lenN
  split_ifs with h1 h2
  · exact absurd h1 (by omega)
  · push_cast
    ring
  · exact absurd ⟨by omega, by omega, by omega⟩ h2

/-! ### The last vertex and the length determine the form -/

-- The form with last vertex `v` and length `L`.
private def decode (q v L : ℕ) : List ℕ :=
  if L = 0 then C q (if v = 0 then q + 1 else v)
  else if q < v then D q (L / (q + 1)) (v - q) else E q (L / (q + 1)) (L % (q + 1)) v

private theorem IsForm.exists_length {q : ℕ} (hq : 1 ≤ q) {f : List ℕ} (hf : IsForm q f) :
    ∃ L : ℕ, pathLength (dR q) f = L := by
  rcases hf with ⟨m, -, -, rfl⟩ | ⟨m, l, hm1, hm2, hl1, hl2, rfl⟩ |
    ⟨m, j, i, hi1, hij, hjm, hm2, rfl⟩
  · exact ⟨0, by rw [pathLength_C hq, Nat.cast_zero]⟩
  · exact ⟨_, pathLength_D hq hm1 hm2 hl1 hl2⟩
  · exact ⟨_, pathLength_E hq hi1 hij hjm hm2⟩

private theorem IsForm.eq_decode {q : ℕ} (hq : 1 ≤ q) {f : List ℕ} (hf : IsForm q f) {v L : ℕ}
    (hv : f.getLast? = some v) (hL : pathLength (dR q) f = L) : f = decode q v L := by
  rcases hf with ⟨m, hm1, hm2, rfl⟩ | ⟨m, l, hm1, hm2, hl1, hl2, rfl⟩ |
    ⟨m, j, i, hi1, hij, hjm, hm2, rfl⟩
  · rw [pathLength_C hq] at hL
    have hL0 : L = 0 := by exact_mod_cast hL.symm
    subst L
    rcases Nat.lt_or_ge q m with hmq | hmq
    · have hm : m = q + 1 := by omega
      subst m
      rw [C_succ] at hv
      have hv0 : v = 0 := by simpa using hv.symm
      subst v
      simp [decode, C_succ]
    · rw [getLast?_C hmq] at hv
      have := Option.some.inj hv
      subst v
      simp [decode, show m ≠ 0 by omega]
  · rw [pathLength_D hq hm1 hm2 hl1 hl2] at hL
    have hL' : L = (q + 1) * m := by exact_mod_cast hL.symm
    rw [getLast?_D hl1] at hv
    have := Option.some.inj hv
    subst v L
    have hpos : (q + 1) * m ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    simp only [decode, hpos, ↓reduceIte, show q < q + l by omega,
      Nat.mul_div_cancel_left m (Nat.succ_pos q), Nat.add_sub_cancel_left]
  · rw [pathLength_E hq hi1 hij hjm hm2] at hL
    have hL' : L = (q + 1) * m + j := by exact_mod_cast hL.symm
    rw [getLast?_E hij] at hv
    have := Option.some.inj hv
    subst v L
    have hpos : (q + 1) * m + j ≠ 0 := by
      have : 1 ≤ (q + 1) * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      omega
    have hdiv : ((q + 1) * m + j) / (q + 1) = m := by
      rw [Nat.mul_add_div (Nat.succ_pos q), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : ((q + 1) * m + j) % (q + 1) = j := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [decode, hpos, ↓reduceIte, show ¬ q < i by omega, hdiv, hmod]

-- Two forms with the same last vertex and the same length are equal.
private theorem IsForm.eq_of_getLast?_eq {q : ℕ} (hq : 1 ≤ q) {f f' : List ℕ} (hf : IsForm q f)
    (hf' : IsForm q f') (hlast : f.getLast? = f'.getLast?)
    (hlen : pathLength (dR q) f = pathLength (dR q) f') : f = f' := by
  obtain ⟨L, hL⟩ := hf.exists_length hq
  obtain ⟨v, hv⟩ : ∃ v, f.getLast? = some v := by
    rcases hf with ⟨m, -, -, rfl⟩ | ⟨m, l, -, -, -, -, rfl⟩ | ⟨m, j, i, -, -, -, -, rfl⟩ <;>
      exact Option.ne_none_iff_exists'.mp (by simp [C, D, E])
  rw [hf.eq_decode hq hv hL, hf'.eq_decode hq (hlast ▸ hv) (hlen ▸ hL)]

-- A form ending at `A_i` with `1 ≤ i < q` that is strictly shorter than the path `E q (i + 1) i i`
-- is the path along the first chain.
private theorem IsForm.eq_C_of_lt {q i : ℕ} (hq : 1 ≤ q) (hi1 : 1 ≤ i) (hiq : i < q)
    {f : List ℕ} (hf : IsForm q f) (hv : f.getLast? = some i)
    (hlt : pathLength (dR q) f < pathLength (dR q) (E q (i + 1) i i)) : f = C q i := by
  rw [pathLength_E hq hi1 le_rfl (by omega) (by omega)] at hlt
  rcases hf with ⟨m, hm1, hm2, rfl⟩ | ⟨m, l, hm1, hm2, hl1, hl2, rfl⟩ |
    ⟨m, j, i', hi1', hij, hjm, hm2, rfl⟩
  · rcases Nat.lt_or_ge q m with hmq | hmq
    · have hm : m = q + 1 := by omega
      subst m
      rw [C_succ] at hv
      have hv0 : (0 : ℕ) = i := by simpa using hv
      omega
    · rw [getLast?_C hmq] at hv
      have := Option.some.inj hv
      subst m
      rfl
  · rw [getLast?_D hl1] at hv
    have := Option.some.inj hv
    omega
  · rw [getLast?_E hij] at hv
    have := Option.some.inj hv
    subst i
    rw [pathLength_E hq hi1' hij hjm hm2] at hlt
    have hlt' : (q + 1) * m + j < (q + 1) * (i' + 1) + i' := by exact_mod_cast hlt
    rcases Nat.lt_or_ge m (i' + 2) with hm | hm
    · have hm' : m = i' + 1 := by omega
      subst m
      omega
    · have h1 : (q + 1) * (i' + 2) ≤ (q + 1) * m := Nat.mul_le_mul_left _ hm
      have h2 : (q + 1) * (i' + 2) = (q + 1) * (i' + 1) + (q + 1) := by ring
      omega

/-! ### The graph on `Fin (2 * q + 1)` -/

-- The example digraph on `Fin (2 * q + 1)`.
private def graph (q : ℕ) : Digraph (Fin (2 * q + 1)) where
  Adj u v := adjN q u v

-- Its edge lengths.
private def len (q : ℕ) (u v : Fin (2 * q + 1)) : ℝ := dR q u v

-- A list of natural numbers below `2 * q + 1` as a list of vertices.
private def toFin (q : ℕ) (l : List ℕ) : List (Fin (2 * q + 1)) :=
  l.map fun x => ⟨x % (2 * q + 1), Nat.mod_lt _ (by omega)⟩

private theorem map_val_toFin {q : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < 2 * q + 1) :
    (toFin q l).map Fin.val = l := by
  rw [toFin, List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun x hx => Nat.mod_eq_of_lt (h x hx)

private theorem pathLength_map {W : Type*} (d : ℕ → ℕ → ℝ) (f : W → ℕ) :
    ∀ l : List W, pathLength (fun a b => d (f a) (f b)) l = pathLength d (l.map f)
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    rw [pathLength_cons_cons, pathLength_map d f (b :: l)]
    rfl

private theorem pathLength_len {q : ℕ} (p : List (Fin (2 * q + 1))) :
    pathLength (len q) p = pathLength (dR q) (p.map Fin.val) :=
  pathLength_map (dR q) Fin.val p

private theorem isSimplePath_iff {q : ℕ} {s t : Fin (2 * q + 1)} {p : List (Fin (2 * q + 1))} :
    IsSimplePath (graph q) s t p ↔ (p.map Fin.val).head? = some s.val ∧
      (p.map Fin.val).getLast? = some t.val ∧ (p.map Fin.val).IsChain (adjN q) ∧
      (p.map Fin.val).Nodup := by
  unfold IsSimplePath
  rw [List.head?_map, List.getLast?_map, List.isChain_map, List.nodup_map_iff Fin.val_injective]
  have hinj := Option.map_injective (Fin.val_injective (n := 2 * q + 1))
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by rw [h1]; rfl, by rw [h2]; rfl, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨hinj (h1.trans rfl), hinj (h2.trans rfl), h3, h4⟩

private theorem isForm_of_mem_simplePaths {q : ℕ} (hq : 1 ≤ q) {t : Fin (2 * q + 1)}
    {p : List (Fin (2 * q + 1))} (hp : p ∈ simplePaths (graph q) 0 t) :
    IsForm q (p.map Fin.val) ∧ (p.map Fin.val).getLast? = some t.val := by
  obtain ⟨h1, h2, h3, h4⟩ := isSimplePath_iff.mp (mem_simplePaths.mp hp)
  exact ⟨isForm_of_chain hq _ h1 h3 h4, h2⟩

private theorem lt_of_mem_E {q m j i x : ℕ} (hjm : j < m) (hm2 : m ≤ q) (hx : x ∈ E q m j i) :
    x < 2 * q + 1 := by
  rcases mem_E.mp hx with hx | hx | hx
  · have := mem_C.mp hx
    omega
  · omega
  · omega

-- The vertex `A_i`.
private def vtx (q i : ℕ) (hi : i ≤ q) : Fin (2 * q + 1) := ⟨i, by omega⟩

-- For `1 ≤ i < q`, the path that leaves the first chain at `A_{i+1}`, runs through the second
-- chain and returns to `A_i` is among the two shortest simple paths to `A_i`.
private theorem mem_topPaths_two {q i : ℕ} (hq : 1 ≤ q) (hi1 : 1 ≤ i) (hiq : i < q) :
    toFin q (E q (i + 1) i i) ∈ topPaths (graph q) (len q) 0 2 (vtx q i hiq.le) := by
  have hval : (toFin q (E q (i + 1) i i)).map Fin.val = E q (i + 1) i i :=
    map_val_toFin fun x hx => lt_of_mem_E (by omega) (by omega) hx
  have hsimple : toFin q (E q (i + 1) i i) ∈ simplePaths (graph q) 0 (vtx q i hiq.le) := by
    refine mem_simplePaths.mpr (isSimplePath_iff.mpr ?_)
    rw [hval]
    exact ⟨rfl, getLast?_E le_rfl, isChain_E hq hi1 le_rfl (by omega) (by omega),
      nodup_E hi1 (by omega) (by omega)⟩
  rw [mem_topPaths]
  refine ⟨hsimple, ?_⟩
  have hsub : shorterPaths (graph q) (len q) 0 (vtx q i hiq.le) (toFin q (E q (i + 1) i i)) ⊆
      {toFin q (C q i)} := by
    intro p hp
    rw [mem_shorterPaths] at hp
    obtain ⟨hform, hlast⟩ := isForm_of_mem_simplePaths hq hp.1
    have hlt := hp.2
    rw [pathLength_len, pathLength_len, hval] at hlt
    have hC := hform.eq_C_of_lt hq hi1 hiq hlast hlt
    have hCval : (toFin q (C q i)).map Fin.val = C q i := by
      refine map_val_toFin fun x hx => ?_
      have := mem_C.mp hx
      omega
    rw [Finset.mem_singleton]
    exact List.map_injective_iff.mpr Fin.val_injective (hC.trans hCval.symm)
  exact (Finset.card_le_card hsub).trans_lt (by simp)

private theorem D_prefix_E {q m l j i : ℕ} (hl : l ≤ q) : D q m l <+: E q m j i := by
  have : List.range' (q + 1) q = List.range' (q + 1) l ++ List.range' (q + 1 + l) (q - l) := by
    rw [List.range'_append_1, Nat.add_sub_cancel' hl]
  rw [D, E, this, List.append_assoc, List.append_assoc, ← List.append_assoc]
  exact List.prefix_append _ _

-- **Graphs with quadratically many pseudo-tree nodes.** For every `k ≥ 2` and every `N` there is
-- a digraph with at least `N` vertices, nonnegative edge lengths and distinct lengths for distinct
-- simple paths from the source to the same vertex, whose pseudo tree has at least `n ^ 2 / 16`
-- nodes, where `n` is its number of vertices.
public theorem exists_card_pseudoTree_ge {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : Digraph W) (d : W → W → ℝ) (s : W),
      N ≤ Fintype.card W ∧ (∀ u v, G.Adj u v → 0 ≤ d u v) ∧
      (∀ a, Set.InjOn (pathLength d) (simplePaths G s a)) ∧
      (Fintype.card W : ℝ) ^ 2 / 16 ≤ (pseudoTree G d s k).card := by
  set q := N + 2 with hqdef
  have hq : 1 ≤ q := by omega
  refine ⟨Fin (2 * q + 1), inferInstance, inferInstance, graph q, len q, 0, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin]
    omega
  · intro u v _
    exact Nat.cast_nonneg _
  · intro t p hp p' hp' hlen
    obtain ⟨hf, hlast⟩ := isForm_of_mem_simplePaths hq hp
    obtain ⟨hf', hlast'⟩ := isForm_of_mem_simplePaths hq hp'
    rw [pathLength_len, pathLength_len] at hlen
    exact List.map_injective_iff.mpr Fin.val_injective
      (hf.eq_of_getLast?_eq hq hf' (hlast.trans hlast'.symm) hlen)
  · -- The prefixes `D q (i + 1) l` of the second shortest paths are distinct tree nodes.
    set S := Finset.Icc 1 (q - 1) ×ˢ Finset.Icc 1 q with hS
    set F : ℕ × ℕ → List (Fin (2 * q + 1)) := fun x => toFin q (D q (x.1 + 1) x.2) with hF
    have hFval : ∀ x ∈ S, (F x).map Fin.val = D q (x.1 + 1) x.2 := by
      intro x hx
      rw [hS, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hx
      refine map_val_toFin fun y hy => ?_
      rcases mem_D.mp hy with hy | hy
      · have := mem_C.mp hy
        omega
      · omega
    have hinj : Set.InjOn F S := by
      intro x hx y hy hxy
      have hx' := hx
      have hy' := hy
      rw [Finset.mem_coe, hS, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hx' hy'
      have hD : D q (x.1 + 1) x.2 = D q (y.1 + 1) y.2 := by
        rw [← hFval x hx, ← hFval y hy, hxy]
      have hl : x.2 = y.2 := by
        have h := congrArg List.getLast? hD
        rw [getLast?_D hx'.2.1, getLast?_D hy'.2.1] at h
        have := Option.some.inj h
        omega
      have hm : x.1 = y.1 := by
        have h := congrArg (pathLength (dR q)) hD
        rw [pathLength_D hq (by omega) (by omega) hx'.2.1 hx'.2.2,
          pathLength_D hq (by omega) (by omega) hy'.2.1 hy'.2.2] at h
        have h' : (q + 1) * (x.1 + 1) = (q + 1) * (y.1 + 1) := by exact_mod_cast h
        have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos q) h'
        omega
      exact Prod.ext hm hl
    have hsub : S.image F ⊆ pseudoTree (graph q) (len q) 0 k := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      have hx' := hx
      rw [hS, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hx'
      have hiq : x.1 < q := by omega
      refine mem_pseudoTree.mpr (Or.inr ⟨vtx q x.1 hiq.le, ?_, toFin q (E q (x.1 + 1) x.1 x.1),
        topPaths_mono hk (mem_topPaths_two hq hx'.1.1 hiq), ?_, ?_⟩)
      · intro h
        have := congrArg Fin.val h
        simp only [vtx, Fin.val_zero] at this
        omega
      · intro h
        have := congrArg List.length h
        simp [hF, toFin, D, C] at this
      · exact (D_prefix_E hx'.2.2).map _
    have hcardS : S.card = (q - 1) * q := by
      rw [hS, Finset.card_product, Nat.card_Icc, Nat.card_Icc]
      congr 1
    have hcard : (q - 1) * q ≤ (pseudoTree (graph q) (len q) 0 k).card := by
      rw [← hcardS, ← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    rw [Fintype.card_fin]
    have hq2 : (2 : ℝ) ≤ q := by
      rw [hqdef]
      push_cast
      linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
    have hcard' : ((q : ℝ) - 1) * q ≤ (pseudoTree (graph q) (len q) 0 k).card := by
      have : (((q - 1) * q : ℕ) : ℝ) = ((q : ℝ) - 1) * q := by
        rw [Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one]
      rw [← this]
      exact_mod_cast hcard
    have : ((2 * q + 1 : ℕ) : ℝ) ^ 2 / 16 ≤ ((q : ℝ) - 1) * q := by
      push_cast
      nlinarith
    linarith

end Cslib.Bioinformatics.GeneNetworks.KShortestPseudoTree.ChainExample
