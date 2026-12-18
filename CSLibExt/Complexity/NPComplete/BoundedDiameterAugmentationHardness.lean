/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BoundedDiameterAugmentationDefs

import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.Host
import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to BOUNDED DIAMETER AUGMENTATION

SAT reduces in polynomial time to BOUNDED DIAMETER AUGMENTATION by composing the existing
reduction from SAT to VERTEX-COVER (`Cslib.Complexity.Karp`) with a polynomial-time reduction
from VERTEX-COVER to BOUNDED DIAMETER AUGMENTATION with diameter bound `D = 3`.

Given a VERTEX-COVER instance `(k, G)` on `n` vertices (`k ≤ n`), the reduction forms a graph `G'`
consisting of:
* a clique `V'` on `n + 2` vertices (the `n` vertices of `G` together with two auxiliary vertices
  `n` and `n + 1` carrying a dummy edge `{n, n + 1}` so that the edge budget `K = k + 1` is always
  positive);
* one independent vertex `w_e` for each edge `e = {u, v}` of `G`, adjacent only to `u` and `v`,
  and one vertex `w_d` adjacent only to `n` and `n + 1`;
* a root vertex `r` joined to a star of `2 * k + 3` degree-one leaves `L`.

With `D = 3` and `K = k + 1`, a vertex cover `S` of `G` of size `k` gives an augmenting set
`H = {{r, v} : v ∈ S ∪ {n}}` of size `k + 1` making the diameter of `G' ⊔ H` at most `3`.
Conversely, in any augmentation `H` of at most `k + 1` edges reaching diameter at most `3`, at
least one leaf in `L` has no incident edge in `H`, forcing every gadget vertex `w` to lie within
distance `2` of `r` in `G' ⊔ H`; each edge of `H` can account for at most one vertex of `V'`,
yielding a vertex cover of `G` of size at most `k`, which pads to exact size `k`.

The problem definition and literature attribution are in
`CSLibExt.Complexity.NPComplete.BoundedDiameterAugmentationDefs`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BoundedDiameterAugmentation

open Cslib.Complexity Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding SimpleGraph

/-! ### Pure graph construction and mathematical correctness -/

/-- Row `i` of `pairs n` in descending order of the second coordinate:
`(i, i + r), (i, i + r - 1), ..., (i, i + 1)`. -/
private def rowPairs (i : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | r + 1 => (i, i + r + 1) :: rowPairs i r

private theorem rowPairs_eq_range (i r : ℕ) :
    rowPairs i r = ((List.range (i + 1 + r)).reverse.filter (i < ·)).map (i, ·) := by
  induction r with
  | zero =>
    have h : ((List.range (i + 1)).reverse.filter (i < ·)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [List.mem_reverse, List.mem_range] at hx
      simp only [decide_eq_true_eq]
      omega
    simp [rowPairs, h]
  | succ r ih =>
    have heq : i + 1 + (r + 1) = (i + 1 + r) + 1 := by omega
    rw [heq, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.filter_cons]
    have hlt : i < i + 1 + r := by omega
    simp only [decide_eq_true hlt, ↓reduceIte, List.map_cons, rowPairs, ih]
    congr 2
    omega

/-- Pairs `(u, v)` with `i ≤ u < v < i + r`, matching `pairs n` when `i = 0, r = n`. -/
private def pairsFrom : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | i, r + 1 => rowPairs i r ++ pairsFrom (i + 1) r

private theorem pairsFrom_eq_flatMap (i r : ℕ) :
    pairsFrom i r = ((List.range r).map (i + ·)).flatMap
      (fun u => ((List.range (i + r)).reverse.filter (u < ·)).map (u, ·)) := by
  induction r generalizing i with
  | zero => simp [pairsFrom]
  | succ r ih =>
    rw [pairsFrom, List.range_succ_eq_map, List.map_cons, List.flatMap_cons,
      List.map_map, Function.comp_def]
    have hhead : rowPairs i r =
        ((List.range (i + (r + 1))).reverse.filter (i + 0 < ·)).map (i + 0, ·) := by
      have h := rowPairs_eq_range i r
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    rw [hhead]
    congr 1
    have htail := ih (i + 1)
    have hsum : i + 1 + r = i + (r + 1) := by omega
    rw [hsum] at htail
    rw [htail]
    have hmap : List.map (fun x => i + (x + 1)) (List.range r) =
        List.map (fun x => i + 1 + x) (List.range r) :=
      List.map_congr_left fun x _ => by omega
    rw [hmap]

private theorem pairsFrom_eq (n : ℕ) : pairsFrom 0 n = pairs n := by
  rw [pairsFrom_eq_flatMap, pairs]
  simp

/-- From a zipped list of vertex pairs and adjacency bits, emit every clique edge `(i, j)` and,
when the bit is `true`, allocate a fresh vertex `c` and emit `(i, c)` and `(j, c)`. -/
private def pairEdgesAux (c : ℕ) : List ((ℕ × ℕ) × Bool) → ℕ × List (ℕ × ℕ)
  | [] => (c, [])
  | ((i, j), b) :: rest =>
    if b then
      let r := pairEdgesAux (c + 1) rest
      (r.1, (i, j) :: (i, c) :: (j, c) :: r.2)
    else
      let r := pairEdgesAux c rest
      (r.1, (i, j) :: r.2)

private theorem pairEdgesAux_fst (c : ℕ) (z : List ((ℕ × ℕ) × Bool)) :
    (pairEdgesAux c z).1 = c + (z.filter Prod.snd).length := by
  induction z generalizing c with
  | nil => simp [pairEdgesAux]
  | cons p rest ih =>
    rcases p with ⟨⟨i, j⟩, b⟩
    cases b
    · simp [pairEdgesAux, ih]
    · simp [pairEdgesAux, ih]; omega

private theorem pairEdgesAux_le_fst (c : ℕ) (z : List ((ℕ × ℕ) × Bool)) :
    c ≤ (pairEdgesAux c z).1 := by
  rw [pairEdgesAux_fst]; omega

private theorem pairEdgesAux_bounds (n c : ℕ) (hc : n + 2 ≤ c)
    (z : List ((ℕ × ℕ) × Bool)) (hz : ∀ p ∈ z, p.1.1 < p.1.2 ∧ p.1.2 < n) :
    ∀ e ∈ (pairEdgesAux c z).2,
      e.1 < n ∧ e.1 < e.2 ∧ (e.2 < n ∨ (c ≤ e.2 ∧ e.2 < (pairEdgesAux c z).1)) := by
  induction z generalizing c with
  | nil => simp [pairEdgesAux]
  | cons p rest ih =>
    rcases p with ⟨⟨i, j⟩, b⟩
    have hp : i < j ∧ j < n := hz ((i, j), b) (by simp)
    have hrest : ∀ q ∈ rest, q.1.1 < q.1.2 ∧ q.1.2 < n :=
      fun q hq => hz q (List.mem_cons_of_mem _ hq)
    cases b
    · intro e he
      simp only [pairEdgesAux, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at he ⊢
      rcases he with rfl | he
      · exact ⟨by omega, hp.1, Or.inl hp.2⟩
      · exact ih c hc hrest e he
    · intro e he
      simp only [pairEdgesAux, ↓reduceIte, List.mem_cons] at he ⊢
      have hle := pairEdgesAux_le_fst (c + 1) rest
      rcases he with rfl | rfl | rfl | he
      · exact ⟨by omega, hp.1, Or.inl hp.2⟩
      · exact ⟨by omega, by omega, Or.inr ⟨le_rfl, by omega⟩⟩
      · exact ⟨hp.2, by omega, Or.inr ⟨le_rfl, by omega⟩⟩
      · obtain ⟨h1, h2, h3⟩ := ih (c + 1) (by omega) hrest e he
        exact ⟨h1, h2, h3.imp id (fun h => ⟨by omega, h.2⟩)⟩

private theorem pairEdgesAux_mem_lt_n (n c : ℕ) (hc : n + 2 ≤ c)
    (z : List ((ℕ × ℕ) × Bool)) (hz : ∀ p ∈ z, p.1.1 < p.1.2 ∧ p.1.2 < n)
    (e : ℕ × ℕ) (he : e.2 < n) :
    e ∈ (pairEdgesAux c z).2 ↔ e ∈ z.map Prod.fst := by
  induction z generalizing c with
  | nil => simp [pairEdgesAux]
  | cons p rest ih =>
    rcases p with ⟨⟨i, j⟩, b⟩
    have hrest : ∀ q ∈ rest, q.1.1 < q.1.2 ∧ q.1.2 < n :=
      fun q hq => hz q (List.mem_cons_of_mem _ hq)
    cases b
    · simp [pairEdgesAux, ih c hc hrest]
    · simp only [pairEdgesAux, ↓reduceIte, List.mem_cons, List.map_cons]
      have hne1 : e ≠ (i, c) := fun h => by rw [h] at he; omega
      have hne2 : e ≠ (j, c) := fun h => by rw [h] at he; omega
      simp [hne1, hne2, ih (c + 1) (by omega) hrest]

private theorem pairEdgesAux_nodup (n c : ℕ) (hc : n + 2 ≤ c)
    (z : List ((ℕ × ℕ) × Bool)) (hnod : (z.map Prod.fst).Nodup)
    (hz : ∀ p ∈ z, p.1.1 < p.1.2 ∧ p.1.2 < n) :
    (pairEdgesAux c z).2.Nodup := by
  induction z generalizing c with
  | nil => simp [pairEdgesAux]
  | cons p rest ih =>
    rcases p with ⟨⟨i, j⟩, b⟩
    have hp : i < j ∧ j < n := hz ((i, j), b) (by simp)
    have hrest : ∀ q ∈ rest, q.1.1 < q.1.2 ∧ q.1.2 < n :=
      fun q hq => hz q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.nodup_cons] at hnod
    cases b
    · simp only [pairEdgesAux, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih c hc hnod.2 hrest⟩
      rw [pairEdgesAux_mem_lt_n n c hc rest hrest (i, j) hp.2]
      exact hnod.1
    · simp only [pairEdgesAux, ↓reduceIte, List.nodup_cons]
      have htail_bnd := pairEdgesAux_bounds n (c + 1) (by omega) rest hrest
      have h1 : (i, j) ∉ (i, c) :: (j, c) :: (pairEdgesAux (c + 1) rest).2 := by
        simp only [List.mem_cons, Prod.mk.injEq, not_or]
        refine ⟨by omega, by omega, ?_⟩
        rw [pairEdgesAux_mem_lt_n n (c + 1) (by omega) rest hrest (i, j) hp.2]
        exact hnod.1
      have h2 : (i, c) ∉ (j, c) :: (pairEdgesAux (c + 1) rest).2 := by
        simp only [List.mem_cons, Prod.mk.injEq, not_or]
        refine ⟨by omega, fun hmem => ?_⟩
        have hb := (htail_bnd _ hmem).2.2
        omega
      have h3 : (j, c) ∉ (pairEdgesAux (c + 1) rest).2 := by
        intro hmem
        have hb := (htail_bnd _ hmem).2.2
        omega
      exact ⟨h1, h2, h3, ih (c + 1) (by omega) hnod.2 hrest⟩

private theorem pairEdgesAux_gadget_of_true (c : ℕ) (z : List ((ℕ × ℕ) × Bool))
    {i j : ℕ} (hmem : ((i, j), true) ∈ z) :
    ∃ w, c ≤ w ∧ w < (pairEdgesAux c z).1 ∧
      (i, w) ∈ (pairEdgesAux c z).2 ∧ (j, w) ∈ (pairEdgesAux c z).2 := by
  induction z generalizing c with
  | nil => simp at hmem
  | cons p rest ih =>
    rcases p with ⟨⟨a, b⟩, flag⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      have hle := pairEdgesAux_le_fst (c + 1) rest
      exact ⟨c, le_rfl, by simp [pairEdgesAux]; omega, by simp [pairEdgesAux],
        by simp [pairEdgesAux]⟩
    · cases flag
      · obtain ⟨w, hw1, hw2, h1, h2⟩ := ih c h
        exact ⟨w, hw1, by simpa [pairEdgesAux] using hw2,
          by simp [pairEdgesAux, h1], by simp [pairEdgesAux, h2]⟩
      · obtain ⟨w, hw1, hw2, h1, h2⟩ := ih (c + 1) h
        exact ⟨w, by omega, by simpa [pairEdgesAux] using hw2,
          by simp [pairEdgesAux, h1], by simp [pairEdgesAux, h2]⟩

private theorem pairEdgesAux_of_gadget (n c : ℕ) (hc : n + 2 ≤ c)
    (z : List ((ℕ × ℕ) × Bool)) (hz : ∀ p ∈ z, p.1.1 < p.1.2 ∧ p.1.2 < n)
    {w : ℕ} (hw1 : c ≤ w) (hw2 : w < (pairEdgesAux c z).1) :
    ∃ i j, ((i, j), true) ∈ z ∧ (i, w) ∈ (pairEdgesAux c z).2 ∧ (j, w) ∈ (pairEdgesAux c z).2 ∧
      ∀ x, (x, w) ∈ (pairEdgesAux c z).2 → x = i ∨ x = j := by
  induction z generalizing c with
  | nil => simp [pairEdgesAux] at hw2; omega
  | cons p rest ih =>
    rcases p with ⟨⟨a, b⟩, flag⟩
    have hp : a < b ∧ b < n := hz ((a, b), flag) (by simp)
    have hrest : ∀ q ∈ rest, q.1.1 < q.1.2 ∧ q.1.2 < n :=
      fun q hq => hz q (List.mem_cons_of_mem _ hq)
    cases flag
    · simp only [pairEdgesAux, Bool.false_eq_true, ↓reduceIte] at hw2 ⊢
      obtain ⟨i, j, hm, h1, h2, hall⟩ := ih c hc hrest hw1 hw2
      refine ⟨i, j, List.mem_cons_of_mem _ hm, List.mem_cons_of_mem _ h1,
        List.mem_cons_of_mem _ h2, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with h | h
      · have : w = b := (Prod.mk.inj h).2
        omega
      · exact hall x h
    · simp only [pairEdgesAux, ↓reduceIte] at hw2 ⊢
      by_cases hwc : w = c
      · subst w
        refine ⟨a, b, List.mem_cons_self, by simp, by simp, fun x hx => ?_⟩
        simp only [List.mem_cons, Prod.mk.injEq] at hx
        rcases hx with ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | htail
        · omega
        · exact Or.inl rfl
        · exact Or.inr rfl
        · have hb := (pairEdgesAux_bounds n (c + 1) (by omega) rest hrest _ htail).2.2
          omega
      · obtain ⟨i, j, hm, h1, h2, hall⟩ := ih (c + 1) (by omega) hrest (by omega) hw2
        refine ⟨i, j, List.mem_cons_of_mem _ hm, by simp [h1], by simp [h2], fun x hx => ?_⟩
        simp only [List.mem_cons, Prod.mk.injEq] at hx
        rcases hx with ⟨_, h2'⟩ | ⟨_, h2'⟩ | ⟨_, h2'⟩ | htail
        · omega
        · omega
        · omega
        · exact hall x htail

/-- Edges joining each vertex `0, ..., m - 1` to the two dummy vertices `n` and `n + 1`. -/
private def dummyCliqueEdges (n : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | m + 1 => (m, n) :: (m, n + 1) :: dummyCliqueEdges n m

private theorem dummyCliqueEdges_bounds (n : ℕ) :
    ∀ m, ∀ e ∈ dummyCliqueEdges n m, e.1 < m ∧ (e.2 = n ∨ e.2 = n + 1)
  | 0, e, he => by simp [dummyCliqueEdges] at he
  | m + 1, e, he => by
    simp only [dummyCliqueEdges, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact ⟨by omega, Or.inl rfl⟩
    · exact ⟨by omega, Or.inr rfl⟩
    · obtain ⟨h1, h2⟩ := dummyCliqueEdges_bounds n m e he
      exact ⟨by omega, h2⟩

private theorem dummyCliqueEdges_nodup (n : ℕ) : ∀ m, (dummyCliqueEdges n m).Nodup
  | 0 => by simp [dummyCliqueEdges]
  | m + 1 => by
    simp only [dummyCliqueEdges, List.nodup_cons, List.mem_cons, Prod.mk.injEq, not_or]
    refine ⟨⟨by omega, fun h => by have := (dummyCliqueEdges_bounds n m _ h).1; omega⟩,
      fun h => by have := (dummyCliqueEdges_bounds n m _ h).1; omega,
      dummyCliqueEdges_nodup n m⟩

private theorem dummyCliqueEdges_mem (n : ℕ) :
    ∀ m i, i < m → (i, n) ∈ dummyCliqueEdges n m ∧ (i, n + 1) ∈ dummyCliqueEdges n m
  | 0, i, hi => by omega
  | m + 1, i, hi => by
    by_cases him : i = m
    · subst him; simp [dummyCliqueEdges]
    · obtain ⟨h1, h2⟩ := dummyCliqueEdges_mem n m i (by omega)
      exact ⟨by simp [dummyCliqueEdges, h1], by simp [dummyCliqueEdges, h2]⟩

/-- Star edges `(r, c), (r, c + 1), ..., (r, c + t - 1)`. -/
private def starEdges (r : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | c, t + 1 => (r, c) :: starEdges r (c + 1) t

private theorem starEdges_bounds (r : ℕ) :
    ∀ c t, ∀ e ∈ starEdges r c t, e.1 = r ∧ c ≤ e.2 ∧ e.2 < c + t
  | _, 0, e, he => by simp [starEdges] at he
  | c, t + 1, e, he => by
    simp only [starEdges, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨rfl, le_rfl, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := starEdges_bounds r (c + 1) t e he
      exact ⟨h1, by omega, by omega⟩

private theorem starEdges_nodup (r : ℕ) : ∀ c t, (starEdges r c t).Nodup
  | _, 0 => by simp [starEdges]
  | c, t + 1 => by
    simp only [starEdges, List.nodup_cons]
    refine ⟨fun h => by have := (starEdges_bounds r (c + 1) t _ h).2.1; omega,
      starEdges_nodup r (c + 1) t⟩

private theorem starEdges_mem (r : ℕ) :
    ∀ c t ℓ, c ≤ ℓ → ℓ < c + t → (r, ℓ) ∈ starEdges r c t
  | _, 0, _, h1, h2 => by omega
  | c, t + 1, ℓ, h1, h2 => by
    by_cases hlc : ℓ = c
    · subst hlc; simp [starEdges]
    · exact List.mem_cons_of_mem _ (starEdges_mem r (c + 1) t ℓ (by omega) (by omega))

/-- The BOUNDED DIAMETER AUGMENTATION instance produced from `(k, n, bits)`. -/
private def target (k n : ℕ) (bits : List Bool) : BoundedDiameterAugmentationInstance :=
  let pe := pairEdgesAux (n + 2) ((pairs n).zip bits)
  let cEnd := pe.1
  let r := cEnd + 1
  let N := r + 1 + (2 * k + 3)
  let es := pe.2 ++ dummyCliqueEdges n n ++ [(n, n + 1), (n, cEnd), (n + 1, cEnd)] ++
    starEdges r (r + 1) (2 * k + 3)
  (List.replicate N true, es, 3, k + 1)

private theorem zip_pairs_bounds (n : ℕ) (bits : List Bool) :
    ∀ p ∈ (pairs n).zip bits, p.1.1 < p.1.2 ∧ p.1.2 < n := by
  intro p hp
  have hmem : p.1 ∈ pairs n := List.of_mem_zip hp |>.1
  exact mem_pairs.1 hmem

private theorem zip_pairs_nodup (n : ℕ) (bits : List Bool)
    (hlen : bits.length = (pairs n).length) :
    (((pairs n).zip bits).map Prod.fst).Nodup := by
  rw [List.map_fst_zip (by omega)]
  exact pairs_nodup n

private theorem target_edges_ordered (k n : ℕ) (bits : List Bool) :
    let pe := pairEdgesAux (n + 2) ((pairs n).zip bits)
    let N := pe.1 + 2 + (2 * k + 3)
    ∀ e ∈ (target k n bits).2.1, e.1 < e.2 ∧ e.2 < N := by
  intro pe N e he
  have hle : n + 2 ≤ pe.1 := pairEdgesAux_le_fst (n + 2) _
  simp only [target, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((he | he) | (rfl | rfl | rfl)) | he
  · obtain ⟨_, h1, h2⟩ := pairEdgesAux_bounds n (n + 2) le_rfl _ (zip_pairs_bounds n bits) e he
    dsimp only [pe, N] at *; omega
  · obtain ⟨h1, h2⟩ := dummyCliqueEdges_bounds n n e he
    dsimp only [pe, N] at *; omega
  · dsimp only [pe, N] at *; omega
  · dsimp only [pe, N] at *; omega
  · dsimp only [pe, N] at *; omega
  · obtain ⟨h1, h2, h3⟩ := starEdges_bounds (pe.1 + 1) (pe.1 + 2) (2 * k + 3) e he
    dsimp only [pe, N] at *; omega

private theorem target_wellFormed (k n : ℕ) (bits : List Bool)
    (hlen : bits.length = (pairs n).length) :
    WellFormed (target k n bits) := by
  let pe := pairEdgesAux (n + 2) ((pairs n).zip bits)
  let cEnd := pe.1
  let r := cEnd + 1
  let N := r + 1 + (2 * k + 3)
  have hle : n + 2 ≤ cEnd := pairEdgesAux_le_fst (n + 2) _
  have hord := target_edges_ordered k n bits
  have hlenN : (target k n bits).1.length = N := by simp [target, N, r, cEnd, pe]
  refine ⟨fun b hb => List.eq_of_mem_replicate hb, ⟨?_, ?_⟩,
    by change 0 < 3; omega,
    by change 3 < (target k n bits).1.length; rw [hlenN]; dsimp only [N, r, cEnd, pe] at *; omega,
    by change 0 < k + 1; omega⟩
  · -- Nodup of edge list
    have h1 := pairEdgesAux_nodup n (n + 2) le_rfl _ (zip_pairs_nodup n bits hlen)
      (zip_pairs_bounds n bits)
    have h1b := pairEdgesAux_bounds n (n + 2) le_rfl _ (zip_pairs_bounds n bits)
    have h2 := dummyCliqueEdges_nodup n n
    have h2b := dummyCliqueEdges_bounds n n
    have h3 : ([(n, n + 1), (n, cEnd), (n + 1, cEnd)] : List (ℕ × ℕ)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        List.nodup_nil, not_false_eq_true, and_true]
      omega
    have h4 := starEdges_nodup r (r + 1) (2 * k + 3)
    have h4b := starEdges_bounds r (r + 1) (2 * k + 3)
    change (pe.2 ++ dummyCliqueEdges n n ++ [(n, n + 1), (n, cEnd), (n + 1, cEnd)] ++
      starEdges r (r + 1) (2 * k + 3)).Nodup
    simp only [List.nodup_append]
    refine ⟨⟨⟨h1, h2, fun a ha b hb hab => ?_⟩, h3, fun a ha b hb hab => ?_⟩,
      h4, fun a ha b hb hab => ?_⟩
    · subst hab
      have := (h1b a ha).2.2
      have := h2b a hb
      omega
    · subst hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      simp only [List.mem_append] at ha
      rcases ha with ha | ha
      · have := (h1b a ha).2.2
        rcases hb with rfl | rfl | rfl <;> dsimp only [cEnd, pe] at * <;> omega
      · have := h2b a ha
        rcases hb with rfl | rfl | rfl <;> dsimp only [cEnd, pe] at * <;> omega
    · subst hab
      have h4a := h4b a hb
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with (ha | ha) | (rfl | rfl | rfl)
      · have := (h1b a ha).2.2; dsimp only [r, cEnd, pe] at *; omega
      · have := h2b a ha; dsimp only [r, cEnd, pe] at *; omega
      · dsimp only [r, cEnd, pe] at *; omega
      · dsimp only [r, cEnd, pe] at *; omega
      · dsimp only [r, cEnd, pe] at *; omega
  · intro e he
    have ⟨h1, h2⟩ := hord e he
    rw [hlenN]
    refine ⟨by dsimp only [N, r, cEnd, pe] at *; omega,
      by dsimp only [N, r, cEnd, pe] at *; omega, by omega, fun hrev => ?_⟩
    have ⟨h3, _⟩ := hord (e.2, e.1) hrev
    omega

/-! ### Adjacency characterization of `Graph (target k n bits)` -/

private theorem mem_zip_pairs_iff {n : ℕ} {bits : List Bool}
    (hlen : bits.length = (pairs n).length) {i j : ℕ} (hij : i < j) (hj : j < n) (b : Bool) :
    ((i, j), b) ∈ (pairs n).zip bits ↔ adjBits n bits i j = b := by
  rw [adjBits_eq_getElem hlen hij hj]
  constructor
  · intro hmem
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.1 hmem
    simp only [List.getElem_zip, Prod.mk.injEq] at heq
    have hidx1 : idx < (pairs n).length := by simp at hidx; omega
    have hpos : (pairs n).idxOf (i, j) = idx := by
      have h := List.Nodup.idxOf_getElem (pairs_nodup n) idx hidx1
      rwa [heq.1] at h
    simpa [hpos] using heq.2
  · intro hb
    have hmem : (i, j) ∈ pairs n := mem_pairs.2 ⟨hij, hj⟩
    set idx := (pairs n).idxOf (i, j)
    have hidx1 : idx < (pairs n).length := List.idxOf_lt_length_of_mem hmem
    have hidx : idx < ((pairs n).zip bits).length := by
      simp only [List.length_zip, hlen, min_self]
      exact hidx1
    have hget : ((pairs n).zip bits)[idx] = ((i, j), b) := by
      simp [List.getElem_zip, idx, hb]
    exact hget ▸ List.getElem_mem hidx

private theorem adj_iff_mem_edges {k n : ℕ} {bits : List Bool}
    {x y : Fin (target k n bits).1.length} :
    (Graph (target k n bits)).Adj x y ↔
      x ≠ y ∧ (((x.val, y.val) ∈ (target k n bits).2.1) ∨
        ((y.val, x.val) ∈ (target k n bits).2.1)) := by
  simp [Graph, edgeGraph, SimpleGraph.fromRel_adj]

private theorem adj_clique {k n : ℕ} {bits : List Bool} (hlen : bits.length = (pairs n).length)
    {x y : Fin (target k n bits).1.length} (hx : x.val < n + 2) (hy : y.val < n + 2)
    (hxy : x ≠ y) : (Graph (target k n bits)).Adj x y := by
  have helper : ∀ a b : ℕ, a < b → b < n + 2 → (a, b) ∈ (target k n bits).2.1 := by
    intro a b hab hb
    simp only [target, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    by_cases hbn : b < n
    · left; left; left
      rw [pairEdgesAux_mem_lt_n n (n + 2) le_rfl _ (zip_pairs_bounds n bits) (a, b) hbn,
        List.map_fst_zip (by omega)]
      exact mem_pairs.2 ⟨hab, hbn⟩
    · by_cases hbe : b = n
      · subst b
        left; left; right
        exact (dummyCliqueEdges_mem n n a hab).1
      · have hbe1 : b = n + 1 := by omega
        subst hbe1
        by_cases han : a < n
        · left; left; right
          exact (dummyCliqueEdges_mem n n a han).2
        · have hae : a = n := by omega
          subst hae
          left; right; left; rfl
  rw [adj_iff_mem_edges]
  refine ⟨hxy, ?_⟩
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hgt
  · exact Or.inl (helper x.val y.val hlt hy)
  · exact Or.inr (helper y.val x.val hgt hx)

private theorem adj_star {k n : ℕ} {bits : List Bool}
    {x y : Fin (target k n bits).1.length}
    (hx : x.val = (pairEdgesAux (n + 2) ((pairs n).zip bits)).1 + 1)
    (hy : (pairEdgesAux (n + 2) ((pairs n).zip bits)).1 + 1 < y.val) :
    (Graph (target k n bits)).Adj x y := by
  rw [adj_iff_mem_edges]
  refine ⟨fun h => by rw [h] at hx; omega, Or.inl ?_⟩
  simp only [target, List.mem_append]
  right
  rw [hx]
  have hyN : y.val < (pairEdgesAux (n + 2) ((pairs n).zip bits)).1 + 2 + (2 * k + 3) := by
    have := y.isLt
    simp only [target, List.length_replicate] at this
    omega
  exact starEdges_mem _ _ _ y.val (by omega) (by omega)

private theorem adj_of_leaf {k n : ℕ} {bits : List Bool}
    {x y : Fin (target k n bits).1.length}
    (hx : (pairEdgesAux (n + 2) ((pairs n).zip bits)).1 + 1 < x.val)
    (hadj : (Graph (target k n bits)).Adj x y) :
    y.val = (pairEdgesAux (n + 2) ((pairs n).zip bits)).1 + 1 := by
  set cEnd := (pairEdgesAux (n + 2) ((pairs n).zip bits)).1 with hcEnd
  have hle : n + 2 ≤ cEnd := pairEdgesAux_le_fst (n + 2) _
  have h1b := pairEdgesAux_bounds n (n + 2) le_rfl _ (zip_pairs_bounds n bits)
  have h2b := dummyCliqueEdges_bounds n n
  have h4b := starEdges_bounds (cEnd + 1) (cEnd + 2) (2 * k + 3)
  have check : ∀ a b : ℕ, (a, b) ∈ (target k n bits).2.1 →
      cEnd + 1 < a ∨ cEnd + 1 < b → a = cEnd + 1 ∧ cEnd + 1 < b := by
    intro a b hab hgt
    simp only [target, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with ((hab | hab) | (h | h | h)) | hab
    · have := h1b _ hab; omega
    · have := h2b _ hab; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega
    · have := h4b _ hab; exact ⟨this.1, by omega⟩
  rw [adj_iff_mem_edges] at hadj
  rcases hadj.2 with h | h
  · have := check x.val y.val h (Or.inl hx); omega
  · exact (check y.val x.val h (Or.inr hx)).1

private theorem adj_of_root {k n : ℕ} {bits : List Bool}
    {x y : Fin (target k n bits).1.length}
    (hx : x.val = (pairEdgesAux (n + 2) ((pairs n).zip bits)).1 + 1)
    (hadj : (Graph (target k n bits)).Adj x y) :
    (pairEdgesAux (n + 2) ((pairs n).zip bits)).1 + 1 < y.val := by
  set cEnd := (pairEdgesAux (n + 2) ((pairs n).zip bits)).1 with hcEnd
  have hle : n + 2 ≤ cEnd := pairEdgesAux_le_fst (n + 2) _
  have h1b := pairEdgesAux_bounds n (n + 2) le_rfl _ (zip_pairs_bounds n bits)
  have h2b := dummyCliqueEdges_bounds n n
  have h4b := starEdges_bounds (cEnd + 1) (cEnd + 2) (2 * k + 3)
  have check : ∀ a b : ℕ, (a, b) ∈ (target k n bits).2.1 →
      a = cEnd + 1 ∨ b = cEnd + 1 → a = cEnd + 1 ∧ cEnd + 1 < b := by
    intro a b hab heq
    simp only [target, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with ((hab | hab) | (h | h | h)) | hab
    · have := h1b _ hab; omega
    · have := h2b _ hab; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega
    · have := h4b _ hab; exact ⟨this.1, by omega⟩
  rw [adj_iff_mem_edges] at hadj
  rcases hadj.2 with h | h
  · exact (check x.val y.val h (Or.inl hx)).2
  · have := check y.val x.val h (Or.inr hx); omega

private theorem adj_of_dummy {k n : ℕ} {bits : List Bool}
    {x y : Fin (target k n bits).1.length}
    (hy : y.val = (pairEdgesAux (n + 2) ((pairs n).zip bits)).1)
    (hadj : (Graph (target k n bits)).Adj x y) :
    x.val = n ∨ x.val = n + 1 := by
  set cEnd := (pairEdgesAux (n + 2) ((pairs n).zip bits)).1 with hcEnd
  have hle : n + 2 ≤ cEnd := pairEdgesAux_le_fst (n + 2) _
  have h1b := pairEdgesAux_bounds n (n + 2) le_rfl _ (zip_pairs_bounds n bits)
  have h2b := dummyCliqueEdges_bounds n n
  have h4b := starEdges_bounds (cEnd + 1) (cEnd + 2) (2 * k + 3)
  have check : ∀ a b : ℕ, (a, b) ∈ (target k n bits).2.1 →
      a = cEnd ∨ b = cEnd → (a = n ∨ a = n + 1) ∧ b = cEnd := by
    intro a b hab heq
    simp only [target, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with ((hab | hab) | (h | h | h)) | hab
    · have := h1b _ hab; omega
    · have := h2b _ hab; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨Or.inl rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨Or.inr rfl, rfl⟩
    · have := h4b _ hab; omega
  rw [adj_iff_mem_edges] at hadj
  rcases hadj.2 with h | h
  · exact (check x.val y.val h (Or.inr hy)).1
  · have := check y.val x.val h (Or.inl hy); omega

private theorem adj_of_gadget {k n : ℕ} {bits : List Bool}
    {x y : Fin (target k n bits).1.length}
    (hy1 : n + 2 ≤ y.val) (hy2 : y.val < (pairEdgesAux (n + 2) ((pairs n).zip bits)).1)
    (hadj : (Graph (target k n bits)).Adj x y) :
    (x.val, y.val) ∈ (pairEdgesAux (n + 2) ((pairs n).zip bits)).2 := by
  set cEnd := (pairEdgesAux (n + 2) ((pairs n).zip bits)).1 with hcEnd
  have h1b := pairEdgesAux_bounds n (n + 2) le_rfl _ (zip_pairs_bounds n bits)
  have h2b := dummyCliqueEdges_bounds n n
  have h4b := starEdges_bounds (cEnd + 1) (cEnd + 2) (2 * k + 3)
  have only1 : ∀ a b : ℕ, (a, b) ∈ (target k n bits).2.1 →
      (n + 2 ≤ a ∧ a < cEnd) ∨ (n + 2 ≤ b ∧ b < cEnd) →
      (a, b) ∈ (pairEdgesAux (n + 2) ((pairs n).zip bits)).2 ∧ n + 2 ≤ b := by
    intro a b hab hrange
    simp only [target, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with ((hab | hab) | (h | h | h)) | hab
    · have hb := h1b _ hab; exact ⟨hab, by omega⟩
    · have := h2b _ hab; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega
    · have := h4b _ hab; omega
  rw [adj_iff_mem_edges] at hadj
  rcases hadj.2 with h | h
  · exact (only1 x.val y.val h (Or.inr ⟨hy1, hy2⟩)).1
  · have ⟨hm, _⟩ := only1 y.val x.val h (Or.inl ⟨hy1, hy2⟩)
    have := (h1b _ hm).1
    omega

/-! ### Equivalence: VERTEX-COVER ↔ BOUNDED DIAMETER AUGMENTATION -/

private theorem edist_le_one_of_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : G.edist u v ≤ 1 :=
  (G.edist_eq_one_iff_adj.2 h).le

private theorem edist_le_one_of_adj_or_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v ∨ u = v) : G.edist u v ≤ 1 :=
  edist_le_one_iff_adj_or_eq.2 h

private theorem feasible_of_vertexCover {k n : ℕ} {bits : List Bool}
    (hlen : bits.length = (pairs n).length)
    (hvc : ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n))) :
    BoundedDiameterAugmentationFeasible (target k n bits) := by
  classical
  obtain ⟨s, hscard, hscov⟩ := hvc
  let pe := pairEdgesAux (n + 2) ((pairs n).zip bits)
  let cEnd := pe.1
  let r := cEnd + 1
  let N := (target k n bits).1.length
  have hle : n + 2 ≤ cEnd := pairEdgesAux_le_fst (n + 2) _
  have hN : N = cEnd + 2 + (2 * k + 3) := by simp [N, target, cEnd, pe]
  let rV : Fin N := ⟨r, by dsimp [r]; omega⟩
  let nV : Fin N := ⟨n, by omega⟩
  let S' : Finset (Fin N) := s.image (fun v => ⟨v.val, by omega⟩) ∪ {nV}
  let E' : Finset (Sym2 (Fin N)) := S'.image (fun v => s(rV, v))
  let H : SimpleGraph (Fin N) := fromEdgeSet (E' : Set (Sym2 (Fin N)))
  refine ⟨H, ?_, ?_⟩
  · -- Edge count bound: H.edgeSet.ncard ≤ k + 1
    have hsub : H.edgeSet ⊆ (E' : Set (Sym2 (Fin N))) := by
      rw [edgeSet_fromEdgeSet]; exact Set.sdiff_subset
    have h1 := Set.ncard_le_ncard hsub E'.finite_toSet
    rw [Set.ncard_coe_finset] at h1
    have h2 : E'.card ≤ S'.card := Finset.card_image_le
    have h3 : S'.card ≤ (s.image (fun v : Fin n => (⟨v.val, by omega⟩ : Fin N))).card +
        ({nV} : Finset (Fin N)).card := Finset.card_union_le _ _
    have h4 : (s.image (fun v : Fin n => (⟨v.val, by omega⟩ : Fin N))).card ≤ s.card :=
      Finset.card_image_le
    have h5 : ({nV} : Finset (Fin N)).card = 1 := Finset.card_singleton _
    change H.edgeSet.ncard ≤ k + 1
    omega
  · -- Diameter bound: (G' ⊔ H).ediam ≤ 3
    let G' := Graph (target k n bits)
    let M := G' ⊔ H
    have hH_adj : ∀ v ∈ S', M.Adj rV v := by
      intro v hv
      right
      rw [fromEdgeSet_adj]
      refine ⟨Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv), ?_⟩
      intro heq
      subst heq
      simp only [S', Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hv
      rcases hv with ⟨u, -, hu⟩ | hu
      · have := congrArg Fin.val hu; dsimp [rV, r] at this; omega
      · have := congrArg Fin.val hu; dsimp [rV, r, nV] at this; omega
    have hM_rn : M.Adj rV nV := hH_adj nV (by simp [S'])
    have hM_clique : ∀ x y : Fin N, x.val < n + 2 → y.val < n + 2 → M.edist x y ≤ 1 := by
      intro x y hx hy
      apply edist_le_one_of_adj_or_eq
      by_cases hxy : x = y
      · exact Or.inr hxy
      · exact Or.inl (Or.inl (adj_clique hlen hx hy hxy))
    have hM_root : ∀ y : Fin N, y.val ≤ cEnd → M.edist rV y ≤ 2 := by
      intro y hy
      by_cases hyV : y.val < n + 2
      · calc M.edist rV y ≤ M.edist rV nV + M.edist nV y := M.edist_triangle
          _ ≤ 1 + 1 := add_le_add (edist_le_one_of_adj hM_rn) (hM_clique nV y (by simp [nV]) hyV)
          _ = 2 := by norm_num
      · by_cases hyD : y.val = cEnd
        · have hny : G'.Adj nV y := by
            rw [adj_iff_mem_edges]
            refine ⟨fun h => by have := congrArg Fin.val h; dsimp [nV] at this; omega, Or.inl ?_⟩
            simp [target, nV, hyD, cEnd, pe]
          calc M.edist rV y ≤ M.edist rV nV + M.edist nV y := M.edist_triangle
            _ ≤ 1 + 1 := add_le_add (edist_le_one_of_adj hM_rn)
                (edist_le_one_of_adj (Or.inl hny))
            _ = 2 := by norm_num
        · obtain ⟨i, j, hmem, hiw, hjw, -⟩ := pairEdgesAux_of_gadget n (n + 2) le_rfl _
            (zip_pairs_bounds n bits) (by omega) (by omega : y.val < pe.1)
          have hpij : i < j ∧ j < n := mem_pairs.1 (List.of_mem_zip hmem).1
          have hadjG : (toGraph n bits).Adj ⟨i, by omega⟩ ⟨j, hpij.2⟩ := by
            refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
            exact (mem_zip_pairs_iff hlen hpij.1 hpij.2 true).1 hmem
          have hcov := hscov hadjG
          have hex : ∃ u : Fin N, u ∈ S' ∧ G'.Adj u y := by
            rcases hcov with hi | hj
            · refine ⟨⟨i, by omega⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi), ?_⟩
              rw [adj_iff_mem_edges]
              refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inl ?_⟩
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hiw))
            · refine ⟨⟨j, by omega⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj), ?_⟩
              rw [adj_iff_mem_edges]
              refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inl ?_⟩
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hjw))
          obtain ⟨u, huS, huy⟩ := hex
          calc M.edist rV y ≤ M.edist rV u + M.edist u y := M.edist_triangle
            _ ≤ 1 + 1 := add_le_add (edist_le_one_of_adj (hH_adj u huS))
                (edist_le_one_of_adj (Or.inl huy))
            _ = 2 := by norm_num
    have hM_root_all : ∀ y : Fin N, M.edist rV y ≤ 2 := by
      intro y
      by_cases hy : y.val ≤ cEnd
      · exact hM_root y hy
      · by_cases hyr : y.val = r
        · have : y = rV := Fin.ext hyr
          subst this; simp
        · have hstar : G'.Adj rV y := adj_star rfl (by dsimp [r, cEnd, pe] at *; omega)
          exact (edist_le_one_of_adj (Or.inl hstar)).trans (by norm_num)
    have hM_nearV : ∀ x : Fin N, x.val ≤ cEnd → ∃ v : Fin N, v.val < n + 2 ∧ M.edist x v ≤ 1 := by
      intro x hx
      by_cases hxV : x.val < n + 2
      · exact ⟨x, hxV, by simp⟩
      · by_cases hxD : x.val = cEnd
        · have hnx : G'.Adj nV x := by
            rw [adj_iff_mem_edges]
            refine ⟨fun h => by have := congrArg Fin.val h; dsimp [nV] at this; omega, Or.inl ?_⟩
            simp [target, nV, hxD, cEnd, pe]
          exact ⟨nV, by simp [nV], edist_le_one_of_adj (Or.inl hnx.symm)⟩
        · obtain ⟨i, j, hmem, hiw, -, -⟩ := pairEdgesAux_of_gadget n (n + 2) le_rfl _
            (zip_pairs_bounds n bits) (by omega) (by omega : x.val < pe.1)
          have hpij : i < j ∧ j < n := mem_pairs.1 (List.of_mem_zip hmem).1
          let iV : Fin N := ⟨i, by omega⟩
          have hix : G'.Adj iV x := by
            rw [adj_iff_mem_edges]
            refine ⟨fun h => by have := congrArg Fin.val h; dsimp [iV] at this; omega, Or.inl ?_⟩
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hiw))
          exact ⟨iV, by simp [iV]; omega, edist_le_one_of_adj (Or.inl hix.symm)⟩
    change M.ediam ≤ (3 : ℕ∞)
    rw [ediam_le_iff]
    intro x y
    by_cases hx : x.val ≤ cEnd
    · by_cases hy : y.val ≤ cEnd
      · obtain ⟨vx, hvx, hdx⟩ := hM_nearV x hx
        obtain ⟨vy, hvy, hdy⟩ := hM_nearV y hy
        calc M.edist x y ≤ M.edist x vx + M.edist vx y := M.edist_triangle
          _ ≤ M.edist x vx + (M.edist vx vy + M.edist vy y) :=
              add_le_add_right M.edist_triangle _
          _ ≤ 1 + (1 + 1) :=
              add_le_add hdx (add_le_add (hM_clique vx vy hvx hvy) (M.edist_comm ▸ hdy))
          _ = 3 := by norm_num
      · by_cases hyr : y = rV
        · subst hyr; rw [edist_comm]; exact (hM_root_all x).trans (by norm_num)
        · have hstar : G'.Adj rV y := adj_star rfl (by
            have : y.val ≠ r := fun h => hyr (Fin.ext h)
            dsimp [r, cEnd, pe] at *; omega)
          calc M.edist x y ≤ M.edist x rV + M.edist rV y := M.edist_triangle
            _ = M.edist rV x + M.edist rV y := by rw [edist_comm]
            _ ≤ 2 + 1 := add_le_add (hM_root_all x) (edist_le_one_of_adj (Or.inl hstar))
            _ = 3 := by norm_num
    · by_cases hxr : x = rV
      · subst hxr; exact (hM_root_all y).trans (by norm_num)
      · have hstar : G'.Adj x rV := (adj_star rfl (by
          have : x.val ≠ r := fun h => hxr (Fin.ext h)
          dsimp [r, cEnd, pe] at *; omega)).symm
        calc M.edist x y ≤ M.edist x rV + M.edist rV y := M.edist_triangle
          _ ≤ 1 + 2 := add_le_add (edist_le_one_of_adj (Or.inl hstar)) (hM_root_all y)
          _ = 3 := by norm_num

private theorem vertexCover_of_feasible {k n : ℕ} {bits : List Bool}
    (hkn : k ≤ n) (hlen : bits.length = (pairs n).length)
    (hfeas : BoundedDiameterAugmentationFeasible (target k n bits)) :
    ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  classical
  let pe := pairEdgesAux (n + 2) ((pairs n).zip bits)
  let cEnd := pe.1
  let r := cEnd + 1
  let N := (target k n bits).1.length
  obtain ⟨H, hcard, hdiam⟩ := hfeas
  have hle : n + 2 ≤ cEnd := pairEdgesAux_le_fst (n + 2) _
  have hN : N = cEnd + 2 + (2 * k + 3) := by simp [N, target, cEnd, pe]
  let G' := Graph (target k n bits)
  let M := G' ⊔ H
  have hHcard : H.edgeFinset.card ≤ k + 1 := by
    change H.edgeSet.ncard ≤ k + 1 at hcard
    rwa [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  -- Step 1: Find a leaf ℓ* ∈ L with no incident edge in H
  let L : Finset (Fin N) := Finset.univ.filter (fun v => r < v.val)
  have hLcard : L.card = 2 * k + 3 := by
    let g : Fin (2 * k + 3) → Fin N := fun t => ⟨r + 1 + t.val, by dsimp [r]; omega⟩
    have hbij : L = Finset.univ.image g := by
      ext v
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hv
        refine ⟨⟨v.val - (r + 1), by dsimp [r] at *; omega⟩, Fin.ext (by dsimp [g, r]; omega)⟩
      · rintro ⟨t, rfl⟩; dsimp [g]; omega
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have := @congrArg (Fin N) ℕ _ _ Fin.val hab; dsimp [g] at this; exact Fin.ext (by omega)
  let touched : Finset (Fin N) :=
    H.edgeFinset.image (fun e => e.out.1) ∪ H.edgeFinset.image (fun e => e.out.2)
  have hTcard : touched.card < L.card := by
    have h1 : touched.card ≤ (H.edgeFinset.image (fun e => e.out.1)).card +
        (H.edgeFinset.image (fun e => e.out.2)).card := Finset.card_union_le _ _
    have h2 : (H.edgeFinset.image (fun e => e.out.1)).card ≤ H.edgeFinset.card :=
      Finset.card_image_le
    have h3 : (H.edgeFinset.image (fun e => e.out.2)).card ≤ H.edgeFinset.card :=
      Finset.card_image_le
    omega
  obtain ⟨leaf, hleafL, hleafNT⟩ := Finset.exists_mem_notMem_of_card_lt_card hTcard
  have hleaf_gt : r < leaf.val := (Finset.mem_filter.1 hleafL).2
  have hleaf_noH : ∀ y : Fin N, ¬ H.Adj leaf y := by
    intro y hadj
    have hmem : s(leaf, y) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.2 hadj
    have hmem_e : leaf ∈ s(leaf, y) := Sym2.mem_mk_left leaf y
    have hout : s(s(leaf, y).out.1, s(leaf, y).out.2) = s(leaf, y) := Quot.out_eq _
    rw [← hout, Sym2.mem_iff] at hmem_e
    apply hleafNT
    rcases hmem_e with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, hmem, h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hmem, h.symm⟩)
  -- Step 2: Every gadget vertex w ∈ [n + 2, cEnd] has distance ≤ 2 from r in M
  let rV : Fin N := ⟨r, by dsimp [r]; omega⟩
  have hdist2 : ∀ w : Fin N, n + 2 ≤ w.val → w.val ≤ cEnd →
      M.Adj rV w ∨ ∃ x : Fin N, M.Adj rV x ∧ M.Adj x w := by
    intro w hw1 hw2
    have hd : M.edist leaf w ≤ (3 : ℕ∞) := (ediam_le_iff.1 hdiam) leaf w
    have hne_top : M.edist leaf w ≠ ⊤ := ne_top_of_le_ne_top (by simp) hd
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne_top
    have hplen : p.length ≤ 3 := by
      have : (p.length : ℕ∞) ≤ 3 := hp ▸ hd
      exact_mod_cast this
    cases p with
    | nil => exfalso; dsimp [r] at *; omega
    | cons h1 q =>
      rename_i z
      have hz_r : z = rV := by
        have hG1 : G'.Adj leaf z := h1.resolve_right (hleaf_noH z)
        exact Fin.ext (adj_of_leaf hleaf_gt hG1)
      subst hz_r
      simp only [Walk.length_cons] at hplen
      cases q with
      | nil => exfalso; dsimp [rV, r] at *; omega
      | cons h2 q2 =>
        rename_i x
        simp only [Walk.length_cons] at hplen
        cases q2 with
        | nil => exact Or.inl h2
        | cons h3 q3 =>
          simp only [Walk.length_cons] at hplen
          cases q3 with
          | nil => exact Or.inr ⟨x, h2, h3⟩
          | cons _ _ => simp only [Walk.length_cons] at hplen; omega
  -- Step 3: Map each edge of H to at most one vertex in V'
  let nV : Fin N := ⟨n, by omega⟩
  let wEnd : Fin N → Fin N := fun w =>
    if h : n + 2 ≤ w.val ∧ w.val < cEnd then
      let hex := pairEdgesAux_of_gadget n (n + 2) le_rfl _ (zip_pairs_bounds n bits) h.1 h.2
      ⟨Classical.choose hex, by
        have hs := Classical.choose_spec hex
        have hm := (Classical.choose_spec hs).1
        have h1 := (zip_pairs_bounds n bits _ hm).1
        have h2 := (zip_pairs_bounds n bits _ hm).2
        dsimp only at h1 h2
        omega⟩
    else nV
  let unlinked : Fin N → Prop := fun v => n + 2 ≤ v.val ∧ v.val ≤ cEnd ∧ ¬ H.Adj rV v
  let pickPair : Fin N → Fin N → Fin N := fun a b =>
    if unlinked a ∧ ¬ unlinked b then wEnd a
    else if unlinked b ∧ ¬ unlinked a then wEnd b
    else if a.val = r ∧ b.val < n + 2 then b
    else if b.val = r ∧ a.val < n + 2 then a
    else if a.val = r ∧ n + 2 ≤ b.val ∧ b.val ≤ cEnd then wEnd b
    else if b.val = r ∧ n + 2 ≤ a.val ∧ a.val ≤ cEnd then wEnd a
    else nV
  have pickPair_symm : ∀ a b : Fin N, pickPair a b = pickPair b a := by
    intro a b
    dsimp only [pickPair]
    by_cases h1 : unlinked a ∧ ¬ unlinked b
    · have h2 : ¬ (unlinked b ∧ ¬ unlinked a) := fun h => h1.2 h.1
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1]
    · by_cases h2 : unlinked b ∧ ¬ unlinked a
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1]
        by_cases h3 : a.val = r ∧ b.val < n + 2
        · have h4 : ¬ (b.val = r ∧ a.val < n + 2) := by dsimp only [r] at *; omega
          rw [ite_eq_left h3, ite_eq_right h4, ite_eq_left h3]
        · by_cases h4 : b.val = r ∧ a.val < n + 2
          · rw [ite_eq_right h3, ite_eq_left h4, ite_eq_left h4]
          · rw [ite_eq_right h3, ite_eq_right h4, ite_eq_right h4, ite_eq_right h3]
            by_cases h5 : a.val = r ∧ n + 2 ≤ b.val ∧ b.val ≤ cEnd
            · have h6 : ¬ (b.val = r ∧ n + 2 ≤ a.val ∧ a.val ≤ cEnd) := by
                dsimp only [r] at *; omega
              rw [ite_eq_left h5, ite_eq_right h6, ite_eq_left h5]
            · by_cases h6 : b.val = r ∧ n + 2 ≤ a.val ∧ a.val ≤ cEnd
              · rw [ite_eq_right h5, ite_eq_left h6, ite_eq_left h6]
              · rw [ite_eq_right h5, ite_eq_right h6, ite_eq_right h6, ite_eq_right h5]
  let pickVertex : Sym2 (Fin N) → Fin N := Sym2.lift ⟨pickPair, pickPair_symm⟩
  let S' : Finset (Fin N) := H.edgeFinset.image pickVertex
  have hS'card : S'.card ≤ k + 1 := Finset.card_image_le.trans hHcard
  -- Key coverage lemma: for any w ∈ W, either wEnd w ∈ S' or some G'-neighbor of w lies in S'
  have hcoverW : ∀ w : Fin N, n + 2 ≤ w.val → w.val ≤ cEnd →
      wEnd w ∈ S' ∨ ∃ u : Fin N, G'.Adj u w ∧ u ∈ S' := by
    intro w hw1 hw2
    have hGrw : ¬ G'.Adj rV w := fun h => by
      have := adj_of_root (show rV.val = cEnd + 1 from rfl) h
      dsimp only [cEnd, pe] at *; omega
    by_cases hlink : H.Adj rV w
    · left
      have hmem : s(rV, w) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.2 hlink
      refine Finset.mem_image.2 ⟨s(rV, w), hmem, ?_⟩
      change pickPair rV w = wEnd w
      have hnu1 : ¬ unlinked rV := fun h => by dsimp [unlinked, rV, r] at h; omega
      have hnu2 : ¬ unlinked w := fun h => h.2.2 hlink
      have hnr2 : ¬ (w.val = r ∧ rV.val < n + 2) := by dsimp [rV, r]; omega
      simp [pickPair, hnu1, hnu2, hnr2, rV, hw1, hw2]
    · have hunw : unlinked w := ⟨hw1, hw2, hlink⟩
      have hd2 := hdist2 w hw1 hw2
      have hnrw : ¬ M.Adj rV w := fun h => h.elim hGrw hlink
      obtain ⟨x, hrx, hxw⟩ := hd2.resolve_left hnrw
      rcases hxw with hGxw | hHxw
      · right
        have hxlt : x.val < n + 2 := by
          by_cases hwc : w.val = cEnd
          · have := adj_of_dummy hwc hGxw; omega
          · have hm := adj_of_gadget hw1 (by dsimp [cEnd, pe] at *; omega) hGxw
            have := (pairEdgesAux_bounds n (n + 2) le_rfl _ (zip_pairs_bounds n bits) _ hm).1
            omega
        have hHrx : H.Adj rV x := hrx.resolve_left (fun h => by
          have := adj_of_root (show rV.val = cEnd + 1 from rfl) h
          dsimp [cEnd, pe] at *; omega)
        have hmem : s(rV, x) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.2 hHrx
        refine ⟨x, hGxw, Finset.mem_image.2 ⟨s(rV, x), hmem, ?_⟩⟩
        change pickPair rV x = x
        have hnu1 : ¬ unlinked rV := fun h => by dsimp [unlinked, rV, r] at h; omega
        have hnu2 : ¬ unlinked x := fun h => by dsimp [unlinked] at h; omega
        simp [pickPair, hnu1, hnu2, rV, hxlt]
      · left
        have hnux : ¬ unlinked x := by
          intro hux
          rcases hrx with hGrx | hHrx
          · have := adj_of_root (show rV.val = cEnd + 1 from rfl) hGrx
            dsimp [unlinked, cEnd, pe] at *; omega
          · exact hux.2.2 hHrx
        have hmem : s(x, w) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.2 hHxw
        refine Finset.mem_image.2 ⟨s(x, w), hmem, ?_⟩
        change pickPair x w = wEnd w
        simp [pickPair, hnux, hunw]
  -- Step 4: Apply hcoverW to the dummy gadget cEnd to get an element ≥ n in S'
  let dW : Fin N := ⟨cEnd, by omega⟩
  have hdummy_in : ∃ d ∈ S', n ≤ d.val := by
    rcases hcoverW dW hle le_rfl with h | ⟨u, hGu, huS⟩
    · have hwe : wEnd dW = nV := by simp [wEnd, dW]
      rw [hwe] at h
      exact ⟨nV, h, le_rfl⟩
    · have := adj_of_dummy (show dW.val = cEnd from rfl) hGu
      exact ⟨u, huS, by omega⟩
  obtain ⟨d, hdS, hdn⟩ := hdummy_in
  -- Step 5: Restrict S' to V = Fin n and check size ≤ k and vertex cover
  let s₀ : Finset (Fin n) := Finset.univ.filter (fun v => (⟨v.val, by omega⟩ : Fin N) ∈ S')
  have hs₀_card : s₀.card ≤ k := by
    let emb : Fin n → Fin N := fun v => ⟨v.val, by omega⟩
    have hinj : Function.Injective emb := fun a b h =>
      Fin.ext (@congrArg (Fin N) ℕ _ _ Fin.val h)
    have hsub : insert d (s₀.image emb) ⊆ S' := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_image] at hv
      rcases hv with rfl | ⟨u, hu, rfl⟩
      · exact hdS
      · exact (Finset.mem_filter.1 hu).2
    have hd_not : d ∉ s₀.image emb := by
      intro hm
      obtain ⟨u, -, hu⟩ := Finset.mem_image.1 hm
      have := @congrArg (Fin N) ℕ _ _ Fin.val hu; dsimp [emb] at this; omega
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hd_not, Finset.card_image_of_injective _ hinj] at hcard_le
    omega
  have hs₀_cov : (toGraph n bits).IsVertexCover (s₀ : Set (Fin n)) := by
    intro u v huv
    have hne : u.val ≠ v.val := Fin.val_ne_of_ne huv.1
    -- Reduce to ordered pair a < b
    have hord : ∀ a b : Fin n, a.val < b.val → (toGraph n bits).Adj a b →
        a ∈ s₀ ∨ b ∈ s₀ := by
      intro a b hab hadj
      have hzip : ((a.val, b.val), true) ∈ (pairs n).zip bits :=
        (mem_zip_pairs_iff hlen hab b.isLt true).2 hadj.2
      obtain ⟨w, hw1, hw2, haw, hbw⟩ := pairEdgesAux_gadget_of_true (n + 2) _ hzip
      have hwN : w < N := by rw [hN]; dsimp only [cEnd, pe]; omega
      let wV : Fin N := ⟨w, hwN⟩
      have hGne : ∀ x : Fin N, G'.Adj x wV → x.val = a.val ∨ x.val = b.val := by
        intro x hGx
        have hm := adj_of_gadget hw1 hw2 hGx
        obtain ⟨i, j, _, hiw, hjw, hall⟩ := pairEdgesAux_of_gadget n (n + 2) le_rfl _
          (zip_pairs_bounds n bits) hw1 hw2
        have ha_ij := hall a.val haw
        have hb_ij := hall b.val hbw
        have hx_ij := hall x.val hm
        have hij_ne : a.val ≠ b.val := by omega
        omega
      rcases hcoverW wV hw1 hw2.le with hwe | ⟨x, hGx, hxS⟩
      · have hwe_mem : ((wEnd wV).val, w) ∈ pe.2 := by
          have hcond : n + 2 ≤ wV.val ∧ wV.val < cEnd := ⟨hw1, hw2⟩
          simp only [wEnd, hcond]
          have hex := pairEdgesAux_of_gadget n (n + 2) le_rfl _ (zip_pairs_bounds n bits) hw1 hw2
          exact (Classical.choose_spec (Classical.choose_spec hex)).2.1
        have hGwe : G'.Adj (wEnd wV) wV := by
          rw [adj_iff_mem_edges]
          have h1b : (wEnd wV).val < n :=
            (pairEdgesAux_bounds n (n + 2) le_rfl _ (zip_pairs_bounds n bits) _ hwe_mem).1
          refine ⟨fun h => by have heq : (wEnd wV).val = w := congrArg Fin.val h; omega, Or.inl ?_⟩
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hwe_mem))
        rcases hGne (wEnd wV) hGwe with h | h
        · left
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          have heq : (⟨a.val, by omega⟩ : Fin N) = wEnd wV := Fin.ext h.symm
          rwa [heq]
        · right
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          have heq : (⟨b.val, by omega⟩ : Fin N) = wEnd wV := Fin.ext h.symm
          rwa [heq]
      · rcases hGne x hGx with h | h
        · left
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          have heq : (⟨a.val, by omega⟩ : Fin N) = x := Fin.ext h.symm
          rwa [heq]
        · right
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          have heq : (⟨b.val, by omega⟩ : Fin N) = x := Fin.ext h.symm
          rwa [heq]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hord u v hlt huv
    · exact (hord v u hgt huv.symm).symm
  -- Step 6: Pad s₀ to exact size k
  obtain ⟨s, hs₀s, -, hscard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s₀)
    hs₀_card (by simpa using hkn)
  exact ⟨s, hscard, hs₀_cov.subset (Finset.coe_subset.2 hs₀s)⟩

/-- The pure reduction function on bitstrings from VERTEX-COVER to BOUNDED DIAMETER AUGMENTATION. -/
private def convF (x : List Bool) : List Bool :=
  match decodeKG x with
  | some (k, n, bits) =>
    if k ≤ n ∧ bits.length = (pairs n).length then bitEncode (target k n bits) else []
  | none => []

private theorem bdaDec_nil : boundedDiameterAugmentationDec [] = false := rfl

private theorem vertexCoverDec_eq_bda_convF (x : List Bool) :
    vertexCoverDec x = boundedDiameterAugmentationDec (convF x) := by
  unfold convF
  cases hd : decodeKG x with
  | none =>
    rw [vertexCoverDec, kgDec_of_decodeKG_eq_none hd, bdaDec_nil]
  | some p =>
    obtain ⟨k, n, bits⟩ := p
    rw [decodeKG_eq_some_iff] at hd
    subst hd
    dsimp only
    split_ifs with hcond
    · obtain ⟨hkn, hlen⟩ := hcond
      rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true]
      simp only [boundedDiameterAugmentationDec, bitDecode_bitEncode, decide_eq_true_eq,
        hlen, true_and, target_wellFormed k n bits hlen]
      exact ⟨feasible_of_vertexCover hlen, vertexCover_of_feasible hkn hlen⟩
    · rw [bdaDec_nil, Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
      rintro ⟨hlen, s, hscard, -⟩
      have hkn : k ≤ n := by
        have := Finset.card_le_univ s
        simp only [Fintype.card_fin] at this
        omega
      exact hcond ⟨hkn, hlen⟩

/-! ### Polynomial-time TM2 transducer -/

namespace Transducer

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Cslib.CookLevin Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding

/-- The transducer's own `Bool`-alphabet stacks. -/
private inductive Own
  | inp | kk | nn | ii | jj | remI | remJ | cc | rr | tmp | tmp2 | acc | pay | gb
  deriving DecidableEq

private instance instFintypeOwn : Fintype Own where
  elems := ⟨↑[Own.inp, .kk, .nn, .ii, .jj, .remI, .remJ, .cc, .rr,
    .tmp, .tmp2, .acc, .pay, .gb], by decide⟩
  complete x := by cases x <;> decide

/-- Combined stacks: the `UnaryNat` converter's workspace plus the transducer's own stacks. -/
private inductive K | ss (k : EmitSS.K) | own (o : Own)
  deriving DecidableEq

private noncomputable instance instFintypeK : Fintype K := Fintype.ofEquiv (EmitSS.K ⊕ Own)
  { toFun := fun | .inl k => .ss k | .inr o => .own o
    invFun := fun | .ss k => .inl k | .own o => .inr o
    left_inv := fun x => by cases x <;> rfl
    right_inv := fun x => by cases x <;> rfl }

@[reducible] private def Γ : K → Type
  | .ss k => EmitSS.Γ k
  | .own _ => Bool

private instance instFintypeΓ : ∀ k : K, Fintype (Γ k)
  | .ss k => by cases k <;> infer_instance
  | .own _ => inferInstanceAs (Fintype Bool)

/-- Which unary counter a `UnaryNat` call site reads. -/
private inductive Src | k | n | i | j | c | r
  deriving DecidableEq

private def Src.own : Src → Own
  | .k => .kk
  | .n => .nn
  | .i => .ii
  | .j => .jj
  | .c => .cc
  | .r => .rr

/-- The nine edge-emission kinds used across the three graph construction loops. -/
private inductive EK
  | eIJ | eIC | eJC | eIN | eIN1 | eNN1 | eNC | eN1C | eRC
  deriving DecidableEq

private instance instFintypeEK : Fintype EK where
  elems := ⟨↑[EK.eIJ, .eIC, .eJC, .eIN, .eIN1, .eNN1, .eNC, .eN1C, .eRC], by decide⟩
  complete x := by cases x <;> decide

private def ekSrc1 : EK → Src
  | .eIJ | .eIC | .eIN | .eIN1 => .i
  | .eJC => .j
  | .eNN1 | .eNC | .eN1C => .n
  | .eRC => .r

private def ekOff1 : EK → ℕ
  | .eN1C => 1
  | _ => 0

private def ekSrc2 : EK → Src
  | .eIJ => .j
  | .eIC | .eJC | .eNC | .eN1C | .eRC => .c
  | .eIN | .eIN1 | .eNN1 => .n

private def ekOff2 : EK → ℕ
  | .eIN1 | .eNN1 => 1
  | _ => 0

/-- A `UnaryNat` call site: `some (ek, false)` writes the second endpoint raw, `some (ek, true)`
writes the first endpoint framed, and `none` writes `K = k + 1` raw in the final phase. -/
private abbrev Site := Option (EK × Bool)

private def siteSrc : Site → Src
  | none => .k
  | some (ek, false) => ekSrc2 ek
  | some (ek, true) => ekSrc1 ek

private def siteOff : Site → ℕ
  | none => 1
  | some (ek, false) => ekOff2 ek
  | some (ek, true) => ekOff1 ek

private def siteFramed : Site → Bool
  | none => false
  | some (_, false) => false
  | some (_, true) => true

/-- Control labels of the transducer. -/
private inductive Lab
  | rdK | popK | rdN | popN | cmpKN | restK | restN
  | init1 | init2 | init3 | init4 | init5
  | outer | setupJ1 | setupJ2 | setupJ3 | setupJ4 | setupJ5 | setupJ6
  | inner | popBit | afterIJ | incC1 | decJ | endRow | incI | chkEnd
  | loop2 | setupL1 | setupL2 | setupL3 | setupL4 | setupL5 | setupL6 | loop3 | incC3
  | cp1 (s : Site) | cp2 (s : Site) | off (s : Site) | un (s : Site) (l : UnaryNat.Lab)
  | fr (ek : EK)
  | f2 | f3 | f4 | f5 | f6 | f7 | done
  deriving DecidableEq

private def siteNext : Site → Lab
  | none => .f2
  | some (ek, false) => .cp1 (some (ek, true))
  | some (ek, true) => .fr ek

private def retEK : EK → Lab
  | .eIJ => .afterIJ
  | .eIC => .cp1 (some (.eJC, false))
  | .eJC => .incC1
  | .eIN => .cp1 (some (.eIN1, false))
  | .eIN1 => .loop2
  | .eNN1 => .cp1 (some (.eNC, false))
  | .eNC => .cp1 (some (.eN1C, false))
  | .eN1C => .setupL1
  | .eRC => .incC3

private def unLabel (s : Site) (l : UnaryNat.Lab) : Lab :=
  if l = .done then siteNext s else .un s l

private def emb : SEmb EmitSS.Γ Γ where
  e := K.ss
  inj _ _ h := K.ss.inj h
  ι _ := Equiv.refl _

private def dOne (b : Bool) : Option Bool := if b then some true else none

private def prog : Lab → TM2.Stmt Γ Lab Bool
  | .rdK => moveB (.own .inp) (.own .kk) dOne (fun _ => true) .rdK .popK
  | .popK => .pop (.own .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .rdN) (.goto fun _ => .done)
  | .rdN => moveB (.own .inp) (.own .nn) dOne (fun _ => true) .rdN .popN
  | .popN => .pop (.own .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .cmpKN) (.goto fun _ => .done)
  | .cmpKN => .peek (.own .kk) (fun _ o => o.isSome) <| .branch id
      (.peek (.own .nn) (fun _ o => o.isSome) <| .branch id
        (.pop (.own .kk) (fun _ _ => true) <| .pop (.own .nn) (fun _ _ => true) <|
          .push (.own .tmp) (fun _ => true) <| .push (.own .tmp2) (fun _ => true) <|
          .goto fun _ => .cmpKN)
        (.goto fun _ => .done))
      (.goto fun _ => .restK)
  | .restK => moveB (.own .tmp) (.own .kk) some id .restK .restN
  | .restN => moveB (.own .tmp2) (.own .nn) some id .restN .init1
  | .init1 => moveB (.own .nn) (.own .tmp) some id .init1 .init2
  | .init2 => splitB (.own .tmp) (.own .nn) (.own .remI) some id id .init2 .init3
  | .init3 => moveB (.own .nn) (.own .tmp) some id .init3 .init4
  | .init4 => splitB (.own .tmp) (.own .nn) (.own .cc) some id id .init4 .init5
  | .init5 => .push (.own .cc) (fun _ => true) <| .push (.own .cc) (fun _ => true) <|
      .goto fun _ => .outer
  | .outer => .peek (.own .remI) (fun _ o => o.isSome) <| .branch id
      (.pop (.own .remI) (fun _ _ => true) (.goto fun _ => .setupJ1))
      (.goto fun _ => .chkEnd)
  | .setupJ1 => moveB (.own .remI) (.own .tmp) some id .setupJ1 .setupJ2
  | .setupJ2 => splitB (.own .tmp) (.own .remI) (.own .remJ) some id id .setupJ2 .setupJ3
  | .setupJ3 => moveB (.own .remI) (.own .tmp) some id .setupJ3 .setupJ4
  | .setupJ4 => splitB (.own .tmp) (.own .remI) (.own .jj) some id id .setupJ4 .setupJ5
  | .setupJ5 => moveB (.own .ii) (.own .tmp) some id .setupJ5 .setupJ6
  | .setupJ6 => splitB (.own .tmp) (.own .ii) (.own .jj) some id id .setupJ6 .inner
  | .inner => .peek (.own .remJ) (fun _ o => o.isSome) <| .branch id
      (.pop (.own .remJ) (fun _ _ => true) (.goto fun _ => .popBit))
      (.goto fun _ => .endRow)
  | .popBit => .peek (.own .inp) (fun _ o => o.isSome) <| .branch id
      (.pop (.own .inp) (fun _ o => o.getD false) <|
        .push (.own .tmp2) id <| .goto fun _ => .cp1 (some (.eIJ, false)))
      (.goto fun _ => .done)
  | .afterIJ => .pop (.own .tmp2) (fun _ o => o.getD false) <| .branch id
      (.goto fun _ => .cp1 (some (.eIC, false)))
      (.goto fun _ => .decJ)
  | .incC1 => .push (.own .cc) (fun _ => true) (.goto fun _ => .decJ)
  | .decJ => .pop (.own .jj) (fun _ _ => false) (.goto fun _ => .inner)
  | .endRow => moveB (.own .jj) (.own .gb) some id .endRow .incI
  | .incI => .push (.own .ii) (fun _ => true) (.goto fun _ => .outer)
  | .chkEnd => .peek (.own .inp) (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .done) (.goto fun _ => .loop2)
  | .loop2 => .peek (.own .ii) (fun _ o => o.isSome) <| .branch id
      (.pop (.own .ii) (fun _ _ => true) (.goto fun _ => .cp1 (some (.eIN, false))))
      (.goto fun _ => .cp1 (some (.eNN1, false)))
  | .setupL1 => .push (.own .cc) (fun _ => true) (.goto fun _ => .setupL2)
  | .setupL2 => moveB (.own .cc) (.own .tmp) some id .setupL2 .setupL3
  | .setupL3 => splitB (.own .tmp) (.own .cc) (.own .rr) some id id .setupL3 .setupL4
  | .setupL4 => .push (.own .cc) (fun _ => true) (.goto fun _ => .setupL5)
  | .setupL5 => moveB (.own .kk) (.own .tmp) some id .setupL5 .setupL6
  | .setupL6 => .peek (.own .tmp) (fun _ o => o.isSome) <| .branch id
      (.pop (.own .tmp) (fun _ _ => true) <|
        .push (.own .kk) (fun _ => true) <|
        .push (.own .remJ) (fun _ => true) <| .push (.own .remJ) (fun _ => true) <|
        .goto fun _ => .setupL6)
      (.push (.own .remJ) (fun _ => true) <| .push (.own .remJ) (fun _ => true) <|
        .push (.own .remJ) (fun _ => true) <| .goto fun _ => .loop3)
  | .loop3 => .peek (.own .remJ) (fun _ o => o.isSome) <| .branch id
      (.pop (.own .remJ) (fun _ _ => true) (.goto fun _ => .cp1 (some (.eRC, false))))
      (.goto fun _ => .cp1 none)
  | .incC3 => .push (.own .cc) (fun _ => true) (.goto fun _ => .loop3)
  | .cp1 s => moveB (.own (siteSrc s).own) (.own .tmp) some id (.cp1 s) (.cp2 s)
  | .cp2 s => splitB (.own .tmp) (.own (siteSrc s).own) (.ss .A) some id (fun _ => EmitSS.U)
      (.cp2 s) (.off s)
  | .off s => emitR (.ss .A) (cnt EmitSS.U (siteOff s)) (.un s (.emit .hv))
  | .un s l => mapS emb (unLabel s) (UnaryNat.prog (siteFramed s) l)
  | .fr ek => emitFrame (.ss .O) (.own .acc) some id (.fr ek) (retEK ek)
  | .f2 => emitR (.ss .O) (delimit (Computability.encodeNat 3)) .f3
  | .f3 => moveB (.own .acc) (.own .pay) some id .f3 .f4
  | .f4 => emitFrame (.own .pay) (.own .acc) some id .f4 .f5
  | .f5 => moveB (.own .acc) (.ss .O) some id .f5 .f6
  | .f6 => .push (.ss .O) (fun _ => false) (.goto fun _ => .f7)
  | .f7 => .peek (.own .cc) (fun _ o => o.isSome) <| .branch id
      (.pop (.own .cc) (fun _ _ => true) <|
        emitR (.ss .O) [true, true, true, true, true, false] .f7)
      (.goto fun _ => .done)
  | .done => .halt

private theorem embeds_un (s : Site) :
    Embeds emb (unLabel s) (UnaryNat.prog (siteFramed s)) prog := by
  intro l
  by_cases h : l = .done
  · subst h; exact Or.inr rfl
  · left; simp [unLabel, h, prog]

/-- Snapshot of the transducer's stacks between phases. -/
private structure St where
  inp : List Bool := []
  k : ℕ := 0
  n : ℕ := 0
  i : ℕ := 0
  j : ℕ := 0
  remI : ℕ := 0
  remJ : ℕ := 0
  c : ℕ := 0
  r : ℕ := 0
  tmp : List Bool := []
  tmp2 : List Bool := []
  o : List Bool := []
  acc : List Bool := []
  pay : List Bool := []
  gb : List Bool := []

private def St.cfg (st : St) : ∀ k, List (Γ k)
  | .ss .O => st.o
  | .ss _ => []
  | .own .inp => st.inp
  | .own .kk => List.replicate st.k true
  | .own .nn => List.replicate st.n true
  | .own .ii => List.replicate st.i true
  | .own .jj => List.replicate st.j true
  | .own .remI => List.replicate st.remI true
  | .own .remJ => List.replicate st.remJ true
  | .own .cc => List.replicate st.c true
  | .own .rr => List.replicate st.r true
  | .own .tmp => st.tmp
  | .own .tmp2 => st.tmp2
  | .own .acc => st.acc
  | .own .pay => st.pay
  | .own .gb => st.gb

private def Src.val (st : St) : Src → ℕ
  | .k => st.k
  | .n => st.n
  | .i => st.i
  | .j => st.j
  | .c => st.c
  | .r => st.r

private theorem cfg_src (src : Src) (st : St) :
    st.cfg (.own src.own) = List.replicate (src.val st) true := by
  cases src <;> rfl

private theorem cfg_ss_ne (st : St) (k : EmitSS.K) (hk : k ≠ .O) :
    st.cfg (.ss k) = [] := by
  cases k <;> first | rfl | exact absurd rfl hk

private def siteVal (s : Site) (st : St) : ℕ := (siteSrc s).val st + siteOff s

private def siteOut (s : Site) (st : St) : List Bool :=
  if siteFramed s then delimit (Computability.encodeNat (siteVal s st))
  else Computability.encodeNat (siteVal s st)

private def pairBits (a b : ℕ) : List Bool :=
  delimit (delimit (Computability.encodeNat a) ++ Computability.encodeNat b)

private theorem bitEncode_pair_cons (a b : ℕ) (es : List (ℕ × ℕ)) :
    bitEncode ((a, b) :: es) = pairBits a b ++ bitEncode es := rfl

private theorem bitEncode_edges_append (es₁ es₂ : List (ℕ × ℕ)) :
    bitEncode (es₁ ++ es₂) = bitEncode es₁ ++ bitEncode es₂ := by
  change ((es₁ ++ es₂).map bitEncode |>.map delimit).flatten =
    (es₁.map bitEncode |>.map delimit).flatten ++ (es₂.map bitEncode |>.map delimit).flatten
  simp

private theorem pairBits_length_le (a b : ℕ) : (pairBits a b).length ≤ 4 * a + 2 * b + 3 := by
  have ha := EmitSS.encodeNat_length_le a
  have hb := EmitSS.encodeNat_length_le b
  simp only [pairBits, length_delimit, List.length_append]
  omega

/-- One `UnaryNat` call site: copy the source counter, add its offset, convert to binary onto `O`,
and jump to `siteNext s`. -/
private theorem site_run (s : Site) (st : St) (htmp : st.tmp = []) (w : Bool) :
    ∃ w', RunLe prog (720 * siteVal s st + 400)
      ⟨some (.cp1 s), w, st.cfg⟩
      ⟨some (siteNext s), w', ({ st with o := siteOut s st ++ st.o }).cfg⟩ := by
  set v := (siteSrc s).val st with hv
  have hsrc : (siteSrc s).own ≠ Own.tmp := by cases siteSrc s <;> decide
  obtain ⟨w₁, S₁, r₁, h1a, h1b, h1f⟩ := moveB_run (M := prog) (self := Lab.cp1 s)
    (next := .cp2 s) (a := K.own (siteSrc s).own) (b := .own .tmp) (d := some) (g := id) rfl
    (by simp [hsrc]) (List.replicate v true) (List.replicate v true) [] w
    st.cfg (by rw [cfg_src]; simp [hv]) (by simp [IsBitBlock]) rfl
  obtain ⟨S₂, r₂, h2a, h2b, h2c, h2f⟩ := splitB_run (M := prog) (self := Lab.cp2 s)
    (next := .off s) (a := K.own .tmp) (b := .own (siteSrc s).own) (c := .ss .A) (d := some)
    (gb := id) (gc := fun _ => EmitSS.U) rfl (by simp [Ne.symm hsrc]) (by simp) (by simp)
    id (fun _ => rfl) (List.replicate v true) [] w₁ S₁ rfl
    (by rw [h1b]; simp [St.cfg, htmp])
  have r₃ := emitR_run (M := prog) (self := Lab.off s) (next := .un s (.emit .hv))
    (k := K.ss .A) (ys := cnt EmitSS.U (siteOff s)) rfl false S₂
  set S₃ := update S₂ (K.ss .A) (cnt EmitSS.U (siteOff s) ++ S₂ (K.ss .A)) with hS₃
  have hA3 : S₃ (.ss .A) = cnt EmitSS.U (siteVal s st) := by
    rw [hS₃, update_self, h2c, h1f _ (by simp) (by simp)]
    simp only [St.cfg, List.map_replicate, List.reverse_replicate, List.append_nil, cnt,
      List.replicate_append_replicate, siteVal, hv]
    congr 1; omega
  have hss3 : ∀ k, k ≠ EmitSS.K.A → S₃ (.ss k) = st.cfg (.ss k) := by
    intro k hk
    rw [hS₃, update_of_ne (by simpa using hk), h2f _ (by simp) (by simp) (by simpa using hk),
      h1f _ (by simp) (by simp)]
  have hown3 : ∀ q, S₃ (.own q) = st.cfg (.own q) := by
    intro q
    rw [hS₃, update_of_ne (by simp)]
    by_cases hq : q = Own.tmp
    · subst hq; rw [h2a]; simpa [St.cfg] using htmp.symm
    by_cases hq' : q = (siteSrc s).own
    · subst hq'; rw [h2b, h1a, cfg_src]; simp [hv]
    · rw [h2f _ (by simpa using hq) (by simpa using hq') (by simp),
        h1f _ (by simpa using hq') (by simpa using hq)]
  let Si : ∀ k, List (EmitSS.Γ k) := fun k => S₃ (.ss k)
  have hag : Agree emb Si S₃ := fun k => by change S₃ (.ss k) = (S₃ (.ss k)).map id; simp
  have hstart : unLabel s (.emit .hv) = .un s (.emit .hv) := by simp [unLabel]
  have hdone : unLabel s .done = siteNext s := by simp [unLabel]
  have finish : ∀ (w₂ : Bool) (U : ∀ k, List (EmitSS.Γ k)) (B : ℕ),
      RunLe (UnaryNat.prog (siteFramed s)) B ⟨some (.emit .hv), false, Si⟩
        ⟨some .done, w₂, U⟩ →
      U .O = siteOut s st ++ st.o → (∀ k, k ≠ EmitSS.K.O → U k = []) →
      B ≤ 710 * siteVal s st + 306 →
      ∃ w', RunLe prog (720 * siteVal s st + 400)
        ⟨some (.cp1 s), w, st.cfg⟩
        ⟨some (siteNext s), w', ({ st with o := siteOut s st ++ st.o }).cfg⟩ := by
    intro w₂ U B hr hUO hU hB
    obtain ⟨T, hT, hTa, hTf⟩ := runLe_embed (unLabel s) (embeds_un s) hr hag
    rw [hstart, hdone] at hT
    have hTss : ∀ k, T (.ss k) = U k := fun k => by
      have := hTa k; change T (.ss k) = (U k).map id at this; simpa using this
    have hTeq : T = ({ st with o := siteOut s st ++ st.o }).cfg := by
      funext k
      rcases k with k | q
      · by_cases hk : k = .O
        · subst hk; rw [hTss, hUO]; rfl
        · rw [hTss, hU k hk, cfg_ss_ne _ k hk]
      · rw [hTf _ (fun _ => by simp [emb]), hown3 q]
        cases q <;> rfl
    subst hTeq
    refine ⟨w₂, ((((r₁.trans r₂).trans r₃).le le_rfl).trans hT).mono ?_⟩
    have : v ≤ siteVal s st := by simp [siteVal, hv]
    simp only [List.length_replicate]
    omega
  cases hf : siteFramed s
  · obtain ⟨w₂, U, hr, hUO, hUA, hUH, hUT, hUX, hUf⟩ := UnaryNat.run_raw (siteVal s st) st.o
      false Si hA3 ((hss3 .H (by decide)).trans rfl)
      ((hss3 .T (by decide)).trans rfl) ((hss3 .O (by decide)).trans rfl)
      ((hss3 .X (by decide)).trans rfl)
    rw [hf] at finish
    refine finish w₂ U _ hr (by simp [hUO, siteOut, hf]) (fun k hk => ?_) le_rfl
    by_cases hkA : k = .A; · subst hkA; exact hUA
    by_cases hkH : k = .H; · subst hkH; exact hUH
    by_cases hkT : k = .T; · subst hkT; exact hUT
    by_cases hkX : k = .X; · subst hkX; exact hUX
    rw [hUf k hkA hkH hkT hk hkX]
    exact (hss3 k hkA).trans (cfg_ss_ne st k hk)
  · obtain ⟨U, hr, hUO, hUA, hUH, hUT, hUf⟩ := UnaryNat.run_framed (siteVal s st) st.o
      false Si hA3 ((hss3 .H (by decide)).trans rfl)
      ((hss3 .T (by decide)).trans rfl) ((hss3 .O (by decide)).trans rfl)
    rw [hf] at finish
    refine finish false U _ hr (by simp [hUO, siteOut, hf]) (fun k hk => ?_) (by omega)
    by_cases hkA : k = .A; · subst hkA; exact hUA
    by_cases hkH : k = .H; · subst hkH; exact hUH
    by_cases hkT : k = .T; · subst hkT; exact hUT
    rw [hUf k hkA hkH hkT hk]
    exact (hss3 k hkA).trans (cfg_ss_ne st k hk)

/-- Emit one edge of kind `ek` onto `acc`, leaving `O` empty and jumping to `retEK ek`. -/
private theorem pair_run (ek : EK) (st : St) (ho : st.o = []) (htmp : st.tmp = []) (w : Bool) :
    let a := (ekSrc1 ek).val st + ekOff1 ek
    let b := (ekSrc2 ek).val st + ekOff2 ek
    ∃ w', RunLe prog (725 * a + 725 * b + 810)
      ⟨some (.cp1 (some (ek, false))), w, st.cfg⟩
      ⟨some (retEK ek), w', ({ st with acc := (pairBits a b).reverse ++ st.acc }).cfg⟩ := by
  intro a b
  obtain ⟨w₁, r₁⟩ := site_run (some (ek, false)) st htmp w
  have hs1 : siteVal (some (ek, false)) st = b := rfl
  have ho1 : siteOut (some (ek, false)) st = Computability.encodeNat b := rfl
  have hn1 : siteNext (some (ek, false)) = .cp1 (some (ek, true)) := rfl
  rw [hs1, ho1, ho, List.append_nil, hn1] at r₁
  obtain ⟨w₂, r₂⟩ := site_run (some (ek, true)) { st with o := Computability.encodeNat b } htmp w₁
  have hs2 : siteVal (some (ek, true)) { st with o := Computability.encodeNat b } = a := by
    simp [siteVal, siteSrc, siteOff, a]; cases ekSrc1 ek <;> rfl
  have ho2 : siteOut (some (ek, true)) { st with o := Computability.encodeNat b } =
      delimit (Computability.encodeNat a) := by
    simp [siteOut, siteFramed, hs2]
  have hn2 : siteNext (some (ek, true)) = .fr ek := rfl
  rw [hs2, ho2, hn2] at r₂
  set P := delimit (Computability.encodeNat a) ++ Computability.encodeNat b with hP
  obtain ⟨S, r₃, h3a, h3b, h3f⟩ := emitFrame_run (M := prog) (self := Lab.fr ek)
    (next := retEK ek) (a := K.ss .O) (b := .own .acc) (d := some) (g := id) rfl (by simp)
    id (fun _ => rfl) P [] w₂ ({ st with o := P }).cfg rfl (by simp [St.cfg])
  have hS : S = ({ st with acc := (pairBits a b).reverse ++ st.acc }).cfg := by
    funext k
    rcases k with k | q
    · by_cases hk : k = .O
      · subst hk; rw [h3a]; simp [St.cfg, ho]
      · rw [h3f _ (by simpa using hk) (by simp), cfg_ss_ne _ k hk, cfg_ss_ne _ k hk]
    · by_cases hq : q = .acc
      · subst hq; rw [h3b]; simp [St.cfg, pairBits, hP]
      · rw [h3f _ (by simp) (by simpa using hq)]
        cases q <;> first | exact absurd rfl hq | rfl
  subst hS
  refine ⟨false, ((r₁.trans r₂).trans (r₃.le le_rfl)).mono ?_⟩
  have hPa := EmitSS.encodeNat_length_le a
  have hPb := EmitSS.encodeNat_length_le b
  have hPl : P.length ≤ 2 * a + b + 1 := by
    simp only [hP, List.length_append, length_delimit]; omega
  omega

/-! ### Phase helpers -/

private theorem move_cnt_to_tmp (st : St) (src : Own) (htmp : st.tmp = []) (n : ℕ)
    (hsrc : st.cfg (.own src) = List.replicate n true) (self next : Lab)
    (hprog : prog self = moveB (.own src) (.own .tmp) some id self next)
    (hneq : src ≠ .tmp) (w : Bool) :
    ∃ w' S', Run prog (n + 1) ⟨some self, w, st.cfg⟩ ⟨some next, w', S'⟩ ∧
      S' (.own src) = [] ∧ S' (.own .tmp) = List.replicate n true ∧
      ∀ k, k ≠ .own src → k ≠ .own .tmp → S' k = st.cfg k := by
  obtain ⟨w', S', r, ha, hb, hf⟩ := moveB_run (M := prog) (self := self) (next := next)
    (a := K.own src) (b := .own .tmp) (d := some) (g := id) hprog (by simpa using hneq)
    (List.replicate n true) (List.replicate n true) [] w st.cfg
    (by simp [hsrc]) (by simp [IsBitBlock]) rfl
  refine ⟨w', S', r.of_eq (by simp), ha, ?_, hf⟩
  rw [hb]; simp [St.cfg, htmp]

private theorem copy_own_add (st : St) (src dst : Own) (m d : ℕ)
    (htmp : st.tmp = [])
    (hsrc : st.cfg (.own src) = List.replicate m true)
    (hdst : st.cfg (.own dst) = List.replicate d true)
    (l1 l2 next : Lab)
    (h1 : prog l1 = moveB (.own src) (.own .tmp) some id l1 l2)
    (h2 : prog l2 = splitB (.own .tmp) (.own src) (.own dst) some id id l2 next)
    (hs : src ≠ .tmp) (hd : dst ≠ .tmp) (hsd : src ≠ dst) (w : Bool) :
    ∃ S', Run prog (2 * m + 2) ⟨some l1, w, st.cfg⟩ ⟨some next, false, S'⟩ ∧
      S' (.own src) = List.replicate m true ∧
      S' (.own dst) = List.replicate (m + d) true ∧
      S' (.own .tmp) = [] ∧
      ∀ k, k ≠ .own src → k ≠ .own dst → k ≠ .own .tmp → S' k = st.cfg k := by
  obtain ⟨w₁, S₁, r₁, h1a, h1b, h1f⟩ := move_cnt_to_tmp st src htmp m hsrc l1 l2 h1 hs w
  obtain ⟨S₂, r₂, h2a, h2b, h2c, h2f⟩ := splitB_run (M := prog) (self := l2) (next := next)
    (a := K.own .tmp) (b := .own src) (c := .own dst) (d := some) (gb := id) (gc := id)
    h2 (by simpa using hs.symm) (by simpa using hd.symm) (by simpa using hsd)
    id (fun _ => rfl) (List.replicate m true) [] w₁ S₁ rfl (by simp [h1b])
  refine ⟨S₂, (r₁.trans r₂).of_eq (by simp; omega), ?_, ?_, h2a, ?_⟩
  · rw [h2b, h1a]; simp
  · rw [h2c, h1f _ (by simpa using hsd.symm) (by simpa using hd), hdst]
    simp only [List.map_id, List.reverse_replicate]
    rw [← List.replicate_add]
  · intro k hks hkd hkt
    rw [h2f k hkt hks hkd, h1f k hks hkt]

/-! ### Phase 1: `scanPrefix` and Loops 1 (inner and outer) -/

private def scanPrefix (c : ℕ) : List (ℕ × ℕ) → List Bool →
    Option (ℕ × List (ℕ × ℕ) × List Bool)
  | [], bs => some (c, [], bs)
  | _ :: _, [] => none
  | (i, j) :: ps, b :: bs =>
    let stepEs := if b then [(i, j), (i, c), (j, c)] else [(i, j)]
    let c' := if b then c + 1 else c
    (scanPrefix c' ps bs).map fun r => (r.1, stepEs ++ r.2.1, r.2.2)

private theorem scanPrefix_append (c : ℕ) (ps₁ ps₂ : List (ℕ × ℕ)) (bs : List Bool) :
    scanPrefix c (ps₁ ++ ps₂) bs =
      (scanPrefix c ps₁ bs).bind fun r₁ =>
        (scanPrefix r₁.1 ps₂ r₁.2.2).map fun r₂ => (r₂.1, r₁.2.1 ++ r₂.2.1, r₂.2.2) := by
  induction ps₁ generalizing c bs with
  | nil =>
    simp only [List.nil_append, scanPrefix, Option.bind_some]
    cases scanPrefix c ps₂ bs <;> simp
  | cons p ps₁ ih =>
    rcases p with ⟨i, j⟩
    cases bs with
    | nil => simp [scanPrefix]
    | cons b bs =>
      simp only [List.cons_append, scanPrefix, ih]
      cases scanPrefix (if b then c + 1 else c) ps₁ bs with
      | none => rfl
      | some r₁ =>
        simp only [Option.map_some, Option.bind_some]
        cases scanPrefix r₁.1 ps₂ r₁.2.2 <;> simp [List.append_assoc]

private theorem scanPrefix_eq_pairEdgesAux (c : ℕ) (ps : List (ℕ × ℕ)) (bs : List Bool)
    (hlen : bs.length = ps.length) :
    scanPrefix c ps bs =
      some ((pairEdgesAux c (ps.zip bs)).1, (pairEdgesAux c (ps.zip bs)).2, []) := by
  induction ps generalizing c bs with
  | nil =>
    obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero hlen
    rfl
  | cons p ps ih =>
    rcases p with ⟨i, j⟩
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases b <;> simp [scanPrefix, pairEdgesAux, ih _ _ hlen]

private theorem scanPrefix_of_lt (c : ℕ) (ps : List (ℕ × ℕ)) (bs : List Bool)
    (hlt : bs.length < ps.length) : scanPrefix c ps bs = none := by
  induction ps generalizing c bs with
  | nil => simp at hlt
  | cons p ps ih =>
    rcases p with ⟨i, j⟩
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [List.length_cons] at hlt
      simp only [scanPrefix, ih (if b then c + 1 else c) bs (by omega), Option.map_none]

private theorem scanPrefix_of_gt (c : ℕ) (ps : List (ℕ × ℕ)) (bs : List Bool)
    (hgt : ps.length < bs.length) :
    ∃ c' es' rest, scanPrefix c ps bs = some (c', es', rest) ∧ rest ≠ [] := by
  induction ps generalizing c bs with
  | nil =>
    cases bs with
    | nil => simp at hgt
    | cons b bs => exact ⟨c, [], b :: bs, rfl, by simp⟩
  | cons p ps ih =>
    rcases p with ⟨i, j⟩
    cases bs with
    | nil => simp at hgt
    | cons b bs =>
      simp only [List.length_cons] at hgt
      obtain ⟨c', es', rest, hsp, hne⟩ := ih (if b then c + 1 else c) bs (by omega)
      refine ⟨c', (if b then [(i, j), (i, c), (j, c)] else [(i, j)]) ++ es', rest, ?_, hne⟩
      simp only [scanPrefix, hsp, Option.map_some]

private theorem scanPrefix_some_props {c c' : ℕ} {ps es' : List (ℕ × ℕ)} {bs rest : List Bool}
    (h : scanPrefix c ps bs = some (c', es', rest)) :
    rest.length + ps.length = bs.length ∧ c' + rest.length ≤ c + bs.length := by
  induction ps generalizing c c' es' bs rest with
  | nil =>
    simp only [scanPrefix, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    simp
  | cons p ps ih =>
    rcases p with ⟨i, j⟩
    cases bs with
    | nil => simp [scanPrefix] at h
    | cons b bs =>
      simp only [scanPrefix, Option.map_eq_some_iff] at h
      obtain ⟨⟨c₁, es₁, r₁⟩, hsp, hEq⟩ := h
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, -, rfl⟩ := hEq
      obtain ⟨h1, h2⟩ := ih hsp
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h2
        exact ⟨by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega⟩
      · simp only [↓reduceIte] at h2
        exact ⟨by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega⟩

/-- Inner loop (`rowPairs st.i st.remJ`): consumes `st.remJ` bits of `st.inp`, emitting clique
edges and edge-gadget vertices, or halts with empty `O` if `st.inp` runs short. -/
private theorem inner_run (L : ℕ) :
    ∀ (remJ : ℕ) (st : St) (w : Bool),
      st.remJ = remJ → st.j = st.i + remJ → st.o = [] → st.tmp = [] → st.tmp2 = [] →
      st.i ≤ L → st.j ≤ L → st.c + st.inp.length ≤ 2 * L + 2 →
      match scanPrefix st.c (rowPairs st.i remJ) st.inp with
      | none =>
        ∃ w' T, RunLe prog (st.inp.length * (15000 * (L + 1)) + 5)
          ⟨some .inner, w, st.cfg⟩ ⟨some .done, w', T⟩ ∧ T (.ss .O) = []
      | some (c', es', rest) =>
        ∃ w', RunLe prog ((st.inp.length - rest.length) * (15000 * (L + 1)) + 5)
          ⟨some .inner, w, st.cfg⟩
          ⟨some .endRow, w',
            ({ st with
              inp := rest, j := st.i, remJ := 0, c := c'
              acc := (bitEncode es').reverse ++ st.acc }).cfg⟩ ∧
          (bitEncode es').length ≤ (st.inp.length - rest.length) * (60 * (L + 1))
  | 0, st, w, hrem, hj, ho, _, _, _, _, _ => by
    simp only [rowPairs, scanPrefix]
    have hstep : Run prog 1 ⟨some .inner, w, st.cfg⟩ ⟨some .endRow, false, st.cfg⟩ := by
      apply Run.single
      simp [prog, TM2.stepAux, St.cfg, hrem]
    have heq : ({ st with
        inp := st.inp, j := st.i, remJ := 0, c := st.c
        acc := (bitEncode ([] : List (ℕ × ℕ))).reverse ++ st.acc } : St).cfg = st.cfg := by
      funext k; rcases k with k | q
      · cases k <;> rfl
      · cases q <;> simp [St.cfg, hrem, hj]
        rfl
    rw [heq]
    refine ⟨false, (hstep.le (by omega)), by simp; rfl⟩
  | remJ + 1, st, w, hrem, hj, ho, htmp, htmp2, hiL, hjL, hcL => by
    -- Pop 1 from remJ at .inner
    have r0 : Run prog 1 ⟨some .inner, w, st.cfg⟩
        ⟨some .popBit, true, ({ st with remJ := remJ }).cfg⟩ := by
      apply Run.single
      have hu : update st.cfg (.own .remJ) (List.replicate remJ true) =
          ({ st with remJ := remJ }).cfg := by
        funext k; rcases k with k | q
        · rw [update_of_ne (by simp)]; cases k <;> rfl
        · cases q <;> simp [St.cfg]
      simp [prog, TM2.stepAux, St.cfg, hrem, List.replicate_succ, hu]
    cases hinp : st.inp with
    | nil =>
      simp only [rowPairs, scanPrefix]
      have r1 : Run prog 1 ⟨some .popBit, true, ({ st with remJ := remJ }).cfg⟩
          ⟨some .done, false, ({ st with remJ := remJ }).cfg⟩ := by
        apply Run.single
        simp [prog, TM2.stepAux, St.cfg, hinp]
      exact ⟨false, _, ((r0.trans r1).le (by omega)), by simp [St.cfg, ho]⟩
    | cons b bs =>
      -- Pop b from inp onto tmp2
      have r1 : Run prog 1 ⟨some .popBit, true, ({ st with remJ := remJ }).cfg⟩
          ⟨some (.cp1 (some (.eIJ, false))), b,
            ({ st with inp := bs, remJ := remJ, tmp2 := b :: st.tmp2 }).cfg⟩ := by
        apply Run.single
        have hu : update (update ({ st with remJ := remJ }).cfg (K.own .inp) bs)
            (K.own .tmp2) (b :: st.tmp2) =
            ({ st with inp := bs, remJ := remJ, tmp2 := b :: st.tmp2 }).cfg := by
          funext k; rcases k with k | q
          · rw [update_of_ne (by simp), update_of_ne (by simp)]; cases k <;> rfl
          · cases q <;> simp [St.cfg]
        have hi' : ({ st with remJ := remJ } : St).cfg (.own .inp) = b :: bs := hinp
        have ht' :
            update ({ st with remJ := remJ }).cfg (K.own .inp) bs (.own .tmp2) = st.tmp2 := rfl
        simp only [prog, TM2.stepAux, hi', ht', List.head?_cons, Option.isSome_some, id_eq,
          Bool.cond_true, List.tail_cons, Option.getD_some, hu]
      -- Emit eIJ = (st.i, st.j)
      let st1 : St := { st with inp := bs, remJ := remJ, tmp2 := b :: st.tmp2 }
      obtain ⟨w2, r2⟩ := pair_run .eIJ st1 ho htmp b
      -- After eIJ, pop b from tmp2
      let st2 : St := { st1 with acc := (pairBits st.i st.j).reverse ++ st.acc }
      have hst2_eq : ({ st1 with acc := (pairBits ((ekSrc1 .eIJ).val st1 + ekOff1 .eIJ)
          ((ekSrc2 .eIJ).val st1 + ekOff2 .eIJ)).reverse ++ st1.acc } : St) = st2 := rfl
      rw [hst2_eq] at r2
      have hpbIJ : (pairBits st.i st.j).length ≤ 6 * L + 3 := by
        have := pairBits_length_le st.i st.j; omega
      have hstep_b : ∃ (w' : Bool) (c1 : ℕ) (stepEs : List (ℕ × ℕ)),
          c1 = (if b then st.c + 1 else st.c) ∧
          stepEs = (if b then [(st.i, st.j), (st.i, st.c), (st.j, st.c)] else [(st.i, st.j)]) ∧
          RunLe prog (15000 * (L + 1)) ⟨some .inner, w, st.cfg⟩
            ⟨some .inner, w',
              ({ st with
                inp := bs, j := st.i + remJ, remJ := remJ, c := c1
                acc := (bitEncode stepEs).reverse ++ st.acc }).cfg⟩ ∧
          (bitEncode stepEs).length ≤ 60 * (L + 1) := by
        cases b
        · -- b = false
          have r3 : Run prog 1 ⟨some .afterIJ, w2, st2.cfg⟩
              ⟨some .decJ, false, ({ st2 with tmp2 := [] }).cfg⟩ := by
            apply Run.single
            have hu : update st2.cfg (K.own .tmp2) [] = ({ st2 with tmp2 := [] }).cfg := by
              funext k; rcases k with k | q
              · rw [update_of_ne (by simp)]; cases k <;> rfl
              · cases q <;> simp [St.cfg]
            have ht2 : st2.cfg (.own .tmp2) = [false] := by simp [St.cfg, st2, st1, htmp2]
            simp only [prog, TM2.stepAux, ht2, List.head?_cons, Option.getD_some, List.tail_cons,
              id_eq, Bool.cond_false, hu]
          have r4 : Run prog 1 ⟨some .decJ, false, ({ st2 with tmp2 := [] }).cfg⟩
              ⟨some .inner, false,
                ({ st with
                  inp := bs, j := st.i + remJ, remJ := remJ, c := st.c
                  acc := (bitEncode [(st.i, st.j)]).reverse ++ st.acc }).cfg⟩ := by
            apply Run.single
            have hacc0 : st2.acc = (bitEncode [(st.i, st.j)]).reverse ++ st.acc := by
              simp [st2, bitEncode_pair_cons, show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl]
            have hu : update ({ st2 with tmp2 := [] }).cfg (K.own .jj)
                (List.replicate (st.i + remJ) true) =
                ({ st with
                  inp := bs, j := st.i + remJ, remJ := remJ, c := st.c
                  acc := (bitEncode [(st.i, st.j)]).reverse ++ st.acc }).cfg := by
              funext k; rcases k with k | q
              · rw [update_of_ne (by simp)]; cases k <;> rfl
              · cases q <;>
                first
                | exact hacc0
                | (simp [St.cfg, st2, st1, htmp2])
            have hj' : ({ st2 with tmp2 := [] } : St).cfg (.own .jj) =
                true :: List.replicate (st.i + remJ) true := by
              change List.replicate st.j true = _
              rw [show st.j = (st.i + remJ) + 1 by omega, List.replicate_succ]
            simp only [prog, TM2.stepAux, hj', List.tail_cons, hu]
          refine ⟨false, st.c, [(st.i, st.j)], rfl, rfl,
            (((r0.trans r1).le le_rfl |>.trans r2).trans ((r3.trans r4).le le_rfl)).mono ?_, ?_⟩
          · dsimp only [ekSrc1, ekSrc2, ekOff1, ekOff2, Src.val, st1]
            omega
          · simp only [bitEncode_pair_cons, show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl,
              List.append_nil]
            omega
        · -- b = true
          have r3 : Run prog 1 ⟨some .afterIJ, w2, st2.cfg⟩
              ⟨some (.cp1 (some (.eIC, false))), true, ({ st2 with tmp2 := [] }).cfg⟩ := by
            apply Run.single
            have hu : update st2.cfg (K.own .tmp2) [] = ({ st2 with tmp2 := [] }).cfg := by
              funext k; rcases k with k | q
              · rw [update_of_ne (by simp)]; cases k <;> rfl
              · cases q <;> simp [St.cfg]
            have ht2 : st2.cfg (.own .tmp2) = [true] := by simp [St.cfg, st2, st1, htmp2]
            simp only [prog, TM2.stepAux, ht2, List.head?_cons, Option.getD_some, List.tail_cons,
              id_eq, Bool.cond_true, hu]
          let st3 : St := { st2 with tmp2 := [] }
          obtain ⟨w4, r4⟩ := pair_run .eIC st3 ho htmp true
          let st4 : St := { st3 with acc := (pairBits st.i st.c).reverse ++ st3.acc }
          have hst4 : ({ st3 with
              acc := (pairBits ((ekSrc1 .eIC).val st3 + ekOff1 .eIC)
                ((ekSrc2 .eIC).val st3 + ekOff2 .eIC)).reverse ++ st3.acc } : St) = st4 := rfl
          rw [hst4] at r4
          obtain ⟨w5, r5⟩ := pair_run .eJC st4 ho htmp w4
          let st5 : St := { st4 with acc := (pairBits st.j st.c).reverse ++ st4.acc }
          have hst5 : ({ st4 with
              acc := (pairBits ((ekSrc1 .eJC).val st4 + ekOff1 .eJC)
                ((ekSrc2 .eJC).val st4 + ekOff2 .eJC)).reverse ++ st4.acc } : St) = st5 := rfl
          rw [hst5] at r5
          have r6 : Run prog 1 ⟨some .incC1, w5, st5.cfg⟩
              ⟨some .decJ, w5, ({ st5 with c := st.c + 1 }).cfg⟩ := by
            apply Run.single
            have hu : update st5.cfg (K.own .cc) (List.replicate (st.c + 1) true) =
                ({ st5 with c := st.c + 1 }).cfg := by
              funext k; rcases k with k | q
              · rw [update_of_ne (by simp)]; cases k <;> rfl
              · cases q <;> simp [St.cfg]
            have hcc : st5.cfg (.own .cc) = List.replicate st.c true := rfl
            simp only [prog, TM2.stepAux, hcc, ← List.replicate_succ, hu]
          have r7 : Run prog 1 ⟨some .decJ, w5, ({ st5 with c := st.c + 1 }).cfg⟩
              ⟨some .inner, false,
                ({ st with
                  inp := bs, j := st.i + remJ, remJ := remJ, c := st.c + 1
                  acc := (bitEncode [(st.i, st.j), (st.i, st.c), (st.j, st.c)]).reverse ++
                    st.acc }).cfg⟩ := by
            apply Run.single
            have hacc_eq : st5.acc =
                (bitEncode [(st.i, st.j), (st.i, st.c), (st.j, st.c)]).reverse ++ st.acc := by
              simp only [st5, st4, st3, st2, bitEncode_pair_cons,
                show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl, List.append_nil,
                List.reverse_append, List.append_assoc]
            have hu : update ({ st5 with c := st.c + 1 }).cfg (K.own .jj)
                (List.replicate (st.i + remJ) true) =
                ({ st with
                  inp := bs, j := st.i + remJ, remJ := remJ, c := st.c + 1
                  acc := (bitEncode [(st.i, st.j), (st.i, st.c), (st.j, st.c)]).reverse ++
                    st.acc }).cfg := by
              funext k; rcases k with k | q
              · rw [update_of_ne (by simp)]; cases k <;> rfl
              · cases q <;>
                first
                | exact hacc_eq
                | (simp [St.cfg, st5, st4, st3, st2, st1, htmp2])
            have hj' : ({ st5 with c := st.c + 1 } : St).cfg (.own .jj) =
                true :: List.replicate (st.i + remJ) true := by
              change List.replicate st.j true = _
              rw [show st.j = (st.i + remJ) + 1 by omega, List.replicate_succ]
            simp only [prog, TM2.stepAux, hj', List.tail_cons, hu]
          have hpbIC := pairBits_length_le st.i st.c
          have hpbJC := pairBits_length_le st.j st.c
          have hcB : st.c ≤ 2 * L + 2 := by rw [hinp] at hcL; simp at hcL; omega
          refine ⟨false, st.c + 1, [(st.i, st.j), (st.i, st.c), (st.j, st.c)], rfl, rfl,
            (((((r0.trans r1).le le_rfl |>.trans r2).trans (r3.le le_rfl)).trans r4).trans
              r5).trans ((r6.trans r7).le le_rfl) |>.mono ?_, ?_⟩
          · dsimp only [ekSrc1, ekSrc2, ekOff1, ekOff2, Src.val, st1, st2, st3, st4]
            omega
          · simp only [bitEncode_pair_cons, show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl,
              List.append_nil, List.length_append]
            omega
      obtain ⟨w', c1, stepEs, hc1, hstepEs, rStep, hlenStep⟩ := hstep_b
      let stNext : St := { st with
        inp := bs, j := st.i + remJ, remJ := remJ, c := c1
        acc := (bitEncode stepEs).reverse ++ st.acc }
      have hcNext : stNext.c + stNext.inp.length ≤ 2 * L + 2 := by
        dsimp only [stNext]
        rw [hinp, List.length_cons] at hcL
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hc1 <;> omega
      have ih := inner_run L remJ stNext w' rfl rfl ho htmp htmp2 hiL (by dsimp [stNext]; omega)
        hcNext
      have hjEq : st.j = st.i + remJ + 1 := by omega
      simp only [rowPairs, scanPrefix]
      rw [← hjEq, ← hc1, ← hstepEs]
      cases hsp : scanPrefix c1 (rowPairs st.i remJ) bs with
      | none =>
        dsimp only [stNext] at ih
        rw [hsp] at ih
        obtain ⟨wEnd, T, rTail, hO⟩ := ih
        refine ⟨wEnd, T, (rStep.trans rTail).mono ?_, hO⟩
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      | some res =>
        obtain ⟨c', es', rest⟩ := res
        dsimp only [stNext] at ih
        rw [hsp] at ih
        obtain ⟨wEnd, rTail, hlenTail⟩ := ih
        have hprops := scanPrefix_some_props hsp
        simp only [Option.map_some]
        have haccEq : (bitEncode es').reverse ++ ((bitEncode stepEs).reverse ++ st.acc) =
            (bitEncode (stepEs ++ es')).reverse ++ st.acc := by
          rw [bitEncode_edges_append, List.reverse_append, List.append_assoc]
        rw [haccEq] at rTail
        refine ⟨wEnd, (rStep.trans rTail).mono ?_, ?_⟩
        · have hsub : (b :: bs).length - rest.length = (bs.length - rest.length) + 1 := by
            simp only [List.length_cons]; omega
          rw [hsub, Nat.add_mul, Nat.one_mul]; omega
        · rw [bitEncode_edges_append, List.length_append]
          have hsub : (b :: bs).length - rest.length = (bs.length - rest.length) + 1 := by
            simp only [List.length_cons]; omega
          rw [hsub, Nat.add_mul, Nat.one_mul]; omega

/-- Outer loop (`pairsFrom st.i st.remI`): runs `inner_run` for each row `i` in turn. -/
private theorem outer_run (L : ℕ) :
    ∀ (remI : ℕ) (st : St) (w : Bool),
      st.remI = remI → st.j = 0 → st.remJ = 0 → st.o = [] → st.tmp = [] → st.tmp2 = [] →
      st.i + remI = st.n → st.n ≤ L → st.c + st.inp.length ≤ 2 * L + 2 →
      match scanPrefix st.c (pairsFrom st.i remI) st.inp with
      | none =>
        ∃ w' T, RunLe prog ((remI + 1) * (10 * L + 20) + st.inp.length * (15000 * (L + 1)))
          ⟨some .outer, w, st.cfg⟩ ⟨some .done, w', T⟩ ∧ T (.ss .O) = []
      | some (c', es', rest) =>
        ∃ w' gb', RunLe prog
          ((remI + 1) * (10 * L + 20) + (st.inp.length - rest.length) * (15000 * (L + 1)))
          ⟨some .outer, w, st.cfg⟩
          ⟨some .chkEnd, w',
            ({ st with
              inp := rest, i := st.n, j := 0, remI := 0, remJ := 0, c := c'
              acc := (bitEncode es').reverse ++ st.acc, gb := gb' }).cfg⟩ ∧
          (bitEncode es').length ≤ (st.inp.length - rest.length) * (60 * (L + 1))
  | 0, st, w, hrem, hj, hremJ, ho, _, _, hsum, _, _ => by
    simp only [pairsFrom, scanPrefix]
    have r0 : Run prog 1 ⟨some .outer, w, st.cfg⟩ ⟨some .chkEnd, false, st.cfg⟩ := by
      apply Run.single
      simp [prog, TM2.stepAux, St.cfg, hrem]
    have heq : ({ st with
        inp := st.inp, i := st.n, j := 0, remI := 0, remJ := 0, c := st.c
        acc := (bitEncode ([] : List (ℕ × ℕ))).reverse ++ st.acc, gb := st.gb } : St).cfg =
        st.cfg := by
      funext k; rcases k with k | q
      · cases k <;> rfl
      · cases q <;> simp [St.cfg, hrem, hj, hremJ, show st.n = st.i by omega]
        rfl
    refine ⟨false, st.gb, ?_, by simp; rfl⟩
    rw [heq]
    exact r0.le (by omega)
  | remI + 1, st, w, hrem, hj, hremJ, ho, htmp, htmp2, hsum, hnL, hcL => by
    -- Pop 1 from remI at .outer
    have r0 : Run prog 1 ⟨some .outer, w, st.cfg⟩
        ⟨some .setupJ1, true, ({ st with remI := remI }).cfg⟩ := by
      apply Run.single
      have hu : update st.cfg (.own .remI) (List.replicate remI true) =
          ({ st with remI := remI }).cfg := by
        funext k; rcases k with k | q
        · rw [update_of_ne (by simp)]; cases k <;> rfl
        · cases q <;> simp [St.cfg]
      simp [prog, TM2.stepAux, St.cfg, hrem, List.replicate_succ, hu]
    -- SetupJ1..6: remJ := remI, j := st.i + remI
    let stA : St := { st with remI := remI }
    obtain ⟨SA, rA, hA1, hA2, hA3, hAf⟩ := copy_own_add stA .remI .remJ remI 0 htmp rfl
      (by simp [St.cfg, stA, hremJ]) .setupJ1 .setupJ2 .setupJ3 rfl rfl (by decide) (by decide)
      (by decide) true
    have hSA : SA = ({ stA with remJ := remI }).cfg := by
      funext k; rcases k with k | q
      · rw [hAf _ (by simp) (by simp) (by simp)]; cases k <;> rfl
      · cases q <;>
        first
        | exact hA1
        | (simpa [St.cfg] using hA2)
        | (rw [hA3]; exact htmp.symm)
        | (rw [hAf _ (by simp) (by simp) (by simp)]; rfl)
    subst hSA
    let stB : St := { stA with remJ := remI }
    obtain ⟨SB, rB, hB1, hB2, hB3, hBf⟩ := copy_own_add stB .remI .jj remI 0 htmp rfl
      (by simp [St.cfg, stB, stA, hj]) .setupJ3 .setupJ4 .setupJ5 rfl rfl (by decide) (by decide)
      (by decide) false
    have hSB : SB = ({ stB with j := remI }).cfg := by
      funext k; rcases k with k | q
      · rw [hBf _ (by simp) (by simp) (by simp)]; cases k <;> rfl
      · cases q <;>
        first
        | exact hB1
        | (simpa [St.cfg] using hB2)
        | (rw [hB3]; exact htmp.symm)
        | (rw [hBf _ (by simp) (by simp) (by simp)]; rfl)
    subst hSB
    let stC : St := { stB with j := remI }
    obtain ⟨SC, rC, hC1, hC2, hC3, hCf⟩ := copy_own_add stC .ii .jj st.i remI htmp rfl rfl
      .setupJ5 .setupJ6 .inner rfl rfl (by decide) (by decide) (by decide) false
    have hSC : SC = ({ stC with j := st.i + remI }).cfg := by
      funext k; rcases k with k | q
      · rw [hCf _ (by simp) (by simp) (by simp)]; cases k <;> rfl
      · cases q <;>
        first
        | exact hC1
        | (simpa [St.cfg] using hC2)
        | (rw [hC3]; exact htmp.symm)
        | (rw [hCf _ (by simp) (by simp) (by simp)]; rfl)
    subst hSC
    let stIn : St := { stC with j := st.i + remI }
    have rSetup : Run prog (4 * remI + 2 * st.i + 7) ⟨some .outer, w, st.cfg⟩
        ⟨some .inner, false, stIn.cfg⟩ :=
      (((r0.trans rA).trans rB).trans rC).of_eq (by omega)
    have hIn := inner_run L remI stIn false rfl rfl ho htmp htmp2
      (by dsimp [stIn, stC, stB, stA]; omega)
      (by dsimp [stIn, stC, stB, stA]; omega) (by dsimp [stIn, stC, stB, stA]; exact hcL)
    simp only [pairsFrom, scanPrefix_append]
    cases hsp1 : scanPrefix st.c (rowPairs st.i remI) st.inp with
    | none =>
      dsimp only [stIn, stC, stB, stA] at hIn
      rw [hsp1] at hIn
      obtain ⟨w', T, rIn, hO⟩ := hIn
      refine ⟨w', T, ((rSetup.le le_rfl).trans rIn).mono ?_, hO⟩
      have : (remI + 1 + 1) * (10 * L + 20) = (remI + 1) * (10 * L + 20) + (10 * L + 20) := by ring
      omega
    | some r1 =>
      obtain ⟨c1, es1, rest1⟩ := r1
      dsimp only [stIn, stC, stB, stA] at hIn
      rw [hsp1] at hIn
      obtain ⟨w1, rIn, hlen1⟩ := hIn
      have hp1 := scanPrefix_some_props hsp1
      -- endRow: drain jj (st.i ones) to gb, then incI: i := st.i + 1
      let stEnd : St := { st with
        inp := rest1, j := st.i, remI := remI, remJ := 0, c := c1
        acc := (bitEncode es1).reverse ++ st.acc }
      obtain ⟨w2, S2, rEnd, hE1, hE2, hEf⟩ := moveB_run (M := prog) (self := Lab.endRow)
        (next := .incI) (a := K.own .jj) (b := .own .gb) (d := some) (g := id) rfl (by decide)
        (List.replicate st.i true) (List.replicate st.i true) [] w1 stEnd.cfg
        (by simp [St.cfg, stEnd]) (by simp [IsBitBlock]) rfl
      have hS2 : S2 = ({ stEnd with j := 0, gb := List.replicate st.i true ++ st.gb }).cfg := by
        funext k; rcases k with k | q
        · rw [hEf _ (by simp) (by simp)]; cases k <;> rfl
        · cases q <;>
          first
          | (simpa [St.cfg] using hE1)
          | (simpa [St.cfg, stEnd] using hE2)
          | (rw [hEf _ (by simp) (by simp)]; rfl)
      subst hS2
      let stNext : St := { stEnd with
        i := st.i + 1, j := 0
        gb := List.replicate st.i true ++ st.gb }
      have rInc : Run prog 1
          ⟨some .incI, w2, ({ stEnd with j := 0, gb := List.replicate st.i true ++ st.gb }).cfg⟩
          ⟨some .outer, w2, stNext.cfg⟩ := by
        apply Run.single
        have hu : update ({ stEnd with j := 0, gb := List.replicate st.i true ++ st.gb }).cfg
            (K.own .ii) (List.replicate (st.i + 1) true) = stNext.cfg := by
          funext k; rcases k with k | q
          · rw [update_of_ne (by simp)]; cases k <;> rfl
          · cases q <;> simp [St.cfg, stNext, stEnd]
        have hii : ({ stEnd with j := 0, gb := List.replicate st.i true ++ st.gb } : St).cfg
            (.own .ii) = List.replicate st.i true := rfl
        simp only [prog, TM2.stepAux, hii, ← List.replicate_succ, hu]
      have rRow : RunLe prog
          ((10 * L + 20) + (st.inp.length - rest1.length) * (15000 * (L + 1)))
          ⟨some .outer, w, st.cfg⟩ ⟨some .outer, w2, stNext.cfg⟩ := by
        have r := ((rSetup.le le_rfl).trans rIn).trans ((rEnd.trans rInc).le le_rfl)
        exact r.mono (by simp only [List.length_replicate]; omega)
      have hc1 : stNext.c + stNext.inp.length ≤ 2 * L + 2 := by
        dsimp only [stNext, stEnd]; omega
      have ih := outer_run L remI stNext w2 rfl rfl rfl ho htmp htmp2
        (by dsimp [stNext, stEnd]; omega) hnL hc1
      simp only [Option.bind_some]
      cases hsp2 : scanPrefix c1 (pairsFrom (st.i + 1) remI) rest1 with
      | none =>
        dsimp only [stNext, stEnd] at ih
        rw [hsp2] at ih
        obtain ⟨w', T, rTail, hO⟩ := ih
        refine ⟨w', T, (rRow.trans rTail).mono ?_, hO⟩
        have h1 : (remI + 1 + 1) * (10 * L + 20) =
            (remI + 1) * (10 * L + 20) + (10 * L + 20) := by ring
        have h2 : (st.inp.length - rest1.length) * (15000 * (L + 1)) +
            rest1.length * (15000 * (L + 1)) = st.inp.length * (15000 * (L + 1)) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      | some r2 =>
        obtain ⟨c2, es2, rest2⟩ := r2
        dsimp only [stNext, stEnd] at ih
        rw [hsp2] at ih
        obtain ⟨w', gb', rTail, hlen2⟩ := ih
        have hp2 := scanPrefix_some_props hsp2
        simp only [Option.map_some]
        have haccEq : (bitEncode es2).reverse ++ ((bitEncode es1).reverse ++ st.acc) =
            (bitEncode (es1 ++ es2)).reverse ++ st.acc := by
          rw [bitEncode_edges_append, List.reverse_append, List.append_assoc]
        rw [haccEq] at rTail
        refine ⟨w', gb', (rRow.trans rTail).mono ?_, ?_⟩
        · have h1 : (remI + 1 + 1) * (10 * L + 20) =
            (remI + 1) * (10 * L + 20) + (10 * L + 20) := by ring
          have h2 : (st.inp.length - rest1.length) + (rest1.length - rest2.length) =
              st.inp.length - rest2.length := by omega
          have h3 : (st.inp.length - rest1.length) * (15000 * (L + 1)) +
              (rest1.length - rest2.length) * (15000 * (L + 1)) =
              (st.inp.length - rest2.length) * (15000 * (L + 1)) := by
            rw [← Nat.add_mul, h2]
          omega
        · rw [bitEncode_edges_append, List.length_append]
          have h2 : (st.inp.length - rest1.length) + (rest1.length - rest2.length) =
              st.inp.length - rest2.length := by omega
          have h3 : (st.inp.length - rest1.length) * (60 * (L + 1)) +
              (rest1.length - rest2.length) * (60 * (L + 1)) =
              (st.inp.length - rest2.length) * (60 * (L + 1)) := by
            rw [← Nat.add_mul, h2]
          omega

/-! ### Phase 2: Loop 2 (dummy clique edges + dummy gadget) -/

private theorem loop2_run (L : ℕ) :
    ∀ (m : ℕ) (st : St) (w : Bool),
      st.i = m → st.o = [] → st.tmp = [] →
      st.n ≤ L → m ≤ L → st.c ≤ 2 * L + 2 →
      ∃ w', RunLe prog ((m + 3) * (10000 * (L + 1)))
        ⟨some .loop2, w, st.cfg⟩
        ⟨some .setupL1, w',
          ({ st with
            i := 0
            acc := (bitEncode (dummyCliqueEdges st.n m ++
              [(st.n, st.n + 1), (st.n, st.c), (st.n + 1, st.c)])).reverse ++ st.acc }).cfg⟩ ∧
        (bitEncode (dummyCliqueEdges st.n m ++
          [(st.n, st.n + 1), (st.n, st.c), (st.n + 1, st.c)])).length ≤ (m + 3) * (50 * (L + 1))
  | 0, st, w, hi, ho, htmp, hnL, _, hcL => by
    have r0 : Run prog 1 ⟨some .loop2, w, st.cfg⟩
        ⟨some (.cp1 (some (.eNN1, false))), false, st.cfg⟩ := by
      apply Run.single
      simp [prog, TM2.stepAux, St.cfg, hi]
    obtain ⟨w1, r1⟩ := pair_run .eNN1 st ho htmp false
    let st1 : St := { st with acc := (pairBits st.n (st.n + 1)).reverse ++ st.acc }
    obtain ⟨w2, r2⟩ := pair_run .eNC st1 ho htmp w1
    let st2 : St := { st1 with acc := (pairBits st.n st.c).reverse ++ st1.acc }
    obtain ⟨w3, r3⟩ := pair_run .eN1C st2 ho htmp w2
    let st3 : St := { st2 with acc := (pairBits (st.n + 1) st.c).reverse ++ st2.acc }
    have hEq : st3.cfg = ({ st with
        i := 0
        acc := (bitEncode (dummyCliqueEdges st.n 0 ++
          [(st.n, st.n + 1), (st.n, st.c), (st.n + 1, st.c)])).reverse ++ st.acc }).cfg := by
      have hacc : st3.acc = (bitEncode (dummyCliqueEdges st.n 0 ++
          [(st.n, st.n + 1), (st.n, st.c), (st.n + 1, st.c)])).reverse ++ st.acc := by
        simp only [st3, st2, st1, dummyCliqueEdges, List.nil_append, bitEncode_pair_cons,
          show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl, List.append_nil,
          List.reverse_append, List.append_assoc]
      funext k; rcases k with k | q
      · cases k <;> rfl
      · cases q <;>
        first
        | exact hacc
        | simp [St.cfg, st3, st2, st1, hi]
    have hpb1 := pairBits_length_le st.n (st.n + 1)
    have hpb2 := pairBits_length_le st.n st.c
    have hpb3 := pairBits_length_le (st.n + 1) st.c
    refine ⟨w3, ?_, ?_⟩
    · have r := (((r0.le le_rfl).trans r1).trans r2).trans r3
      rw [show ({ st2 with
          acc := (pairBits ((ekSrc1 .eN1C).val st2 + ekOff1 .eN1C)
            ((ekSrc2 .eN1C).val st2 + ekOff2 .eN1C)).reverse ++ st2.acc } : St) = st3 from rfl,
        hEq] at r
      refine r.mono ?_
      dsimp only [ekSrc1, ekSrc2, ekOff1, ekOff2, Src.val, st1, st2]
      omega
    · simp only [dummyCliqueEdges, List.nil_append, bitEncode_pair_cons,
        show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl, List.append_nil, List.length_append]
      omega
  | m + 1, st, w, hi, ho, htmp, hnL, hmL, hcL => by
    have r0 : Run prog 1 ⟨some .loop2, w, st.cfg⟩
        ⟨some (.cp1 (some (.eIN, false))), true, ({ st with i := m }).cfg⟩ := by
      apply Run.single
      have hu : update st.cfg (.own .ii) (List.replicate m true) = ({ st with i := m }).cfg := by
        funext k; rcases k with k | q
        · rw [update_of_ne (by simp)]; cases k <;> rfl
        · cases q <;> simp [St.cfg]
      simp [prog, TM2.stepAux, St.cfg, hi, List.replicate_succ, hu]
    let stA : St := { st with i := m }
    obtain ⟨w1, r1⟩ := pair_run .eIN stA ho htmp true
    let stB : St := { stA with acc := (pairBits m st.n).reverse ++ st.acc }
    obtain ⟨w2, r2⟩ := pair_run .eIN1 stB ho htmp w1
    let stC : St := { stB with acc := (pairBits m (st.n + 1)).reverse ++ stB.acc }
    obtain ⟨w3, rTail, hlenTail⟩ := loop2_run L m stC w2 rfl ho htmp hnL (by omega) hcL
    have haccEq : (bitEncode (dummyCliqueEdges st.n m ++
        [(st.n, st.n + 1), (st.n, st.c), (st.n + 1, st.c)])).reverse ++ stC.acc =
        (bitEncode (dummyCliqueEdges st.n (m + 1) ++
          [(st.n, st.n + 1), (st.n, st.c), (st.n + 1, st.c)])).reverse ++ st.acc := by
      simp only [stC, stB, dummyCliqueEdges, List.cons_append, bitEncode_pair_cons,
        List.reverse_append, List.append_assoc]
    dsimp only [stC, stB, stA] at hlenTail
    rw [haccEq] at rTail
    have hpb1 := pairBits_length_le m st.n
    have hpb2 := pairBits_length_le m (st.n + 1)
    refine ⟨w3, (((r0.le le_rfl).trans r1).trans r2).trans rTail |>.mono ?_, ?_⟩
    · dsimp only [ekSrc1, ekSrc2, ekOff1, ekOff2, Src.val, stA, stB]
      have : (m + 1 + 3) * (10000 * (L + 1)) = (m + 3) * (10000 * (L + 1)) + 10000 * (L + 1) := by
        ring
      omega
    · simp only [dummyCliqueEdges, List.cons_append, bitEncode_pair_cons, List.length_append]
      have : (m + 1 + 3) * (50 * (L + 1)) = (m + 3) * (50 * (L + 1)) + 50 * (L + 1) := by ring
      omega

/-! ### Phase 3: Setup root/leaves and Loop 3 (star edges) -/

private theorem setupL6_run :
    ∀ (m : ℕ) (st : St) (w : Bool),
      st.tmp = List.replicate m true →
      Run prog (m + 1) ⟨some .setupL6, w, st.cfg⟩
        ⟨some .loop3, false,
          ({ st with tmp := [], k := st.k + m, remJ := st.remJ + 2 * m + 3 }).cfg⟩
  | 0, st, w, htmp => by
    apply Run.single
    have hu : update st.cfg (K.own .remJ) (true :: true :: true :: List.replicate st.remJ true) =
        ({ st with tmp := [], k := st.k + 0, remJ := st.remJ + 2 * 0 + 3 }).cfg := by
      funext k; rcases k with k | q
      · rw [update_of_ne (by simp)]; cases k <;> rfl
      · cases q <;> simp [St.cfg, htmp, List.replicate_succ]
    simp [prog, TM2.stepAux, St.cfg, htmp, hu]
  | m + 1, st, w, htmp => by
    have r0 : Run prog 1 ⟨some .setupL6, w, st.cfg⟩
        ⟨some .setupL6, true,
          ({ st with tmp := List.replicate m true, k := st.k + 1, remJ := st.remJ + 2 }).cfg⟩ := by
      apply Run.single
      have hu : update (update (update st.cfg (K.own .tmp) (List.replicate m true))
          (K.own .kk) (true :: List.replicate st.k true))
          (K.own .remJ) (true :: true :: List.replicate st.remJ true) =
          ({ st with tmp := List.replicate m true, k := st.k + 1, remJ := st.remJ + 2 }).cfg := by
        funext k; rcases k with k | q
        · rw [update_of_ne (by simp), update_of_ne (by simp), update_of_ne (by simp)]
          cases k <;> rfl
        · cases q <;> simp [St.cfg, List.replicate_succ]
      simp [prog, TM2.stepAux, St.cfg, htmp, List.replicate_succ, hu]
    have ih := setupL6_run m
      { st with tmp := List.replicate m true, k := st.k + 1, remJ := st.remJ + 2 } true rfl
    have heq : ({ st with
        tmp := [], k := st.k + 1 + m
        remJ := st.remJ + 2 + 2 * m + 3 } : St) =
        { st with tmp := [], k := st.k + (m + 1), remJ := st.remJ + 2 * (m + 1) + 3 } := by
      congr 1 <;> omega
    rw [heq] at ih
    exact (r0.trans ih).of_eq (by omega)

private theorem loop3_run (L : ℕ) :
    ∀ (t : ℕ) (st : St) (w : Bool),
      st.remJ = t → st.o = [] → st.tmp = [] →
      st.r ≤ 2 * L + 3 → st.c + t ≤ 4 * L + 7 →
      ∃ w', RunLe prog ((t + 1) * (9000 * (L + 1)))
        ⟨some .loop3, w, st.cfg⟩
        ⟨some (.cp1 none), w',
          ({ st with
            remJ := 0, c := st.c + t
            acc := (bitEncode (starEdges st.r st.c t)).reverse ++ st.acc }).cfg⟩ ∧
        (bitEncode (starEdges st.r st.c t)).length ≤ t * (35 * (L + 1))
  | 0, st, w, hrem, _, _, _, _ => by
    have r0 : Run prog 1 ⟨some .loop3, w, st.cfg⟩ ⟨some (.cp1 none), false, st.cfg⟩ := by
      apply Run.single
      simp [prog, TM2.stepAux, St.cfg, hrem]
    have heq : ({ st with
        remJ := 0, c := st.c + 0
        acc := (bitEncode (starEdges st.r st.c 0)).reverse ++ st.acc } : St).cfg = st.cfg := by
      funext k; rcases k with k | q
      · cases k <;> rfl
      · cases q <;> simp [St.cfg, hrem, starEdges]
        rfl
    rw [heq]
    exact ⟨false, r0.le (by omega), by simp [starEdges]; rfl⟩
  | t + 1, st, w, hrem, ho, htmp, hrL, hctL => by
    have r0 : Run prog 1 ⟨some .loop3, w, st.cfg⟩
        ⟨some (.cp1 (some (.eRC, false))), true, ({ st with remJ := t }).cfg⟩ := by
      apply Run.single
      have hu : update st.cfg (.own .remJ) (List.replicate t true) =
          ({ st with remJ := t }).cfg := by
        funext k; rcases k with k | q
        · rw [update_of_ne (by simp)]; cases k <;> rfl
        · cases q <;> simp [St.cfg]
      simp [prog, TM2.stepAux, St.cfg, hrem, List.replicate_succ, hu]
    let stA : St := { st with remJ := t }
    obtain ⟨w1, r1⟩ := pair_run .eRC stA ho htmp true
    let stB : St := { stA with acc := (pairBits st.r st.c).reverse ++ st.acc }
    have r2 : Run prog 1 ⟨some .incC3, w1, stB.cfg⟩
        ⟨some .loop3, w1, ({ stB with c := st.c + 1 }).cfg⟩ := by
      apply Run.single
      have hu : update stB.cfg (.own .cc) (List.replicate (st.c + 1) true) =
          ({ stB with c := st.c + 1 }).cfg := by
        funext k; rcases k with k | q
        · rw [update_of_ne (by simp)]; cases k <;> rfl
        · cases q <;> simp [St.cfg]
      have hcc : stB.cfg (.own .cc) = List.replicate st.c true := rfl
      simp only [prog, TM2.stepAux, hcc, ← List.replicate_succ, hu]
    obtain ⟨w3, rTail, hlenTail⟩ := loop3_run L t { stB with c := st.c + 1 } w1 rfl ho htmp hrL
      (by dsimp only [stB, stA]; omega)
    dsimp only [stB, stA] at hlenTail
    have haccEq : (bitEncode (starEdges st.r (st.c + 1) t)).reverse ++ stB.acc =
        (bitEncode (starEdges st.r st.c (t + 1))).reverse ++ st.acc := by
      simp only [stB, starEdges, bitEncode_pair_cons, List.reverse_append, List.append_assoc]
    have hcEq : st.c + 1 + t = st.c + (t + 1) := by omega
    rw [haccEq, hcEq] at rTail
    have hpb := pairBits_length_le st.r st.c
    refine ⟨w3, (((r0.le le_rfl).trans r1).trans (r2.le le_rfl)).trans rTail |>.mono ?_, ?_⟩
    · dsimp only [ekSrc1, ekSrc2, ekOff1, ekOff2, Src.val, stA]
      have : (t + 1 + 1) * (9000 * (L + 1)) = (t + 1) * (9000 * (L + 1)) + 9000 * (L + 1) := by
        ring
      omega
    · simp only [starEdges, bitEncode_pair_cons, List.length_append]
      have : (t + 1) * (35 * (L + 1)) = t * (35 * (L + 1)) + 35 * (L + 1) := by ring
      omega

/-! ### Phase 4: Final assembly onto `O` -/

private theorem delimit_bitEncode_replicate_true (N : ℕ) :
    delimit (bitEncode (List.replicate N true)) =
      (List.replicate N [true, true, true, true, true, false]).flatten ++ [false] := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have h1 : bitEncode (List.replicate (N + 1) true) =
        [true, true, false] ++ bitEncode (List.replicate N true) := by
      rw [List.replicate_succ]
      rfl
    rw [h1]
    change true :: true :: true :: true :: true :: false ::
        delimit (bitEncode (List.replicate N true)) = _
    rw [ih]
    simp [List.replicate_succ]

private theorem f7_run :
    ∀ (N : ℕ) (st : St) (w : Bool),
      st.c = N →
      ∃ w' T, Run prog (N + 1) ⟨some .f7, w, st.cfg⟩ ⟨some .done, w', T⟩ ∧
        T (.ss .O) = (List.replicate N [true, true, true, true, true, false]).flatten ++ st.o
  | 0, st, w, hc => by
    refine ⟨false, st.cfg, Run.single ?_, by simp [St.cfg]⟩
    simp [prog, TM2.stepAux, St.cfg, hc]
  | N + 1, st, w, hc => by
    have r0 : Run prog 1 ⟨some .f7, w, st.cfg⟩
        ⟨some .f7, true,
          ({ st with c := N, o := [true, true, true, true, true, false] ++ st.o }).cfg⟩ := by
      apply Run.single
      have hu : update (update st.cfg (.own .cc) (List.replicate N true))
          (.ss .O) ([true, true, true, true, true, false] ++ st.o) =
          ({ st with c := N, o := [true, true, true, true, true, false] ++ st.o }).cfg := by
        funext k; rcases k with k | q
        · cases k <;> simp [St.cfg]
        · cases q <;> simp [St.cfg]
      have hO : update st.cfg (.own .cc) (List.replicate N true) (.ss .O) = st.o := rfl
      simp only [prog, TM2.stepAux, emitR, emit, stepAux_pushList, St.cfg, hc, List.replicate_succ,
        List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons, hO,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      exact congrArg _ hu
    obtain ⟨w', T, rTail, hO⟩ := f7_run N
      { st with c := N, o := [true, true, true, true, true, false] ++ st.o } true rfl
    refine ⟨w', T, (r0.trans rTail).of_eq (by omega), ?_⟩
    rw [hO]
    have hrep : (List.replicate (N + 1) [true, true, true, true, true, false]).flatten =
        (List.replicate N [true, true, true, true, true, false]).flatten ++
          [true, true, true, true, true, false] := by
      rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    rw [hrep, List.append_assoc]

private theorem final_run (st : St) (es : List (ℕ × ℕ)) (w : Bool)
    (ho : st.o = []) (htmp : st.tmp = []) (hpay : st.pay = [])
    (hacc : st.acc = (bitEncode es).reverse) :
    ∃ w' T, RunLe prog (4 * (bitEncode es).length + 720 * (st.k + 1) + st.c + 420)
      ⟨some (.cp1 none), w, st.cfg⟩ ⟨some .done, w', T⟩ ∧
      T (.ss .O) = bitEncode ((List.replicate st.c true, es, 3, st.k + 1) :
        BoundedDiameterAugmentationInstance) := by
  obtain ⟨w1, r1⟩ := site_run none st htmp w
  have hs1 : siteVal none st = st.k + 1 := rfl
  have ho1 : siteOut none st = Computability.encodeNat (st.k + 1) := rfl
  have hn1 : siteNext none = .f2 := rfl
  rw [hs1, ho1, ho, List.append_nil, hn1] at r1
  let o1 := Computability.encodeNat (st.k + 1)
  let o2 := delimit (Computability.encodeNat 3) ++ o1
  have r2 : Run prog 1 ⟨some .f2, w1, ({ st with o := o1 }).cfg⟩
      ⟨some .f3, w1, ({ st with o := o2 }).cfg⟩ := by
    have hr := emitR_run (M := prog) (self := Lab.f2) (next := .f3) (k := K.ss .O)
      (ys := delimit (Computability.encodeNat 3)) rfl w1 ({ st with o := o1 }).cfg
    have hu : update ({ st with o := o1 }).cfg (.ss .O) o2 = ({ st with o := o2 }).cfg := by
      funext k; rcases k with k | q
      · cases k <;> simp [St.cfg]
      · rw [update_of_ne (by simp)]; cases q <;> rfl
    simpa [St.cfg, o2, hu] using hr
  obtain ⟨w3, S3, r3, h3a, h3b, h3f⟩ := moveB_run (M := prog) (self := Lab.f3) (next := .f4)
    (a := K.own .acc) (b := .own .pay) (d := some) (g := id) rfl (by decide)
    st.acc st.acc [] w1 ({ st with o := o2 }).cfg (by simp [St.cfg]) (by simp [IsBitBlock]) rfl
  have hS3 : S3 = ({ st with o := o2, acc := [], pay := bitEncode es }).cfg := by
    funext k; rcases k with k | q
    · rw [h3f _ (by simp) (by simp)]; cases k <;> rfl
    · cases q <;>
      first
      | exact h3a
      | (rw [h3b]; simp [St.cfg, hpay, hacc])
      | (rw [h3f _ (by simp) (by simp)]; rfl)
  subst hS3
  obtain ⟨S4, r4, h4a, h4b, h4f⟩ := emitFrame_run (M := prog) (self := Lab.f4) (next := .f5)
    (a := K.own .pay) (b := .own .acc) (d := some) (g := id) rfl (by decide) id (fun _ => rfl)
    (bitEncode es) [] w3 ({ st with o := o2, acc := [], pay := bitEncode es }).cfg rfl
    (by simp [St.cfg])
  have hS4 :
      S4 = ({ st with o := o2, acc := (delimit (bitEncode es)).reverse, pay := [] }).cfg := by
    funext k; rcases k with k | q
    · rw [h4f _ (by simp) (by simp)]; cases k <;> rfl
    · cases q <;>
      first
      | exact h4a
      | (rw [h4b]; simp [St.cfg])
      | (rw [h4f _ (by simp) (by simp)]; rfl)
  subst hS4
  let o3 := delimit (bitEncode es) ++ o2
  obtain ⟨w5, S5, r5, h5a, h5b, h5f⟩ := moveB_run (M := prog) (self := Lab.f5) (next := .f6)
    (a := K.own .acc) (b := .ss .O) (d := some) (g := id) rfl (by decide)
    (delimit (bitEncode es)).reverse (delimit (bitEncode es)).reverse [] false
    ({ st with o := o2, acc := (delimit (bitEncode es)).reverse, pay := [] }).cfg
    (by simp [St.cfg]) (by simp [IsBitBlock]) rfl
  have hS5 : S5 = ({ st with o := o3, acc := [], pay := [] }).cfg := by
    funext k; rcases k with k | q
    · by_cases hk : k = .O
      · subst hk; rw [h5b]; simp [St.cfg, o3]
      · rw [h5f _ (by simp) (by simpa using hk)]
        exact (cfg_ss_ne _ k hk).trans (cfg_ss_ne _ k hk).symm
    · cases q <;>
      first
      | exact h5a
      | (rw [h5f _ (by simp) (by simp)]; rfl)
  subst hS5
  have r6 : Run prog 1 ⟨some .f6, w5, ({ st with o := o3, acc := [], pay := [] }).cfg⟩
      ⟨some .f7, w5, ({ st with o := false :: o3, acc := [], pay := [] }).cfg⟩ := by
    apply Run.single
    have hu : update ({ st with o := o3, acc := [], pay := [] }).cfg (K.ss .O) (false :: o3) =
        ({ st with o := false :: o3, acc := [], pay := [] }).cfg := by
      funext k; rcases k with k | q
      · cases k <;> simp [St.cfg]
      · rw [update_of_ne (by simp)]; cases q <;> rfl
    simp [prog, TM2.stepAux, St.cfg, hu]
  obtain ⟨w7, T, r7, hO7⟩ := f7_run st.c ({ st with o := false :: o3, acc := [], pay := [] }) w5 rfl
  refine ⟨w7, T, ?_, ?_⟩
  · have r := r1.trans (((((r2.trans r3).trans r4).trans r5).trans r6).trans r7 |>.le le_rfl)
    refine r.mono ?_
    simp only [hacc, List.length_reverse, length_delimit]
    omega
  · rw [hO7]
    have henc : bitEncode ((List.replicate st.c true, es, 3, st.k + 1) :
        BoundedDiameterAugmentationInstance) =
        delimit (bitEncode (List.replicate st.c true)) ++
          (delimit (bitEncode es) ++ (delimit (Computability.encodeNat 3) ++
            Computability.encodeNat (st.k + 1))) := by
      change delimit (bitEncode (List.replicate st.c true)) ++
        (delimit (bitEncode es) ++ (delimit (bitEncode (3 : ℕ)) ++ bitEncode (st.k + 1))) = _
      simp only [BinaryNatEncoding.bitEncode_nat]
    rw [henc, delimit_bitEncode_replicate_true]
    simp [o3, o2, o1, List.append_assoc]

/-! ### Phase 0: Parsing unary `k`, `n` and checking `k ≤ n` -/

private def leadOnes (x : List Bool) : ℕ := (x.takeWhile id).length

private theorem leadOnes_split : ∀ x : List Bool,
    x = List.replicate (leadOnes x) true ++ x.dropWhile id
  | [] => rfl
  | true :: t => by
    have := leadOnes_split t
    simp only [leadOnes, List.takeWhile_cons, id, ↓reduceIte, List.length_cons,
      List.dropWhile_cons, List.replicate_succ, List.cons_append] at this ⊢
    exact congrArg _ this
  | false :: t => by simp [leadOnes]

private theorem ends_dropWhile : ∀ x : List Bool, EndsBitBlock dOne (x.dropWhile id)
  | [] => rfl
  | true :: t => by simpa using ends_dropWhile t
  | false :: t => by simp [EndsBitBlock, dOne]

private theorem leadOnes_length_le (x : List Bool) :
    leadOnes x + (x.dropWhile id).length = x.length := by
  conv_rhs => rw [leadOnes_split x]
  simp

private theorem readUnaryLength_eq_dropWhile (x : List Bool) :
    readUnaryLength x = match x.dropWhile id with
      | [] => none
      | _ :: r => some (leadOnes x, r) := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    cases b
    · simp [readUnaryLength, leadOnes]
    · simp only [readUnaryLength, List.dropWhile_cons, id_eq, leadOnes, List.takeWhile_cons,
        ↓reduceIte, List.length_cons, ih]
      cases t.dropWhile id <;> simp

private theorem cmpKN_run :
    ∀ (k n p : ℕ) (st : St) (w : Bool),
      st.k = k → st.n = n →
      st.tmp = List.replicate p true → st.tmp2 = List.replicate p true → st.o = [] →
      if k ≤ n then
        ∃ w', Run prog (k + 1) ⟨some .cmpKN, w, st.cfg⟩
          ⟨some .restK, w',
            ({ st with
              k := 0, n := n - k
              tmp := List.replicate (k + p) true
              tmp2 := List.replicate (k + p) true }).cfg⟩
      else
        ∃ w' T, Run prog (n + 1) ⟨some .cmpKN, w, st.cfg⟩ ⟨some .done, w', T⟩ ∧ T (.ss .O) = []
  | 0, n, p, st, w, hk, hn, htmp, htmp2, _ => by
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.zero_add]
    have r0 : Run prog 1 ⟨some .cmpKN, w, st.cfg⟩ ⟨some .restK, false, st.cfg⟩ := by
      apply Run.single
      simp [prog, TM2.stepAux, St.cfg, hk]
    have heq : ({ st with
        k := 0, n := n, tmp := List.replicate p true
        tmp2 := List.replicate p true } : St).cfg = st.cfg := by
      funext j; rcases j with j | q
      · cases j <;> rfl
      · cases q <;> simp [St.cfg, hk, hn, htmp, htmp2]
    rw [heq]; exact ⟨false, r0⟩
  | k + 1, 0, p, st, w, hk, hn, _, _, ho => by
    rw [ite_eq_right (show ¬ (k + 1 ≤ 0) by omega)]
    refine ⟨false, st.cfg, Run.single ?_, by simp [St.cfg, ho]⟩
    simp [prog, TM2.stepAux, St.cfg, hk, hn]
  | k + 1, n + 1, p, st, w, hk, hn, htmp, htmp2, ho => by
    have r0 : Run prog 1 ⟨some .cmpKN, w, st.cfg⟩
        ⟨some .cmpKN, true,
          ({ st with
            k := k, n := n
            tmp := List.replicate (p + 1) true
            tmp2 := List.replicate (p + 1) true }).cfg⟩ := by
      apply Run.single
      have hu : update (update (update (update st.cfg (.own .kk) (List.replicate k true))
          (.own .nn) (List.replicate n true))
          (.own .tmp) (true :: List.replicate p true))
          (.own .tmp2) (true :: List.replicate p true) =
          ({ st with
            k := k, n := n, tmp := List.replicate (p + 1) true
            tmp2 := List.replicate (p + 1) true }).cfg := by
        funext j; rcases j with j | q
        · rw [update_of_ne (by simp), update_of_ne (by simp), update_of_ne (by simp),
            update_of_ne (by simp)]
          cases j <;> rfl
        · cases q <;> simp [St.cfg, List.replicate_succ]
      simp [prog, TM2.stepAux, St.cfg, hk, hn, htmp, htmp2, List.replicate_succ, hu]
    have ih := cmpKN_run k n (p + 1)
      { st with
        k := k, n := n, tmp := List.replicate (p + 1) true
        tmp2 := List.replicate (p + 1) true } true rfl rfl rfl rfl ho
    by_cases hkn : k ≤ n
    · have hkn' : k + 1 ≤ n + 1 := by omega
      simp only [hkn, ↓reduceIte] at ih
      simp only [hkn', ↓reduceIte]
      obtain ⟨w', rTail⟩ := ih
      have heq : ({ st with
          k := 0, n := n - k, tmp := List.replicate (k + (p + 1)) true
          tmp2 := List.replicate (k + (p + 1)) true } : St) =
          { st with
            k := 0, n := (n + 1) - (k + 1), tmp := List.replicate (k + 1 + p) true
            tmp2 := List.replicate (k + 1 + p) true } := by
        simp only [show k + (p + 1) = k + 1 + p by omega, show (n + 1) - (k + 1) = n - k by omega]
      rw [heq] at rTail
      exact ⟨w', (r0.trans rTail).of_eq (by omega)⟩
    · have hkn' : ¬ (k + 1 ≤ n + 1) := by omega
      simp only [hkn, ↓reduceIte] at ih
      simp only [hkn', ↓reduceIte]
      obtain ⟨w', T, rTail, hO⟩ := ih
      exact ⟨w', T, (r0.trans rTail).of_eq (by omega), hO⟩

/-! ### Complete run from `.rdK` to `.done` -/

private theorem start_run (x : List Bool) :
    ∃ w' T, RunLe prog (100000 * (x.length + 1) ^ 2)
      ⟨some .rdK, false, ({ inp := x } : St).cfg⟩ ⟨some .done, w', T⟩ ∧
      T (.ss .O) = convF x := by
  set L := x.length with hL
  -- Read unary k
  let k := leadOnes x
  let rK := x.dropWhile id
  have hxSplit := leadOnes_split x
  have hxLen := leadOnes_length_le x
  obtain ⟨w1, S1, r1, h1a, h1b, h1f⟩ := moveB_run (M := prog) (self := Lab.rdK) (next := .popK)
    (a := K.own .inp) (b := .own .kk) (d := dOne) (g := fun _ => true) rfl (by decide)
    (List.replicate k true) (List.replicate k true) rK false ({ inp := x } : St).cfg
    (by simp [St.cfg, k, rK, ← hxSplit]) (by simp [IsBitBlock, dOne]) (ends_dropWhile x)
  have hS1 : S1 = ({ inp := rK, k := k } : St).cfg := by
    funext j; rcases j with j | q
    · rw [h1f _ (by simp) (by simp)]; cases j <;> rfl
    · cases q <;>
      first
      | exact h1a
      | (rw [h1b]; simp [St.cfg])
      | (rw [h1f _ (by simp) (by simp)]; rfl)
  subst hS1
  cases hrK : rK with
  | nil =>
    rw [hrK] at r1
    have r2 : Run prog 1 ⟨some .popK, w1, ({ inp := [], k := k } : St).cfg⟩
        ⟨some .done, false, ({ inp := [], k := k } : St).cfg⟩ := by
      apply Run.single; simp [prog, TM2.stepAux, St.cfg]
    have hdec : decodeKG x = none := by
      simp [decodeKG, readUnaryLength_eq_dropWhile, show x.dropWhile id = [] from hrK]
    refine ⟨false, _, (r1.trans r2).le ?_, by simp [St.cfg, convF, hdec]⟩
    simp only [List.length_replicate]; nlinarith
  | cons bK restK =>
    rw [hrK] at r1
    have r2 : Run prog 1 ⟨some .popK, w1, ({ inp := bK :: restK, k := k } : St).cfg⟩
        ⟨some .rdN, true, ({ inp := restK, k := k } : St).cfg⟩ := by
      apply Run.single
      have hu : update ({ inp := bK :: restK, k := k } : St).cfg (K.own .inp) restK =
          ({ inp := restK, k := k } : St).cfg := by
        funext j; rcases j with j | q
        · rw [update_of_ne (by simp)]; cases j <;> rfl
        · cases q <;> simp [St.cfg]
      simp [prog, TM2.stepAux, St.cfg, hu]
    -- Read unary n
    let n := leadOnes restK
    let rN := restK.dropWhile id
    have hrSplit := leadOnes_split restK
    have hrLen := leadOnes_length_le restK
    obtain ⟨w3, S3, r3, h3a, h3b, h3f⟩ := moveB_run (M := prog) (self := Lab.rdN) (next := .popN)
      (a := K.own .inp) (b := .own .nn) (d := dOne) (g := fun _ => true) rfl (by decide)
      (List.replicate n true) (List.replicate n true) rN true ({ inp := restK, k := k } : St).cfg
      (by simp [St.cfg, n, rN, ← hrSplit]) (by simp [IsBitBlock, dOne]) (ends_dropWhile restK)
    have hS3 : S3 = ({ inp := rN, k := k, n := n } : St).cfg := by
      funext j; rcases j with j | q
      · rw [h3f _ (by simp) (by simp)]; cases j <;> rfl
      · cases q <;>
        first
        | exact h3a
        | (rw [h3b]; simp [St.cfg])
        | (rw [h3f _ (by simp) (by simp)]; rfl)
    subst hS3
    cases hrN : rN with
    | nil =>
      rw [hrN] at r3
      have r4 : Run prog 1 ⟨some .popN, w3, ({ inp := [], k := k, n := n } : St).cfg⟩
          ⟨some .done, false, ({ inp := [], k := k, n := n } : St).cfg⟩ := by
        apply Run.single; simp [prog, TM2.stepAux, St.cfg]
      have hdec : decodeKG x = none := by
        simp [decodeKG, readUnaryLength_eq_dropWhile, show x.dropWhile id = bK :: restK from hrK,
          show restK.dropWhile id = [] from hrN]
      refine ⟨false, _, (((r1.trans r2).trans r3).trans r4).le ?_, by simp [St.cfg, convF, hdec]⟩
      change k + rK.length = L at hxLen
      rw [hrK, List.length_cons] at hxLen
      change n + rN.length = restK.length at hrLen
      simp only [List.length_replicate]; nlinarith
    | cons bN bits =>
      rw [hrN] at r3
      have r4 : Run prog 1 ⟨some .popN, w3, ({ inp := bN :: bits, k := k, n := n } : St).cfg⟩
          ⟨some .cmpKN, true, ({ inp := bits, k := k, n := n } : St).cfg⟩ := by
        apply Run.single
        have hu : update ({ inp := bN :: bits, k := k, n := n } : St).cfg (K.own .inp) bits =
            ({ inp := bits, k := k, n := n } : St).cfg := by
          funext j; rcases j with j | q
          · rw [update_of_ne (by simp)]; cases j <;> rfl
          · cases q <;> simp [St.cfg]
        simp [prog, TM2.stepAux, St.cfg, hu]
      have hdec : decodeKG x = some (k, n, bits) := by
        simp [decodeKG, readUnaryLength_eq_dropWhile, show x.dropWhile id = bK :: restK from hrK,
          show restK.dropWhile id = bN :: bits from hrN, k, n]
      have hlenSum : k + n + bits.length + 2 = L := by
        change k + rK.length = L at hxLen
        change n + rN.length = restK.length at hrLen
        rw [hrK, List.length_cons] at hxLen
        rw [hrN, List.length_cons] at hrLen
        omega
      have rPre : Run prog (k + n + 4) ⟨some .rdK, false, ({ inp := x } : St).cfg⟩
          ⟨some .cmpKN, true, ({ inp := bits, k := k, n := n } : St).cfg⟩ :=
        (((r1.trans r2).trans r3).trans r4).of_eq (by simp only [List.length_replicate]; omega)
      -- Compare k ≤ n
      have hcmp := cmpKN_run k n 0 { inp := bits, k := k, n := n } true rfl rfl rfl rfl rfl
      by_cases hkn : k ≤ n
      · simp only [hkn, ↓reduceIte, Nat.add_zero] at hcmp
        obtain ⟨w5, r5⟩ := hcmp
        -- Restore k and n
        obtain ⟨w6, S6, r6, h6a, h6b, h6f⟩ := moveB_run (M := prog) (self := Lab.restK)
          (next := .restN) (a := K.own .tmp) (b := .own .kk) (d := some) (g := id) rfl (by decide)
          (List.replicate k true) (List.replicate k true) [] w5
          ({ inp := bits, k := 0, n := n - k, tmp := List.replicate k true
             tmp2 := List.replicate k true } : St).cfg (by simp [St.cfg]) (by simp [IsBitBlock]) rfl
        have hS6 : S6 = ({ inp := bits, k := k, n := n - k
                           tmp2 := List.replicate k true } : St).cfg := by
          funext j; rcases j with j | q
          · rw [h6f _ (by simp) (by simp)]; cases j <;> rfl
          · cases q <;>
            first
            | exact h6a
            | (rw [h6b]; simp [St.cfg])
            | (rw [h6f _ (by simp) (by simp)]; rfl)
        subst hS6
        obtain ⟨w7, S7, r7, h7a, h7b, h7f⟩ := moveB_run (M := prog) (self := Lab.restN)
          (next := .init1) (a := K.own .tmp2) (b := .own .nn) (d := some) (g := id) rfl (by decide)
          (List.replicate k true) (List.replicate k true) [] w6
          ({ inp := bits, k := k, n := n - k, tmp2 := List.replicate k true } : St).cfg
          (by simp [St.cfg]) (by simp [IsBitBlock]) rfl
        have hS7 : S7 = ({ inp := bits, k := k, n := n } : St).cfg := by
          funext j; rcases j with j | q
          · rw [h7f _ (by simp) (by simp)]; cases j <;> rfl
          · cases q <;>
            first
            | exact h7a
            | (rw [h7b]; simp only [St.cfg, List.map_id, List.reverse_replicate];
               rw [← List.replicate_add, Nat.add_sub_of_le hkn])
            | (rw [h7f _ (by simp) (by simp)]; rfl)
        subst hS7
        -- Init remI := n, cc := n + 2
        obtain ⟨S8, r8, h8a, h8b, h8c, h8f⟩ := copy_own_add { inp := bits, k := k, n := n }
          .nn .remI n 0 rfl rfl rfl .init1 .init2 .init3 rfl rfl (by decide) (by decide)
          (by decide) w7
        have hS8 : S8 = ({ inp := bits, k := k, n := n, remI := n } : St).cfg := by
          funext j; rcases j with j | q
          · rw [h8f _ (by simp) (by simp) (by simp)]; cases j <;> rfl
          · cases q <;>
            first
            | exact h8a
            | (simpa [St.cfg] using h8b)
            | exact h8c
            | (rw [h8f _ (by simp) (by simp) (by simp)]; rfl)
        subst hS8
        obtain ⟨S9, r9, h9a, h9b, h9c, h9f⟩ := copy_own_add
          { inp := bits, k := k, n := n, remI := n }
          .nn .cc n 0 rfl rfl rfl .init3 .init4 .init5 rfl rfl (by decide) (by decide)
          (by decide) false
        have hS9 : S9 = ({ inp := bits, k := k, n := n, remI := n, c := n } : St).cfg := by
          funext j; rcases j with j | q
          · rw [h9f _ (by simp) (by simp) (by simp)]; cases j <;> rfl
          · cases q <;>
            first
            | exact h9a
            | (simpa [St.cfg] using h9b)
            | exact h9c
            | (rw [h9f _ (by simp) (by simp) (by simp)]; rfl)
        subst hS9
        have r10 : Run prog 1
            ⟨some .init5, false, ({ inp := bits, k := k, n := n, remI := n, c := n } : St).cfg⟩
            ⟨some .outer, false,
              ({ inp := bits, k := k, n := n, remI := n, c := n + 2 } : St).cfg⟩ := by
          apply Run.single
          have hu : update (update ({ inp := bits, k := k, n := n, remI := n, c := n } : St).cfg
              (.own .cc) (true :: List.replicate n true))
              (.own .cc) (true :: true :: List.replicate n true) =
              ({ inp := bits, k := k, n := n, remI := n, c := n + 2 } : St).cfg := by
            funext j; rcases j with j | q
            · rw [update_of_ne (by simp), update_of_ne (by simp)]; cases j <;> rfl
            · cases q <;> simp [St.cfg, List.replicate_succ]
          simp [prog, TM2.stepAux, St.cfg, hu]
        have rInit : Run prog (4 * k + 5 * n + 12) ⟨some .rdK, false, ({ inp := x } : St).cfg⟩
            ⟨some .outer, false,
              ({ inp := bits, k := k, n := n, remI := n, c := n + 2 } : St).cfg⟩ :=
          ((((((rPre.trans r5).trans r6).trans r7).trans r8).trans r9).trans r10).of_eq
            (by simp only [List.length_replicate]; omega)
        -- Outer loop
        have hnL : n ≤ L := by omega
        have hbitsL : bits.length ≤ L := by omega
        have hOut := outer_run L n { inp := bits, k := k, n := n, remI := n, c := n + 2 } false
          rfl rfl rfl rfl rfl rfl (by simp) hnL (by dsimp; omega)
        rw [pairsFrom_eq n] at hOut
        rcases lt_trichotomy bits.length (pairs n).length with hlt | heqLen | hgt
        · -- bits too short
          rw [scanPrefix_of_lt (n + 2) (pairs n) bits hlt] at hOut
          obtain ⟨w', T, rOut, hO⟩ := hOut
          refine ⟨w', T, ((rInit.le le_rfl).trans rOut).mono ?_, ?_⟩
          · nlinarith
          · have hne : bits.length ≠ (pairs n).length := by omega
            simp [hO, convF, hdec, hne]
        · -- bits.length = (pairs n).length: valid instance!
          rw [scanPrefix_eq_pairEdgesAux (n + 2) (pairs n) bits heqLen] at hOut
          obtain ⟨wOut, gbOut, rOut, hlenOut⟩ := hOut
          set pe := pairEdgesAux (n + 2) ((pairs n).zip bits) with hpe
          have hcEnd_le : pe.1 ≤ 2 * L + 2 := by
            have hfst := pairEdgesAux_fst (n + 2) ((pairs n).zip bits)
            have hfl : (((pairs n).zip bits).filter Prod.snd).length ≤ bits.length := by
              calc _ ≤ ((pairs n).zip bits).length := List.length_filter_le _ _
                _ ≤ bits.length := by simp
            dsimp only [pe]
            omega
          let stChk : St :=
            { inp := [], k := k, n := n, i := n, c := pe.1
              acc := (bitEncode pe.2).reverse, gb := gbOut }
          have hOutEq : ({ inp := [], k := k, n := n, i := n, j := 0, remI := 0, remJ := 0
                           c := pe.1, acc := (bitEncode pe.2).reverse ++ [], gb := gbOut } : St) =
              stChk := by
            simp [stChk]
          change RunLe prog _ _ ⟨some .chkEnd, wOut,
            ({ inp := [], k := k, n := n, i := n, j := 0, remI := 0, remJ := 0
               c := pe.1, acc := (bitEncode pe.2).reverse ++ [], gb := gbOut } : St).cfg⟩ at rOut
          rw [hOutEq] at rOut
          have rChk : Run prog 1 ⟨some .chkEnd, wOut, stChk.cfg⟩
              ⟨some .loop2, false, stChk.cfg⟩ := by
            apply Run.single; simp [prog, TM2.stepAux, St.cfg, stChk]
          -- Phase 2: Loop 2
          obtain ⟨wL2, rL2, hlenL2⟩ := loop2_run L n stChk false rfl rfl rfl (by omega) (by omega)
            hcEnd_le
          let es2 := dummyCliqueEdges n n ++ [(n, n + 1), (n, pe.1), (n + 1, pe.1)]
          let stS1 : St := { stChk with i := 0, acc := (bitEncode es2).reverse ++ stChk.acc }
          -- Phase 3: Setup root/leaves and Loop 3
          have rS1 : Run prog 1 ⟨some .setupL1, wL2, stS1.cfg⟩
              ⟨some .setupL2, wL2, ({ stS1 with c := pe.1 + 1 }).cfg⟩ := by
            apply Run.single
            have hu : update stS1.cfg (K.own .cc) (List.replicate (pe.1 + 1) true) =
                ({ stS1 with c := pe.1 + 1 }).cfg := by
              funext j; rcases j with j | q
              · rw [update_of_ne (by simp)]; cases j <;> rfl
              · cases q <;> simp [St.cfg]
            have hcc : stS1.cfg (.own .cc) = List.replicate pe.1 true := rfl
            simp only [prog, TM2.stepAux, hcc, ← List.replicate_succ, hu]
          obtain ⟨SS2, rS2, hS2a, hS2b, hS2c, hS2f⟩ := copy_own_add
            { stS1 with c := pe.1 + 1 } .cc .rr (pe.1 + 1) 0 rfl rfl rfl
            .setupL2 .setupL3 .setupL4 rfl rfl (by decide) (by decide) (by decide) wL2
          have hSS2 : SS2 = ({ stS1 with c := pe.1 + 1, r := pe.1 + 1 }).cfg := by
            funext j; rcases j with j | q
            · rw [hS2f _ (by simp) (by simp) (by simp)]; cases j <;> rfl
            · cases q <;>
              first
              | exact hS2a
              | (simpa [St.cfg] using hS2b)
              | exact hS2c
              | (rw [hS2f _ (by simp) (by simp) (by simp)]; rfl)
          subst hSS2
          have rS4 : Run prog 1
              ⟨some .setupL4, false, ({ stS1 with c := pe.1 + 1, r := pe.1 + 1 }).cfg⟩
              ⟨some .setupL5, false, ({ stS1 with c := pe.1 + 2, r := pe.1 + 1 }).cfg⟩ := by
            apply Run.single
            have hu : update ({ stS1 with c := pe.1 + 1, r := pe.1 + 1 }).cfg (K.own .cc)
                (List.replicate (pe.1 + 2) true) =
                ({ stS1 with c := pe.1 + 2, r := pe.1 + 1 }).cfg := by
              funext j; rcases j with j | q
              · rw [update_of_ne (by simp)]; cases j <;> rfl
              · cases q <;> simp [St.cfg]
            have hcc : ({ stS1 with c := pe.1 + 1, r := pe.1 + 1 } : St).cfg (.own .cc) =
                List.replicate (pe.1 + 1) true := rfl
            simp only [prog, TM2.stepAux, hcc, ← List.replicate_succ, hu]
          obtain ⟨wS5, SS5, rS5, hS5a, hS5b, hS5f⟩ := move_cnt_to_tmp
            { stS1 with c := pe.1 + 2, r := pe.1 + 1 } .kk rfl k rfl .setupL5 .setupL6 rfl
            (by decide) false
          have hSS5 : SS5 = ({ stS1 with
              k := 0, c := pe.1 + 2, r := pe.1 + 1
              tmp := List.replicate k true }).cfg := by
            funext j; rcases j with j | q
            · rw [hS5f _ (by simp) (by simp)]; cases j <;> rfl
            · cases q <;>
              first
              | exact hS5a
              | exact hS5b
              | (rw [hS5f _ (by simp) (by simp)]; rfl)
          subst hSS5
          have rS6 := setupL6_run k
            { stS1 with k := 0, c := pe.1 + 2, r := pe.1 + 1, tmp := List.replicate k true }
            wS5 rfl
          simp only [Nat.zero_add] at rS6
          let stL3 : St := { stS1 with c := pe.1 + 2, r := pe.1 + 1, remJ := 2 * k + 3 }
          have hS6Eq : ({ stS1 with
              k := k, c := pe.1 + 2, r := pe.1 + 1, remJ := stS1.remJ + 2 * k + 3 } : St) =
              stL3 := by
            simp [stL3, stS1, stChk]
          change Run prog (k + 1) _ ⟨some .loop3, false, ({ stS1 with
              k := k, c := pe.1 + 2, r := pe.1 + 1, remJ := stS1.remJ + 2 * k + 3 } : St).cfg⟩
            at rS6
          rw [hS6Eq] at rS6
          obtain ⟨wL3, rL3, hlenL3⟩ := loop3_run L (2 * k + 3) stL3 false rfl rfl rfl
            (by dsimp [stL3]; omega) (by dsimp [stL3]; omega)
          let es3 := starEdges (pe.1 + 1) (pe.1 + 2) (2 * k + 3)
          let esAll := pe.2 ++ es2 ++ es3
          let stFin : St := { stL3 with
            remJ := 0, c := pe.1 + 2 + (2 * k + 3)
            acc := (bitEncode esAll).reverse }
          have hAccFin : (bitEncode es3).reverse ++ stL3.acc = (bitEncode esAll).reverse := by
            simp only [stL3, stS1, stChk, esAll, bitEncode_edges_append, List.reverse_append,
              List.append_assoc]
          have hStFin : ({ stL3 with
              remJ := 0, c := stL3.c + (2 * k + 3)
              acc := (bitEncode (starEdges stL3.r stL3.c (2 * k + 3))).reverse ++
                stL3.acc } : St) = stFin := by
            dsimp only [stFin]
            rw [show starEdges stL3.r stL3.c (2 * k + 3) = es3 from rfl, hAccFin]
          rw [hStFin] at rL3
          -- Phase 4: Final assembly
          obtain ⟨wFin, T, rFin, hOFin⟩ := final_run stFin esAll wL3 rfl rfl rfl rfl
          have hAllLen : (bitEncode esAll).length ≤ 140 * (L + 1) ^ 2 := by
            simp only [esAll, bitEncode_edges_append, List.length_append]
            simp only [List.length_nil, Nat.sub_zero] at hlenOut
            nlinarith
          have rSetupL := (((rS1.trans rS2).trans rS4).trans rS5).trans rS6
          have rTot := (((((rInit.le le_rfl).trans rOut).trans (rChk.le le_rfl)).trans rL2).trans
            (rSetupL.le le_rfl)).trans rL3 |>.trans rFin
          refine ⟨wFin, T, rTot.mono ?_, ?_⟩
          · simp only [List.length_nil, Nat.sub_zero] at *
            dsimp only [stFin, stL3, stS1, stChk]
            nlinarith
          · rw [hOFin]
            simp only [convF, hdec, hkn, heqLen, and_self, ↓reduceIte, target, ← hpe, esAll, es2,
              es3, stFin, stL3, stS1, stChk, List.append_assoc,
              show pe.1 + 1 + 1 = pe.1 + 2 by omega]
        · -- bits too long
          obtain ⟨c', es', rest, hsp, hne⟩ := scanPrefix_of_gt (n + 2) (pairs n) bits hgt
          rw [hsp] at hOut
          obtain ⟨wOut, gbOut, rOut, -⟩ := hOut
          obtain ⟨bR, bsR, rfl⟩ := List.exists_cons_of_ne_nil hne
          let stChk : St :=
            { inp := bR :: bsR, k := k, n := n, i := n, c := c'
              acc := (bitEncode es').reverse, gb := gbOut }
          have hOutEq : ({ inp := bR :: bsR, k := k, n := n, i := n, j := 0, remI := 0, remJ := 0
                           c := c', acc := (bitEncode es').reverse ++ [], gb := gbOut } : St) =
              stChk := by
            simp [stChk]
          change RunLe prog _ _ ⟨some .chkEnd, wOut,
            ({ inp := bR :: bsR, k := k, n := n, i := n, j := 0, remI := 0, remJ := 0
               c := c', acc := (bitEncode es').reverse ++ [], gb := gbOut } : St).cfg⟩ at rOut
          rw [hOutEq] at rOut
          have rChk : Run prog 1 ⟨some .chkEnd, wOut, stChk.cfg⟩
              ⟨some .done, true, stChk.cfg⟩ := by
            apply Run.single; simp [prog, TM2.stepAux, St.cfg, stChk]
          refine ⟨true, _, ((rInit.le le_rfl).trans rOut).trans (rChk.le le_rfl) |>.mono ?_, ?_⟩
          · have hsub : bits.length - (bR :: bsR).length ≤ L := by omega
            have hmul : (bits.length - (bR :: bsR).length) * (15000 * (L + 1)) ≤
                L * (15000 * (L + 1)) := Nat.mul_le_mul_right _ hsub
            nlinarith
          · have hne' : bits.length ≠ (pairs n).length := by omega
            simp [St.cfg, stChk, convF, hdec, hne']
      · -- k > n
        simp only [hkn, ↓reduceIte] at hcmp
        obtain ⟨w', T, r5, hO⟩ := hcmp
        refine ⟨w', T, (rPre.trans r5).le ?_, ?_⟩
        · nlinarith
        · simp [hO, convF, hdec, hkn]

private noncomputable instance instFintypeLab : Fintype Lab := Fintype.ofList
  ([.rdK, .popK, .rdN, .popN, .cmpKN, .restK, .restN,
    .init1, .init2, .init3, .init4, .init5,
    .outer, .setupJ1, .setupJ2, .setupJ3, .setupJ4, .setupJ5, .setupJ6,
    .inner, .popBit, .afterIJ, .incC1, .decJ, .endRow, .incI, .chkEnd,
    .loop2, .setupL1, .setupL2, .setupL3, .setupL4, .setupL5, .setupL6, .loop3, .incC3,
    .f2, .f3, .f4, .f5, .f6, .f7, .done] ++
    (Finset.univ : Finset Site).toList.map .cp1 ++
    (Finset.univ : Finset Site).toList.map .cp2 ++
    (Finset.univ : Finset Site).toList.map .off ++
    (Finset.univ : Finset EK).toList.map .fr ++
    ((Finset.univ : Finset Site).toList.flatMap fun s =>
      (Finset.univ : Finset UnaryNat.Lab).toList.map (.un s)))
  (by intro l; cases l <;> simp)

private noncomputable abbrev comp : Host.Comp where
  K := K
  Γ := Γ
  L := Lab
  prog := prog
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks k := by simp

private theorem init_eq (x : List Bool) :
    update (β := fun k => List (Γ k)) (fun _ => []) (K.own .inp) (x.map id) =
      ({ inp := x } : St).cfg := by
  funext k
  rcases k with k | q
  · rw [update_of_ne (by simp)]; cases k <;> rfl
  · cases q <;> simp [St.cfg]

private theorem isPolyTime_convF : ComplexityTheory.IsPolyTime convF := by
  apply Host.isPolyTime_reduction (c := comp) (cX := K.own .inp) (cO := K.ss .O)
    (gX := id) (start := Lab.rdK) (done := Lab.done) (Equiv.refl Bool) convF
    (Polynomial.C 100000 * (Polynomial.X + 1) ^ 2) rfl
  intro x
  obtain ⟨w, T, r, hT⟩ := start_run x
  refine ⟨w, T, ?_, ?_⟩
  · rw [init_eq]
    simpa using r
  · change T (.ss .O) = (convF x).map id
    simpa using hT

end Transducer

/-- **SAT reduces to BOUNDED DIAMETER AUGMENTATION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann (2000), MINIMUM BOUNDED DIAMETER
AUGMENTATION; Li, McCormick and Simchi-Levi (1992). -/
public theorem satDec_polyManyOneRed_boundedDiameterAugmentation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec boundedDiameterAugmentationDec :=
  ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans
    ⟨convF, Transducer.isPolyTime_convF, vertexCoverDec_eq_bda_convF⟩

end MetaMathlibExt.Complexity.NPComplete.BoundedDiameterAugmentation
