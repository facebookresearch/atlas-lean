/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Spec

/-!
# A variant of Reingold's decision procedure for undirected s-t connectivity

O. Reingold, *Undirected connectivity in log-space*, J. ACM 55 (2008), Article 17, Section 4
(Theorem 4.1), decides undirected `s`-`t` connectivity by making the instance regular, applying
logarithmically many levels of his transformation and searching walks of logarithmic length. The
variant here: build the dart graph `G₀` of the instance (`dartGraph`), apply `ℓ = O(log |E|)`
levels of the zig-zag recursion `reingoldFamily` with a fixed `(d⁴, d, 1/16)`-graph `H` (Reingold
uses a `(D^16, D, 1/2)`-graph and eighth powers), and try every label sequence of a length
`M = O(log |E|)` from the vertex `(first dart of s, 0, …, 0)`; `t` is reachable exactly when one of
these walks ends at a vertex whose base is a valid dart of value `t`.

* `reingoldSearch H hd ℓ M`: the procedure for explicit `ℓ` and `M`.
* `reingoldDecideAux H hd c₀ B`: `reingoldSearch` with `ℓ = numLevels d c₀ B` and
  `M = walkLength d c₀ B`, computed from a bound `B` on the number of edges and a constant
  `c₀ ≥ 2`, the constant of the spectral-gap bound `isNDLambdaGraph_of_reachable_of_loop`;
  `reingoldDecide` takes `B = |E|`.
* `reingoldDecideAux_iff`: for every `c₀ ≥ 2` and `B ≥ |E|`, the procedure accepts exactly the
  yes-instances (`ustconSpec`); `reingoldDecide_iff` is the case `B = |E|`.

A log-space implementation needs to store only a dart index below `2 |E|`, `ℓ` digits below `d⁴`,
a label sequence of `M` labels below `d²` and counters of the same size; instance numbers are only
compared (`dartValid`, `dartValue`), never stored.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap

variable {d : ℕ}

/-- **The first label value.** The element `0` of `Fin d`, for `2 ≤ d`. -/
def lab0 (hd : 2 ≤ d) : Fin d := ⟨0, by omega⟩

/-- **The second label value.** The element `1` of `Fin d`, for `2 ≤ d`. -/
def lab1 (hd : 2 ≤ d) : Fin d := ⟨1, by omega⟩

theorem lab0_ne_lab1 (hd : 2 ≤ d) : lab0 hd ≠ lab1 hd := by
  simp [lab0, lab1, Fin.ext_iff]

/-- **Pairing of labels.** The bijection `(Fin d × Fin d) × (Fin d × Fin d) ≃ Fin (d⁴)` sending
`((a, b), (c, e))` to `(a d + b) d² + (c d + e)`, built from `finProdFinEquiv`. -/
def labelEquiv (d : ℕ) : (Fin d × Fin d) × (Fin d × Fin d) ≃ Fin (d ^ 4) :=
  ((finProdFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv).trans
    (finCongr (by ring))

/-- **All labels.** The list of all pairs in `Fin d × Fin d`. -/
def allLabels (d : ℕ) : List (Fin d × Fin d) :=
  (List.finRange d).flatMap fun i => (List.finRange d).map fun j => (i, j)

theorem mem_allLabels (p : Fin d × Fin d) : p ∈ allLabels d :=
  List.mem_flatMap.2 ⟨p.1, List.mem_finRange _, List.mem_map.2 ⟨p.2, List.mem_finRange _, rfl⟩⟩

/-- **All label sequences of a given length.** `labelLists xs m` lists every list of length `m`
with entries from `xs`. -/
def labelLists {α : Type*} (xs : List α) : ℕ → List (List α)
  | 0 => [[]]
  | m + 1 => (labelLists xs m).flatMap fun ls => xs.map (· :: ls)

theorem mem_labelLists {α : Type*} {xs : List α} (hxs : ∀ a, a ∈ xs) :
    ∀ {m : ℕ} {ls : List α}, ls.length = m → ls ∈ labelLists xs m
  | 0, [], _ => by simp [labelLists]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h
  | m + 1, a :: ls, h => by
    rw [labelLists, List.mem_flatMap]
    exact ⟨ls, mem_labelLists hxs (by simpa using h), List.mem_map.2 ⟨a, hxs a, rfl⟩⟩

/-- **Number of levels.** `ℓ = 4 ⌈log₂ (c₀ d² (2B)²)⌉`, enough levels of `reingoldFamily` for a
dart graph with at most `2B` darts when `c₀ ≥ 2`. -/
def numLevels (d c₀ B : ℕ) : ℕ := 4 * Nat.clog 2 (c₀ * d ^ 2 * (2 * B) ^ 2)

/-- **Length of the walks.** `M = ⌈log₂ (2B (d⁴)^ℓ)⌉ + 1`, so that `2^M` exceeds the number of
vertices of the `ℓ`-th graph. -/
def walkLength (d c₀ B : ℕ) : ℕ := Nat.clog 2 (2 * B * (d ^ 4) ^ numLevels d c₀ B) + 1

/-- **The search of the procedure.** For a rotation map `H` on `Fin (d⁴)` with labels `Fin d`,
`2 ≤ d`, numbers `ℓ` and `M` and an instance `(n, E, s, t)`: accept when `s < n`, `t < n` and either
`s = t` or the first valid dart `c` of value `s` exists and some label sequence of length `M` leads,
in the `ℓ`-th graph of `reingoldFamily` over the dart graph, from `(c, 0, …, 0)` to a vertex whose
base is a valid dart of value `t`. -/
def reingoldSearch (H : RotationMap (Fin (d ^ 4)) (Fin d)) (hd : 2 ≤ d) (ℓ M : ℕ)
    (i : ℕ × List (ℕ × ℕ) × ℕ × ℕ) : Bool :=
  decide (i.2.2.1 < i.1) && decide (i.2.2.2 < i.1) && (decide (i.2.2.1 = i.2.2.2) ||
    match firstDart i.1 i.2.1 i.2.2.1 with
    | none => false
    | some c =>
      if hc : c < 2 * i.2.1.length then
        (labelLists (allLabels d) M).any fun ls =>
          let y := ReingoldVertex.base ℓ
            ((reingoldFamily (dartGraph i.1 i.2.1 (lab0 hd) (lab1 hd)) H (labelEquiv d) ℓ).walkEnd
                (ReingoldVertex.mk ⟨c, hc⟩ ⟨0, pow_pos (by omega) 4⟩ ℓ) ls)
          dartValid i.1 i.2.1 y && dartValue i.2.1 y == i.2.2.2
      else false)

/-- **A variant of Reingold's procedure, with size parameters from a bound.** `reingoldSearch`
with `ℓ = numLevels d c₀ B` levels and walks of length `M = walkLength d c₀ B`. -/
def reingoldDecideAux (H : RotationMap (Fin (d ^ 4)) (Fin d)) (hd : 2 ≤ d) (c₀ B : ℕ)
    (i : ℕ × List (ℕ × ℕ) × ℕ × ℕ) : Bool :=
  reingoldSearch H hd (numLevels d c₀ B) (walkLength d c₀ B) i

theorem reingoldDecideAux_eq_reingoldSearch (H : RotationMap (Fin (d ^ 4)) (Fin d)) (hd : 2 ≤ d)
    (c₀ B : ℕ) (i : ℕ × List (ℕ × ℕ) × ℕ × ℕ) :
    reingoldDecideAux H hd c₀ B i = reingoldSearch H hd (numLevels d c₀ B) (walkLength d c₀ B) i :=
  rfl

/-- **A variant of Reingold's procedure.** `reingoldDecideAux` with the bound `B = |E|`. -/
def reingoldDecide (H : RotationMap (Fin (d ^ 4)) (Fin d)) (hd : 2 ≤ d) (c₀ : ℕ)
    (i : ℕ × List (ℕ × ℕ) × ℕ × ℕ) : Bool :=
  reingoldDecideAux H hd c₀ i.2.1.length i

/-- **Correctness of the variant of Reingold's procedure.** Let `H` be a `(d⁴, d, 1/16)`-graph
with `2 ≤ d` and let `c₀ ≥ 2`. Then for every instance `i = (n, E, s, t)` and every `B ≥ |E|`,
`reingoldDecideAux H hd c₀ B i = true` iff `ustconSpec i` (compare O. Reingold, J. ACM 55 (2008),
Article 17, Theorem 4.1, without the space bound). -/
theorem reingoldDecideAux_iff (H : RotationMap (Fin (d ^ 4)) (Fin d)) (hd : 2 ≤ d)
    (hH : H.IsNDLambdaGraph (1 / 16)) {c₀ : ℕ} (hc₀ : 2 ≤ c₀)
    (i : ℕ × List (ℕ × ℕ) × ℕ × ℕ) {B : ℕ} (hB : i.2.1.length ≤ B) :
    reingoldDecideAux H hd c₀ B i = true ↔ ustconSpec i := by
  obtain ⟨n, E, s, t⟩ := i
  simp only at hB
  rw [ustconSpec_iff_firstDart (lab0_ne_lab1 hd)]
  simp only [reingoldDecideAux, reingoldSearch, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => or_congr_right ?_
  constructor
  · intro h
    split at h
    · exact absurd h (by simp)
    · rename_i c hc
      split at h
      · rename_i hlt
        obtain ⟨ls, -, hls⟩ := List.any_eq_true.1 h
        simp only [Bool.and_eq_true, beq_iff_eq] at hls
        obtain ⟨ls₀, h₀⟩ := exists_walkEnd_base (G₀ := dartGraph n E (lab0 hd) (lab1 hd))
          (H := H) (e := labelEquiv d) (numLevels d c₀ B)
          (ReingoldVertex.mk ⟨c, hlt⟩ ⟨0, pow_pos (by omega) 4⟩ (numLevels d c₀ B)) ls
        rw [ReingoldVertex.base_mk] at h₀
        exact ⟨⟨c, hlt⟩, hc, _, hls.1, hls.2, ls₀, h₀⟩
      · exact absurd h (by simp)
  · rintro ⟨x, hx, y, hy, hyt, hr⟩
    simp only [hx, x.2, ↓reduceDIte]
    have hm : 2 * E.length ≤ 2 * B := by omega
    have hN : 2 * Fintype.card (Fin d × Fin d) * Fintype.card (Fin (2 * E.length)) ^ 2 ≤
        c₀ * d ^ 2 * (2 * B) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      rw [← sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hc₀) (Nat.pow_le_pow_left hm 2)
    have hM : Fintype.card (Fin (2 * E.length)) * Fintype.card (Fin (d ^ 4)) ^ numLevels d c₀ B <
        2 ^ walkLength d c₀ B := by
      simp only [Fintype.card_fin, walkLength]
      calc 2 * E.length * (d ^ 4) ^ numLevels d c₀ B
          ≤ 2 * B * (d ^ 4) ^ numLevels d c₀ B := Nat.mul_le_mul_right _ hm
        _ ≤ 2 ^ Nat.clog 2 (2 * B * (d ^ 4) ^ numLevels d c₀ B) :=
          Nat.le_pow_clog (by norm_num) _
        _ < 2 ^ (Nat.clog 2 (2 * B * (d ^ 4) ^ numLevels d c₀ B) + 1) :=
          Nat.pow_lt_pow_right (by norm_num) (by omega)
    obtain ⟨ls, hlen, hls⟩ := exists_walkEnd_reingoldFamily (e := labelEquiv d) hH le_rfl
      (fun v => ⟨_, dartGraph_rot_loop (lab0_ne_lab1 hd) v⟩)
      (N := c₀ * d ^ 2 * (2 * B) ^ 2) (t := numLevels d c₀ B) (m := walkLength d c₀ B) hN le_rfl
      hM hr ⟨0, pow_pos (by omega) 4⟩
    refine List.any_eq_true.2 ⟨ls, mem_labelLists mem_allLabels hlen, ?_⟩
    simp only [Fin.eta, hls, ReingoldVertex.base_mk, hy, hyt, beq_self_eq_true, Bool.and_self]

/-- **Correctness of the variant of Reingold's procedure with `B = |E|`.** For a
`(d⁴, d, 1/16)`-graph `H` with `2 ≤ d` and `c₀ ≥ 2`, `reingoldDecide H hd c₀ i = true` iff
`ustconSpec i`. -/
theorem reingoldDecide_iff (H : RotationMap (Fin (d ^ 4)) (Fin d)) (hd : 2 ≤ d)
    (hH : H.IsNDLambdaGraph (1 / 16)) {c₀ : ℕ} (hc₀ : 2 ≤ c₀) (i : ℕ × List (ℕ × ℕ) × ℕ × ℕ) :
    reingoldDecide H hd c₀ i = true ↔ ustconSpec i :=
  reingoldDecideAux_iff H hd hH hc₀ i le_rfl

end Cslib.Complexity.USTCON
