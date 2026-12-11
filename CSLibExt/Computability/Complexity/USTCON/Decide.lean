/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Spec

/-!
# Reingold's decision procedure for undirected s-t connectivity

O. Reingold, *Undirected connectivity in log-space*, J. ACM 55 (2008), Article 17, Section 4: to
decide whether `t` is reachable from `s`, build the dart graph `G₀` of the instance
(`dartGraph`), apply `ℓ = O(log |E|)` levels of Reingold's transformation with a fixed
`(d⁴, d, 1/16)`-graph `H`, and try every label sequence of a length `M = O(log |E|)` from the
vertex `(first dart of s, 0, …, 0)`; `t` is reachable exactly when one of these walks ends at a
vertex whose base is a valid dart of value `t`.

* `reingoldDecideAux H hd c₀ B`: the procedure with the size parameters `ℓ = numLevels d c₀ B`
  and `M = walkLength d c₀ B` computed from a bound `B` on the number of edges and the constant
  `c₀` of the spectral-gap bound for connected graphs; `reingoldDecide` takes `B = |E|`.
* `reingoldDecideAux_iff`: for every `B ≥ |E|`, the procedure accepts exactly the yes-instances
  (`ustconSpec`).

Everything the procedure stores is a dart index below `2 |E|`, `ℓ` digits below `d⁴` and a label
sequence of `M` labels below `d²`; instance numbers are only compared (`dartValid`,
`dartValue`), never stored. The two spectral facts of the argument are hypotheses of
`reingoldDecideAux_iff` (see `exists_walkEnd_reingoldFamily`).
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

/-- **Number of levels.** `ℓ = 4 ⌈log₂ (c₀ d² (2B)²)⌉`, enough levels of Reingold's
transformation for a dart graph with at most `2B` darts. -/
def numLevels (d c₀ B : ℕ) : ℕ := 4 * Nat.clog 2 (c₀ * d ^ 2 * (2 * B) ^ 2)

/-- **Length of the walks.** `M = ⌈log₂ (2B (d⁴)^ℓ)⌉ + 1`, so that `2^M` exceeds the number of
vertices of the `ℓ`-th graph. -/
def walkLength (d c₀ B : ℕ) : ℕ := Nat.clog 2 (2 * B * (d ^ 4) ^ numLevels d c₀ B) + 1

/-- **Reingold's procedure with size parameters from a bound.** For a rotation map `H` on
`Fin (d⁴)` with labels `Fin d`, `2 ≤ d`, a constant `c₀`, a bound `B` and an instance
`(n, E, s, t)`: accept when `s < n`, `t < n` and either `s = t` or the first valid dart `c` of
value `s` exists and some label sequence of length `M = walkLength d c₀ B` leads, in the
`ℓ`-th graph (`ℓ = numLevels d c₀ B`) of Reingold's family over the dart graph, from
`(c, 0, …, 0)` to a vertex whose base is a valid dart of value `t`. -/
def reingoldDecideAux (H : RotationMap (Fin (d ^ 4)) (Fin d)) (hd : 2 ≤ d) (c₀ B : ℕ)
    (i : ℕ × List (ℕ × ℕ) × ℕ × ℕ) : Bool :=
  decide (i.2.2.1 < i.1) && decide (i.2.2.2 < i.1) && (decide (i.2.2.1 = i.2.2.2) ||
    match firstDart i.1 i.2.1 i.2.2.1 with
    | none => false
    | some c =>
      if hc : c < 2 * i.2.1.length then
        (labelLists (allLabels d) (walkLength d c₀ B)).any fun ls =>
          let y := ReingoldVertex.base (numLevels d c₀ B)
            ((reingoldFamily (dartGraph i.1 i.2.1 (lab0 hd) (lab1 hd)) H (labelEquiv d)
              (numLevels d c₀ B)).walkEnd
                (ReingoldVertex.mk ⟨c, hc⟩ ⟨0, pow_pos (by omega) 4⟩ (numLevels d c₀ B)) ls)
          dartValid i.1 i.2.1 y && dartValue i.2.1 y == i.2.2.2
      else false)

/-- **Reingold's procedure.** `reingoldDecideAux` with the bound `B = |E|`. -/
def reingoldDecide (H : RotationMap (Fin (d ^ 4)) (Fin d)) (hd : 2 ≤ d) (c₀ : ℕ)
    (i : ℕ × List (ℕ × ℕ) × ℕ × ℕ) : Bool :=
  reingoldDecideAux H hd c₀ i.2.1.length i

/-- **Correctness of Reingold's procedure.** Let `H` be a `(d⁴, d, 1/16)`-graph with `2 ≤ d` and
`c₀ > 0` a constant for which the spectral facts `hconn` and `hwalk` hold (stated as in
`exists_walkEnd_reingoldFamily`). Then for every instance `i = (n, E, s, t)` and every
`B ≥ |E|`, `reingoldDecideAux H hd c₀ B i = true` iff `ustconSpec i`. -/
theorem reingoldDecideAux_iff (H : RotationMap (Fin (d ^ 4)) (Fin d)) (hd : 2 ≤ d)
    (hH : H.IsNDLambdaGraph (1 / 16)) {c₀ : ℕ} (hc₀ : 0 < c₀)
    (hconn : ∀ {W : Type} [Fintype W] [Nonempty W] [DecidableEq W]
      (G : RotationMap W (Fin d × Fin d)), (∀ a b, G.Reachable a b) →
        (∀ w, ∃ l, G.rot (w, l) = (w, l)) →
          G.IsNDLambdaGraph
            (1 - 1 / ((c₀ * Fintype.card (Fin d × Fin d) * Fintype.card W ^ 2 : ℕ) : ℝ)))
    (hwalk : ∀ {W : Type} [Fintype W] [DecidableEq W] (G : RotationMap W (Fin d × Fin d))
      (lam : ℝ) (m : ℕ), G.IsNDLambdaGraph lam → lam ^ m * Fintype.card W < 1 →
        ∀ a b, ∃ ls : List (Fin d × Fin d), ls.length = m ∧ G.walkEnd a ls = b)
    (i : ℕ × List (ℕ × ℕ) × ℕ × ℕ) {B : ℕ} (hB : i.2.1.length ≤ B) :
    reingoldDecideAux H hd c₀ B i = true ↔ ustconSpec i := by
  obtain ⟨n, E, s, t⟩ := i
  simp only at hB
  rw [ustconSpec_iff_firstDart (lab0_ne_lab1 hd)]
  simp only [reingoldDecideAux, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, and_assoc]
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
    have hN : c₀ * Fintype.card (Fin d × Fin d) * Fintype.card (Fin (2 * E.length)) ^ 2 ≤
        c₀ * d ^ 2 * (2 * B) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      rw [← sq]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2)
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
      (fun v => ⟨_, dartGraph_rot_loop (lab0_ne_lab1 hd) v⟩) hc₀ hconn hwalk
      (N := c₀ * d ^ 2 * (2 * B) ^ 2) (t := numLevels d c₀ B) (m := walkLength d c₀ B) hN le_rfl
      hM hr ⟨0, pow_pos (by omega) 4⟩
    refine List.any_eq_true.2 ⟨ls, mem_labelLists mem_allLabels hlen, ?_⟩
    simp only [Fin.eta, hls, ReingoldVertex.base_mk, hy, hyt, beq_self_eq_true, Bool.and_self]

end Cslib.Complexity.USTCON
