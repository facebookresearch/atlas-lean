/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Biology.ComputationalBiology.ShortestSuperstringGreedyDefs
-- Reuse the private lemmas of the proof of MGREEDY's bound instead of copying them.
import all CSLibExt.Biology.ComputationalBiology.ShortestSuperstringMGreedy

/-!
# TGREEDY is a 3-approximation

Blum, Jiang, Li, Tromp and Yannakakis (1994), Section 4: TGREEDY runs MGREEDY on a substring-free
set `S` of strings and then merges the finished strings, the set `T`, by GREEDY instead of
concatenating them. Theorem 11: the result `r` is a common superstring of `S` of length at most
`3 OPT(S)` (`tgreedy_le_three_opt`; `tgreedy_le_three_opt_of_nodup` also allows `S` to be empty,
where there is no result).

Write `per(t) = |t| - ov(t, t)` and `W = Σ_{t ∈ T} per(t)`, the weight of the cycle cover of
MGREEDY; for an ordering `π` of `T`, write `pathOv(π)` for the sum of the overlaps of consecutive
strings of `π`; and let `x` be a shortest common superstring of `S`. The proof uses the lemmas of
the proof of `mgreedy_le_four_opt`, and three more steps.

* GREEDY keeps at least half of the overlap of every ordering of its input:
  `2 |r| + pathOv(π) ≤ 2 Σ_{t ∈ T} |t|` for every ordering `π` of `T`. The source uses the
  corresponding fact about compression, from Tarhio and Ukkonen and from Turner (its references
  [15] and [16]). Here it is proved by induction along the run of GREEDY: when GREEDY merges a
  pair `u, v` of maximum overlap, an exchange argument with the Monge inequality (Lemma 7) turns
  `π` into an ordering of the new list that loses at most `2 ov(u, v)`.
* A finished string never becomes a factor of a later working string: if it occurred across the
  junction of the merge of `u` and `v`, its period would give `u` and `v` an overlap larger than
  `ov(u, v)`. So `T` is substring-free and has no repetition, and each `t ∈ T` starts with a
  string `f_t` of `S` with `ov(t, t) ≤ |f_t|`.
* Order `T` by the positions `a_t` of occurrences of the `f_t` in `x`. The last `ov(t, t)` letters
  of `t` repeat its first ones, which are those of `f_t`, so consecutive strings `t, t'` overlap by
  at least `a_t + ov(t, t) - a_{t'}`. Summing, `Σ_{t ∈ T} |t| ≤ OPT(S) + W + pathOv(π)`, which
  stands in for the source's bound `OPT(T) ≤ OPT(S) + W`.

With `W ≤ OPT(S)` (from Theorem 10, as in the proof of `mgreedy_le_four_opt`) and
`Σ_{t ∈ T} |t| ≤ 4 OPT(S)` (`mgreedy_le_four_opt_of_nodup`), this gives
`2 |r| ≤ Σ_{t ∈ T} |t| + OPT(S) + W ≤ 6 OPT(S)`. The source instead bounds the overlap saved by a
shortest superstring of `T` by `2 W`, with Lemma 9.

## References

* [A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, *Linear approximation of shortest
  superstrings* (Section 2, Lemma 7; Section 3, Theorem 10; Section 4, Theorem 11)][blum1994linear]
-/

set_option autoImplicit false

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.ShortestSuperstringGreedyWanted

/-! ### Overlaps, orderings and weights -/

/-- Extending the second string never lowers an overlap. -/
private theorem overlap_le_append_right {α : Type*} [DecidableEq α] (z x e : List α) :
    overlap z x ≤ overlap z (x ++ e) := by
  rcases eq_or_ne z [] with rfl | hz
  · simp [overlap_nil_left]
  rcases eq_or_ne x [] with rfl | hx
  · simp [overlap_nil_right]
  obtain ⟨a, v, b, ha, hb, hza, hxv, hv⟩ := overlap_decomp hz hx
  rw [← hv, hza, hxv, List.append_assoc]
  exact le_overlap_append ha (by simp [hb])

/-- Extending the first string to the left never lowers an overlap. -/
private theorem overlap_le_append_left {α : Type*} [DecidableEq α] (e y w : List α) :
    overlap y w ≤ overlap (e ++ y) w := by
  rcases eq_or_ne y [] with rfl | hy
  · simp [overlap_nil_left]
  rcases eq_or_ne w [] with rfl | hw
  · simp [overlap_nil_right]
  obtain ⟨a, v, b, ha, hb, hya, hwv, hv⟩ := overlap_decomp hy hw
  rw [← hv, hya, hwv, ← List.append_assoc]
  exact le_overlap_append (by simp [ha]) hb

/-- Two entries of a list at distinct positions. -/
private theorem exists_pos_of_perm {α : Type*} {L : List (List α)} {u v : List α}
    {R : List (List α)} (h : L.Perm (u :: v :: R)) :
    ∃ i j : Fin L.length, i ≠ j ∧ L.get i = u ∧ L.get j = v := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (h.symm.subset List.mem_cons_self)
  have h2 : (L.eraseIdx i).Perm (v :: R) := by
    have h3 := (perm_eraseIdx L i).symm.trans h
    rw [hi] at h3
    exact h3.cons_inv
  obtain ⟨j, hj, hji, hjv⟩ :=
    List.mem_eraseIdx_iff_getElem.mp (h2.symm.subset List.mem_cons_self)
  exact ⟨i, ⟨j, hj⟩, fun e => hji (congrArg Fin.val e).symm, hi, hjv⟩

private theorem wt_perm {α : Type*} [DecidableEq α] {L L' : List (List α)} (h : L.Perm L') :
    wt L = wt L' :=
  (h.map _).sum_eq

private theorem tlen_eq_wt_add {α : Type*} [DecidableEq α] (L : List (List α)) :
    tlen L = wt L + (L.map fun t => overlap t t).sum := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    rw [tlen_cons, wt_cons, List.map_cons, List.sum_cons, ih]
    have := per_add_overlap t
    omega

/-! ### Total overlap along a path -/

private theorem pathOv_nil {α : Type*} [DecidableEq α] : pathOv ([] : List (List α)) = 0 := rfl

private theorem pathOv_singleton {α : Type*} [DecidableEq α] (a : List α) : pathOv [a] = 0 :=
  rfl

private theorem pathOv_cons_cons {α : Type*} [DecidableEq α] (a b : List α)
    (l : List (List α)) : pathOv (a :: b :: l) = overlap a b + pathOv (b :: l) :=
  rfl

/-- Splitting a path at one of its entries. -/
private theorem pathOv_append_cons {α : Type*} [DecidableEq α] (a : List α)
    (l₂ : List (List α)) : ∀ l₁ : List (List α),
    pathOv (l₁ ++ a :: l₂) = pathOv (l₁ ++ [a]) + pathOv (a :: l₂)
  | [] => by simp only [List.nil_append, pathOv_singleton, Nat.zero_add]
  | [b] => by
    simp only [List.cons_append, List.nil_append, pathOv_cons_cons, pathOv_singleton,
      Nat.add_zero]
  | b :: c :: l₁ => by
    have := pathOv_append_cons a l₂ (c :: l₁)
    simp only [List.cons_append, pathOv_cons_cons] at this ⊢
    omega

/-- Concatenating two paths does not lower the total overlap. -/
private theorem pathOv_append_le {α : Type*} [DecidableEq α] (l₂ : List (List α)) :
    ∀ l₁ : List (List α), pathOv l₁ + pathOv l₂ ≤ pathOv (l₁ ++ l₂)
  | [] => by simp only [List.nil_append, pathOv_nil, Nat.zero_add, le_refl]
  | [a] => by
    cases l₂ with
    | nil => simp only [List.append_nil, pathOv_nil, Nat.add_zero, le_refl]
    | cons b l =>
      simp only [List.singleton_append, pathOv_cons_cons, pathOv_singleton]
      omega
  | a :: b :: l₁ => by
    have := pathOv_append_le l₂ (b :: l₁)
    simp only [List.cons_append, pathOv_cons_cons] at this ⊢
    omega

/-- Replacing the last entry by one with larger overlaps from every string. -/
private theorem pathOv_mono_last {α : Type*} [DecidableEq α] {a m : List α}
    (h : ∀ z, overlap z a ≤ overlap z m) :
    ∀ l : List (List α), pathOv (l ++ [a]) ≤ pathOv (l ++ [m])
  | [] => by simp only [List.nil_append, pathOv_singleton, le_refl]
  | [b] => by
    simp only [List.singleton_append, pathOv_cons_cons, pathOv_singleton]
    have := h b
    omega
  | b :: c :: l => by
    have := pathOv_mono_last h (c :: l)
    simp only [List.cons_append, pathOv_cons_cons] at this ⊢
    omega

/-- Replacing the first entry by one with larger overlaps into every string. -/
private theorem pathOv_mono_head {α : Type*} [DecidableEq α] {a m : List α}
    (h : ∀ w, overlap a w ≤ overlap m w) :
    ∀ l : List (List α), pathOv (a :: l) ≤ pathOv (m :: l)
  | [] => by simp only [pathOv_singleton, le_refl]
  | b :: l => by
    simp only [pathOv_cons_cons]
    have := h b
    omega

private theorem pathOv_cons_le {α : Type*} [DecidableEq α] (a : List α) (l : List (List α))
    (c : ℕ) (h : ∀ b l', l = b :: l' → overlap a b ≤ c) : pathOv (a :: l) ≤ c + pathOv l := by
  cases l with
  | nil => simp only [pathOv_singleton, pathOv_nil]; omega
  | cons b l' =>
    rw [pathOv_cons_cons]
    have := h b l' rfl
    omega

private theorem pathOv_concat_le {α : Type*} [DecidableEq α] (a : List α)
    (l : List (List α)) (c : ℕ) (h : ∀ l' b, l = l' ++ [b] → overlap b a ≤ c) :
    pathOv (l ++ [a]) ≤ pathOv l + c := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', b, rfl⟩
  · simp only [List.nil_append, pathOv_singleton]
    omega
  · rw [List.concat_eq_append] at h ⊢
    have hb := h l' b rfl
    have e : pathOv (l' ++ [b] ++ [a]) = pathOv (l' ++ [b]) + overlap b a := by
      rw [List.append_assoc, List.singleton_append, pathOv_append_cons b [a] l',
        pathOv_cons_cons, pathOv_singleton, Nat.add_zero]
    omega

/-- Joining the path ending in `y` to the path following `x` costs at most `ov(x, y)`, by the
Monge property. -/
private theorem pathOv_join {α : Type*} [DecidableEq α] {x y : List α}
    (A C : List (List α)) (hA : ∀ A₀ a, A = A₀ ++ [a] → overlap a y ≤ overlap x y)
    (hC : ∀ c C₁, C = c :: C₁ → overlap x c ≤ overlap x y) :
    pathOv (A ++ [y]) + pathOv (x :: C) ≤ pathOv (A ++ C) + overlap x y := by
  rcases List.eq_nil_or_concat A with rfl | ⟨A₀, a, rfl⟩
  · simp only [List.nil_append, pathOv_singleton, Nat.zero_add]
    have := pathOv_cons_le x C (overlap x y) hC
    omega
  · rw [List.concat_eq_append] at hA ⊢
    cases C with
    | nil =>
      have := pathOv_concat_le y (A₀ ++ [a]) (overlap x y) hA
      simp only [pathOv_singleton, List.append_nil]
      omega
    | cons c C₁ =>
      have hm := monge x y a c (hC c C₁ rfl) (hA A₀ a rfl)
      have e1 : pathOv (A₀ ++ [a] ++ [y]) = pathOv (A₀ ++ [a]) + overlap a y := by
        rw [List.append_assoc, List.singleton_append, pathOv_append_cons a [y] A₀,
          pathOv_cons_cons, pathOv_singleton, Nat.add_zero]
      have e2 : pathOv (A₀ ++ [a] ++ c :: C₁) =
          pathOv (A₀ ++ [a]) + (overlap a c + pathOv (c :: C₁)) := by
        rw [List.append_assoc, List.singleton_append, pathOv_append_cons a (c :: C₁) A₀,
          pathOv_cons_cons]
      rw [e1, e2, pathOv_cons_cons]
      omega

/-! ### GREEDY keeps at least half of the overlap of every ordering -/

/-- **Exchange step**: an ordering of `x :: y :: rest` whose consecutive overlaps are at most
`ov(x, y)` turns into an ordering of `mergeStr x y :: rest` losing at most `2 ov(x, y)`. -/
private theorem path_exchange {α : Type*} [DecidableEq α] {x y : List α}
    {rest π : List (List α)} (hπ : π.Perm (x :: y :: rest))
    (hmax : ∀ P u v Q, π = P ++ u :: v :: Q → overlap u v ≤ overlap x y) :
    ∃ π' : List (List α), π'.Perm (mergeStr x y :: rest) ∧
      pathOv π ≤ pathOv π' + 2 * overlap x y := by
  have hzm : ∀ z, overlap z x ≤ overlap z (mergeStr x y) := fun z => by
    rw [mergeStr_eq]
    exact overlap_le_append_right z x _
  have hmw : ∀ w, overlap y w ≤ overlap (mergeStr x y) w := fun w =>
    overlap_le_append_left _ y w
  obtain ⟨A, D, rfl⟩ := List.append_of_mem (hπ.symm.subset List.mem_cons_self)
  have hAD : (A ++ D).Perm (y :: rest) := (List.perm_middle.symm.trans hπ).cons_inv
  rcases List.mem_append.mp (hAD.symm.subset List.mem_cons_self) with hy | hy
  · -- `y` comes before `x`
    obtain ⟨A', B, rfl⟩ := List.append_of_mem hy
    have hr : (A' ++ (B ++ D)).Perm rest := by
      have h := hAD
      rw [List.append_assoc, List.cons_append] at h
      exact (List.perm_middle.symm.trans h).cons_inv
    have e0 : A' ++ y :: B ++ x :: D = A' ++ y :: (B ++ x :: D) := by simp
    rw [e0] at hmax
    refine ⟨A' ++ D ++ (B ++ [mergeStr x y]), ?_, ?_⟩
    · have h1 : A' ++ D ++ (B ++ [mergeStr x y]) = A' ++ (D ++ B) ++ [mergeStr x y] := by simp
      rw [h1]
      exact (List.perm_append_singleton _ _).trans
        (((List.perm_append_comm.append_left A').trans hr).cons _)
    · rw [e0]
      have f1 : pathOv (A' ++ y :: (B ++ x :: D)) =
          pathOv (A' ++ [y]) + pathOv (y :: (B ++ x :: D)) := pathOv_append_cons y _ A'
      have f2 : pathOv (y :: (B ++ x :: D)) = pathOv (y :: (B ++ [x])) + pathOv (x :: D) :=
        pathOv_append_cons x D (y :: B)
      have f3 : pathOv (y :: (B ++ [x])) ≤ overlap x y + pathOv (B ++ [x]) :=
        pathOv_cons_le y (B ++ [x]) _ fun b l' e => hmax A' y b (l' ++ D) (by
          rw [show B ++ x :: D = b :: (l' ++ D) by rw [← List.cons_append, ← e]; simp])
      have f4 : pathOv (B ++ [x]) ≤ pathOv (B ++ [mergeStr x y]) := pathOv_mono_last hzm B
      have f5 : pathOv (A' ++ [y]) + pathOv (x :: D) ≤ pathOv (A' ++ D) + overlap x y :=
        pathOv_join A' D (fun A₀ a e => hmax A₀ a y (B ++ x :: D) (by rw [e]; simp))
          (fun c D₁ e => hmax (A' ++ y :: B) x c D₁ (by rw [e]; simp))
      have f6 := pathOv_append_le (B ++ [mergeStr x y]) (A' ++ D)
      omega
  · -- `x` comes before `y`
    obtain ⟨B, C, rfl⟩ := List.append_of_mem hy
    have hr : (A ++ (B ++ C)).Perm rest := by
      have h : (A ++ B ++ y :: C).Perm (y :: rest) := by
        rw [List.append_assoc]
        exact hAD
      rw [← List.append_assoc]
      exact (List.perm_middle.symm.trans h).cons_inv
    refine ⟨A ++ mergeStr x y :: (C ++ B), ?_, ?_⟩
    · exact List.perm_middle.trans (((List.perm_append_comm.append_left A).trans hr).cons _)
    · have g1 : pathOv (A ++ x :: (B ++ y :: C)) =
          pathOv (A ++ [x]) + pathOv (x :: (B ++ y :: C)) := pathOv_append_cons x _ A
      have g2 : pathOv (x :: (B ++ y :: C)) = pathOv (x :: (B ++ [y])) + pathOv (y :: C) :=
        pathOv_append_cons y C (x :: B)
      have g3 : pathOv (x :: (B ++ [y])) ≤ overlap x y + pathOv (B ++ [y]) :=
        pathOv_cons_le x (B ++ [y]) _ fun b l' e => hmax A x b (l' ++ C) (by
          rw [show B ++ y :: C = b :: (l' ++ C) by rw [← List.cons_append, ← e]; simp])
      have g4 : pathOv (B ++ [y]) ≤ pathOv B + overlap x y :=
        pathOv_concat_le y B _ fun B₀ a e => hmax (A ++ x :: B₀) a y C (by rw [e]; simp)
      have g5 : pathOv (A ++ [x]) ≤ pathOv (A ++ [mergeStr x y]) := pathOv_mono_last hzm A
      have g6 : pathOv (y :: C) ≤ pathOv (mergeStr x y :: C) := pathOv_mono_head hmw C
      have g7 : pathOv (A ++ mergeStr x y :: (C ++ B)) =
          pathOv (A ++ [mergeStr x y]) + pathOv (mergeStr x y :: (C ++ B)) :=
        pathOv_append_cons _ _ A
      have g8 : pathOv (mergeStr x y :: C) + pathOv B ≤ pathOv (mergeStr x y :: (C ++ B)) :=
        pathOv_append_le B (mergeStr x y :: C)
      omega

/-- **GREEDY keeps at least half of the overlap of every ordering** `π` of its input `L`:
`2 |r| + pathOv π ≤ 2 Σ_{s ∈ L} |s|`. The proof of the source's Theorem 11 uses the corresponding
fact about compression, from Tarhio and Ukkonen and from Turner; here it is proved directly. -/
private theorem greedy_half {α : Type*} [DecidableEq α] {L : List (List α)} {r : List α}
    (h : GreedyReaches L r) :
    ∀ π : List (List α), π.Perm L → 2 * r.length + pathOv π ≤ 2 * tlen L := by
  induction h with
  | single s =>
    intro π hπ
    rw [List.perm_singleton.mp hπ, pathOv_singleton, tlen_cons]
    simp [tlen]
  | step L i j hij hmax r h ih =>
    intro π hπ
    have hp := perm_eraseTwo L hij
    have hsplit : ∀ P u v Q, π = P ++ u :: v :: Q →
        overlap u v ≤ overlap (L.get i) (L.get j) := by
      intro P u v Q e
      have h1 : L.Perm (u :: v :: (P ++ Q)) := by
        rw [e] at hπ
        exact hπ.symm.trans (List.perm_middle.trans (List.perm_middle.cons u))
      obtain ⟨i', j', hne, hi', hj'⟩ := exists_pos_of_perm h1
      rw [← hi', ← hj']
      exact hmax i' j' hne
    obtain ⟨π', hπ', hle⟩ := path_exchange (hπ.trans hp) hsplit
    have h2 := ih π' hπ'
    have hlen := length_mergeStr (L.get i) (L.get j)
    rw [tlen_cons] at h2
    rw [tlen_perm hp, tlen_cons, tlen_cons]
    omega

/-- Every input string of a run of GREEDY is a factor of its result. -/
private theorem greedy_infix {α : Type*} [DecidableEq α] {L : List (List α)} {r : List α}
    (h : GreedyReaches L r) : ∀ z ∈ L, z <:+: r := by
  induction h with
  | single s =>
    intro z hz
    rw [List.mem_singleton.mp hz]
  | step L i j hij hmax r h ih =>
    intro z hz
    rcases List.mem_cons.mp ((perm_eraseTwo L hij).subset hz) with hz | hz
    · rw [hz]
      exact (prefix_mergeStr _ _).isInfix.trans (ih _ List.mem_cons_self)
    rcases List.mem_cons.mp hz with hz | hz
    · rw [hz]
      exact (suffix_mergeStr _ _).isInfix.trans (ih _ List.mem_cons_self)
    · exact ih z (List.mem_cons_of_mem _ hz)

/-! ### A finished string does not occur in a later merge -/

private theorem drop_per {α : Type*} [DecidableEq α] (t : List α) :
    t.drop (per t) = t.take (overlap t t) :=
  drop_overlap t t

/-- Shifting a window of a string by its least period does not change it. -/
private theorem take_drop_add_per {α : Type*} [DecidableEq α] (t : List α) {a k : ℕ}
    (h : a + per t + k ≤ t.length) :
    (t.drop (a + per t)).take k = (t.drop a).take k := by
  have hp := per_add_overlap t
  have e : t.drop (a + per t) = (t.drop (per t)).drop a := by
    rw [List.drop_drop, Nat.add_comm]
  rw [e, drop_per, List.drop_take, List.take_take]
  congr 1
  omega

/-- **A finished string does not occur in a later merge.** If `t` lies in neither `x` nor `y`,
contains neither of them, and `ov(x, t)` and `ov(t, y)` are at most `ov(t, t)`, then `t` does not
occur in the merge of `x` and `y`: an occurrence across the junction would, through the period of
`t`, give `x` and `y` an overlap larger than `ov(x, y)`. -/
private theorem not_infix_mergeStr {α : Type*} [DecidableEq α] {t x y : List α}
    (htx : ¬ t <:+: x) (hty : ¬ t <:+: y) (hxt : ¬ x <:+: t) (hyt : ¬ y <:+: t)
    (hxo : overlap x t ≤ overlap t t) (hyo : overlap t y ≤ overlap t t) :
    ¬ t <:+: mergeStr x y := by
  rintro ⟨P, Q, hPQ⟩
  have e1 : P ++ (t ++ Q) = x.take (x.length - overlap x y) ++ y := by
    rw [← List.append_assoc, hPQ]
    rfl
  have e2 : P ++ (t ++ Q) = x ++ y.drop (overlap x y) := by
    rw [← List.append_assoc, hPQ, mergeStr_eq]
  have hdo := drop_overlap x y
  have hoxl := overlap_le_left x y
  generalize ho : overlap x y = o at e1 e2 hdo hoxl
  rcases List.append_eq_append_iff.mp e1 with ⟨a', hX, htQ⟩ | ⟨c', -, hy⟩
  swap
  · exact hty ⟨c', Q, by rw [hy, List.append_assoc]⟩
  have hlenX := congrArg List.length hX
  simp only [List.length_append, List.length_take] at hlenX
  have ha' : a' ≠ [] := by
    rintro rfl
    exact hty ⟨[], Q, by simpa using htQ⟩
  have ha'0 := List.length_pos_of_ne_nil ha'
  rcases List.append_eq_append_iff.mp e2 with ⟨u, hx, htQ'⟩ | ⟨c', hP, -⟩
  swap
  · have := congrArg List.length hP
    simp only [List.length_append] at this
    omega
  rcases List.append_eq_append_iff.mp htQ' with ⟨c, hu, -⟩ | ⟨ds, ht, he⟩
  · exact htx ⟨P, c, by rw [hx, hu, List.append_assoc]⟩
  have hlx := congrArg List.length hx
  simp only [List.length_append] at hlx
  have hj : o < u.length := by omega
  have hds : ds ≠ [] := by
    rintro rfl
    rw [List.append_nil] at ht
    exact htx ⟨P, [], by rw [List.append_nil, hx, ht]⟩
  have hP0 : P ≠ [] := by
    rintro rfl
    rw [List.nil_append] at hx
    exact hxt ⟨[], ds, by rw [List.nil_append, hx, ht]⟩
  have hy : y = t.drop (u.length - o) ++ Q := by
    have h1 : y.take o = u.drop (u.length - o) := by
      rw [← hdo, hx, List.length_append,
        show P.length + u.length - o = P.length + (u.length - o) by omega]
      simp
    conv_lhs => rw [← List.take_append_drop o y]
    rw [h1, he, ht, List.drop_append_of_le_length (by omega), List.append_assoc]
  have hlt : t.length = u.length + ds.length := by rw [ht, List.length_append]
  have hQ0 : Q ≠ [] := by
    rintro rfl
    rw [List.append_nil] at hy
    exact hyt (hy ▸ (List.drop_suffix _ _).isInfix)
  have hpo := per_add_overlap t
  have hp1 := one_le_per (t := t) (by rw [ht]; simp [hds])
  -- `ov(x, t) ≥ |u|`
  have k1 : u.length ≤ overlap x t := by
    have := le_overlap_append (v := u) hP0 hds
    rwa [← hx, ← ht] at this
  -- `ov(t, y) ≥ |t| - |u| + o`
  have k2 : (t.drop (u.length - o)).length ≤ overlap t y := by
    have hne : t.take (u.length - o) ≠ [] := by
      simp only [ne_eq, List.take_eq_nil_iff, not_or]
      exact ⟨by omega, by rw [ht]; simp [hds]⟩
    have := le_overlap_append (v := t.drop (u.length - o)) hne hQ0
    rwa [List.take_append_drop, ← hy] at this
  simp only [List.length_drop] at k2
  -- the period of `t` gives `x` and `y` an overlap of `o + per t`
  have hv : y.take (o + per t) = u.drop (u.length - (o + per t)) := by
    have s1 : y.take (o + per t) = (t.drop (u.length - o)).take (o + per t) := by
      rw [hy, List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
    have s2 : (t.drop (u.length - o)).take (o + per t) =
        (t.drop (u.length - (o + per t))).take (o + per t) := by
      rw [show u.length - o = u.length - (o + per t) + per t by omega]
      exact take_drop_add_per t (by omega)
    have s3 : t.drop (u.length - (o + per t)) = u.drop (u.length - (o + per t)) ++ ds := by
      have := List.drop_append_of_le_length (l₁ := u) (l₂ := ds)
        (i := u.length - (o + per t)) (by omega)
      rwa [← ht] at this
    rw [s1, s2, s3, List.take_append_of_le_length (by simp only [List.length_drop]; omega),
      List.take_of_length_le (by simp only [List.length_drop]; omega)]
  have k3 : o + per t ≤ overlap x y := by
    have hb : y.drop (o + per t) ≠ [] := by
      have := congrArg List.length hy
      simp only [List.length_append, List.length_drop] at this
      have := List.length_pos_of_ne_nil hQ0
      simp only [ne_eq, List.drop_eq_nil_iff, not_le]
      omega
    have ha : P ++ u.take (u.length - (o + per t)) ≠ [] := by simp [hP0]
    have := le_overlap_append (v := u.drop (u.length - (o + per t))) ha hb
    have hl : (u.drop (u.length - (o + per t))).length = o + per t := by
      simp only [List.length_drop]
      omega
    have hX' : P ++ u.take (u.length - (o + per t)) ++ u.drop (u.length - (o + per t)) = x := by
      rw [List.append_assoc, List.take_append_drop, ← hx]
    have hY' : u.drop (u.length - (o + per t)) ++ y.drop (o + per t) = y := by
      rw [← hv, List.take_append_drop]
    rwa [hl, hX', hY'] at this
  omega

/-! ### The invariant of the finished strings -/

/-- No working string of a run of MGREEDY is a factor of a finished string: it would fit the
periodic pattern of the finished string. -/
private theorem Inv.not_infix_fin {α : Type*} [DecidableEq α] {S L T : List (List α)}
    (hI : Inv S L T) {t z : List α} (ht : t ∈ T) (hz : z ∈ L) : ¬ z <:+: t :=
  fun h => hI.compatL t ht z hz ((compat_self t).infix h)

/-- What a run of MGREEDY from `S`, with working list `L` and finished list `T`, keeps true about
`T` beyond the invariant `Inv` of the proof of `mgreedy_le_four_opt`: each finished string starts
with a string of `S` at least as long as its self-overlap, the finished strings are distinct and
substring-free, no finished string is a factor of a working string, and the overlaps of a finished
string with a working string, either way, are at most the self-overlap of the finished string. -/
private structure TInv {α : Type*} [DecidableEq α] (S L T : List (List α)) : Prop where
  prefT : ∀ t ∈ T, ∃ f ∈ S, f <+: t ∧ overlap t t ≤ f.length
  tnodup : T.Nodup
  tfree : SubstringFree T
  finL : ∀ t ∈ T, ∀ z ∈ L, ¬ t <:+: z
  ovT : ∀ t ∈ T, ∀ z ∈ L, overlap t z ≤ overlap t t ∧ overlap z t ≤ overlap t t

private theorem tinv_nil {α : Type*} [DecidableEq α] (S L : List (List α)) : TInv S L [] where
  prefT _ ht := absurd ht List.not_mem_nil
  tnodup := List.nodup_nil
  tfree _ hs := absurd hs List.not_mem_nil
  finL _ ht := absurd ht List.not_mem_nil
  ovT _ ht := absurd ht List.not_mem_nil

private theorem TInv.perm {α : Type*} [DecidableEq α] {S L L' T : List (List α)}
    (hJ : TInv S L T) (h : L.Perm L') : TInv S L' T where
  prefT := hJ.prefT
  tnodup := hJ.tnodup
  tfree := hJ.tfree
  finL t ht z hz := hJ.finL t ht z (h.symm.subset hz)
  ovT t ht z hz := hJ.ovT t ht z (h.symm.subset hz)

private theorem tinv_merge {α : Type*} [DecidableEq α] {S T : List (List α)} {x y : List α}
    {rest : List (List α)} (hI : Inv S (x :: y :: rest) T) (hJ : TInv S (x :: y :: rest) T) :
    TInv S (mergeStr x y :: rest) T := by
  have hx : x ∈ x :: y :: rest := List.mem_cons_self
  have hy : y ∈ x :: y :: rest := List.mem_cons_of_mem _ List.mem_cons_self
  have hr : ∀ z ∈ rest, z ∈ x :: y :: rest := fun z hz =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)
  refine ⟨hJ.prefT, hJ.tnodup, hJ.tfree, ?_, ?_⟩
  · intro t ht w hw
    rcases List.mem_cons.mp hw with hw | hw
    · rw [hw]
      exact not_infix_mergeStr (hJ.finL t ht x hx) (hJ.finL t ht y hy) (hI.not_infix_fin ht hx)
        (hI.not_infix_fin ht hy) (hJ.ovT t ht x hx).2 (hJ.ovT t ht y hy).1
    · exact hJ.finL t ht w (hr w hw)
  · intro t ht w hw
    rcases List.mem_cons.mp hw with hw | hw
    · have e1 : overlap t (mergeStr x y) = overlap t x := by
        rw [mergeStr_eq]
        exact overlap_append_right _ (hI.not_infix_fin ht hx)
      have e2 : overlap (mergeStr x y) t = overlap y t :=
        overlap_append_left _ (hI.not_infix_fin ht hy)
      rw [hw, e1, e2]
      exact ⟨(hJ.ovT t ht x hx).1, (hJ.ovT t ht y hy).2⟩
    · exact hJ.ovT t ht w (hr w hw)

private theorem tinv_finish {α : Type*} [DecidableEq α] {S T : List (List α)} {x : List α}
    {rest : List (List α)} (hI : Inv S (x :: rest) T) (hJ : TInv S (x :: rest) T)
    (hmax : ∀ a ∈ x :: rest, ∀ b ∈ x :: rest, overlap a b ≤ overlap x x) :
    TInv S rest (x :: T) := by
  have hx : x ∈ x :: rest := List.mem_cons_self
  have hr : ∀ z ∈ rest, z ∈ x :: rest := fun z hz => List.mem_cons_of_mem _ hz
  have hxr : x ∉ rest := (List.nodup_cons.mp hI.nodup).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with ht | ht
    · rw [ht]
      obtain ⟨f, hf, hfx, hov⟩ := hI.prefL x hx
      exact ⟨f, hf, hfx, hov x hx⟩
    · exact hJ.prefT t ht
  · exact List.nodup_cons.mpr ⟨fun hxT => hJ.finL x hxT x hx (List.infix_refl x), hJ.tnodup⟩
  · intro s hs t ht hst
    rcases List.mem_cons.mp hs with hs | hs <;> rcases List.mem_cons.mp ht with ht | ht
    · rw [hs, ht]
    · rw [hs] at hst
      exact absurd hst (hI.not_infix_fin ht hx)
    · rw [ht] at hst
      exact absurd hst (hJ.finL s hs x hx)
    · exact hJ.tfree s hs t ht hst
  · intro t ht z hz
    rcases List.mem_cons.mp ht with ht | ht
    · rw [ht]
      exact not_infix_of_ne hI.free hx (hr z hz) (fun h => hxr (h ▸ hz))
    · exact hJ.finL t ht z (hr z hz)
  · intro t ht z hz
    rcases List.mem_cons.mp ht with ht | ht
    · rw [ht]
      exact ⟨hmax _ hx _ (hr z hz), hmax _ (hr z hz) _ hx⟩
    · exact hJ.ovT t ht z (hr z hz)

private theorem run_tinv {α : Type*} [DecidableEq α] {S L T R : List (List α)}
    (h : MGreedyReaches L T R) (hI : Inv S L T) (hJ : TInv S L T) : TInv S [] R := by
  induction h with
  | done T => exact hJ
  | mergeStep L T i j hij hmax R h ih =>
    have hp := perm_eraseTwo L hij
    have hmax' := forall_mem_of_forall_get hmax
    exact ih (inv_merge (hI.perm hp) fun a ha b hb =>
      hmax' a (hp.symm.subset ha) b (hp.symm.subset hb)) (tinv_merge (hI.perm hp) (hJ.perm hp))
  | finish L T i hmax R h ih =>
    have hp := perm_eraseIdx L i
    have hmax' := forall_mem_of_forall_get hmax
    have hmax'' : ∀ a ∈ L.get i :: L.eraseIdx i, ∀ b ∈ L.get i :: L.eraseIdx i,
        overlap a b ≤ overlap (L.get i) (L.get i) := fun a ha b hb =>
      hmax' a (hp.symm.subset ha) b (hp.symm.subset hb)
    exact ih (inv_finish (hI.perm hp) hmax'') (tinv_finish (hI.perm hp) (hJ.perm hp) hmax'')

/-! ### An ordering of the finished strings with large overlaps -/

/-- Two finished strings `t₀`, `t₁` starting with strings `f₀`, `f₁` of `S` that occur in `x` at
positions `a₀ ≤ a₁` overlap by at least `a₀ + ov(t₀, t₀) - a₁`: the end of `t₀` is the beginning
of the occurrence of `f₀`. -/
private theorem pair_bound {α : Type*} [DecidableEq α] {S : List (List α)}
    (hfree : SubstringFree S) {x t₀ t₁ f₀ f₁ : List α} {a₀ a₁ : ℕ} (hf₀S : f₀ ∈ S)
    (hf₁S : f₁ ∈ S) (hp₀ : f₀ <+: t₀) (hp₁ : f₁ <+: t₁) (ho₀ : overlap t₀ t₀ ≤ f₀.length)
    (hA₀ : (x.drop a₀).take f₀.length = f₀) (hA₁ : (x.drop a₁).take f₁.length = f₁)
    (hle : a₀ ≤ a₁) (hnot : ¬ t₁ <:+: t₀) :
    overlap t₀ t₀ + a₀ ≤ a₁ + overlap t₀ t₁ := by
  by_cases hk0 : overlap t₀ t₀ + a₀ ≤ a₁
  · omega
  rw [not_le] at hk0
  obtain ⟨k, hk⟩ : ∃ k, k = overlap t₀ t₀ + a₀ - a₁ := ⟨_, rfl⟩
  have ht₀ : t₀ ≠ [] := by
    rintro rfl
    rw [overlap_nil_left] at hk0
    omega
  have hlt₀ := overlap_lt_left t₀ ht₀
  have hf₀ : f₀ = t₀.take f₀.length := List.prefix_iff_eq_take.mp hp₀
  have hf₁ : f₁ = t₁.take f₁.length := List.prefix_iff_eq_take.mp hp₁
  have hkf₁ : k ≤ f₁.length := by
    by_contra hcon
    rw [not_le] at hcon
    have hw := window_infix hA₀ (s := a₁) (e := a₁ + f₁.length) hle (by omega)
    rw [show a₁ + f₁.length - a₁ = f₁.length by omega, hA₁] at hw
    have heq := hfree f₁ hf₁S f₀ hf₀S hw
    rw [heq] at hcon
    omega
  have e₀ : t₀.drop (t₀.length - k) = (x.drop a₁).take k := by
    have h1 : t₀.drop (t₀.length - k) =
        (t₀.drop (t₀.length - overlap t₀ t₀)).drop (overlap t₀ t₀ - k) := by
      rw [List.drop_drop]
      congr 1
      omega
    have h2 : t₀.take (overlap t₀ t₀) = f₀.take (overlap t₀ t₀) := by
      rw [hf₀, List.take_take, min_eq_left ho₀]
    rw [h1, drop_overlap, h2, ← hA₀, List.take_take, min_eq_left ho₀, List.drop_take,
      List.drop_drop, show overlap t₀ t₀ - (overlap t₀ t₀ - k) = k by omega,
      show a₀ + (overlap t₀ t₀ - k) = a₁ by omega]
  have e₁ : t₁.take k = (x.drop a₁).take k := by
    have h1 : t₁.take k = (t₁.take f₁.length).take k := by
      rw [List.take_take, min_eq_left hkf₁]
    rw [h1, ← hf₁, ← hA₁, List.take_take, min_eq_left hkf₁]
  have heq : t₀.drop (t₀.length - k) = t₁.take k := e₀.trans e₁.symm
  have hk₁ : k < t₁.length := by
    by_contra hcon
    rw [not_lt] at hcon
    rw [List.take_of_length_le hcon] at heq
    exact hnot (heq ▸ (List.drop_suffix _ _).isInfix)
  have := le_overlap (s := t₀) (t := t₁) (k := k) (by omega) heq
  omega

/-- Along an ordering of finished strings by the positions of their representatives in `x`,
the self-overlaps add up to at most `|x|` plus the overlaps of consecutive strings. -/
private theorem sorted_path {α : Type*} [DecidableEq α] {S T : List (List α)}
    (hfree : SubstringFree S) (htfree : SubstringFree T) {x : List α} {F : List α → List α}
    {A : List α → ℕ} (hFS : ∀ t ∈ T, F t ∈ S) (hFT : ∀ t ∈ T, F t <+: t)
    (hFov : ∀ t ∈ T, overlap t t ≤ (F t).length)
    (hA : ∀ t ∈ T, (x.drop (A t)).take (F t).length = F t ∧ A t + (F t).length ≤ x.length)
    (l : List (List α)) :
    ∀ t₀ : List α, (t₀ :: l).Pairwise (fun a b => A a ≤ A b) → (t₀ :: l).Nodup →
      (∀ t ∈ t₀ :: l, t ∈ T) →
      ((t₀ :: l).map fun t => overlap t t).sum + A t₀ ≤ x.length + pathOv (t₀ :: l) := by
  induction l with
  | nil =>
    intro t₀ _ _ hT
    have h1 := hFov t₀ (hT t₀ List.mem_cons_self)
    have h2 := (hA t₀ (hT t₀ List.mem_cons_self)).2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pathOv_singleton]
    omega
  | cons t₁ l ih =>
    intro t₀ hs hnd hT
    have h0 := hT t₀ List.mem_cons_self
    have h1 := hT t₁ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hrec := ih t₁ hs.of_cons hnd.of_cons fun t ht => hT t (List.mem_cons_of_mem _ ht)
    have hle : A t₀ ≤ A t₁ := List.rel_of_pairwise_cons hs List.mem_cons_self
    have hne : t₀ ≠ t₁ := fun h =>
      (List.nodup_cons.mp hnd).1 (by rw [h]; exact List.mem_cons_self)
    have hb := pair_bound hfree (hFS t₀ h0) (hFS t₁ h1) (hFT t₀ h0) (hFT t₁ h1) (hFov t₀ h0)
      (hA t₀ h0).1 (hA t₁ h1).1 hle (fun h => hne (htfree t₁ h1 t₀ h0 h).symm)
    simp only [List.map_cons, List.sum_cons, pathOv_cons_cons] at hrec ⊢
    omega

section

variable {α : Type*} [DecidableEq α]

/-- **TGREEDY is a 3-approximation, the empty list included.** For a substring-free list $S$ of
strings without repetition, possibly empty, for every run of MGREEDY from $S$ with an empty
finished list that ends with the finished list $T$, and every result $r$ of a run of GREEDY on
$T$, $r$ is a common superstring of $S$ of length at most $3\,\mathrm{OPT}(S)$, where
$\mathrm{OPT}(S)$ is the length of a shortest common superstring of $S$.

The source states this bound for algorithm TGREEDY, which runs MGREEDY and then merges the
finished strings by GREEDY, on a set of strings that it assumes substring-free (Section 2;
Section 4, Theorem 11). Here the set is listed without repetition, and every run of the two
algorithms is covered, however they break ties. The case of the empty list is derived here: there
the run of MGREEDY finishes no string, and GREEDY has no result on an empty list, so the statement
holds vacuously.

Source: [A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, *Linear approximation of shortest
superstrings* (Section 4, Theorem 11)][blum1994linear]. -/
public theorem tgreedy_le_three_opt_of_nodup (S : List (List α)) (hnd : S.Nodup)
    (hfree : SubstringFree S) (T : List (List α)) (hT : MGreedyReaches S [] T) (r : List α)
    (hr : GreedyReaches T r) :
    IsSuperstring r S ∧ r.length ≤ 3 * optLength S := by
  have hI := run_inv hT (inv_init hnd hfree)
  have hJ := run_tinv hT (inv_init hnd hfree) (tinv_nil S S)
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨z, hz, hsz⟩ := hI.cover s hs
    exact hsz.trans (greedy_infix hr z (hz.resolve_left List.not_mem_nil))
  obtain ⟨x, hx, hxlen⟩ := exists_opt S
  have hW := wt_le_length hT hnd hfree hx
  have h4 := (mgreedy_le_four_opt_of_nodup S hnd hfree T hT T (List.Perm.refl T)).2
  rw [List.length_flatten] at h4
  choose! F hFS hFT hFov using hJ.prefT
  have hocc : ∀ t ∈ T, ∃ a, (x.drop a).take (F t).length = F t ∧
      a + (F t).length ≤ x.length := by
    intro t ht
    obtain ⟨P, Q, hPQ⟩ := hx (F t) (hFS t ht)
    refine ⟨P.length, ?_, ?_⟩
    · rw [← hPQ, List.append_assoc, List.drop_left, List.take_left]
    · rw [← hPQ]
      simp only [List.length_append]
      omega
  choose! A hA using hocc
  have key : ∀ π : List (List α), π.Perm T → π.Pairwise (fun a b => A a ≤ A b) →
      tlen T ≤ x.length + wt T + pathOv π := by
    intro π hp hs
    rw [← tlen_perm hp, ← wt_perm hp]
    cases π with
    | nil => simp [tlen]
    | cons t₀ l =>
      have := sorted_path hfree hJ.tfree hFS hFT hFov hA l t₀ hs (hp.nodup_iff.mpr hJ.tnodup)
        fun t ht => hp.subset ht
      rw [tlen_eq_wt_add]
      omega
  have hs := List.pairwise_mergeSort (le := fun a b => decide (A a ≤ A b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) T
  have hp := List.mergeSort_perm T fun a b => decide (A a ≤ A b)
  have hK := key _ hp (hs.imp fun h => of_decide_eq_true h)
  have hG := greedy_half hr _ hp
  have ht4 : tlen T ≤ 4 * optLength S := h4
  omega

-- `hne` is kept from the wanted statement; `tgreedy_le_three_opt_of_nodup` does not need it.
set_option linter.unusedVariables false in
/-- **TGREEDY is a 3-approximation** (Blum, Jiang, Li, Tromp and Yannakakis 1994, Theorem 11): for
a nonempty, substring-free list `S` without repetition, for every run of MGREEDY from `S` with an
empty finished list that ends with the finished list `T`, and every result `r` of a run of GREEDY
on `T`, `r` is a common superstring of `S` of length at most `3 OPT(S)`.

Source: Blum, Jiang, Li, Tromp and Yannakakis (1994), Theorem 11. -/
@[nolint unusedArguments]
public theorem tgreedy_le_three_opt (S : List (List α)) (hne : S ≠ []) (hnd : S.Nodup)
    (hfree : SubstringFree S) (T : List (List α)) (hT : MGreedyReaches S [] T) (r : List α)
    (hr : GreedyReaches T r) :
    IsSuperstring r S ∧ r.length ≤ 3 * optLength S :=
  tgreedy_le_three_opt_of_nodup S hnd hfree T hT r hr

end

end WantedExt.Biology.ComputationalBiology.ShortestSuperstringGreedyWanted
