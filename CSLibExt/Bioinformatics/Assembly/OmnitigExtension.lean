/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.Omnitig
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find

/-!
# Extension property of omnitigs

An omnitig is a walk `e₀ … e_t` with no forbidden path: no nonempty path from the tail of some
`e_j` to the head of some `e_{i-1}`, with `1 ≤ i ≤ j ≤ t`, whose first arc differs from `e_j` and
whose last arc differs from `e_{i-1}` (`Cslib.Bioinformatics.Assembly.Omnitig`). When a circular
edge-covering walk exists, the omnitigs are exactly the nonempty walks that occur in all of them
(`IsOmnitig.isSafe`, `isOmnitig_of_isSafe`). Cairo,
Rizzi, Tomescu and Zirondelli extend an omnitig `fW` that starts with a join arc `f`, an arc whose
head has in-degree at least two, one arc at a time. Their Extension Property states that `fWg` is
an omnitig exactly when `g` is the only arc leaving the end of `fW` from whose head `h(f)` can be
reached in `G ∖ f`, so that one reachability query per candidate arc decides each step. As
stated, it needs two corrections (see the design notes).

## Main results

* `isOmnitig_extension_property`: let `G` be a multigraph in which every node reaches every node
  by a walk, `f` an arc such that some other arc has the same head, and `f :: W` an omnitig.
  (1a) If `fWg` is an omnitig, then `g ≠ f`, and `g` is the only arc other than `f` that leaves the
  end of `fW` and from whose head a walk avoiding `f` leads to `h(f)`. (1b) Conversely, if no arc
  of `W` has head `h(f)` and `g` is the only such arc, then `fWg` is an omnitig. (2) At most one arc
  `g` makes `fWg` an omnitig. (3) The step `extensionStep`, given a duplicate-free list of the
  arcs other than `f` leaving the end of `fW` and an oracle that answers those reachability
  questions, makes one query per arc of the list, and, when no arc of `W` has head `h(f)`, it
  returns the arc that extends `fW`, if any.

## Design notes

* The graph `G ∖ f` is not built: its walks are the walks of `G` that avoid `f`. Reachability is
  stated with walks, which may be empty, as the source's paths may be; `exists_walk_avoiding_iff`
  turns such a walk into a path.
* The source assumes `G` finite and not a single closed path. Neither is needed: every node of a
  closed path has in-degree one, so a join arc already rules that case out.
* The source's Theorem 6 states the equivalence of (1a) and (1b) for every omnitig `fW` and every
  arc `g` of `G`. As written, both implications fail.
  - The forward implication fails in the multigraph with one node and two loops `a`, `b`, with
    `f = a` and `W = []`: the walk `[a, b]` is an omnitig, although `a` itself also leaves the end
    of `fW` and reaches `h(f)` in `G ∖ f` by the empty walk. So `g` must range over the arcs other
    than `f`; with that change the forward implication (1a) holds for every omnitig `fW`.
  - The converse fails in the multigraph with nodes `p`, `q`, `r` and arcs `f : p → q`,
    `y : q → r`, `f' : r → q`, `z : r → p`, with `W = [y, f', y]`. Then `fW` is an omnitig, and
    `f'` is the only arc that leaves `r` and from whose head `q = h(f)` is reachable in `G ∖ f`;
    yet `[z, f]` is a forbidden path for `fWf'`.
  - With `g` ranging over the arcs other than `f`, the converse still fails in the one-node
    multigraph for `W = [b]`: `b` is the only arc other than `f` that qualifies, yet `[a, b, b]`
    is not an omnitig (the loop `a` is a forbidden path). So the converse needs a condition on
    `W`.

  The source's proof of its Lemma 30 indexes the nodes of `W` as those of a path. When no arc of
  `W` has head `h(f)`, `W` is a prefix of every closed path through a sibling join arc of `f` (an
  argument of the source's Lemma 16), hence a path, and the argument goes through. This
  condition is sufficient, not necessary.
* Running time: statement (3) counts oracle queries in Cslib's cost monad `TimeM`, one tick per
  query. The source's linear preprocessing and constant query time (the data structure of
  Georgiadis et al., its Theorem 7) and its constant-degree transformation (its Section 6.1) are
  not proved here; they are statable with `TimeM`.

## References

* M. Cairo, R. Rizzi, A. I. Tomescu and E. C. Zirondelli, *Genome assembly, from practice to
  theory: safe, complete and linear-time*, ICALP 2021, LIPIcs 198, 43:1–43:18; arXiv:2002.10498v3,
  whose numbering is used here: Section 3 (walks and paths), Theorem 6 and its proof in Section 5
  (with Lemma 30), Lemma 16, Theorem 7, Section 6.1, and Algorithms 1 and 4.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Assembly.Omnitig

variable {V E : Type*} (G : Multigraph V E)

-- After the last occurrence of `b`, a walk avoids `b`.
private theorem walkFrom_after_last (b : E) {u v : V} {s : List E} (hs : WalkFrom G u v s) :
    b ∉ s ∨ ∃ t, WalkFrom G (G.tgt b) v t ∧ b ∉ t ∧ t ⊆ s := by
  induction s generalizing u with
  | nil => exact Or.inl (by simp)
  | cons e es ih =>
    rcases ih hs.2 with h | ⟨t, ht, htb, hts⟩
    · by_cases heb : e = b
      · subst heb
        exact Or.inr ⟨es, hs.2, h, List.subset_cons_self _ _⟩
      · exact Or.inl (by simp [List.mem_cons, h, Ne.symm heb])
    · exact Or.inr ⟨t, ht, htb, fun x hx => List.mem_cons_of_mem _ (hts hx)⟩

-- Before the first occurrence of `b`, a walk avoids `b`.
private theorem walkFrom_before_first (b : E) {u v : V} {s : List E} (hs : WalkFrom G u v s)
    (hb : b ∈ s) : ∃ t, WalkFrom G u (G.src b) t ∧ b ∉ t ∧ t ⊆ s := by
  induction s generalizing u with
  | nil => simp at hb
  | cons e es ih =>
    by_cases heb : e = b
    · subst heb
      exact ⟨[], hs.1.symm, by simp, List.nil_subset _⟩
    · have hb' : b ∈ es := by
        rcases List.mem_cons.mp hb with h | h
        · exact absurd h.symm heb
        · exact h
      obtain ⟨t, ht, htb, hts⟩ := ih hs.2 hb'
      exact ⟨e :: t, ⟨hs.1, ht⟩, by simp [List.mem_cons, Ne.symm heb, htb],
        List.cons_subset_cons _ hts⟩

-- In a strongly connected multigraph, a sibling `f'` of `f` closes a closed path through
-- `h(f)` that avoids `f`.
private theorem exists_closedPath_sibling (hG : ∀ u v : V, ∃ p, WalkFrom G u v p) {f f' : E}
    (hff : f' ≠ f) (ht : G.tgt f' = G.tgt f) :
    ∃ C, IsPath G C ∧ WalkFrom G (G.tgt f) (G.tgt f) C ∧ f ∉ C ∧ f' ∈ C.getLast? := by
  obtain ⟨s, hs⟩ := hG (G.tgt f) (G.src f')
  obtain ⟨s', hs', hfs'⟩ : ∃ s', WalkFrom G (G.tgt f) (G.src f') s' ∧ f ∉ s' := by
    rcases walkFrom_after_last G f hs with h | ⟨t, ht, htf, -⟩
    · exact ⟨s, hs, h⟩
    · exact ⟨t, ht, htf⟩
  obtain ⟨q, hq, hqf, hqn, hqu⟩ := hs'.exists_simple hfs'
  have hwalk : WalkFrom G (G.tgt f) (G.tgt f) (q ++ [f']) :=
    hq.append ⟨rfl, ht⟩
  refine ⟨q ++ [f'], isPath_append_singleton hwalk hqn hqu hqu ht, hwalk, ?_, by simp⟩
  simp [hqf, Ne.symm hff]

-- The edges of a path are distinct.
private theorem path_nodup {p : List E} (hp : IsPath G p) : p.Nodup :=
  List.Nodup.of_map G.tgt hp.2.2.1

private theorem walk_chain_at {l : List E} (h : IsWalk G l) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k < l.length) :
    G.tgt (l[k - 1]'(by omega)) = G.src l[k] := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simpa using List.isChain_iff_getElem.mp h m hk

/-- In a path `p` with first edge `e₀`, no edge at a positive index `k < p.length` has the
same source as `e₀`. -/
private theorem path_src_ne_head {p : List E} (hp : IsPath G p) {e₀ : E} (he₀ : e₀ ∈ p.head?)
    {k : ℕ} (hk : k < p.length) (hpos : 0 < k) : G.src p[k] ≠ G.src e₀ := by
  intro heq
  apply hp.2.2.2 e₀ he₀
  rw [← heq, ← walk_chain_at G hp.2.1 hpos hk]
  have hb : k - 1 < (p.map G.tgt).dropLast.length := by simp; omega
  simpa only [List.getElem_dropLast, List.getElem_map] using List.getElem_mem hb

-- In a path, the source of an edge determines its position.
private theorem path_src_inj {p : List E} (hp : IsPath G p) {k₁ k₂ : ℕ} (h₁ : k₁ < p.length)
    (h₂ : k₂ < p.length) (h : G.src p[k₁] = G.src p[k₂]) : k₁ = k₂ := by
  have hsrc : ∀ k (hk : k < p.length), 0 < k → G.src p[k] = G.tgt p[k - 1] :=
    fun k hk hpos => (walk_chain_at G hp.2.1 hpos hk).symm
  have h0 : p[0] ∈ p.head? := by simp [List.head?_eq_getElem?]
  rcases Nat.eq_zero_or_pos k₁ with hk₁ | hk₁ <;> rcases Nat.eq_zero_or_pos k₂ with hk₂ | hk₂
  · omega
  · subst hk₁
    exact absurd h.symm (path_src_ne_head G hp h0 h₂ hk₂)
  · subst hk₂
    exact absurd h (path_src_ne_head G hp h0 h₁ hk₁)
  · rw [hsrc k₁ h₁ hk₁, hsrc k₂ h₂ hk₂] at h
    have hm₁ : k₁ - 1 < (p.map G.tgt).length := by simp; omega
    have hm₂ : k₂ - 1 < (p.map G.tgt).length := by simp; omega
    have heq : (p.map G.tgt)[k₁ - 1] = (p.map G.tgt)[k₂ - 1] := by
      simpa only [List.getElem_map] using h
    have := hp.2.2.1.getElem_inj_iff.mp heq
    omega

-- Indexing facts for `f :: W ++ [g]`.
private theorem getElem_ext_zero {f g : E} {W : List E} (h : 0 < (f :: W ++ [g]).length) :
    (f :: W ++ [g])[0] = f := rfl

private theorem getElem_ext_last {f g : E} {W : List E}
    (h : W.length + 1 < (f :: W ++ [g]).length) :
    (f :: W ++ [g])[W.length + 1] = g := by
  simp

private theorem getElem_ext_succ {f g : E} {W : List E} {k : ℕ} (hk : k < W.length)
    (h : k + 1 < (f :: W ++ [g]).length) : (f :: W ++ [g])[k + 1] = W[k] := by
  simp [List.getElem_append_left hk]

private theorem getElem_ext_of_le {f g : E} {W : List E} {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ W.length)
    (h : k < (f :: W ++ [g]).length) : (f :: W ++ [g])[k] = W[k - 1] := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp [List.getElem_append_left (show m < W.length by omega)]

/-- Let `C` be a closed walk at `h(f)` and `W` a list with no arc whose head is `h(f)`. If
`C[m] = W[m]` for an index `m` with `m < W.length` and `m < C.length`, then `m + 1 < C.length`,
that is, `C[m]` is not the last edge of `C`. -/
private theorem closedWalk_succ_lt_length {f : E} {W : List E} (hW : ∀ e ∈ W, G.tgt e ≠ G.tgt f)
    {C : List E} (hCw : WalkFrom G (G.tgt f) (G.tgt f) C) {m : ℕ} (hm : m < W.length)
    (hmC : m < C.length) (hCm : C[m] = W[m]) : m + 1 < C.length := by
  by_contra hge
  have hlast : C[m] ∈ C.getLast? := by
    rw [List.getLast?_eq_getElem?]
    simp [show C.length - 1 = m by omega]
  have h1 : G.tgt W[m] = G.tgt f := hCm ▸ hCw.tgt_eq_of_mem_getLast? hlast
  exact hW W[m] (List.getElem_mem hm) h1

-- The tail of an omnitig `f :: W` that never returns to `h(f)` begins every closed path through
-- `h(f)` that avoids `f`.
private theorem omnitig_tail_prefix {f : E} {W : List E} (hw : IsOmnitig G (f :: W))
    (hW : ∀ e ∈ W, G.tgt e ≠ G.tgt f) {C : List E} (hC : IsPath G C)
    (hCw : WalkFrom G (G.tgt f) (G.tgt f) C) (hCf : f ∉ C) :
    ∀ m (hm : m < W.length), ∃ hmC : m < C.length, C[m] = W[m] := by
  have hchain : ∀ k (hk : k + 1 < (f :: W).length),
      G.tgt (f :: W)[k] = G.src (f :: W)[k + 1] :=
    fun k hk => List.isChain_iff_getElem.mp hw.2.1 k hk
  have hlastC : ∀ d ∈ C.getLast?, G.tgt d = G.tgt f := fun d hd => hCw.tgt_eq_of_mem_getLast? hd
  intro m hm
  obtain ⟨d, hd⟩ : ∃ d, d ∈ C.getLast? := ⟨_, List.getLast?_eq_some_getLast hC.1⟩
  have hdf : d ≠ f := fun h => hCf (h ▸ List.mem_of_getLast? hd)
  have hW0 : 0 < W.length := by omega
  have h01 := hchain 0 (by simpa using hW0)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h01
  induction m with
  | zero =>
    have hpos : 0 < C.length := List.length_pos_iff.mpr hC.1
    refine ⟨hpos, ?_⟩
    by_contra hne
    have hsrc : G.src C[0] = G.tgt f :=
      hCw.src_eq_of_mem_head? (by simp [List.head?_eq_getElem?])
    exact hw.2.2 1 1 le_rfl le_rfl (by simp; omega) C hC C[0]
      (by simp [List.head?_eq_getElem?]) d hd (by simpa [hsrc] using h01)
      (by simpa using (hlastC d hd).trans h01) (by simpa using hne) (by simpa using hdf)
  | succ m ih =>
    obtain ⟨hmC, hCm⟩ := ih (by omega)
    have hm1C : m + 1 < C.length := closedWalk_succ_lt_length G hW hCw (by omega) hmC hCm
    refine ⟨hm1C, ?_⟩
    by_contra hne
    have hsrc : G.src C[m + 1] = G.src W[m + 1] := by
      have hc := List.isChain_iff_getElem.mp hC.2.1 m hm1C
      have hw1 := hchain (m + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at hw1
      rw [← hc, hCm, hw1]
    have hdrop := hC.drop (m + 1) hm1C
    have hhead : C[m + 1] ∈ (C.drop (m + 1)).head? := by
      simp [List.head?_eq_getElem?, List.getElem?_drop]
    have hdd : d ∈ (C.drop (m + 1)).getLast? := by
      simpa [List.getLast?_drop, Nat.not_le.mpr hm1C] using hd
    exact hw.2.2 1 (m + 2) le_rfl (by omega) (by simp; omega) _ hdrop C[m + 1] hhead d hdd
      (by simpa using hsrc) (by simpa using (hlastC d hd).trans h01) (by simpa using hne)
      (by simpa using hdf)

-- The last node of `f :: W` is the source of `g` when `f :: W ++ [g]` is a walk.
private theorem src_last_of_isWalk {f g : E} {W : List E} (h : IsWalk G (f :: W ++ [g])) :
    G.src g = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)) := by
  have := List.isChain_iff_getElem.mp h W.length (by simp)
  rw [getElem_ext_last] at this
  rw [← this, List.getLast_eq_getElem]
  congr 1
  simp only [List.length_cons, Nat.add_sub_cancel]
  exact List.getElem_append_left _

-- The forward implication of the extension property.
private theorem extension_imp (hG : ∀ u v : V, ∃ p, WalkFrom G u v p) {f f' : E} (hff : f' ≠ f)
    (ht : G.tgt f' = G.tgt f) {W : List E} {g : E} (hw' : IsOmnitig G (f :: W ++ [g])) :
    g ≠ f ∧ G.src g = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)) ∧
      (∃ p, WalkFrom G (G.tgt g) (G.tgt f) p ∧ f ∉ p) ∧
      ∀ g', g' ≠ f → G.src g' = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)) →
        (∃ p, WalkFrom G (G.tgt g') (G.tgt f) p ∧ f ∉ p) → g' = g := by
  have hlen : (f :: W ++ [g]).length = W.length + 2 := by simp
  have hx := src_last_of_isWalk G hw'.2.1
  have h1 : G.src ((f :: W ++ [g])[1]'(by omega)) = G.tgt f :=
    (List.isChain_iff_getElem.mp hw'.2.1 0 (by omega)).symm
  have hn : G.src ((f :: W ++ [g])[W.length + 1]'(by omega)) = G.src g := by
    rw [getElem_ext_last]
  obtain ⟨C, hC, hCw, hCf, hCl⟩ := exists_closedPath_sibling G hG hff ht
  have hgC : g ∈ C := by
    have := hw'.getElem_mem_of_isPath 1 (W.length + 1) le_rfl (by omega) (by omega) hC
      (by rw [h1]; exact hCw) hCl (by simpa using hff)
    simpa using this
  have hgf : g ≠ f := fun h => hCf (h ▸ hgC)
  refine ⟨hgf, hx, ?_, ?_⟩
  · obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hgC
    have hCw' : WalkFrom G (G.tgt f) (G.tgt f) (pre ++ g :: post) := hsplit ▸ hCw
    obtain ⟨z, -, hrest⟩ := hCw'.exists_of_append
    exact ⟨post, hrest.2, fun h => hCf (by rw [hsplit]; simp [h])⟩
  · rintro g' hg'f hg'x ⟨P, hP, hPf⟩
    by_contra hne
    by_cases hgP : g ∈ P
    · obtain ⟨P₁, hP₁, hgP₁, hP₁P⟩ := walkFrom_before_first G g hP hgP
      have hcl : WalkFrom G (G.src g) (G.src g) (g' :: P₁) := ⟨hg'x.trans hx.symm, hP₁⟩
      obtain ⟨B, hB, hBlen, hBg, hBf⟩ := hcl.exists_long_closed (by simp) (a := g) (b := f)
        (by simp [List.mem_cons, Ne.symm hne, hgP₁])
        (by simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hg'f, fun h => hPf (hP₁P h)⟩)
        (W.length + 1)
      obtain ⟨pre, hpre, -⟩ := hw'.exists_eq_append_take (W.length + 1) (by omega) (W.length + 1)
        le_rfl B (by rw [hn]; exact hB) (by rw [getElem_ext_last]; exact hBg) hBlen
      apply hBf
      rw [hpre]
      simp
    · have hs : WalkFrom G (G.src g) (G.tgt f) (g' :: P) := ⟨hg'x.trans hx.symm, hP⟩
      have hd : (g' :: P).getLast (List.cons_ne_nil _ _) ∈ (g' :: P).getLast? :=
        List.getLast?_eq_some_getLast _
      have := hw'.eq_getElem_of_mem_getLast? 1 (W.length + 1) le_rfl (by omega) (by omega)
        (g' :: P) (by rw [hn, h1]; exact hs)
        (by rw [getElem_ext_last]; simp [List.mem_cons, Ne.symm hne, hgP]) hd
      have hmem := List.getLast_mem (List.cons_ne_nil g' P)
      rw [this] at hmem
      simp only [Nat.sub_self, getElem_ext_zero] at hmem
      rcases List.mem_cons.mp hmem with h | h
      · exact hg'f h.symm
      · exact hPf h

-- Strengthening of `omnitig_tail_prefix`: the closed path is longer than `W`.
private theorem omnitig_tail_prefix' {f : E} {W : List E} (hw : IsOmnitig G (f :: W))
    (hW : ∀ e ∈ W, G.tgt e ≠ G.tgt f) {C : List E} (hC : IsPath G C)
    (hCw : WalkFrom G (G.tgt f) (G.tgt f) C) (hCf : f ∉ C) :
    ∃ hlt : W.length < C.length, ∀ m (hm : m < W.length), C[m]'(by omega) = W[m] := by
  have hpre := omnitig_tail_prefix G hw hW hC hCw hCf
  have hlt : W.length < C.length := by
    rcases Nat.eq_zero_or_pos W.length with h0 | hpos
    · rw [h0]; exact List.length_pos_iff.mpr hC.1
    · obtain ⟨hmC, hCm⟩ := hpre (W.length - 1) (by omega)
      have := closedWalk_succ_lt_length G hW hCw (by omega) hmC hCm
      omega
  exact ⟨hlt, fun m hm => (hpre m hm).2⟩

-- The reverse implication of the extension property, for a candidate forbidden path that
-- starts at the end of `f :: W`.
private theorem no_forbidden_last (hG : ∀ u v : V, ∃ p, WalkFrom G u v p) {f f' : E} (hff : f' ≠ f)
    (ht : G.tgt f' = G.tgt f) {W : List E} (hw : IsOmnitig G (f :: W))
    (hW : ∀ e ∈ W, G.tgt e ≠ G.tgt f) {g : E} (hgf : g ≠ f)
    (hwalk : IsWalk G (f :: W ++ [g]))
    (hgx : G.src g = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)))
    (hR : ∃ p, WalkFrom G (G.tgt g) (G.tgt f) p ∧ f ∉ p)
    (hU : ∀ g', g' ≠ f → G.src g' = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)) →
      (∃ p, WalkFrom G (G.tgt g') (G.tgt f) p ∧ f ∉ p) → g' = g)
    (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ W.length + 1) (p : List E) (hp : IsPath G p) (f₁ l : E)
    (hf₁ : f₁ ∈ p.head?) (hl : l ∈ p.getLast?) (hsrc : G.src f₁ = G.src g)
    (htgt : G.tgt l = G.src ((f :: W ++ [g])[i]'(by simp; omega))) (hf₁g : f₁ ≠ g)
    (hlne : l ≠ (f :: W ++ [g])[i - 1]'(by simp; omega)) : False := by
  classical
  obtain ⟨S, hS, hSf⟩ := hR
  have hfW : f ∉ W := fun h => hW f h rfl
  -- A walk from the `i`-th node to `h(f)` that avoids `f`.
  have hT : ∃ T, WalkFrom G (G.src ((f :: W ++ [g])[i]'(by simp; omega))) (G.tgt f) T ∧ f ∉ T := by
    have hseg := hwalk.walkFrom_take_drop i (W.length + 1 - i) (by simp; omega)
    have hend : ∀ k (hk : k = W.length + 1) (h : k < (f :: W ++ [g]).length),
        G.src ((f :: W ++ [g])[k]'h) = G.src g := by
      intro k hk h
      subst hk
      rw [getElem_ext_last]
    rw [hend (i + (W.length + 1 - i)) (by omega)] at hseg
    refine ⟨_ ++ g :: S, hseg.append ⟨rfl, hS⟩, ?_⟩
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · have h' := List.mem_of_mem_take h
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rw [List.cons_append, List.drop_succ_cons] at h'
      rcases List.mem_append.mp (List.mem_of_mem_drop h') with h'' | h''
      · exact hfW h''
      · exact hgf (List.mem_singleton.mp h'').symm
    · rcases List.mem_cons.mp h with h' | h'
      · exact hgf h'.symm
      · exact hSf h'
  obtain ⟨T, hTw, hTf⟩ := hT
  -- The path as a walk.
  have hpw : WalkFrom G (G.src g) (G.src ((f :: W ++ [g])[i]'(by simp; omega))) p := by
    apply IsWalk.walkFrom hp.2.1 hp.1
    · intro e he
      rw [Option.mem_unique he hf₁]
      exact hsrc
    · intro e he
      rw [Option.mem_unique he hl]
      exact htgt
  -- Step 1: the path traverses `f`.
  have hfp : f ∈ p := by
    by_contra hfp
    obtain ⟨tl, rfl⟩ : ∃ tl, p = f₁ :: tl := by
      cases p with
      | nil => simp at hf₁
      | cons a tl =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hf₁
        exact ⟨tl, by rw [hf₁]⟩
    have hf₁f : f₁ ≠ f := fun h => hfp (by simp [h])
    apply hf₁g
    refine hU f₁ hf₁f (hsrc.trans hgx) ⟨tl ++ T, WalkFrom.append hpw.2 hTw, ?_⟩
    simp only [List.mem_append, not_or]
    exact ⟨fun h => hfp (List.mem_cons_of_mem _ h), hTf⟩
  have h1src : ∀ (h : 1 < (f :: W ++ [g]).length),
      G.src ((f :: W ++ [g])[1]'h) = G.tgt f :=
    fun h => (List.isChain_iff_getElem.mp hwalk 0 h).symm
  -- Step 2: the path ends at a node other than `h(f)`, so `i ≥ 2`.
  have hi2 : 2 ≤ i := by
    by_contra hlt
    have hi1 : i = 1 := by omega
    subst hi1
    have hlt' : G.tgt f = G.tgt l := by rw [htgt, h1src]
    exact hp.notMem_of_tgt_eq hl hlt' (fun h => hlne (by rw [← h]; rfl)) hfp
  -- Step 3: split the path at `f`; the part after `f` is nonempty.
  obtain ⟨p₁, p₂, hsplit⟩ := List.mem_iff_append.mp hfp
  have hprev : (f :: W ++ [g])[i - 1]'(by simp; omega) = W[i - 2]'(by omega) := by
    rw [getElem_ext_of_le (by omega) (by omega)]
    simp only [show i - 1 - 1 = i - 2 by omega]
  have hchain_i : G.tgt ((f :: W ++ [g])[i - 1]'(by simp; omega)) =
      G.src ((f :: W ++ [g])[i]'(by simp; omega)) :=
    walk_chain_at G hwalk (by omega) (by simp; omega)
  have hp₂ : p₂ ≠ [] := by
    rintro rfl
    have hlf : l = f := by
      rw [hsplit] at hl
      simpa using hl.symm
    apply hW _ (List.getElem_mem (show i - 2 < W.length by omega))
    rw [← hprev, hchain_i, ← htgt, hlf]
  have hpnd := path_nodup G hp
  have hfp₂ : f ∉ p₂ := by
    rw [hsplit] at hpnd
    exact (List.nodup_cons.mp (List.nodup_append.mp hpnd).2.1).1
  have hpw' : WalkFrom G (G.src g) (G.src ((f :: W ++ [g])[i]'(by simp; omega))) (p₁ ++ f :: p₂) :=
    hsplit ▸ hpw
  obtain ⟨z, -, hz⟩ := hpw'.exists_of_append
  have hp₂w : WalkFrom G (G.tgt f) (G.src ((f :: W ++ [g])[i]'(by simp; omega))) p₂ := hz.2
  have hdrop₂ : p.drop (p₁.length + 1) = p₂ := by
    rw [hsplit, show p₁.length + 1 = p₁.length + 1 from rfl, List.drop_append]
    simp
  have hp₂len : p₁.length + 1 + p₂.length = p.length := by
    rw [hsplit]; simp; omega
  have hp₂pos : 0 < p₂.length := List.length_pos_iff.mpr hp₂
  have hp₂path : IsPath G p₂ := by
    rw [← hdrop₂]; exact hp.drop _ (by omega)
  have hl₂ : l ∈ p₂.getLast? := by
    rw [hsplit, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons,
      List.getLast?_eq_some_getLast hp₂, Option.getD_some] at hl
    rw [List.getLast?_eq_some_getLast hp₂]
    exact hl
  -- No node of `p₂` is the start `h(fW)` of the path.
  have hnotx : ∀ q (hq : q < p₂.length), G.src p₂[q] ≠ G.src g := by
    intro q hq heq
    have hk : p₁.length + 1 + q < p.length := by omega
    have hpk : p₂[q] = p[p₁.length + 1 + q] := by
      simp only [← hdrop₂, List.getElem_drop]
    exact path_src_ne_head G hp hf₁ hk (by omega) (by rw [← hpk, heq, hsrc])
  -- Step 4: the closed path through a sibling of `f` starts with `W`.
  obtain ⟨C, hC, hCw, hCf, hCl⟩ := exists_closedPath_sibling G hG hff ht
  obtain ⟨hlt, hpre⟩ := omnitig_tail_prefix' G hw hW hC hCw hCf
  have hCnd := path_nodup G hC
  have hCx : G.src (C[W.length]'hlt) = G.src g := by
    rw [hgx]
    rcases Nat.eq_zero_or_pos W.length with h0 | hpos
    · have hWnil : W = [] := List.eq_nil_of_length_eq_zero h0
      subst hWnil
      simpa using hCw.src_eq_of_mem_head? (by simp [List.head?_eq_getElem?])
    · have hc := walk_chain_at G hC.2.1 (k := W.length) (by omega) hlt
      rw [hpre (W.length - 1) (by omega)] at hc
      rw [← hc, List.getLast_eq_getElem]
      congr 1
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [List.getElem_cons]
      simp [show W.length ≠ 0 by omega]
  have hnode : ∀ k (hk1 : 1 ≤ k) (hk : k ≤ W.length + 1),
      G.src ((f :: W ++ [g])[k]'(by simp; omega)) = G.src (C[k - 1]'(by omega)) := by
    intro k hk1 hk
    rcases Nat.lt_or_ge k (W.length + 1) with hlt' | hge
    · rw [getElem_ext_of_le hk1 (by omega), hpre (k - 1) (by omega)]
    · obtain rfl : k = W.length + 1 := by omega
      rw [getElem_ext_last, ← hCx]
      simp only [Nat.add_sub_cancel]
  have hdist : ∀ c₁ c₂ (h₁ : c₁ < C.length) (h₂ : c₂ < C.length),
      G.src C[c₁] = G.src C[c₂] → c₁ = c₂ :=
    fun c₁ c₂ h₁ h₂ h => path_src_inj G hC h₁ h₂ h
  -- Step 5: the last node of `p₂` on `W` before its end.
  let P : ℕ → Prop := fun q => ∃ hq : q < p₂.length,
    ∃ c, ∃ hc : c ≤ W.length, G.src (C[c]'(by omega)) = G.src p₂[q]
  have hP0 : P 0 := by
    refine ⟨List.length_pos_iff.mpr hp₂, 0, Nat.zero_le _, ?_⟩
    have h1 := hCw.src_eq_of_mem_head? (e := C[0]'(by omega))
      (by simp [List.head?_eq_getElem?])
    have h2 := hp₂w.src_eq_of_mem_head?
      (by simp [List.head?_eq_getElem?] : p₂[0]'(List.length_pos_iff.mpr hp₂) ∈ p₂.head?)
    rw [h1, h2]
  have hq₀ : P (Nat.findGreatest P p₂.length) := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ∀ q', Nat.findGreatest P p₂.length < q' → q' ≤ p₂.length → ¬P q' :=
    fun q' h1 h2 => Nat.findGreatest_is_greatest h1 h2
  set q₀ := Nat.findGreatest P p₂.length with hq₀def
  obtain ⟨hq₀lt, a, ha, hasrc⟩ := hq₀
  have haW : a < W.length := by
    rcases Nat.lt_or_ge a W.length with h | h
    · exact h
    · obtain rfl : a = W.length := by omega
      exact absurd (hasrc.symm.trans hCx) (hnotx q₀ hq₀lt)
  set PW := p₂.drop q₀ with hPWdef
  have hPW : IsPath G PW := hp₂path.drop q₀ hq₀lt
  have hPWw := hp₂w.drop q₀ hq₀lt
  have hPWhead : p₂[q₀] ∈ PW.head? := by
    simp [PW, List.head?_eq_getElem?, List.getElem?_drop]
  have hPWlast : l ∈ PW.getLast? := by
    simpa [PW, List.getLast?_drop, Nat.not_le.mpr hq₀lt] using hl₂
  have hfPW : f ∉ PW := fun h => hfp₂ (List.mem_of_mem_drop h)
  have htgtC : G.tgt l = G.src (C[i - 1]'(by omega)) := by
    rw [htgt, hnode i hi hin]
  have hprevC : (f :: W ++ [g])[i - 1]'(by simp; omega) = C[i - 2]'(by omega) := by
    rw [hprev, hpre (i - 2) (by omega)]
  -- The first edge of `PW` is not the edge of `W` that leaves its first node.
  have hfirst : p₂[q₀] ≠ C[a]'(by omega) := by
    intro heq
    have hc := walk_chain_at G hC.2.1 (k := a + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hc
    rw [← heq] at hc
    rcases Nat.lt_or_ge (q₀ + 1) p₂.length with hlt₂ | hge₂
    · apply hmax (q₀ + 1) (by omega) (by omega)
      refine ⟨hlt₂, a + 1, by omega, ?_⟩
      rw [← hc]
      have := walk_chain_at G hp₂path.2.1 (k := q₀ + 1) (by omega) hlt₂
      simpa using this
    · have hlast : l = p₂[q₀] := by
        have h' : p₂[q₀] ∈ p₂.getLast? := by
          rw [List.getLast?_eq_getElem?]
          simp [show p₂.length - 1 = q₀ by omega]
        exact Option.mem_unique hl₂ h'
      have hidx := hdist (a + 1) (i - 1) (by omega) (by omega) (by rw [← hc, ← hlast, htgtC])
      apply hlne
      rw [hprevC, hlast, heq]
      simp only [show a = i - 2 by omega]
  have havoid : (C[a]'(by omega)) ∉ PW := by
    intro hmem
    obtain ⟨r, hr, hre⟩ := List.mem_iff_getElem.mp hmem
    simp only [PW, List.getElem_drop] at hre
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0
      exact hfirst (by simpa using hre)
    · apply hmax (q₀ + r) (by omega) (by simp [PW] at hr; omega)
      exact ⟨by simp [PW] at hr; omega, a, ha, by rw [hre]⟩
  have hh1 : G.src ((f :: W)[1]'(by simp; omega)) = G.tgt f :=
    (List.isChain_iff_getElem.mp hw.2.1 0 (by simp; omega)).symm
  rcases Nat.lt_or_ge (a + 1) i with hai | hai
  · -- Step 6a: the forward case contradicts the omnitig `f :: W` at `(1, a + 1)`.
    have hCd := hCw.drop (i - 1) (by omega)
    have hZ : WalkFrom G (G.src p₂[q₀]) (G.tgt f) (PW ++ C.drop (i - 1)) := by
      refine hPWw.append ?_
      rw [hnode i hi hin]
      exact hCd
    have hZa : (C[a]'(by omega)) ∉ PW ++ C.drop (i - 1) := by
      simp only [List.mem_append, not_or]
      refine ⟨havoid, fun h => ?_⟩
      obtain ⟨r, hr, hre⟩ := List.mem_iff_getElem.mp h
      simp only [List.getElem_drop] at hre
      have := (hCnd.getElem_inj_iff).mp hre
      omega
    have hZl : f' ∈ (PW ++ C.drop (i - 1)).getLast? := by
      have hne : C.drop (i - 1) ≠ [] := by simp; omega
      rw [List.getLast?_append_of_ne_nil _ hne]
      simpa [List.getLast?_drop, show ¬ C.length ≤ i - 1 by omega] using hCl
    have := hw.eq_getElem_of_mem_getLast? 1 (a + 1) le_rfl (by omega) (by simp; omega)
      (PW ++ C.drop (i - 1)) (by rw [hh1]; simpa [← hpre a haW, hasrc] using hZ)
      (by simpa [← hpre a haW] using hZa) hZl
    exact hff (by simpa using this)
  · -- Step 6b: the backward case is a forbidden path of `f :: W` at `(i, a + 1)`.
    exact hw.2.2 i (a + 1) hi hai (by simp; omega) PW hPW p₂[q₀] hPWhead l hPWlast
      (by simpa [← hpre a haW] using hasrc.symm)
      (by rw [htgtC]; simp [List.getElem_cons, show i ≠ 0 by omega,
        ← hpre (i - 1) (by omega)])
      (by simpa [← hpre a haW] using hfirst)
      (by rw [hprev] at hlne
          simpa [List.getElem_cons, show i - 1 ≠ 0 by omega,
            show i - 1 - 1 = i - 2 by omega] using hlne)

-- The reverse implication of the extension property.
private theorem extension_of (hG : ∀ u v : V, ∃ p, WalkFrom G u v p) {f f' : E} (hff : f' ≠ f)
    (ht : G.tgt f' = G.tgt f) {W : List E} (hw : IsOmnitig G (f :: W))
    (hW : ∀ e ∈ W, G.tgt e ≠ G.tgt f) {g : E} (hgf : g ≠ f)
    (hgx : G.src g = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)))
    (hR : ∃ p, WalkFrom G (G.tgt g) (G.tgt f) p ∧ f ∉ p)
    (hU : ∀ g', g' ≠ f → G.src g' = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)) →
      (∃ p, WalkFrom G (G.tgt g') (G.tgt f) p ∧ f ∉ p) → g' = g) :
    IsOmnitig G (f :: W ++ [g]) := by
  have hwalk : IsWalk G (f :: W ++ [g]) := by
    refine List.isChain_append.mpr ⟨hw.2.1, List.isChain_singleton g, ?_⟩
    intro x hx y hy
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil f W), Option.mem_def,
      Option.some.injEq] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy, hgx]
  refine ⟨by simp, hwalk, ?_⟩
  intro i j hi hij hj p hp f₁ hf₁ l hl hsrc htgt hf₁ne hlne
  rcases Nat.lt_or_ge j (W.length + 1) with hjlt | hjge
  · have hjw : j < (f :: W).length := by simp; omega
    have hiw : i < (f :: W).length := by simp; omega
    have him : i - 1 < (f :: W).length := by simp; omega
    exact hw.2.2 i j hi hij hjw p hp f₁ hf₁ l hl
      (by rwa [List.getElem_append_left hjw] at hsrc)
      (by rwa [List.getElem_append_left hiw] at htgt)
      (by rwa [List.getElem_append_left hjw] at hf₁ne)
      (by rwa [List.getElem_append_left him] at hlne)
  · obtain rfl : j = W.length + 1 := by simp at hj; omega
    rw [getElem_ext_last] at hsrc hf₁ne
    exact no_forbidden_last G hG hff ht hw hW hgf hwalk hgx hR hU i hi hij p hp f₁ l hf₁ hl
      hsrc htgt hf₁ne hlne

-- A walk avoiding `f` exists exactly when the endpoints coincide or a path avoiding `f` joins
-- them.
theorem exists_walk_avoiding_iff {f : E} {u v : V} :
    (∃ p, WalkFrom G u v p ∧ f ∉ p) ↔ u = v ∨ ∃ p, IsPath G p ∧ WalkFrom G u v p ∧ f ∉ p := by
  constructor
  · rintro ⟨p, hp, hpf⟩
    obtain ⟨q, hq, hqf, hqn, hqu⟩ := hp.exists_simple hpf
    by_cases hne : q = []
    · subst hne
      exact Or.inl hq
    · refine Or.inr ⟨q, ⟨hne, hq.isWalk, hqn, ?_⟩, hq, hqf⟩
      intro e he hmem
      rw [hq.src_eq_of_mem_head? he] at hmem
      exact hqu (List.mem_of_mem_dropLast hmem)
  · rintro (rfl | ⟨p, -, hp, hpf⟩)
    · exact ⟨[], rfl, by simp⟩
    · exact ⟨p, hp, hpf⟩

open Cslib.Algorithms.Lean

-- The reachability queries of one extension step: one tick per arc of `out`, returning the arcs
-- whose head the oracle `reach` accepts.
def extensionQueries (G : Multigraph V E) (reach : V → Bool) : List E → TimeM ℕ (List E)
  | [] => pure []
  | g :: gs => do
    TimeM.tick 1
    let rest ← extensionQueries G reach gs
    pure (if reach (G.tgt g) then g :: rest else rest)

/-- **Omnitig extension step with a reachability oracle.** A computation in Cslib's cost monad
`TimeM` that queries the oracle `reach` once for the head of each entry of the list `out`, at a
cost of one tick per query and no other cost, and returns `some g` when exactly one entry of `out`
has a successful query and that entry is `g`, and `none` otherwise.

Source: M. Cairo, R. Rizzi, A. I. Tomescu and E. C. Zirondelli, *Genome assembly, from practice
to theory: safe, complete and linear-time*, arXiv:2002.10498v3, the function `RightExtension` of
Algorithm 1 and Algorithm 4 (`IsOmnitigRightExtension`). Their candidates are all the arcs that
leave the end of the omnitig, including its first arc `f` when `f` leaves that end; here the
candidates are the entries of `out`. -/
def extensionStep (G : Multigraph V E) (reach : V → Bool) (out : List E) :
    TimeM ℕ (Option E) := do
  let S ← extensionQueries G reach out
  pure (if S.length = 1 then S.head? else none)

theorem extensionQueries_time (reach : V → Bool) (out : List E) :
    (extensionQueries G reach out).time = out.length := by
  induction out with
  | nil => rfl
  | cons g gs ih =>
    simp only [extensionQueries, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih,
      List.length_cons]
    omega

theorem extensionQueries_ret (reach : V → Bool) (out : List E) :
    (extensionQueries G reach out).ret = out.filter (fun g => reach (G.tgt g)) := by
  induction out with
  | nil => rfl
  | cons g gs ih =>
    simp only [extensionQueries, TimeM.ret_bind, TimeM.ret_pure, ih, List.filter_cons]

theorem extensionStep_time (reach : V → Bool) (out : List E) :
    (extensionStep G reach out).time = out.length := by
  simp [extensionStep, extensionQueries_time]

private theorem ite_head?_eq_some {S : List E} {g : E} :
    (if S.length = 1 then S.head? else none) = some g ↔ S = [g] := by
  match S with
  | [] => simp
  | [a] => simp
  | a :: b :: rest => simp

private theorem filter_eq_singleton_iff {l : List E} (hl : l.Nodup) (P : E → Bool) (g : E) :
    l.filter P = [g] ↔ g ∈ l ∧ P g ∧ ∀ b ∈ l, P b → b = g := by
  constructor
  · intro h
    have hg : g ∈ l.filter P := by rw [h]; simp
    refine ⟨List.mem_of_mem_filter hg, (List.mem_filter.mp hg).2, fun b hb hPb => ?_⟩
    have : b ∈ l.filter P := List.mem_filter.mpr ⟨hb, hPb⟩
    rw [h] at this
    simpa using this
  · rintro ⟨hg, hPg, huniq⟩
    have hnd : (l.filter P).Nodup := hl.filter P
    have hall : ∀ b ∈ l.filter P, b = g := fun b hb =>
      huniq b (List.mem_of_mem_filter hb) (List.mem_filter.mp hb).2
    have hrep := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    rw [hrep] at hnd ⊢
    have hpos : 0 < (l.filter P).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hg, hPg⟩)
    have hle := List.nodup_replicate.mp hnd
    obtain h1 : (l.filter P).length = 1 := by omega
    rw [h1]
    rfl

/-- **Extension property of omnitigs.** Let `G` be a multigraph in which every node reaches
every node by a walk, let `f` be a join arc (some arc `f' ≠ f` has the same head `h(f)`), let
`f :: W` (the walk `fW`) be an omnitig, and let `x` be the head of the last arc of `fW`. Say that an
arc `g` reaches back when a walk of `G` that avoids `f`, that is a walk of `G ∖ f`, leads from the
head of `g` to `h(f)`; the walk may be empty. Call `g` the unique candidate when `g ≠ f`, `g`
leaves `x`, `g` reaches back, and every arc `g' ≠ f` that leaves `x` and reaches back equals `g`.
Then:

1. (a) for every arc `g`, if `fWg` is an omnitig, then `g` is the unique candidate; (b) if no arc
   of `W` has head `h(f)`, then `fWg` is an omnitig for the unique candidate `g`, if there is one;
2. at most one arc `g` makes `fWg` an omnitig;
3. for every duplicate-free list `out` whose members are exactly the arcs `e ≠ f` leaving `x`,
   and every oracle `reach` that accepts a node `v` exactly when a walk of `G` avoiding `f` leads
   from `v` to `h(f)`, the step `extensionStep G reach out` costs `out.length` oracle queries,
   one per candidate arc, and, if no arc of `W` has head `h(f)`, it returns `some g` exactly when
   `fWg` is an omnitig.

The source states the equivalence of (1a) and (1b) for every omnitig `fW`, with `g` ranging over
all arcs. Both changes are needed: in the multigraph with one node and two loops `a = f` and `b`,
for `W = []` the walk `[a, b]` is an omnitig although `a` also leaves `x` and reaches back, and
for `W = [b]` the walk `[a, b, b]` is not an omnitig although `b` is the unique candidate.

Source: M. Cairo, R. Rizzi, A. I. Tomescu and E. C. Zirondelli, *Genome assembly, from practice
to theory: safe, complete and linear-time*, ICALP 2021; arXiv:2002.10498v3, Theorem 6 (Extension
Property) and its proof in Section 5. -/
theorem isOmnitig_extension_property (hG : ∀ u v : V, ∃ p, WalkFrom G u v p) {f : E}
    (hf : ∃ f', f' ≠ f ∧ G.tgt f' = G.tgt f) {W : List E} (hw : IsOmnitig G (f :: W)) :
    (∀ g, IsOmnitig G (f :: W ++ [g]) →
      g ≠ f ∧ G.src g = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)) ∧
        (∃ p, WalkFrom G (G.tgt g) (G.tgt f) p ∧ f ∉ p) ∧
        ∀ g', g' ≠ f → G.src g' = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)) →
          (∃ p, WalkFrom G (G.tgt g') (G.tgt f) p ∧ f ∉ p) → g' = g) ∧
    ((∀ e ∈ W, G.tgt e ≠ G.tgt f) → ∀ g,
      (g ≠ f ∧ G.src g = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)) ∧
        (∃ p, WalkFrom G (G.tgt g) (G.tgt f) p ∧ f ∉ p) ∧
        ∀ g', g' ≠ f → G.src g' = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)) →
          (∃ p, WalkFrom G (G.tgt g') (G.tgt f) p ∧ f ∉ p) → g' = g) →
      IsOmnitig G (f :: W ++ [g])) ∧
    (∀ g₁ g₂, IsOmnitig G (f :: W ++ [g₁]) → IsOmnitig G (f :: W ++ [g₂]) → g₁ = g₂) ∧
    ∀ out : List E, out.Nodup →
      (∀ e, e ∈ out ↔ e ≠ f ∧ G.src e = G.tgt ((f :: W).getLast (List.cons_ne_nil f W))) →
      ∀ reach : V → Bool, (∀ v, reach v = true ↔ ∃ p, WalkFrom G v (G.tgt f) p ∧ f ∉ p) →
        (extensionStep G reach out).time = out.length ∧
        ((∀ e ∈ W, G.tgt e ≠ G.tgt f) → ∀ g,
          ((extensionStep G reach out).ret = some g ↔ IsOmnitig G (f :: W ++ [g]))) := by
  obtain ⟨f', hff, ht⟩ := hf
  have hfwd : ∀ g, IsOmnitig G (f :: W ++ [g]) →
      g ≠ f ∧ G.src g = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)) ∧
        (∃ p, WalkFrom G (G.tgt g) (G.tgt f) p ∧ f ∉ p) ∧
        ∀ g', g' ≠ f → G.src g' = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)) →
          (∃ p, WalkFrom G (G.tgt g') (G.tgt f) p ∧ f ∉ p) → g' = g :=
    fun g h => extension_imp G hG hff ht h
  have hbwd : (∀ e ∈ W, G.tgt e ≠ G.tgt f) → ∀ g,
      (g ≠ f ∧ G.src g = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)) ∧
        (∃ p, WalkFrom G (G.tgt g) (G.tgt f) p ∧ f ∉ p) ∧
        ∀ g', g' ≠ f → G.src g' = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)) →
          (∃ p, WalkFrom G (G.tgt g') (G.tgt f) p ∧ f ∉ p) → g' = g) →
      IsOmnitig G (f :: W ++ [g]) :=
    fun hW g ⟨hgf, hgx, hR, hU⟩ => extension_of G hG hff ht hw hW hgf hgx hR hU
  refine ⟨hfwd, hbwd, fun g₁ g₂ h₁ h₂ => ?_, fun out hnd hout reach hreach =>
    ⟨extensionStep_time G reach out, fun hW g => ?_⟩⟩
  · obtain ⟨-, -, -, hU₁⟩ := hfwd g₁ h₁
    obtain ⟨hg₂f, hg₂x, hR₂, -⟩ := hfwd g₂ h₂
    exact (hU₁ g₂ hg₂f hg₂x hR₂).symm
  · rw [show IsOmnitig G (f :: W ++ [g]) ↔ _ from ⟨hfwd g, hbwd hW g⟩]
    simp only [extensionStep, TimeM.ret_bind, TimeM.ret_pure, extensionQueries_ret]
    rw [ite_head?_eq_some, filter_eq_singleton_iff hnd, hout, hreach]
    constructor
    · rintro ⟨⟨hgf, hgx⟩, hR, hU⟩
      exact ⟨hgf, hgx, hR, fun g' hg'f hg'x hR' =>
        hU g' ((hout g').mpr ⟨hg'f, hg'x⟩) ((hreach _).mpr hR')⟩
    · rintro ⟨hgf, hgx, hR, hU⟩
      exact ⟨⟨hgf, hgx⟩, hR, fun b hb hRb =>
        hU b ((hout b).mp hb).1 ((hout b).mp hb).2 ((hreach _).mp hRb)⟩

end Cslib.Bioinformatics.Assembly.Omnitig
