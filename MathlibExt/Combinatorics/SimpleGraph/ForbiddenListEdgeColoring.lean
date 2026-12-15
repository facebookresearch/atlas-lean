/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Basic
public import Mathlib.Basic.Real.Basic
import MathlibExt.Combinatorics.SimpleGraph.HallTutteMatchings
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-!
# Edge colourings that avoid forbidden lists

Lemma 9.2 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698). A graph is
a finite set of two-element vertex sets. If every edge meets a small vertex set `U`, every vertex
`w` forbids a small list `C_w` of colours, few vertices forbid each colour, and every vertex has
degree at most `|C| - |C_w|`, then the graph has a proper edge colouring from `C` in which no edge
gets a colour forbidden at one of its ends. The proof colours the edges at the vertices of `U`
one vertex at a time, each step by a matching from `exists_injective_of_le_add_minDegree`
(Observation 9.1 of the paper).

## Main results

* `exists_isProperEdgeColoring_avoiding_lists`: Lemma 9.2 of the paper.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset

variable {V : Type*} [DecidableEq V]

/-- A two-element set containing `u` is `{u, v}` for some `v ≠ u`. -/
private lemma eq_pair_of_card_eq_two {e : Finset V} {u : V} (he : e.card = 2) (hu : u ∈ e) :
    ∃ v, v ≠ u ∧ e = {u, v} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 he
  rcases Finset.mem_insert.1 hu with rfl | hu
  · exact ⟨y, hxy.symm, rfl⟩
  · rw [Finset.mem_singleton] at hu
    subst hu
    exact ⟨x, hxy, Finset.pair_comm _ _⟩

/-- In a graph, a vertex `v ∉ W` lies on at most `|W|` edges that meet `W`. -/
private lemma card_filter_mem_le {G : Finset (Finset V)} (hG : ∀ e ∈ G, e.card = 2)
    (W : Finset V) (v : V) (hv : v ∉ W) :
    ((G.filter fun e => (e ∩ W).Nonempty).filter (v ∈ ·)).card ≤ W.card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le (s := W)
    (f := fun x => ({v, x} : Finset V)))
  intro e he
  simp only [Finset.mem_filter] at he
  obtain ⟨⟨heG, x, hx⟩, hve⟩ := he
  rw [Finset.mem_inter] at hx
  obtain ⟨w, -, rfl⟩ := eq_pair_of_card_eq_two (hG e heG) hve
  rcases Finset.mem_insert.1 hx.1 with rfl | hxw
  · exact absurd hx.2 hv
  · rw [Finset.mem_singleton] at hxw
    subst hxw
    exact Finset.mem_image.2 ⟨x, hx.2, rfl⟩

variable [Fintype V]

/-- **Edge colourings avoiding forbidden lists** (Lemma 9.2 of Kang–Kelly–Kühn–Methuku–Osthus).
Let $\delta$ be a real number, let $V$ be a finite set of $n$ vertices, and let $G$ be a graph on
$V$, given as a set of two-element subsets of $V$; $d_G(w)$ is the number of edges containing $w$.
Let $K$ be a nonempty set of colours, let $C \subseteq K$ be a finite set with
$|C| \ge 7 \delta n$, and for every vertex $w$ let $C_w \subseteq K$ be a finite set, such that
(i) $d_G(w) + |C_w| \le |C|$ for every vertex $w$;
(ii) some vertex set $U$ with $|U| \le \delta n$ meets every edge of $G$;
(iii) $|C_w| \le \delta n$ for every vertex $w$;
(iv) $|\{w \in V : c \in C_w\}| \le \delta n$ for every colour $c \in K$.
Then there is a map $\varphi$ from the subsets of $V$ to $K$ that is a proper edge colouring of
$G$ (distinct edges sharing a vertex get distinct colours) with
$\varphi(uv) \in C \setminus (C_u \cup C_v)$ for every edge $uv$.

The paper also assumes $\delta \in (0, 1)$ and $C_w \subseteq C$; neither is needed. The set $K$
of colours is assumed nonempty, because the colouring is a total map on vertex sets.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku, D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Lemma 9.2. -/
theorem exists_isProperEdgeColoring_avoiding_lists (δ : ℝ) (G : Finset (Finset V))
    (hG : ∀ e ∈ G, e.card = 2) {κ : Type*} [DecidableEq κ] [Nonempty κ] (C : Finset κ)
    (hC : 7 * δ * Fintype.card V ≤ C.card) (Cw : V → Finset κ)
    (h1 : ∀ w, degree G w + (Cw w).card ≤ C.card) (U : Finset V)
    (hU : (U.card : ℝ) ≤ δ * Fintype.card V) (hcov : ∀ e ∈ G, (e ∩ U).Nonempty)
    (h3 : ∀ w, ((Cw w).card : ℝ) ≤ δ * Fintype.card V)
    (h4 : ∀ c, ((univ.filter fun w => c ∈ Cw w).card : ℝ) ≤ δ * Fintype.card V) :
    ∃ φ : Finset V → κ, IsProperEdgeColoring G φ ∧
      ∀ e ∈ G, φ e ∈ C ∧ ∀ w ∈ e, φ e ∉ Cw w := by
  classical
  set n : ℝ := (Fintype.card V : ℝ) with hn
  suffices key : ∃ φ : Finset V → κ,
      IsProperEdgeColoring (G.filter fun e => (e ∩ U).Nonempty) φ ∧
      ∀ e ∈ G.filter (fun e => (e ∩ U).Nonempty), φ e ∈ C ∧ ∀ w ∈ e, φ e ∉ Cw w by
    rwa [Finset.filter_true_of_mem hcov] at key
  refine Finset.induction_on' (motive := fun W => ∃ φ : Finset V → κ,
      IsProperEdgeColoring (G.filter fun e => (e ∩ W).Nonempty) φ ∧
      ∀ e ∈ G.filter (fun e => (e ∩ W).Nonempty), φ e ∈ C ∧ ∀ w ∈ e, φ e ∉ Cw w) U ?_ ?_
  · refine ⟨fun _ => Classical.arbitrary κ, ?_, ?_⟩
    · unfold IsProperEdgeColoring
      intro e he
      simp at he
    · intro e he
      simp at he
  intro u W huU hWU huW ih
  obtain ⟨φ, hprop, hlist⟩ := ih
  have hWn : (W.card : ℝ) ≤ δ * n :=
    (by exact_mod_cast Finset.card_le_card hWU : (W.card : ℝ) ≤ U.card).trans hU
  -- the edges coloured so far, and the colours they put at each vertex
  obtain ⟨GW, hGW⟩ : ∃ GW : Finset (Finset V), GW = G.filter fun e => (e ∩ W).Nonempty :=
    ⟨_, rfl⟩
  rw [← hGW] at hprop hlist
  have hmemGW : ∀ e, e ∈ GW ↔ e ∈ G ∧ (e ∩ W).Nonempty := by
    intro e
    rw [hGW, Finset.mem_filter]
  obtain ⟨Cstar, hCstar⟩ : ∃ Cstar : V → Finset κ,
      ∀ v, Cstar v = (GW.filter (v ∈ ·)).image φ := ⟨_, fun _ => rfl⟩
  have hmemCstar : ∀ v c, c ∈ Cstar v ↔ ∃ e ∈ GW, v ∈ e ∧ φ e = c := by
    intro v c
    rw [hCstar]
    simp only [Finset.mem_image, Finset.mem_filter, and_assoc]
  -- the new edges, at `u` and not yet coloured, and the colours available at `u`
  obtain ⟨A, hA⟩ : ∃ A : Finset (Finset V),
      A = (G.filter (u ∈ ·)).filter fun e => ¬ (e ∩ W).Nonempty := ⟨_, rfl⟩
  have hmemA : ∀ e, e ∈ A ↔ (e ∈ G ∧ u ∈ e) ∧ ¬ (e ∩ W).Nonempty := by
    intro e
    rw [hA, Finset.mem_filter, Finset.mem_filter]
  obtain ⟨B, hB⟩ : ∃ B : Finset κ, B = C \ (Cw u ∪ Cstar u) := ⟨_, rfl⟩
  have hmemB : ∀ c, c ∈ B ↔ c ∈ C ∧ c ∉ Cw u ∧ c ∉ Cstar u := by
    intro c
    rw [hB, Finset.mem_sdiff, Finset.mem_union, not_or]
  -- an edge `e` may get colour `c` when `c` is neither forbidden nor used at an end of `e`
  obtain ⟨r, hr⟩ : ∃ r : Finset V → κ → Prop,
      ∀ e c, r e c ↔ ∀ w ∈ e, c ∉ Cw w ∧ c ∉ Cstar w := ⟨_, fun _ _ => Iff.rfl⟩
  have hApair : ∀ e ∈ A, ∃ v, v ≠ u ∧ v ∉ W ∧ e = {u, v} := by
    intro e he
    obtain ⟨⟨heG, hue⟩, heW⟩ := (hmemA e).1 he
    obtain ⟨v, hvu, rfl⟩ := eq_pair_of_card_eq_two (hG e heG) hue
    exact ⟨v, hvu, fun hvW => heW ⟨v, Finset.mem_inter.2 ⟨by simp, hvW⟩⟩, rfl⟩
  have hCstar_le : ∀ v ∉ W, ((Cstar v).card : ℝ) ≤ δ * n := by
    intro v hv
    have h : (Cstar v).card ≤ W.card := by
      rw [hCstar, hGW]
      exact Finset.card_image_le.trans (card_filter_mem_le hG W v hv)
    exact (by exact_mod_cast h : ((Cstar v).card : ℝ) ≤ W.card).trans hWn
  -- each colour is used at most `2 |W|` times at vertices
  have hEc : ∀ c, (univ.filter fun v => c ∈ Cstar v).card ≤ 2 * W.card := by
    intro c
    obtain ⟨Ec, hEc⟩ : ∃ Ec : Finset (Finset V), Ec = GW.filter fun e => φ e = c := ⟨_, rfl⟩
    have hmemEc : ∀ e, e ∈ Ec ↔ e ∈ GW ∧ φ e = c := by
      intro e
      rw [hEc, Finset.mem_filter]
    have hsub1 : (univ.filter fun v => c ∈ Cstar v) ⊆ Ec.biUnion id := by
      intro v hv
      rw [Finset.mem_filter] at hv
      obtain ⟨e, heGW, hve, hφ⟩ := (hmemCstar v c).1 hv.2
      exact Finset.mem_biUnion.2 ⟨e, (hmemEc e).2 ⟨heGW, hφ⟩, hve⟩
    have hsub2 : Ec ⊆ W.biUnion fun w => Ec.filter (w ∈ ·) := by
      intro e he
      obtain ⟨w, hw⟩ := ((hmemGW e).1 ((hmemEc e).1 he).1).2
      rw [Finset.mem_inter] at hw
      exact Finset.mem_biUnion.2 ⟨w, hw.2, Finset.mem_filter.2 ⟨he, hw.1⟩⟩
    have hone : ∀ w ∈ W, (Ec.filter (w ∈ ·)).card ≤ 1 := by
      intro w _
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      by_contra hab
      rw [Finset.mem_filter, hmemEc] at ha hb
      exact hprop a ha.1.1 b hb.1.1 hab ⟨w, Finset.mem_inter.2 ⟨ha.2, hb.2⟩⟩
        (ha.1.2.trans hb.1.2.symm)
    have hEcW : Ec.card ≤ W.card := by
      refine (Finset.card_le_card hsub2).trans (Finset.card_biUnion_le.trans ?_)
      calc ∑ w ∈ W, (Ec.filter (w ∈ ·)).card ≤ ∑ _w ∈ W, 1 := Finset.sum_le_sum hone
        _ = W.card := by simp
    have hbu : (Ec.biUnion id).card ≤ 2 * Ec.card := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ e ∈ Ec, (id e).card = ∑ _e ∈ Ec, 2 :=
            Finset.sum_congr rfl fun e he =>
              hG e ((hmemGW e).1 ((hmemEc e).1 he).1).1
        _ ≤ 2 * Ec.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have := Finset.card_le_card hsub1
    omega
  -- Hall's condition through Observation 9.1
  have hAB : A.card ≤ B.card := by
    have hdeg : degree G u =
        ((G.filter (u ∈ ·)).filter fun e => (e ∩ W).Nonempty).card + A.card := by
      rw [hA, Finset.card_filter_add_card_filter_not]
      rfl
    have hCs : (Cstar u).card ≤ ((G.filter (u ∈ ·)).filter fun e => (e ∩ W).Nonempty).card := by
      rw [hCstar, hGW, Finset.filter_comm]
      exact Finset.card_image_le
    have hB1 := Finset.le_card_sdiff (Cw u ∪ Cstar u) C
    have hB2 := Finset.card_union_le (Cw u) (Cstar u)
    have := h1 u
    rw [hB]
    omega
  have hdegA : ∀ e ∈ A, ⌈3 * δ * n⌉₊ ≤ (B.filter (r e)).card := by
    intro e he
    obtain ⟨v, -, hvW, rfl⟩ := hApair e he
    have hsubX : C \ (Cw u ∪ Cstar u ∪ Cw v ∪ Cstar v) ⊆ B.filter (r {u, v}) := by
      intro c hc
      rw [Finset.mem_sdiff] at hc
      simp only [Finset.mem_union, not_or] at hc
      obtain ⟨hcC, ⟨⟨hu1, hu2⟩, hv1⟩, hv2⟩ := hc
      rw [Finset.mem_filter, hmemB, hr]
      refine ⟨⟨hcC, hu1, hu2⟩, fun w hw => ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact ⟨hu1, hu2⟩
      · rw [Finset.mem_singleton] at hw
        subst hw
        exact ⟨hv1, hv2⟩
    have hcard1 := Finset.card_le_card hsubX
    have hcard2 := Finset.le_card_sdiff (Cw u ∪ Cstar u ∪ Cw v ∪ Cstar v) C
    have hcard3 : (Cw u ∪ Cstar u ∪ Cw v ∪ Cstar v).card ≤
        (Cw u).card + (Cstar u).card + (Cw v).card + (Cstar v).card := by
      have h5 := Finset.card_union_le (Cw u ∪ Cstar u ∪ Cw v) (Cstar v)
      have h6 := Finset.card_union_le (Cw u ∪ Cstar u) (Cw v)
      have h7 := Finset.card_union_le (Cw u) (Cstar u)
      omega
    have hnat : C.card ≤ (B.filter (r {u, v})).card +
        ((Cw u).card + (Cstar u).card + (Cw v).card + (Cstar v).card) := by
      omega
    have hR : (C.card : ℝ) ≤ (B.filter (r {u, v})).card +
        ((Cw u).card + (Cstar u).card + (Cw v).card + (Cstar v).card) := by
      exact_mod_cast hnat
    have := h3 u
    have := h3 v
    have := hCstar_le u huW
    have := hCstar_le v hvW
    exact Nat.ceil_le.2 (by linarith)
  have hdegB : ∀ c ∈ B, A.card - ⌊3 * δ * n⌋₊ ≤ (A.filter fun e => r e c).card := by
    intro c hc
    obtain ⟨-, hcu1, hcu2⟩ := (hmemB c).1 hc
    have hbad : (A.filter fun e => ¬ r e c) ⊆
        ((univ.filter fun v => c ∈ Cw v) ∪ (univ.filter fun v => c ∈ Cstar v)).image
          (fun v => ({u, v} : Finset V)) := by
      intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨heA, hnr⟩ := he
      obtain ⟨v, -, -, rfl⟩ := hApair e heA
      rw [hr] at hnr
      by_cases hvbad : c ∈ Cw v ∨ c ∈ Cstar v
      · exact Finset.mem_image.2 ⟨v, by rcases hvbad with h | h <;> simp [h], rfl⟩
      · exfalso
        apply hnr
        intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact ⟨hcu1, hcu2⟩
        · rw [Finset.mem_singleton] at hw
          subst hw
          exact not_or.1 hvbad
    have hcount1 := Finset.card_le_card hbad
    have hcount2 := Finset.card_image_le
      (s := (univ.filter fun v => c ∈ Cw v) ∪ (univ.filter fun v => c ∈ Cstar v))
      (f := fun v => ({u, v} : Finset V))
    have hcount3 := Finset.card_union_le (univ.filter fun v => c ∈ Cw v)
      (univ.filter fun v => c ∈ Cstar v)
    have hcount4 := hEc c
    have hsplit : A.card ≤ (A.filter fun e => r e c).card + (A.filter fun e => ¬ r e c).card := by
      refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
      intro e he
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h : r e c
      · exact Or.inl ⟨he, h⟩
      · exact Or.inr ⟨he, h⟩
    have hfl : (univ.filter fun v => c ∈ Cw v).card + 2 * W.card ≤ ⌊3 * δ * n⌋₊ := by
      apply Nat.le_floor
      push_cast
      have := h4 c
      linarith
    omega
  have hδ : A.card ≤ ⌈3 * δ * n⌉₊ + (A.card - ⌊3 * δ * n⌋₊) := by
    have := Nat.floor_le_ceil (3 * δ * n)
    omega
  obtain ⟨g, hginj, hg⟩ := MathlibExt.Combinatorics.Matching.exists_injective_of_le_add_minDegree
    r A B _ _ hdegA hdegB hAB hδ
  -- colour the new edges by the matching `g`
  have hnew : ∀ e ∈ G.filter (fun e => (e ∩ insert u W).Nonempty), e ∈ GW ∨ e ∈ A := by
    intro e he
    rw [Finset.mem_filter] at he
    by_cases heW : (e ∩ W).Nonempty
    · exact Or.inl ((hmemGW e).2 ⟨he.1, heW⟩)
    · right
      obtain ⟨x, hx⟩ := he.2
      rw [Finset.mem_inter, Finset.mem_insert] at hx
      rcases hx.2 with rfl | hxW
      · exact (hmemA _).2 ⟨⟨he.1, hx.1⟩, heW⟩
      · exact absurd ⟨x, Finset.mem_inter.2 ⟨hx.1, hxW⟩⟩ heW
  have hGWnotA : ∀ e ∈ GW, e ∉ A := fun e he heA => ((hmemA e).1 heA).2 ((hmemGW e).1 he).2
  have hφA : ∀ e (h : e ∈ A), (if h' : e ∈ A then g ⟨e, h'⟩ else φ e) = g ⟨e, h⟩ := by
    intro e h
    simp [h]
  have hφGW : ∀ e ∈ GW, (if h' : e ∈ A then g ⟨e, h'⟩ else φ e) = φ e := by
    intro e he
    simp [hGWnotA e he]
  refine ⟨fun e => if h : e ∈ A then g ⟨e, h⟩ else φ e, ?_, ?_⟩
  · unfold IsProperEdgeColoring
    intro e he e' he' hne hint
    dsimp only
    obtain ⟨x, hx⟩ := hint
    rw [Finset.mem_inter] at hx
    rcases hnew e he with heGW | heA <;> rcases hnew e' he' with he'GW | he'A
    · rw [hφGW e heGW, hφGW e' he'GW]
      exact hprop e heGW e' he'GW hne ⟨x, Finset.mem_inter.2 hx⟩
    · rw [hφGW e heGW, hφA e' he'A]
      intro heq
      have hr' := (hr e' _).1 (hg ⟨e', he'A⟩).2 x hx.2
      exact hr'.2 ((hmemCstar x _).2 ⟨e, heGW, hx.1, heq⟩)
    · rw [hφA e heA, hφGW e' he'GW]
      intro heq
      have hr' := (hr e _).1 (hg ⟨e, heA⟩).2 x hx.1
      exact hr'.2 ((hmemCstar x _).2 ⟨e', he'GW, hx.2, heq.symm⟩)
    · rw [hφA e heA, hφA e' he'A]
      intro heq
      exact hne (congrArg Subtype.val (hginj heq))
  · intro e he
    dsimp only
    rcases hnew e he with heGW | heA
    · rw [hφGW e heGW]
      exact hlist e heGW
    · rw [hφA e heA]
      obtain ⟨hgB, hgr⟩ := hg ⟨e, heA⟩
      exact ⟨((hmemB _).1 hgB).1, fun w hw => ((hr e _).1 hgr w hw).1⟩

end MathlibExt.Combinatorics.LinearHypergraph
