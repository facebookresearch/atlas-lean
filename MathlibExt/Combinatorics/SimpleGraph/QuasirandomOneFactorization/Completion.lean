/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.QuasirandomOneFactorization.Kempe
public import MathlibExt.Combinatorics.SimpleGraph.QuasirandomOneFactorization.AlternatingPaths
import MathlibExt.Combinatorics.SimpleGraph.HallTutteMatchings
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Steps 1, 3 and 4 of Shan's proof

The remaining steps of the proof of Theorem 3.3 of S. Shan, *Chromatic index of dense quasirandom
graphs*, J. Combin. Theory Ser. B 157 (2022), 429–450, for graphs, and their assembly.

Let $G$ be $d$-regular and let $A$ be half of the vertices. Step 1 colours the edges inside the
two halves with $k = \Delta + 1$ colours ($\Delta$ the maximum degree of that inner graph) so that
every colour class has as many edges inside $A$ as outside $A$ (Vizing's theorem and equalized
colourings, `exists_balanced_isProperSym2Coloring`). Step 2
(`exists_perfect_matchings_of_alternating_paths`) turns these classes into perfect matchings,
leaving a few inner edges uncoloured. Step 3 colours the uncoloured inner edges with $\ell$ new
colours, again balanced, and completes every new colour class to a perfect matching with edges
between the halves, using Hall's theorem (Lemma 2.4 of Shan, `exists_injective_of_dense`). Step 4
colours the remaining edges, which form a regular bipartite graph, by Kőnig's theorem
(`exists_isProperSym2Coloring_of_perfectMatchings`).

`exists_isProperSym2Coloring_of_parameters` states the whole argument with explicit natural-number
parameters; every hypothesis is an inequality between them or a density condition between the two
halves, which lower regularity supplies.

## Main results

* `exists_injective_of_dense`: Lemma 2.4 of Shan for a bipartite graph between the halves.
* `exists_perfect_extension`: extending a matching to a perfect matching by a bijection between
  the unmatched vertices of the two halves.
* `exists_completion_matchings`: Step 3.
* `exists_isProperSym2Coloring_of_parameters`: Steps 1–4.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.QuasirandomOneFactorization

open Finset
open MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted (IsProperSym2Coloring)

variable {V : Type*}

section ColorClasses

variable [Fintype V] [DecidableEq V] {K : Type*} [DecidableEq K] {H : _root_.SimpleGraph V}
  [DecidableRel H.Adj]
  {c : Sym2 V → K}

-- In a proper colouring, the colour-$l$ degree of $v$ is $0$ if $v$ is unmatched in colour $l$
-- and $1$ otherwise.
private theorem colorDegree_eq_ite (hc : IsProperSym2Coloring H c) (l : K) (v : V) :
    colorDegree H c l v = if colorClassMap H c l v = v then 0 else 1 := by
  unfold colorDegree
  split_ifs with h
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro w - ⟨hadj, hw⟩
    have := colorClassMap_eq_of_adj hc hadj hw
    rw [h] at this
    exact H.ne_of_adj hadj this
  · rw [card_eq_one]
    refine ⟨colorClassMap H c l v, ?_⟩
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hadj, hw⟩
      exact (colorClassMap_eq_of_adj hc hadj hw).symm
    · rintro rfl
      exact colorClassMap_spec h

-- The vertices of $S$ matched in colour $l$ are counted by the colour-$l$ degrees.
theorem card_filter_colorClassMap_ne (hc : IsProperSym2Coloring H c) (l : K) (S : Finset V) :
    (S.filter fun v => ¬ colorClassMap H c l v = v).card = ∑ v ∈ S, colorDegree H c l v := by
  rw [card_filter]
  refine sum_congr rfl fun v _ => ?_
  rw [colorDegree_eq_ite hc]
  split_ifs <;> rfl

omit [DecidableEq K] in
-- The colours matched at $v$ are counted by the degree of $v$.
theorem card_filter_colorClassMap_ne_univ [Fintype K] (hc : IsProperSym2Coloring H c) (v : V) :
    (univ.filter fun l => ¬ colorClassMap H c l v = v).card = H.degree v := by
  classical
  rw [card_filter, ← sum_colorDegree_eq_degree H c v]
  refine sum_congr rfl fun l _ => ?_
  rw [colorDegree_eq_ite hc]
  split_ifs <;> rfl

end ColorClasses

-- A matching of a subgraph is a matching of the graph.
theorem IsMatchingMap.mono {G H : _root_.SimpleGraph V} {f : V → V} (hf : IsMatchingMap H f)
    (hle : H ≤ G) : IsMatchingMap G f :=
  ⟨hf.invol, fun v hv => hle (hf.adj v hv)⟩

-- **Colour classes are edge-disjoint.**
private theorem pairwiseEdgeDisjoint_colorClassMap {K : Type*} {H : _root_.SimpleGraph V}
    {c : Sym2 V → K} :
    PairwiseEdgeDisjoint (colorClassMap H c) := by
  intro j j' hjj' v hv heq
  obtain ⟨-, h1⟩ := colorClassMap_spec hv
  have hv' : colorClassMap H c j' v ≠ v := by
    rw [← heq]
    exact hv
  obtain ⟨-, h2⟩ := colorClassMap_spec hv'
  rw [heq] at h1
  exact hjj' (h1.symm.trans h2)

section Hall

variable {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

/-- **Perfect matchings between dense sets.** Let $G$ be a simple graph on a vertex set $V$, let
$X, Y \subseteq V$ be finite sets with $|X| = |Y|$, let $P$ be a binary relation on $V$ (the
allowed pairs), and let $\gamma, \delta_0$ be natural numbers. Suppose that

- every $x \in X$ has at least $\delta_0$ elements $y \in Y$ with $P(x, y)$;
- every $y \in Y$ has at least $\delta_0$ elements $x \in X$ with $P(x, y)$, and at most
  $\gamma$ elements $x \in X$ adjacent to $y$ with $P(x, y)$ false;
- for all $S \subseteq X$ and $S' \subseteq Y$ with $|S| > \delta_0$ and $|S'| > \delta_0$, more
  than $\gamma |S'|$ pairs $(s, s') \in S \times S'$ have $s$ adjacent to $s'$.

Then there is an injective map $h : X \to V$ with $h(x) \in Y$ and $P(x, h(x))$ for every
$x \in X$.

Source: S. Shan, *Chromatic index of dense quasirandom graphs*, J. Combin. Theory Ser. B 157
(2022), 429–450, Lemma 2.4, graph case.
-/
theorem exists_injective_of_dense (X Y : Finset V) (hXY : X.card = Y.card) (P : V → V → Prop)
    [DecidableRel P] {γ δ0 : ℕ}
    (hdegX : ∀ x ∈ X, δ0 ≤ (Y.filter fun y => P x y).card)
    (hdegY : ∀ y ∈ Y, δ0 ≤ (X.filter fun x => P x y).card)
    (hforbY : ∀ y ∈ Y, (X.filter fun x => G.Adj x y ∧ ¬ P x y).card ≤ γ)
    (hdense : ∀ S ⊆ X, ∀ S' ⊆ Y, δ0 < S.card → δ0 < S'.card →
      γ * S'.card < ((S ×ˢ S').filter fun q => G.Adj q.1 q.2).card) :
    ∃ h : X → V, Function.Injective h ∧ ∀ x, h x ∈ Y ∧ P x (h x) := by
  classical
  refine MathlibExt.Combinatorics.Matching.exists_injective_of_card_le_card_biUnion P X Y ?_
  intro S hS
  by_contra hlt
  push Not at hlt
  have hNY : (S.biUnion fun a => Y.filter (P a)) ⊆ Y :=
    biUnion_subset.mpr fun a _ => filter_subset _ _
  obtain ⟨x, hx⟩ : S.Nonempty := by
    rw [← card_pos]
    omega
  have hδS : δ0 < S.card := by
    have h1 := hdegX x (hS hx)
    have h2 : (Y.filter fun y => P x y).card ≤ (S.biUnion fun a => Y.filter (P a)).card :=
      card_le_card (subset_biUnion_of_mem (fun a => Y.filter (P a)) hx)
    omega
  have hB1c : (Y \ S.biUnion fun a => Y.filter (P a)).card =
      Y.card - (S.biUnion fun a => Y.filter (P a)).card := card_sdiff_of_subset hNY
  have hXS : (X \ S).card = X.card - S.card := card_sdiff_of_subset hS
  have hSX := card_le_card hS
  have hNYc := card_le_card hNY
  obtain ⟨b, hb⟩ : (Y \ S.biUnion fun a => Y.filter (P a)).Nonempty := by
    rw [← card_pos]
    omega
  have hδB : δ0 < (Y \ S.biUnion fun a => Y.filter (P a)).card := by
    have hb' := mem_sdiff.mp hb
    have h1 := hdegY b hb'.1
    have h2 : (X.filter fun x => P x b) ⊆ X \ S := by
      intro x hx'
      rw [mem_filter] at hx'
      rw [mem_sdiff]
      refine ⟨hx'.1, fun hxS => hb'.2 ?_⟩
      exact mem_biUnion.mpr ⟨x, hxS, mem_filter.mpr ⟨hb'.1, hx'.2⟩⟩
    have := card_le_card h2
    omega
  have hd := hdense S hS _ sdiff_subset hδS hδB
  have hle : ((S ×ˢ (Y \ S.biUnion fun a => Y.filter (P a))).filter
      fun q => G.Adj q.1 q.2).card ≤ γ * (Y \ S.biUnion fun a => Y.filter (P a)).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := Y \ S.biUnion fun a => Y.filter (P a))
      (fun q hq => (mem_product.mp (mem_filter.mp hq).1).2)]
    calc _ ≤ ∑ _b ∈ Y \ S.biUnion (fun a => Y.filter (P a)), γ := by
          refine sum_le_sum fun b hb => ?_
          have hb' := mem_sdiff.mp hb
          refine le_trans (card_le_card_of_injOn Prod.fst (fun q hq => ?_)
            (fun q hq q' hq' hqq => ?_)) (hforbY b hb'.1)
          · rw [mem_coe, mem_filter, mem_filter] at hq
            rw [mem_coe, mem_filter]
            obtain ⟨⟨hqp, hqadj⟩, hq2⟩ := hq
            obtain ⟨hq1S, -⟩ := mem_product.mp hqp
            refine ⟨hS hq1S, by rw [← hq2]; exact hqadj, fun hP => hb'.2 ?_⟩
            exact mem_biUnion.mpr ⟨q.1, hq1S, mem_filter.mpr ⟨hb'.1, hP⟩⟩
          · rw [mem_coe, mem_filter] at hq hq'
            exact Prod.ext hqq (hq.2.trans hq'.2.symm)
      _ = γ * (Y \ S.biUnion fun a => Y.filter (P a)).card := by
          rw [sum_const, smul_eq_mul, mul_comm]
  exact absurd hd (not_lt.mpr hle)

end Hall

section Extension

variable {G : _root_.SimpleGraph V}

/-- **Completing a matching.** Let $G$ be a simple graph on a vertex set $V$ and let
$g : V \to V$ be the partner map of a matching of $G$: $g(g(v)) = v$ for every $v$, and $v$ is
adjacent to $g(v)$ whenever $g(v) \ne v$. Let $X, Y \subseteq V$ be disjoint finite sets with
$|X| = |Y|$ such that $g(v) = v$ if and only if $v \in X \cup Y$. Let $P$ be a binary relation
on $V$ such that $P(x, y)$ implies that $x$ is adjacent to $y$, and let $h : X \to V$ be
injective with $h(x) \in Y$ and $P(x, h(x))$ for every $x \in X$. Then there is a partner map
$F$ of a matching of $G$ with $F(v) \ne v$ for every $v$ (a perfect matching) such that
$F(v) = g(v)$ whenever $g(v) \ne v$, $F(x) \in Y$ and $P(x, F(x))$ for every $x \in X$, and
$F(y) \in X$ and $P(F(y), y)$ for every $y \in Y$. -/
theorem exists_perfect_extension {g : V → V} (hg : IsMatchingMap G g) (X Y : Finset V)
    (hdisj : Disjoint X Y) (hfix : ∀ v, g v = v ↔ v ∈ X ∨ v ∈ Y) (hXY : X.card = Y.card)
    (P : V → V → Prop) (hPadj : ∀ x y, P x y → G.Adj x y)
    (h : X → V) (hinj : Function.Injective h) (hh : ∀ x, h x ∈ Y ∧ P x (h x)) :
    ∃ F : V → V, IsMatchingMap G F ∧ (∀ v, F v ≠ v) ∧ (∀ v, g v ≠ v → F v = g v) ∧
      (∀ x ∈ X, F x ∈ Y ∧ P x (F x)) ∧ (∀ y ∈ Y, F y ∈ X ∧ P (F y) y) := by
  classical
  have hsurj : ∀ y ∈ Y, ∃ x : X, h x = y := by
    have himg : univ.image h = Y := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x, -, rfl⟩ := mem_image.mp hy
        exact (hh x).1
      · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe, hXY]
    intro y hy
    rw [← himg] at hy
    obtain ⟨x, -, hx⟩ := mem_image.mp hy
    exact ⟨x, hx⟩
  let F : V → V := fun v =>
    if hv : v ∈ X then h ⟨v, hv⟩ else if hy : ∃ x : X, h x = v then (hy.choose : V) else g v
  have hFX : ∀ v (hv : v ∈ X), F v = h ⟨v, hv⟩ := by
    intro v hv
    simp only [F]
    rw [dite_eq_left hv]
  have hFY : ∀ y ∈ Y, ∃ hm : F y ∈ X, h ⟨F y, hm⟩ = y := by
    intro y hy
    have hyX : y ∉ X := disjoint_right.mp hdisj hy
    have hex := hsurj y hy
    have hFy : F y = (hex.choose : V) := by
      simp only [F]
      rw [dite_eq_right hyX, dite_eq_left hex]
    have hm' : F y ∈ X := by rw [hFy]; exact hex.choose.2
    refine ⟨hm', ?_⟩
    have e : (⟨F y, hm'⟩ : X) = hex.choose := Subtype.ext hFy
    rw [e]
    exact hex.choose_spec
  have hFo : ∀ v, v ∉ X → v ∉ Y → F v = g v := by
    intro v hvX hvY
    have hn : ¬ ∃ x : X, h x = v := fun ⟨x, hx⟩ => hvY (hx ▸ (hh x).1)
    simp only [F]
    rw [dite_eq_right hvX, dite_eq_right hn]
  have hYX : ∀ y ∈ Y, y ∉ X := fun y hy => disjoint_right.mp hdisj hy
  have hgo : ∀ v, v ∉ X → v ∉ Y → g v ≠ v := fun v hvX hvY e => by
    rcases (hfix v).mp e with h1 | h1
    · exact hvX h1
    · exact hvY h1
  refine ⟨F, ⟨fun v => ?_, fun v hv => ?_⟩, fun v => ?_, fun v hv => ?_, fun x hx => ?_,
    fun y hy => ?_⟩
  · by_cases hvX : v ∈ X
    · have hy := (hh ⟨v, hvX⟩).1
      rw [hFX v hvX]
      obtain ⟨hm, hhm⟩ := hFY _ hy
      exact congrArg Subtype.val (hinj hhm)
    · by_cases hvY : v ∈ Y
      · obtain ⟨hm, hhm⟩ := hFY v hvY
        rw [hFX _ hm, hhm]
      · rw [hFo v hvX hvY]
        have hne := hgo v hvX hvY
        have hgg : g (g v) ≠ g v := hg.apply_ne_self hne
        have hgX : g v ∉ X := fun h1 => hgg ((hfix (g v)).mpr (Or.inl h1))
        have hgY : g v ∉ Y := fun h1 => hgg ((hfix (g v)).mpr (Or.inr h1))
        rw [hFo _ hgX hgY, hg.invol]
  · by_cases hvX : v ∈ X
    · rw [hFX v hvX]
      exact hPadj _ _ (hh ⟨v, hvX⟩).2
    · by_cases hvY : v ∈ Y
      · obtain ⟨hm, hhm⟩ := hFY v hvY
        have := (hh ⟨F v, hm⟩).2
        rw [hhm] at this
        exact (hPadj _ _ this).symm
      · rw [hFo v hvX hvY] at hv ⊢
        exact hg.adj v hv
  · by_cases hvX : v ∈ X
    · rw [hFX v hvX]
      intro e
      have hy := (hh ⟨v, hvX⟩).1
      rw [e] at hy
      exact hYX v hy hvX
    · by_cases hvY : v ∈ Y
      · obtain ⟨hm, -⟩ := hFY v hvY
        intro e
        rw [e] at hm
        exact hvX hm
      · rw [hFo v hvX hvY]
        exact hgo v hvX hvY
  · have hvX : v ∉ X := fun h1 => hv ((hfix v).mpr (Or.inl h1))
    have hvY : v ∉ Y := fun h1 => hv ((hfix v).mpr (Or.inr h1))
    exact hFo v hvX hvY
  · rw [hFX x hx]
    exact hh ⟨x, hx⟩
  · obtain ⟨hm, hhm⟩ := hFY y hy
    refine ⟨hm, ?_⟩
    have := (hh ⟨F y, hm⟩).2
    rw [hhm] at this
    exact this

end Extension


section Step3

variable [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

private theorem card_forbidden_le {κ : Type*} [Fintype κ] (f : κ → V → V) {ℓ : ℕ}
    (F : Fin ℓ → V → V) (v : V) :
    ((univ.filter fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A) ∧ ∃ i, f i v = w) ∪
      univ.image fun j => F j v).card ≤ crossColDeg G A f v + ℓ := by
  refine (card_union_le _ _).trans (add_le_add le_rfl ?_)
  exact card_image_le.trans (by rw [card_univ, Fintype.card_fin])

/-- **Step 3 of Shan's proof: completing new colour classes.** Let $G$ be a simple graph on a
finite vertex set $V$ and let $A \subseteq V$ with $|A| = |V \setminus A|$. Let $\kappa$ be a
finite set and let $(f_i)_{i \in \kappa}$ be partner maps of matchings of $G$: $f_i(f_i(v)) = v$
for every $v$, and $v$ is adjacent to $f_i(v)$ whenever $f_i(v) \ne v$. For a vertex $v$ let
$u(v)$ be the number of neighbours $w$ of $v$ on the same side of $A$ as $v$ with $f_i(v) \ne w$
for every $i$, and $x(v)$ the number of neighbours $w$ of $v$ on the other side with $f_i(v) = w$
for some $i$. Let $\ell, \gamma, \delta_0, s$ be natural numbers with $\ell > 0$ such that

- $u(v) < \ell$ and $x(v) + \ell \le \gamma$ for every vertex $v$;
- $D = \sum_{v \in A} u(v)$ equals $\sum_{v \in V \setminus A} u(v)$, and
  $2(\lfloor \lfloor D/2 \rfloor / \ell \rfloor + 1) \le s$;
- every vertex has at least $\delta_0 + \gamma + s$ neighbours on the other side of $A$;
- for all $S \subseteq A$ and $S' \subseteq V \setminus A$ with $|S| > \delta_0$ and
  $|S'| > \delta_0$, more than $\gamma |S'|$ pairs $(y, z) \in S \times S'$ have $y$ adjacent
  to $z$.

Then there are partner maps $F_0, \dots, F_{\ell-1}$ of matchings of $G$ without fixed points
(perfect matchings) that are pairwise edge-disjoint ($F_j(v) \ne F_{j'}(v)$ for $j \ne j'$),
satisfy $f_i(v) \ne F_j(v)$ for all $i$, $j$ and $v$, and such that every edge $vw$ of $G$ with
$v, w$ on the same side of $A$ and $f_i(v) \ne w$ for every $i$ has $F_j(v) = w$ for some $j$.

Source: S. Shan, *Chromatic index of dense quasirandom graphs*, J. Combin. Theory Ser. B 157
(2022), 429–450, proof of Theorem 3.3 (Step 3), for graphs.
-/
theorem exists_completion_matchings (hA : A.card = Aᶜ.card) {κ : Type*} [Fintype κ]
    (f : κ → V → V) (hf : ∀ i, IsMatchingMap G (f i))
    {ℓ : ℕ} (hℓ0 : 0 < ℓ) (hℓ : ∀ v, freeDeg G A f v < ℓ)
    (hbal : ∑ v ∈ A, freeDeg G A f v = ∑ v ∈ Aᶜ, freeDeg G A f v)
    {γ δ0 s : ℕ} (hs : 2 * ((∑ v ∈ A, freeDeg G A f v) / 2 / ℓ + 1) ≤ s)
    (hγ : ∀ v, crossColDeg G A f v + ℓ ≤ γ)
    (hcross : ∀ v, δ0 + γ + s ≤ (univ.filter fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A)).card)
    (hdense : ∀ S ⊆ A, ∀ S' ⊆ Aᶜ, δ0 < S.card → δ0 < S'.card →
      γ * S'.card < ((S ×ˢ S').filter fun q => G.Adj q.1 q.2).card) :
    ∃ F : Fin ℓ → V → V, (∀ j, IsMatchingMap G (F j)) ∧ (∀ j v, F j v ≠ v) ∧
      PairwiseEdgeDisjoint F ∧ (∀ i j v, f i v ≠ F j v) ∧
      (∀ u w, G.Adj u w → (u ∈ A ↔ w ∈ A) → (∀ i, f i u ≠ w) → ∃ j, F j u = w) := by
  classical
  let R : _root_.SimpleGraph V :=
    { Adj := fun u w => G.Adj u w ∧ (u ∈ A ↔ w ∈ A) ∧ ∀ i, f i u ≠ w
      symm := ⟨fun u w h => ⟨h.1.symm, h.2.1.symm, fun i hi => h.2.2 i ((hf i).eq_comm.mp hi)⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  have hRadj : ∀ u w, R.Adj u w ↔ G.Adj u w ∧ (u ∈ A ↔ w ∈ A) ∧ ∀ i, f i u ≠ w :=
    fun _ _ => Iff.rfl
  have hRdeg : ∀ v, R.degree v = freeDeg G A f v := by
    intro v
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    unfold freeDeg
    congr 1
    ext w
    rw [_root_.SimpleGraph.mem_neighborFinset, mem_filter, hRadj]
    exact ⟨fun h => ⟨mem_univ w, h⟩, fun h => h.2⟩
  have hRmax : R.maxDegree < ℓ := by
    have := _root_.SimpleGraph.maxDegree_le_of_forall_degree_le (G := R) (ℓ - 1)
      (fun v => by rw [hRdeg]; have := hℓ v; omega)
    omega
  have hside : ∀ u w, R.Adj u w → (u ∈ A ↔ w ∈ A) := fun u w h => ((hRadj u w).mp h).2.1
  have hbalR : ∑ v ∈ A, R.degree v = ∑ v ∈ Aᶜ, R.degree v := by
    simp only [hRdeg]
    exact hbal
  obtain ⟨c, hc, hcl⟩ := exists_balanced_isProperSym2Coloring hside hRmax hbalR
  have hRG : R ≤ G := fun u w h => ((hRadj u w).mp h).1
  have hgG : ∀ j, IsMatchingMap G (colorClassMap R c j) :=
    fun j => (isMatchingMap_colorClassMap hc j).mono hRG
  have hgdisj : PairwiseEdgeDisjoint (colorClassMap R c) := pairwiseEdgeDisjoint_colorClassMap
  have hgf : ∀ i j v, colorClassMap R c j v ≠ v → f i v ≠ colorClassMap R c j v := by
    intro i j v hv
    exact ((hRadj _ _).mp (colorClassMap_spec (H := R) (c := c) hv).1).2.2 i
  have hgcov : ∀ u w, R.Adj u w → ∃ j, colorClassMap R c j u = w :=
    fun u w h => ⟨c s(u, w), colorClassMap_eq_of_adj hc h rfl⟩
  have hDle : ∀ j : Fin ℓ, ∑ v ∈ A, colorDegree R c j v ≤ s := by
    intro j
    have := (hcl j).2.2
    rw [show ∑ v ∈ A, R.degree v = ∑ v ∈ A, freeDeg G A f v from by simp only [hRdeg]] at this
    omega
  have hcovA : ∀ j : Fin ℓ, (A.filter fun v => ¬ colorClassMap R c j v = v).card ≤ s := by
    intro j
    rw [card_filter_colorClassMap_ne hc]
    exact hDle j
  have hcovB : ∀ j : Fin ℓ, (Aᶜ.filter fun v => ¬ colorClassMap R c j v = v).card ≤ s := by
    intro j
    rw [card_filter_colorClassMap_ne hc, ← (hcl j).1]
    exact hDle j
  have hXY : ∀ j : Fin ℓ, (A.filter fun v => colorClassMap R c j v = v).card =
      (Aᶜ.filter fun v => colorClassMap R c j v = v).card := by
    intro j
    have h1 := card_filter_add_card_filter_not (s := A) (fun v => colorClassMap R c j v = v)
    have h2 := card_filter_add_card_filter_not (s := Aᶜ) (fun v => colorClassMap R c j v = v)
    rw [card_filter_colorClassMap_ne hc] at h1 h2
    have h3 := (hcl j).1
    omega
  have key : ∀ t, t ≤ ℓ → ∃ F : Fin ℓ → V → V, (∀ j, IsMatchingMap G (F j)) ∧
      (∀ j v, colorClassMap R c j v ≠ v → F j v = colorClassMap R c j v) ∧
      (∀ j : Fin ℓ, t ≤ j.val → F j = colorClassMap R c j) ∧
      (∀ j : Fin ℓ, j.val < t → ∀ v, F j v ≠ v) ∧ PairwiseEdgeDisjoint F ∧
      (∀ i j v, F j v ≠ v → f i v ≠ F j v) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨colorClassMap R c, hgG, fun _ _ _ => rfl, fun _ _ => rfl,
        fun j hj => absurd hj (Nat.not_lt_zero _), hgdisj, hgf⟩
    | succ t ih =>
      intro ht
      obtain ⟨F, hF1, hF2, hF3, hF4, hF5, hF6⟩ := ih (Nat.le_of_succ_le ht)
      let j0 : Fin ℓ := ⟨t, ht⟩
      have hFj0 : F j0 = colorClassMap R c j0 := hF3 j0 le_rfl
      let P : V → V → Prop := fun x y => G.Adj x y ∧ (∀ i, f i x ≠ y) ∧ ∀ j, F j x ≠ y
      have hforb : ∀ v w, G.Adj v w → ¬ (v ∈ A ↔ w ∈ A) → ¬ P v w →
          w ∈ ((univ.filter fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A) ∧ ∃ i, f i v = w) ∪
            univ.image fun j => F j v) := by
        intro v w hadj hcr hP
        rw [mem_union]
        by_cases h1 : ∃ i, f i v = w
        · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hadj, hcr, h1⟩)
        · right
          push Not at h1
          by_contra h2
          apply hP
          refine ⟨hadj, h1, fun j hj => h2 ?_⟩
          exact mem_image.mpr ⟨j, mem_univ _, hj⟩
      have hforb' : ∀ v w, G.Adj v w → ¬ (v ∈ A ↔ w ∈ A) → ¬ P w v →
          w ∈ ((univ.filter fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A) ∧ ∃ i, f i v = w) ∪
            univ.image fun j => F j v) := by
        intro v w hadj hcr hP
        apply hforb v w hadj hcr
        intro hP'
        apply hP
        refine ⟨hadj.symm, fun i e => hP'.2.1 i ((hf i).eq_comm.mp e),
          fun j e => hP'.2.2 j ((hF1 j).eq_comm.mp e)⟩
      have hFb : ∀ v, ((univ.filter fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A) ∧ ∃ i, f i v = w) ∪
          univ.image fun j => F j v).card ≤ γ :=
        fun v => (card_forbidden_le f F v).trans (hγ v)
      have hdegX : ∀ x ∈ A.filter (fun v => colorClassMap R c j0 v = v),
          δ0 ≤ ((Aᶜ.filter fun v => colorClassMap R c j0 v = v).filter fun y => P x y).card := by
        intro x hx
        have hxA := (mem_filter.mp hx).1
        have hsub : (univ.filter fun w => G.Adj x w ∧ ¬ (x ∈ A ↔ w ∈ A)) ⊆
            ((Aᶜ.filter fun v => colorClassMap R c j0 v = v).filter fun y => P x y) ∪
              ((Aᶜ.filter fun v => ¬ colorClassMap R c j0 v = v) ∪
                ((univ.filter fun w => G.Adj x w ∧ ¬ (x ∈ A ↔ w ∈ A) ∧ ∃ i, f i x = w) ∪
                  univ.image fun j => F j x)) := by
          intro w hw
          obtain ⟨-, hadj, hcr⟩ := mem_filter.mp hw
          have hwA : w ∈ Aᶜ := mem_compl.mpr (fun h => hcr (iff_of_true hxA h))
          rw [mem_union, mem_union]
          by_cases hfix : colorClassMap R c j0 w = w
          · by_cases hP : P x w
            · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hwA, hfix⟩, hP⟩)
            · exact Or.inr (Or.inr (hforb x w hadj hcr hP))
          · exact Or.inr (Or.inl (mem_filter.mpr ⟨hwA, hfix⟩))
        have h1 := card_le_card hsub
        have h2 := card_union_le ((Aᶜ.filter fun v => colorClassMap R c j0 v = v).filter
          fun y => P x y) ((Aᶜ.filter fun v => ¬ colorClassMap R c j0 v = v) ∪
            ((univ.filter fun w => G.Adj x w ∧ ¬ (x ∈ A ↔ w ∈ A) ∧ ∃ i, f i x = w) ∪
              univ.image fun j => F j x))
        have h3 := card_union_le (Aᶜ.filter fun v => ¬ colorClassMap R c j0 v = v)
          ((univ.filter fun w => G.Adj x w ∧ ¬ (x ∈ A ↔ w ∈ A) ∧ ∃ i, f i x = w) ∪
            univ.image fun j => F j x)
        have h4 := hcross x
        have h5 := hcovB j0
        have h6 := hFb x
        omega
      have hdegY : ∀ y ∈ Aᶜ.filter (fun v => colorClassMap R c j0 v = v),
          δ0 ≤ ((A.filter fun v => colorClassMap R c j0 v = v).filter fun x => P x y).card := by
        intro y hy
        have hyA := mem_compl.mp (mem_filter.mp hy).1
        have hsub : (univ.filter fun w => G.Adj y w ∧ ¬ (y ∈ A ↔ w ∈ A)) ⊆
            ((A.filter fun v => colorClassMap R c j0 v = v).filter fun x => P x y) ∪
              ((A.filter fun v => ¬ colorClassMap R c j0 v = v) ∪
                ((univ.filter fun w => G.Adj y w ∧ ¬ (y ∈ A ↔ w ∈ A) ∧ ∃ i, f i y = w) ∪
                  univ.image fun j => F j y)) := by
          intro w hw
          obtain ⟨-, hadj, hcr⟩ := mem_filter.mp hw
          have hwA : w ∈ A := by
            by_contra h
            exact hcr (iff_of_false hyA h)
          rw [mem_union, mem_union]
          by_cases hfix : colorClassMap R c j0 w = w
          · by_cases hP : P w y
            · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hwA, hfix⟩, hP⟩)
            · exact Or.inr (Or.inr (hforb' y w hadj hcr hP))
          · exact Or.inr (Or.inl (mem_filter.mpr ⟨hwA, hfix⟩))
        have h1 := card_le_card hsub
        have h2 := card_union_le ((A.filter fun v => colorClassMap R c j0 v = v).filter
          fun x => P x y) ((A.filter fun v => ¬ colorClassMap R c j0 v = v) ∪
            ((univ.filter fun w => G.Adj y w ∧ ¬ (y ∈ A ↔ w ∈ A) ∧ ∃ i, f i y = w) ∪
              univ.image fun j => F j y))
        have h3 := card_union_le (A.filter fun v => ¬ colorClassMap R c j0 v = v)
          ((univ.filter fun w => G.Adj y w ∧ ¬ (y ∈ A ↔ w ∈ A) ∧ ∃ i, f i y = w) ∪
            univ.image fun j => F j y)
        have h4 := hcross y
        have h5 := hcovA j0
        have h6 := hFb y
        omega
      have hforbY : ∀ y ∈ Aᶜ.filter (fun v => colorClassMap R c j0 v = v),
          ((A.filter fun v => colorClassMap R c j0 v = v).filter
            fun x => G.Adj x y ∧ ¬ P x y).card ≤ γ := by
        intro y hy
        have hyA := mem_compl.mp (mem_filter.mp hy).1
        refine le_trans (card_le_card fun x hx => ?_) (hFb y)
        obtain ⟨hxX, hadj, hP⟩ := mem_filter.mp hx
        have hxA := (mem_filter.mp hxX).1
        exact hforb' y x hadj.symm (fun h => hyA (h.mpr hxA)) hP
      obtain ⟨h, hinj, hh⟩ := exists_injective_of_dense (G := G)
        (A.filter fun v => colorClassMap R c j0 v = v)
        (Aᶜ.filter fun v => colorClassMap R c j0 v = v) (hXY j0) P hdegX hdegY hforbY
        (fun S hS S' hS' h1 h2 =>
          hdense S (hS.trans (filter_subset _ _)) S' (hS'.trans (filter_subset _ _)) h1 h2)
      have hdXY : Disjoint (A.filter fun v => colorClassMap R c j0 v = v)
          (Aᶜ.filter fun v => colorClassMap R c j0 v = v) := by
        rw [disjoint_left]
        intro v hv hv'
        exact mem_compl.mp (mem_filter.mp hv').1 (mem_filter.mp hv).1
      have hfixXY : ∀ v, colorClassMap R c j0 v = v ↔
          v ∈ A.filter (fun v => colorClassMap R c j0 v = v) ∨
            v ∈ Aᶜ.filter (fun v => colorClassMap R c j0 v = v) := by
        intro v
        simp only [mem_filter, mem_compl]
        tauto
      obtain ⟨Fn, hFn1, hFn2, hFn3, hFnX, hFnY⟩ := exists_perfect_extension (hgG j0)
        (A.filter fun v => colorClassMap R c j0 v = v)
        (Aᶜ.filter fun v => colorClassMap R c j0 v = v) hdXY hfixXY (hXY j0) P
        (fun x y hp => hp.1) h hinj hh
      have hFnfree : ∀ v, colorClassMap R c j0 v = v →
          (∀ i, f i v ≠ Fn v) ∧ (∀ j, F j v ≠ Fn v) := by
        intro v hv
        rcases (hfixXY v).mp hv with hvX | hvY
        · obtain ⟨-, hp⟩ := hFnX v hvX
          exact ⟨hp.2.1, hp.2.2⟩
        · obtain ⟨-, hp⟩ := hFnY v hvY
          exact ⟨fun i e => hp.2.1 i ((hf i).eq_comm.mp e),
            fun j e => hp.2.2 j ((hF1 j).eq_comm.mp e)⟩
      have hFnold : ∀ v, colorClassMap R c j0 v ≠ v → Fn v = F j0 v := by
        intro v hv
        rw [hFn3 v hv, hFj0]
      refine ⟨fun j => if j = j0 then Fn else F j, fun j => ?_, fun j v hv => ?_, fun j hj => ?_,
        fun j hj v => ?_, ?_, fun i j v hv => ?_⟩
      · by_cases hj : j = j0
        · simp only [hj, ↓reduceIte]
          exact hFn1
        · simp only [hj, ↓reduceIte]
          exact hF1 j
      · by_cases hj : j = j0
        · simp only [hj, ↓reduceIte]
          rw [hj] at hv
          exact hFn3 v hv
        · simp only [hj, ↓reduceIte]
          exact hF2 j v hv
      · have hj0 : j ≠ j0 := by
          intro e
          rw [e] at hj
          exact absurd hj (by simp [j0])
        simp only [hj0, ↓reduceIte]
        exact hF3 j (by omega)
      · by_cases hj' : j = j0
        · simp only [hj', ↓reduceIte]
          exact hFn2 v
        · simp only [hj', ↓reduceIte]
          have : j.val ≠ t := fun e => hj' (Fin.ext e)
          exact hF4 j (by omega) v
      · intro j1 j2 h12 v hv
        by_cases e1 : j1 = j0
        · have e2 : j2 ≠ j0 := fun e => h12 (e1.trans e.symm)
          simp only [e1, e2, ↓reduceIte] at hv ⊢
          by_cases hg : colorClassMap R c j0 v = v
          · exact Ne.symm ((hFnfree v hg).2 j2)
          · rw [hFnold v hg]
            exact hF5 j0 j2 (Ne.symm e2) v (by rw [← hFnold v hg]; exact hv)
        · by_cases e2 : j2 = j0
          · simp only [e1, e2, ↓reduceIte] at hv ⊢
            by_cases hg : colorClassMap R c j0 v = v
            · exact (hFnfree v hg).2 j1
            · rw [hFnold v hg]
              exact hF5 j1 j0 e1 v hv
          · simp only [e1, e2, ↓reduceIte] at hv ⊢
            exact hF5 j1 j2 h12 v hv
      · by_cases hj : j = j0
        · simp only [hj, ↓reduceIte] at hv ⊢
          by_cases hg : colorClassMap R c j0 v = v
          · exact (hFnfree v hg).1 i
          · rw [hFnold v hg]
            exact hF6 i j0 v (by rw [← hFnold v hg]; exact hv)
        · simp only [hj, ↓reduceIte] at hv ⊢
          exact hF6 i j v hv
  obtain ⟨F, hF1, hF2, -, hF4, hF5, hF6⟩ := key ℓ le_rfl
  refine ⟨F, hF1, fun j v => hF4 j j.isLt v, hF5, fun i j v => hF6 i j v (hF4 j j.isLt v), ?_⟩
  intro u w hadj hside' hfree
  obtain ⟨j, hj⟩ := hgcov u w ((hRadj u w).mpr ⟨hadj, hside', hfree⟩)
  refine ⟨j, ?_⟩
  rw [hF2 j u (by rw [hj]; exact (G.ne_of_adj hadj).symm), hj]

end Step3

section Assembly

variable [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

/-- **Shan's proof with explicit parameters.** Let $G$ be a simple graph on a finite vertex set
$V$ with $N = |V|$, in which every vertex has degree $d$, where $d > 0$. Let $A \subseteq V$ with
$|A| = |V \setminus A|$, and let $D_0, T, Q, U_1, L, \delta_0, s$ be natural numbers. For a vertex
$v$ let $d_{\mathrm{in}}(v)$ and $d_{\mathrm{out}}(v)$ be the numbers of neighbours of $v$ on the
same side of $A$ as $v$ and on the other side. In the conditions below $d - D_0$ is truncated
subtraction ($0$ if $D_0 > d$) and $\lfloor \cdot \rfloor$ is the floor of a quotient of natural
numbers. Suppose that

- $d_{\mathrm{in}}(v) \le d_{\mathrm{out}}(v) + D_0$ and
  $d_{\mathrm{out}}(v) \le d_{\mathrm{in}}(v) + D_0$ for every vertex $v$;
- $0 < T$, $N(D_0 + 1) \le TQ$, $4 \le U_1$ and
  $2|A|(D_0 + 1) \le \lfloor (d - D_0)/2 \rfloor (U_1 - 4)$;
- $D_0 + 1 + T + 3U_1 + 2Q + L \le \lfloor (d - D_0)/2 \rfloor$;
- $2(\lfloor \lfloor N(D_0+1)/2 \rfloor / (T+1) \rfloor + 1) \le s$ and
  $\delta_0 + (D_0 + 2T + 2) + s \le \lfloor (d - D_0)/2 \rfloor$;
- $\lfloor (d + D_0)/2 \rfloor + T + 2 \le d$;
- for all $S \subseteq A$ and $S' \subseteq V \setminus A$, writing $e(S, S')$ for the number of
  pairs $(x, y) \in S \times S'$ with $x$ adjacent to $y$: if $|S| \ge L$ and $|S'| \ge L$ then
  $e(S, S') > (D_0 + 1 + T)|S|$, and if $|S| > \delta_0$ and $|S'| > \delta_0$ then
  $e(S, S') > (D_0 + 2T + 2)|S'|$.

Then $G$ has a proper edge colouring with $d$ colours: a map $c$ from the unordered pairs of
vertices to $\{0, \dots, d-1\}$ with $c(\{x, y\}) \ne c(\{x, z\})$ whenever $y \ne z$ are both
neighbours of $x$.

Source: S. Shan, *Chromatic index of dense quasirandom graphs*, J. Combin. Theory Ser. B 157
(2022), 429–450, proof of Theorem 3.3, for graphs.
-/
theorem exists_isProperSym2Coloring_of_parameters {d : ℕ} (hd : 0 < d)
    (hreg : ∀ v, G.degree v = d) (A : Finset V) (hA : A.card = Aᶜ.card)
    {D0 T Q U1 L δ0 s : ℕ}
    (hdisc : ∀ v, (univ.filter fun w => G.Adj v w ∧ (v ∈ A ↔ w ∈ A)).card ≤
        (univ.filter fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A)).card + D0 ∧
      (univ.filter fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A)).card ≤
        (univ.filter fun w => G.Adj v w ∧ (v ∈ A ↔ w ∈ A)).card + D0)
    (hT : 0 < T) (hQ : Fintype.card V * (D0 + 1) ≤ T * Q)
    (hU1 : 4 ≤ U1) (hU1' : 2 * (A.card * (D0 + 1)) ≤ (d - D0) / 2 * (U1 - 4))
    (hbud : D0 + 1 + T + 3 * U1 + 2 * Q + L ≤ (d - D0) / 2)
    (hs : 2 * (Fintype.card V * (D0 + 1) / 2 / (T + 1) + 1) ≤ s)
    (hcr3 : δ0 + (D0 + 1 + 2 * T + 1) + s ≤ (d - D0) / 2)
    (h4 : (d + D0) / 2 + T + 2 ≤ d)
    (hdense2 : ∀ S ⊆ A, ∀ S' ⊆ Aᶜ, L ≤ S.card → L ≤ S'.card →
      (D0 + 1 + T) * S.card < ((S ×ˢ S').filter fun q => G.Adj q.1 q.2).card)
    (hdense3 : ∀ S ⊆ A, ∀ S' ⊆ Aᶜ, δ0 < S.card → δ0 < S'.card →
      (D0 + 1 + 2 * T + 1) * S'.card < ((S ×ˢ S').filter fun q => G.Adj q.1 q.2).card) :
    ∃ c : Sym2 V → Fin d, IsProperSym2Coloring G c := by
  classical
  let I : _root_.SimpleGraph V :=
    { Adj := fun u w => G.Adj u w ∧ (u ∈ A ↔ w ∈ A)
      symm := ⟨fun u w h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  have hIadj : ∀ u w, I.Adj u w ↔ G.Adj u w ∧ (u ∈ A ↔ w ∈ A) := fun _ _ => Iff.rfl
  have hIG : I ≤ G := fun u w h => ((hIadj u w).mp h).1
  have hIdeg : ∀ v, I.degree v = (univ.filter fun w => G.Adj v w ∧ (v ∈ A ↔ w ∈ A)).card := by
    intro v
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    rw [_root_.SimpleGraph.mem_neighborFinset, mem_filter, hIadj]
    exact ⟨fun h => ⟨mem_univ w, h⟩, fun h => h.2⟩
  have hsc : ∀ v, (univ.filter fun w => G.Adj v w ∧ (v ∈ A ↔ w ∈ A)).card +
      (univ.filter fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A)).card = d := by
    intro v
    have e1 : (univ.filter fun w => G.Adj v w ∧ (v ∈ A ↔ w ∈ A)) =
        (G.neighborFinset v).filter (fun w => v ∈ A ↔ w ∈ A) := by
      ext w
      simp
    have e2 : (univ.filter fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A)) =
        (G.neighborFinset v).filter (fun w => ¬ (v ∈ A ↔ w ∈ A)) := by
      ext w
      simp
    rw [e1, e2, card_filter_add_card_filter_not, _root_.SimpleGraph.card_neighborFinset_eq_degree,
      hreg]
  have hImax : I.maxDegree ≤ (d + D0) / 2 :=
    _root_.SimpleGraph.maxDegree_le_of_forall_degree_le (G := I) _ (fun v => by
      rw [hIdeg]
      have := hdisc v
      have := hsc v
      omega)
  have hmiss : ∀ v, I.maxDegree + 1 ≤ I.degree v + (D0 + 1) := by
    intro v
    rw [hIdeg]
    have := hdisc v
    have := hsc v
    omega
  -- the two sides have the same inner degree sum
  have hcrossSum : ∑ v ∈ A, (univ.filter fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A)).card =
      ∑ v ∈ Aᶜ, (univ.filter fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A)).card := by
    have h1 : ∀ v ∈ A, (univ.filter fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A)).card =
        (Aᶜ.bipartiteAbove G.Adj v).card := by
      intro v hv
      unfold bipartiteAbove
      congr 1
      ext w
      simp [hv, and_comm]
    have h2 : ∀ v ∈ Aᶜ, (univ.filter fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A)).card =
        (A.bipartiteBelow G.Adj v).card := by
      intro v hv
      rw [mem_compl] at hv
      unfold bipartiteBelow
      congr 1
      ext w
      simp only [mem_filter, mem_univ, true_and, hv, false_iff, not_not]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1.symm⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2.symm, h1⟩
    rw [sum_congr rfl h1, sum_congr rfl h2]
    exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := G.Adj) (s := A) (t := Aᶜ)
  have hbalI : ∑ v ∈ A, I.degree v = ∑ v ∈ Aᶜ, I.degree v := by
    have hA' : ∑ v ∈ A, (I.degree v + (univ.filter fun w => G.Adj v w ∧
        ¬ (v ∈ A ↔ w ∈ A)).card) = A.card * d := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun v _ => by rw [hIdeg, hsc]
    have hB' : ∑ v ∈ Aᶜ, (I.degree v + (univ.filter fun w => G.Adj v w ∧
        ¬ (v ∈ A ↔ w ∈ A)).card) = Aᶜ.card * d := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun v _ => by rw [hIdeg, hsc]
    rw [sum_add_distrib] at hA' hB'
    rw [hA] at hA'
    omega
  obtain ⟨k, hk⟩ : ∃ k, k = I.maxDegree + 1 := ⟨_, rfl⟩
  have hkI : I.maxDegree < k := by omega
  have hsideI : ∀ u w, I.Adj u w → (u ∈ A ↔ w ∈ A) := fun u w h => ((hIadj u w).mp h).2
  obtain ⟨c, hc, hcl⟩ := exists_balanced_isProperSym2Coloring hsideI hkI hbalI
  have h0m : ∀ i, IsMatchingMap G (colorClassMap I c i) :=
    fun i => (isMatchingMap_colorClassMap hc i).mono hIG
  have h0d : PairwiseEdgeDisjoint (colorClassMap I c) := pairwiseEdgeDisjoint_colorClassMap
  have h0in : ∀ i v, (colorClassMap I c i v ∈ A ↔ v ∈ A) := by
    intro i v
    by_cases hv : colorClassMap I c i v = v
    · rw [hv]
    · exact ((hIadj _ _).mp (colorClassMap_spec (H := I) (c := c) hv).1).2.symm
  have h0cov : ∀ u w, G.Adj u w → (u ∈ A ↔ w ∈ A) → ∃ i, colorClassMap I c i u = w :=
    fun u w h1 h2 => ⟨c s(u, w), colorClassMap_eq_of_adj hc ((hIadj u w).mpr ⟨h1, h2⟩) rfl⟩
  have hfixA : ∀ i : Fin k, (A.filter fun v => colorClassMap I c i v = v).card +
      ∑ v ∈ A, colorDegree I c i v = A.card := by
    intro i
    have := card_filter_add_card_filter_not (s := A) (fun v => colorClassMap I c i v = v)
    rw [card_filter_colorClassMap_ne hc] at this
    exact this
  have hfixB : ∀ i : Fin k, (Aᶜ.filter fun v => colorClassMap I c i v = v).card +
      ∑ v ∈ Aᶜ, colorDegree I c i v = Aᶜ.card := by
    intro i
    have := card_filter_add_card_filter_not (s := Aᶜ) (fun v => colorClassMap I c i v = v)
    rw [card_filter_colorClassMap_ne hc] at this
    exact this
  have h0bal : ∀ i, (A.filter fun v => colorClassMap I c i v = v).card =
      (Aᶜ.filter fun v => colorClassMap I c i v = v).card := by
    intro i
    have h1 := hfixA i
    have h2 := hfixB i
    have h3 := (hcl i).1
    omega
  have hM : ∀ v, missDeg (colorClassMap I c) v ≤ D0 + 1 := by
    intro v
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
      (fun i => colorClassMap I c i v = v)
    rw [card_filter_colorClassMap_ne_univ hc, card_univ, Fintype.card_fin] at h1
    have h2 := hmiss v
    unfold missDeg
    omega
  have hU0 : ∑ v, missDeg (colorClassMap I c) v ≤ Fintype.card V * (D0 + 1) := by
    calc ∑ v, missDeg (colorClassMap I c) v ≤ ∑ _v : V, (D0 + 1) := sum_le_sum fun v _ => hM v
      _ = Fintype.card V * (D0 + 1) := by rw [sum_const, card_univ, smul_eq_mul]
  have hU1f : ∀ i, (univ.filter fun v => colorClassMap I c i v = v).card ≤ U1 := by
    intro i
    have hsplit : (univ.filter fun v => colorClassMap I c i v = v).card =
        (A.filter fun v => colorClassMap I c i v = v).card +
          (Aᶜ.filter fun v => colorClassMap I c i v = v).card := by
      have := card_filter_add_card_filter_not (s := univ.filter fun v => colorClassMap I c i v = v)
        (fun v => v ∈ A)
      rw [← this, filter_filter, filter_filter]
      congr 2
      · ext v
        simp only [mem_filter, mem_univ, true_and]
        tauto
      · ext v
        simp only [mem_filter, mem_univ, true_and, mem_compl]
        tauto
    rw [hsplit, ← h0bal i]
    rcases A.eq_empty_or_nonempty with hAe | ⟨v0, hv0⟩
    · rw [hAe]
      simp
    -- the colour-`i` degrees over `A` are large
    have hK0k : (d - D0) / 2 ≤ k := by
      have := hdisc v0
      have := hsc v0
      have := I.degree_le_maxDegree v0
      rw [hIdeg] at this
      omega
    set uA := (A.filter fun v => colorClassMap I c i v = v).card with huA
    set D := ∑ v ∈ A, I.degree v with hD
    set sc := ∑ v ∈ A, colorDegree I c i v with hsc
    have hkpos : 0 < k := by omega
    have F1 : k * uA + k * sc = k * A.card := by rw [← mul_add, hfixA i]
    have hcd := (hcl i).2.1
    have F2 : k * (2 * (D / 2 / k)) ≤ k * sc := Nat.mul_le_mul_left k hcd
    have F2' : k * (2 * (D / 2 / k)) = 2 * (k * (D / 2 / k)) := by ring
    have F3 : k * (D / 2 / k) + D / 2 % k = D / 2 := Nat.div_add_mod (D / 2) k
    have F4 : D / 2 % k < k := Nat.mod_lt _ hkpos
    have F6 : A.card * k ≤ D + A.card * (D0 + 1) := by
      have : ∑ _v ∈ A, k ≤ ∑ v ∈ A, (I.degree v + (D0 + 1)) :=
        sum_le_sum fun v _ => by have := hmiss v; omega
      rw [sum_const, smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul] at this
      exact this
    have F7 : k * A.card = A.card * k := mul_comm _ _
    have G1 : k * uA ≤ A.card * (D0 + 1) + 2 * k := by omega
    have X1 : (d - D0) / 2 * (U1 - 4) ≤ k * (U1 - 4) := Nat.mul_le_mul_right _ hK0k
    have X2 : k * U1 = k * (U1 - 4) + 4 * k := by
      rw [mul_comm 4 k, ← mul_add, Nat.sub_add_cancel hU1]
    have X3 : k * (2 * uA) = 2 * (k * uA) := by ring
    have G2 : k * (2 * uA) ≤ k * U1 := by omega
    have := Nat.le_of_mul_le_mul_left G2 hkpos
    omega
  have hδ : ∀ v, (d - D0) / 2 ≤ (univ.filter fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A)).card := by
    intro v
    have := hdisc v
    have := hsc v
    omega
  obtain ⟨f, hfm, hfperf, hfdisj, hfr, hfc, hfA, -, hfeq⟩ :=
    exists_perfect_matchings_of_alternating_paths (G := G) (A := A) (f₀ := colorClassMap I c) h0m
      h0d h0in
      h0cov h0bal (M := D0 + 1) (T := T) (U0 := Fintype.card V * (D0 + 1)) (U1 := U1) (Q := Q)
      (L := L) (δ := (d - D0) / 2) hM hU0 hU1f hT hQ hδ hbud
      (fun S S' hS hS' => hdense2 S hS S' hS')
  have hs' : 2 * ((∑ v ∈ A, freeDeg G A f v) / 2 / (T + 1) + 1) ≤ s := by
    have := Nat.div_le_div_right (c := T + 1) (Nat.div_le_div_right (c := 2) hfA)
    omega
  obtain ⟨F, hF1, hF2, hF3, hF4, hF5⟩ := exists_completion_matchings hA f hfm
    (ℓ := T + 1) (Nat.succ_pos T) (fun v => Nat.lt_succ_of_le (hfr v)) hfeq
    (γ := D0 + 1 + 2 * T + 1) (δ0 := δ0) (s := s) hs' (fun v => by have := hfc v; omega)
    (fun v => by have := hδ v; omega) hdense3
  have hcardk : 2 * (k - 1) ≤ d + D0 := by omega
  refine exists_isProperSym2Coloring_of_perfectMatchings hd hreg A (Sum.elim f F) ?_ ?_ ?_ ?_ ?_
  · rintro (i | j)
    · exact hfm i
    · exact hF1 j
  · rintro (i | j) v
    · exact hfperf i v
    · exact hF2 j v
  · rintro (i | j) (i' | j') hne v hv
    · exact hfdisj i i' (fun e => hne (congrArg Sum.inl e)) v hv
    · exact hF4 i j' v
    · exact (hF4 i' j v).symm
    · exact hF3 j j' (fun e => hne (congrArg Sum.inr e)) v hv
  · intro u w hadj hside
    by_cases h1 : ∃ i, f i u = w
    · obtain ⟨i, hi⟩ := h1
      exact ⟨Sum.inl i, hi⟩
    · push Not at h1
      obtain ⟨j, hj⟩ := hF5 u w hadj hside h1
      exact ⟨Sum.inr j, hj⟩
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega

end Assembly

end MathlibExt.Combinatorics.QuasirandomOneFactorization
