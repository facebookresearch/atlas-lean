/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Kneser
public import MathlibExt.Combinatorics.SimpleGraph.Circumference
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Finset.Powerset

/-!
# Parity and distance in Kneser graphs

Two steps can replace at most the excess of the ground-set size over twice the subset size.
Conversely, any exchange within that budget has a common disjoint intermediate vertex.
Iterating yields parity-specific walk certificates before taking the shorter parity.
-/

namespace MetaMathlibExt

open Finset SimpleGraph

variable {n k s : ℕ}

private abbrev Vtx (n k : ℕ) := {A : Finset (Fin n) // A.card = k}
private abbrev gap (A B : Vtx n k) := (A.val \ B.val).card
private abbrev overlap (A B : Vtx n k) := (A.val ∩ B.val).card
private abbrev Exact (A B : Vtx n k) (l : ℕ) := ∃ p : (kneserGraph n k).Walk A B, p.length = l

private lemma gap_add (A B : Vtx n k) : gap A B + overlap A B = k :=
  (card_sdiff_add_card_inter _ _).trans A.prop

private lemma gap_symm (A B : Vtx n k) : gap A B = gap B A :=
  card_sdiff_comm (A.prop.trans B.prop.symm)

private lemma adj_disj (hk : 0 < k) (A B : Vtx n k) :
    (kneserGraph n k).Adj A B ↔ Disjoint A.val B.val := by
  change (A ≠ B ∧ (A.val ∩ B.val).card = 0) ↔ _
  rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]
  refine ⟨And.right, fun d => ⟨?_, d⟩⟩
  rintro rfl; have := disjoint_self.mp d; have := A.prop; simp_all

private lemma two_iff (hk : 0 < k) (order : n = 2 * k + s) (A B : Vtx n k) :
    (∃ M, (kneserGraph n k).Adj A M ∧ (kneserGraph n k).Adj M B) ↔ gap A B ≤ s := by
  let U := A.val ∪ B.val
  have cardU : gap A B + k = U.card := by
    simpa only [B.prop] using card_sdiff_add_card A.val B.val
  have enough : k ≤ Uᶜ.card ↔ gap A B ≤ s := by rw [card_compl, Fintype.card_fin]; omega
  constructor
  · rintro ⟨M, a, b⟩
    apply enough.mp; rw [← M.prop]; apply card_le_card
    exact subset_compl_iff_disjoint_right.mpr (disjoint_union_right.mpr
      ⟨((adj_disj hk ..).mp a).symm, (adj_disj hk ..).mp b⟩)
  · intro bound; obtain ⟨M, sub, size⟩ := exists_subset_card_eq (enough.mpr bound)
    obtain ⟨am, bm⟩ := disjoint_union_right.mp (subset_compl_iff_disjoint_right.mp sub)
    exact ⟨⟨M, size⟩, (adj_disj hk ..).mpr am.symm, (adj_disj hk ..).mpr bm⟩

private lemma gap_triangle (A B C : Vtx n k) : gap A C ≤ gap A B + gap B C := by
  exact (card_le_card (_root_.sdiff_triangle A.val B.val C.val)).trans (card_union_le ..)

-- Move d coordinates towards the target, without changing the subset size.
private lemma exchange (A B : Vtx n k) {d : ℕ} (hd : d ≤ gap A B) :
    ∃ M : Vtx n k, gap A M = d ∧ gap M B = gap A B - d := by
  obtain ⟨L, sl, hl⟩ := exists_subset_card_eq hd
  obtain ⟨R, sr, hr⟩ := exists_subset_card_eq (hd.trans_eq (gap_symm A B))
  let M := (A.val \ L) ∪ R
  have la : L ⊆ A.val := sl.trans sdiff_subset
  have ra : Disjoint A.val R := disjoint_left.mpr fun _ ha r => (mem_sdiff.mp (sr r)).2 ha
  have size : M.card = k := by
    rw [card_union_of_disjoint (ra.mono_left sdiff_subset), card_sdiff_of_subset la, hl, hr, A.prop]
    have := gap_add A B; omega
  refine ⟨⟨M, size⟩, ?_, ?_⟩
  · have eq : A.val \ M = L := by
      ext x; simp only [M, mem_sdiff, mem_union]
      constructor
      · rintro ⟨ha, no⟩; by_contra h; exact no (.inl ⟨ha, h⟩)
      · exact fun h => ⟨la h, fun p => p.elim (fun a => a.2 h)
          (fun r => disjoint_left.mp ra (la h) r)⟩
    exact (congrArg card eq).trans hl
  · have eq : M \ B.val = (A.val \ B.val) \ L := by
      ext x; simp only [M, mem_sdiff, mem_union]; constructor
      · rintro ⟨h | r, nb⟩
        · exact ⟨⟨h.1, nb⟩, h.2⟩
        · exact (nb (mem_sdiff.mp (sr r)).1).elim
      · exact fun h => ⟨.inl ⟨h.1.1, h.2⟩, h.1.2⟩
    change (M \ B.val).card = _
    rw [eq, card_sdiff_of_subset sl, hl]

private lemma step (A B : Vtx n k) (l : ℕ) : Exact A B (l + 1) ↔
    ∃ M, (kneserGraph n k).Adj A M ∧ Exact M B l := by
  constructor
  · rintro ⟨p, hp⟩; cases p with
    | nil => simp at hp
    | cons h tail => exact ⟨_, h, tail, by simpa using hp⟩
  · rintro ⟨_, h, p, hp⟩; exact ⟨.cons h p, by simp [hp]⟩

/-- **Even walk lengths in a Kneser graph.** Let $n,k,s,t$ be natural numbers with $k>0$
and $n=2k+s$ (the case $s=0$ is allowed), and consider the Kneser graph whose vertices are
the $k$-element subsets of an $n$-element ground set, two being adjacent when disjoint. For
vertices $A$ and $B$, a walk of length $2t$ from $A$ to $B$ exists exactly when at most $ts$
elements of $A$ are absent from $B$. Vertices and edges may repeat, and $t=0$ is allowed.

Sources:
- S. Stahl’s even-path necessity bound, as stated in M. Valencia-Pabón and J.-C. Vera,
  [*On the diameter of Kneser graphs*, §1, Lemma 1](https://doi.org/10.1016/j.disc.2005.10.001).
- Valencia-Pabón and Vera, §2, proof of Lemma 2, as presented in D. E. Roberson,
  [§3, proof of Lemma 3.8, p. 7](https://arxiv.org/pdf/1008.2199#page=7), for the even-length
  construction in the restricted distance range. The exact-length criterion, including
  padding and the zero-excess case, is derived here. -/
public theorem kneserGraph_even_walk_iff (hk : 0 < k) (order : n = 2 * k + s)
    (A B : {S : Finset (Fin n) // S.card = k}) (t : ℕ) :
    (∃ p : (kneserGraph n k).Walk A B, p.length = 2 * t) ↔ (A.val \ B.val).card ≤ s * t := by
  change Exact A B (2 * t) ↔ gap A B ≤ s * t
  induction t generalizing A with
  | zero =>
    simp only [Nat.mul_zero, Nat.le_zero]; constructor
    · intro h; obtain rfl := Walk.exists_length_eq_zero_iff.mp h; simp
    · intro h; have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)
      have eq : A = B := Subtype.ext (eq_of_subset_of_card_le sub (B.prop.trans A.prop.symm).le)
      subst B; exact ⟨.nil, rfl⟩
  | succ t ih =>
    rw [Nat.mul_succ, show 2 * t + 2 = (2 * t + 1) + 1 by omega, step]; constructor
    · rintro ⟨M, am, p⟩; obtain ⟨C, mc, tail⟩ := (step ..).mp p
      have one := (two_iff hk order A C).mp ⟨M, am, mc⟩
      have rest := (ih C).mp tail; have := gap_triangle A C B; rw [Nat.mul_succ]; omega
    · intro h
      obtain ⟨C, ac, cb⟩ := exchange A B (min_le_right s (gap A B))
      obtain ⟨M, am, mc⟩ := (two_iff hk order A C).mpr (ac.trans_le (min_le_left ..))
      refine ⟨M, am, (step ..).mpr ⟨C, mc, (ih C).mpr ?_⟩⟩
      rw [cb]; rw [Nat.mul_succ] at h; omega

-- A neighbor of A as close as possible to B: keep every element of B outside A and
-- fill the remaining slots from the complement of A ∪ B.
private lemma closest_neighbor (hk : 0 < k) (order : n = 2 * k + s) (A B : Vtx n k) :
    ∃ M, (kneserGraph n k).Adj A M ∧ gap M B = overlap A B := by
  have count := card_union_add_card_inter A.val B.val
  change (A.val ∪ B.val).card + overlap A B = A.val.card + B.val.card at count
  rw [A.prop, B.prop] at count
  have room : overlap A B ≤ (A.val ∪ B.val)ᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨Z, sub, hz⟩ := exists_subset_card_eq room
  have za {x} (h : x ∈ Z) : x ∉ A.val := fun ha => mem_compl.mp (sub h) (mem_union_left _ ha)
  have zb {x} (h : x ∈ Z) : x ∉ B.val := fun hb => mem_compl.mp (sub h) (mem_union_right _ hb)
  let M := (B.val \ A.val) ∪ Z
  have size : M.card = k := by
    rw [card_union_of_disjoint (disjoint_left.mpr (fun x hx h => zb h (mem_sdiff.mp hx).1)), hz]
    exact (congrArg (· + overlap A B) (gap_symm B A)).trans (gap_add A B)
  refine ⟨⟨M, size⟩, (adj_disj hk ..).mpr ?_, ?_⟩
  · apply Finset.disjoint_left.mpr; intro x ha hm
    exact (mem_union.mp hm).elim (fun b => (mem_sdiff.mp b).2 ha) (fun h => za h ha)
  · have eq : M \ B.val = Z := by
      ext x; simp only [M, mem_sdiff, mem_union]; constructor
      · rintro ⟨p | z, nb⟩
        · exact (nb p.1).elim
        · exact z
      · exact fun z => ⟨Or.inr z, zb z⟩
    exact (congrArg card eq).trans hz

/-- **Odd walk lengths in a Kneser graph.** Let $n,k,s,t$ be natural numbers with $k>0$
and $n=2k+s$ (the case $s=0$ is allowed), and consider the Kneser graph whose vertices are
the $k$-element subsets of an $n$-element ground set, two being adjacent when disjoint. For
vertices $A$ and $B$, a walk of length $2t+1$ from $A$ to $B$ exists exactly when $A\cap B$
has at most $ts$ elements. Vertices and edges may repeat.

Sources:
- M. Valencia-Pabón and J.-C. Vera,
  [*On the diameter of Kneser graphs*, §1, Corollary 1](https://doi.org/10.1016/j.disc.2005.10.001),
  for the necessary odd-path bound, deduced from Stahl’s even-path bound.
- Valencia-Pabón and Vera, §2, proof of Lemma 2, as presented in D. E. Roberson,
  [§3, proof of Lemma 3.8, p. 7](https://arxiv.org/pdf/1008.2199#page=7), for the odd-length
  construction. The exact-length criterion, including padding and zero excess, is derived here. -/
public theorem kneserGraph_odd_walk_iff (hk : 0 < k) (order : n = 2 * k + s)
    (A B : {S : Finset (Fin n) // S.card = k}) (t : ℕ) :
    (∃ p : (kneserGraph n k).Walk A B, p.length = 2 * t + 1) ↔ (A.val ∩ B.val).card ≤ s * t := by
  change Exact A B (2 * t + 1) ↔ _; rw [step]; constructor
  · rintro ⟨M, am, tail⟩; have dis := (adj_disj hk ..).mp am
    have sub : A.val ∩ B.val ⊆ B.val \ M.val := fun x h => mem_sdiff.mpr
      ⟨(mem_inter.mp h).2, fun hm => disjoint_left.mp dis (mem_inter.mp h).1 hm⟩
    have even := (kneserGraph_even_walk_iff hk order ..).mp tail
    exact (card_le_card sub).trans ((gap_symm B M).trans_le even)
  · intro h; obtain ⟨M, am, eq⟩ := closest_neighbor hk order A B
    exact ⟨M, am, (kneserGraph_even_walk_iff hk order ..).mpr (eq.trans_le h)⟩

private lemma vertices (h : k ≤ n) : Nonempty (Vtx n k) := by
  obtain ⟨A, _, eq⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using h)
  exact ⟨⟨A, eq⟩⟩

private lemma connected (hk : 0 < k) (hs : 0 < s) (order : n = 2 * k + s) :
    (kneserGraph n k).Connected := by
  let : Nonempty (Vtx n k) := vertices (by omega)
  refine ⟨fun A B => ?_⟩
  obtain ⟨p, _⟩ := (kneserGraph_even_walk_iff hk order A B (gap A B ⌈/⌉ s)).mpr (le_smul_ceilDiv hs)
  exact p.reachable

/-- **Distance between two Kneser vertices.** Let $n,k,s$ be natural numbers with $k>0$,
$s>0$ (unlike the walk criteria, $s=0$ is excluded) and $n=2k+s$, and consider the Kneser
graph whose vertices are the $k$-element subsets of an $n$-element ground set, two being
adjacent when disjoint. For vertices $A$ and $B$ with $r=|A\cap B|$, the graph distance is
the smaller of $2\lceil(k-r)/s\rceil$ and $2\lceil r/s\rceil+1$.

Sources:
- M. Valencia-Pabón and J.-C. Vera,
  [*On the diameter of Kneser graphs*, §2, Lemma 2 and Proposition 1](https://doi.org/10.1016/j.disc.2005.10.001),
  for the restricted distance formula and the diameter-two regime, respectively.
- Valencia-Pabón and Vera’s Lemma 2 as stated in D. E. Roberson,
  [§3, Lemma 3.8, p. 7](https://arxiv.org/pdf/1008.2199#page=7), for distinct vertices
  when $1\le s\le k-2$. The uniform expression including coincident vertices and all
  other positive excesses is derived here. -/
public theorem kneserGraph_dist (hk : 0 < k) (hs : 0 < s) (order : n = 2 * k + s)
    (A B : {S : Finset (Fin n) // S.card = k}) : (kneserGraph n k).dist A B =
      min (2 * ((A.val \ B.val).card ⌈/⌉ s)) (2 * ((A.val ∩ B.val).card ⌈/⌉ s) + 1) := by
  let E := gap A B ⌈/⌉ s; let O := overlap A B ⌈/⌉ s
  obtain ⟨pe, he⟩ := (kneserGraph_even_walk_iff hk order A B E).mpr (le_smul_ceilDiv hs)
  obtain ⟨po, ho⟩ := (kneserGraph_odd_walk_iff hk order A B O).mpr (le_smul_ceilDiv hs)
  refine le_antisymm (le_min ((dist_le pe).trans_eq he) ((dist_le po).trans_eq ho)) ?_
  obtain ⟨p, h⟩ := pe.reachable.exists_walk_length_eq_dist; rw [← h]
  rcases Nat.even_or_odd p.length with ⟨t, ht⟩ | ⟨t, ht⟩
  · have bound := (kneserGraph_even_walk_iff hk order A B t).mp ⟨p, by omega⟩
    exact min_le_of_left_le (by have := (ceilDiv_le_iff_le_mul hs).mpr bound; omega)
  · have bound := (kneserGraph_odd_walk_iff hk order A B t).mp ⟨p, by omega⟩
    exact min_le_of_right_le (by have := (ceilDiv_le_iff_le_mul hs).mpr bound; omega)

private lemma realize (order : n = 2 * k + s) (A : Vtx n k) {r : ℕ} (small : r ≤ k) :
    ∃ B : Vtx n k, overlap A B = r := by
  obtain ⟨I, ia, si⟩ := exists_subset_card_eq (small.trans_eq A.prop.symm)
  have room : k - r ≤ A.valᶜ.card := by rw [card_compl, Fintype.card_fin, A.prop]; omega
  obtain ⟨J, ja, sj⟩ := exists_subset_card_eq room
  have dis : Disjoint I J := disjoint_left.mpr fun _ hi hj => mem_compl.mp (ja hj) (ia hi)
  have size : (I ∪ J).card = k := by rw [card_union_of_disjoint dis, si, sj]; omega
  have eq : A.val ∩ (I ∪ J) = I := by
    ext x; constructor
    · intro h; obtain ⟨ha, choice⟩ := mem_inter.mp h
      exact (mem_union.mp choice).resolve_right (fun hj => mem_compl.mp (ja hj) ha)
    · exact fun hi => mem_inter.mpr ⟨ia hi, mem_union_left _ hi⟩
  exact ⟨⟨_, size⟩, (congrArg card eq).trans si⟩

private lemma within (hk : 0 < k) (hs : 0 < s) (order : n = 2 * k + s) (A B : Vtx n k) {h : ℕ}
    (pos : 0 < h) : (kneserGraph n k).dist A B ≤ h ↔
    gap A B ≤ s * (h / 2) ∨ overlap A B ≤ s * ((h - 1) / 2) := by
  rw [kneserGraph_dist hk hs order, min_le_iff,
    ← ceilDiv_le_iff_le_mul hs, ← ceilDiv_le_iff_le_mul hs]
  change 2 * (gap A B ⌈/⌉ s) ≤ h ∨ 2 * (overlap A B ⌈/⌉ s) + 1 ≤ h ↔ _; omega

private lemma diam_bound (hk : 0 < k) (hs : 0 < s) (order : n = 2 * k + s) {h : ℕ} (pos : 0 < h) :
    (kneserGraph n k).diam ≤ h ↔ k ≤ s * (h - 1) + 1 := by
  let := vertices (n := n) (k := k) (by omega)
  let G := kneserGraph n k
  have finite : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp (connected hk hs order)
  have split : s * (h / 2) + s * ((h - 1) / 2) = s * (h - 1) := by
    rw [← Nat.mul_add]; congr 1; omega
  constructor
  · intro bound; by_contra! large
    let r := s * ((h - 1) / 2) + 1
    let A := Classical.choice (inferInstance : Nonempty (Vtx n k))
    obtain ⟨B, eq⟩ := realize order A (r := r) (by dsimp [r]; omega)
    have pair := (within hk hs order A B pos).mp ((G.dist_le_diam finite).trans bound)
    have sum := gap_add A B; dsimp [r] at eq; omega
  · intro room; obtain ⟨A, B, maximal⟩ := G.exists_dist_eq_diam
    change G.diam ≤ h; rw [← maximal]; apply (within hk hs order A B pos).mpr
    have := gap_add A B; omega

/-- **Diameter of the connected Kneser graphs.** For positive $k,s$, the diameter of
$KG(2k+s,k)$ is $1+\lceil(k-1)/s\rceil$.

Sources:
- M. Valencia-Pabón and J.-C. Vera,
  [*On the diameter of Kneser graphs*, §2, Proposition 1 and Theorem 1](https://doi.org/10.1016/j.disc.2005.10.001),
  for the diameter-two case and the general diameter formula.
- Valencia-Pabón and Vera’s diameter formula as stated in D. E. Roberson,
  [§3, Lemma 3.2, p. 4](https://arxiv.org/pdf/1008.2199#page=4). -/
public theorem kneserGraph_diam (hk : 0 < k) (hs : 0 < s) (order : n = 2 * k + s) :
    (kneserGraph n k).diam = ((k - 1) ⌈/⌉ s) + 1 := by
  let G := kneserGraph n k
  let D := (k - 1) ⌈/⌉ s
  change G.diam = D + 1
  let := vertices (n := n) (k := k) (by omega)
  have finite : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp (connected hk hs order)
  let A := Classical.choice (vertices (n := n) (k := k) (by omega))
  obtain ⟨M, adj, _⟩ := closest_neighbor hk order A A
  have positive : 0 < G.diam := (dist_eq_one_iff_adj.mpr adj).symm.trans_le (G.dist_le_diam finite)
  refine le_antisymm ((diam_bound hk hs order (h := D + 1) (by omega)).mpr ?_) ?_
  · have low : k - 1 ≤ s * D := le_smul_ceilDiv hs
    simpa only [Nat.add_one_sub_one] using (by omega : k ≤ s * D + 1)
  · have h := (diam_bound hk hs order positive).mp (le_refl G.diam)
    have lower : D ≤ G.diam - 1 := (ceilDiv_le_iff_le_mul hs).mpr (by omega)
    omega

/-- **Which Kneser pairs attain the diameter.** For $k\ge 2$, $s>0$ and $n=2k+s$, put
$D=1+\lceil(k-1)/s\rceil$. Two vertices are diametral exactly when their common elements
outnumber $s\lfloor(D-2)/2\rfloor$ and their differing elements on either one side
outnumber $s\lfloor(D-1)/2\rfloor$.

Source: M. Bedo, J. V. S. Leite, R. A. Oliveira and F. Protti, *Geodetic convexity and
Kneser graphs*, [§2, Theorem 1, p. 3](https://arxiv.org/pdf/2203.03406#page=3), for the
intersection interval for distinct diametral endpoints. The two strict cutoffs here give
that interval; coincident vertices satisfy neither the criterion nor the diameter equality. -/
public theorem kneserGraph_dist_eq_diam_iff (hk : 2 ≤ k) (hs : 0 < s) (order : n = 2 * k + s)
    (A B : {S : Finset (Fin n) // S.card = k}) : let G := kneserGraph n k; let D := G.diam
    G.dist A B = D ↔ s * ((D - 2) / 2) < (A.val ∩ B.val).card ∧
      s * ((D - 1) / 2) < (A.val \ B.val).card := by
  let G := kneserGraph n k
  have pos : 0 < k := by omega
  let := vertices (n := n) (k := k) (by omega)
  have finite : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp (connected pos hs order)
  have cap := G.dist_le_diam (u := A) (v := B) finite
  have two : 2 ≤ G.diam := by
    rw [kneserGraph_diam pos hs order]
    have low : k - 1 ≤ s * ((k - 1) ⌈/⌉ s) := le_smul_ceilDiv hs
    by_contra! small; have z : ((k - 1) ⌈/⌉ s) = 0 := by omega
    rw [z, Nat.mul_zero] at low; omega
  have cut := within pos hs order A B (h := G.diam - 1) (by omega)
  change G.dist A B ≤ G.diam - 1 ↔ _ at cut
  change G.dist A B = G.diam ↔
    s * ((G.diam - 2) / 2) < overlap A B ∧ s * ((G.diam - 1) / 2) < gap A B
  have eq : G.diam - 1 - 1 = G.diam - 2 := by omega
  rw [eq] at cut; omega

-- Repetition before the last vertex splits a closed walk into two shorter closed walks.
-- If the original length is odd, one of the shorter lengths must also be odd.
private lemma shortest_cycle {V : Type*} {G : SimpleGraph V} {a : V} (p : G.Walk a a)
    (atLeast : 3 ≤ p.length) (odd : Odd p.length)
    (least : ∀ (x : V) (q : G.Walk x x), Odd q.length → p.length ≤ q.length) : p.IsCycle := by
  have distinct {i j : ℕ} (lt : i < j) (bound : j < p.length)
      (same : p.getVert i = p.getVert j) : False := by
    let inner := (p.drop i).take (j - i)
    have close : (p.drop i).getVert (j - i) = p.getVert i := by
      rw [Walk.drop_getVert, show i + (j - i) = j by omega]; exact same.symm
    let loop := inner.copy rfl close
    let outer := ((p.take i).copy rfl same).append (p.drop j)
    have inside : loop.length = j - i := by
      simp [loop, inner, min_eq_left (by omega : j - i ≤ p.length - i)]
    have outside : outer.length = i + (p.length - j) := by
      simp [outer, min_eq_left (by omega : i ≤ p.length)]
    by_cases io : Odd loop.length
    · have := least _ loop io; omega
    · have oo : Odd outer.length := by rw [Nat.not_odd_iff] at io; rw [Nat.odd_iff] at odd ⊢; omega
      have := least _ outer oo; omega
  apply Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr; refine ⟨?_, atLeast⟩
  apply p.dropLast.isPath_iff_injective_get_support.mpr; intro i j h
  have idx (z : Fin p.dropLast.support.length) : z.val < p.length := by
    have size := p.dropLast.length_support.trans (congrArg (· + 1) p.length_dropLast)
    have hz := z.isLt.trans_eq size; omega
  have val (z : Fin p.dropLast.support.length) : p.dropLast.support.get z = p.getVert z.val := by
    change p.dropLast.support[z.val] = _
    rw [Walk.support_getElem_eq_getVert, Walk.getVert_dropLast (idx z)]
  change p.dropLast.support.get i = p.dropLast.support.get j at h
  rw [val i, val j] at h
  apply Fin.ext; by_contra ne
  obtain lt | lt := lt_or_gt_of_ne ne
  · exact distinct lt (idx j) h
  · exact distinct lt (idx i) h.symm

/-- **Odd girth of a Kneser graph.** In $KG(2k+s,k)$ with $k,s>0$, the shortest odd
cycle has length $2\lceil k/s\rceil+1$. Every vertex lies on a cycle of this length, and
no odd closed walk based anywhere is shorter.

Source: S. Poljak and Z. Tuza’s odd-girth formula, as stated in D. E. Roberson,
[*Häggkvist–Hell graphs: a class of Kneser-colorable graphs*, §4, Theorem 4.1, p. 10](https://arxiv.org/pdf/1008.2199#page=10).
Attainment through each vertex and the lower bound for every odd closed walk are derived here. -/
public theorem kneserGraph_odd_girth (hk : 0 < k) (hs : 0 < s) (order : n = 2 * k + s) :
    let G := kneserGraph n k; let L := 2 * (k ⌈/⌉ s) + 1
    (∀ A, ∃ p : G.Walk A A, p.IsCycle ∧ p.length = L) ∧
      ∀ B (q : G.Walk B B), Odd q.length → L ≤ q.length := by
  let G := kneserGraph n k; let L := 2 * (k ⌈/⌉ s) + 1
  have low (B) (q : G.Walk B B) (odd : Odd q.length) : L ≤ q.length := by
    obtain ⟨t, ht⟩ := odd
    have h := (kneserGraph_odd_walk_iff hk order B B t).mp ⟨q, by omega⟩
    rw [inter_self, B.prop] at h; have := (ceilDiv_le_iff_le_mul hs).mpr h; dsimp [L]; omega
  refine ⟨fun A => ?_, low⟩
  have count : k ≤ s * (k ⌈/⌉ s) := le_smul_ceilDiv hs
  obtain ⟨p, hp⟩ := (kneserGraph_odd_walk_iff hk order A A (k ⌈/⌉ s)).mpr
    (by simpa only [inter_self, A.prop] using count)
  refine ⟨p, shortest_cycle p ?_ ⟨_, hp⟩ (fun x q h => hp ▸ low x q h), hp⟩
  by_contra! small; have z : k ⌈/⌉ s = 0 := by omega
  rw [z, Nat.mul_zero] at count; omega

/-- **Least odd cycle length in a Kneser graph.** For $k,s>0$, the set of lengths of odd cycles
in $KG(2k+s,k)$ has least element $2\lceil k/s\rceil+1$.

Source: Poljak and Tuza, as stated in Roberson,
[§4, Theorem 4.1, p. 10](https://arxiv.org/pdf/1008.2199#page=10). -/
public theorem kneserGraph_isLeast_oddCycleLengths (hk : 0 < k) (hs : 0 < s)
    (order : n = 2 * k + s) :
    IsLeast (kneserGraph n k).oddCycleLengths (2 * (k ⌈/⌉ s) + 1) := by
  obtain ⟨attain, low⟩ := kneserGraph_odd_girth hk hs order
  obtain ⟨A⟩ := vertices (n := n) (k := k) (by omega)
  obtain ⟨p, cycle, length⟩ := attain A
  refine ⟨⟨⟨A, p, cycle, length⟩, ⟨_, rfl⟩⟩, ?_⟩
  rintro l ⟨⟨B, q, _, rfl⟩, odd⟩; exact low B q odd

end MetaMathlibExt
