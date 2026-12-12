/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# De Caen question on `k * (1 - π(K_{k+1}^k))`

Source: [AIM-COMBINATORICS-0149], aim-combinatorics-notes.json notes[148],
Source item 11.3, Section Complete hypergraphs, Workshop Hypergraph Turan problem,
Source collection AIM Problem Lists, Source URL http://aimpl.org/hypergraphturan/1/.
UnsolvedMath record `AIM-COMBINATORICS-0149`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Clause list from the source; every item appears in the formal text below:
1. Uniformity parameter `k : ℕ` with `k → ∞` via `Filter.atTop`.
2. `K_{k+1}^k` is the complete `k`-uniform hypergraph on `k + 1` vertices.
3. Vertex set `Fin (k + 1)`; edge set is all `k`-element subsets.
4. `F`-free means no embedding `Fin (k + 1) ↪ Fin n` sending each forbidden edge to an edge.
5. Turán number is the maximum edge count among `F`-free `k`-families on `Fin n`.
6. Ratio is `ex / C(n, k)`, with value `0` when `C(n, k) = 0`.
7. Density `π` is the `limsup` of the ratios as `n → ∞`.
8. Sequence `a k = k * (1 - π(K_{k+1}^k))`.
9. Question: does `a k` tend to `∞` as `k → ∞`, i.e. `Tendsto a atTop atTop`.
-/

namespace MathlibExt.Combinatorics.DeCaenTuranDefectGrowthWanted

@[expose] public section

/-- **Edges of the complete uniform hypergraph.** For natural numbers $k$ and $m$, the edge
family of the complete $k$-uniform hypergraph on the vertex set $\{0, 1, \dots, m-1\}$ is the
family of all $k$-element subsets of $\{0, 1, \dots, m-1\}$.

Source: [AIM-COMBINATORICS-0149], aim-combinatorics-notes.json notes[148],
Source item 11.3, Section Complete hypergraphs, Workshop Hypergraph Turan problem,
Source URL http://aimpl.org/hypergraphturan/1/. -/
def completeHypergraphEdges (k m : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.powersetCard k

open Classical in
/-- **Turán number of the complete $k$-graph on $k+1$ vertices.** For natural numbers $k$ and
$n$, let $K_{k+1}^{(k)}$ be the complete $k$-uniform hypergraph on the vertex set
$\{0, 1, \dots, k\}$, whose edges are all $k$-element subsets of that set. The Turán number
$\mathrm{ex}(n, K_{k+1}^{(k)})$ is the largest size of a family $E$ of $k$-element subsets of
$\{0, 1, \dots, n-1\}$ that contains no copy of $K_{k+1}^{(k)}$, that is, for which there is no
injective map $f \colon \{0, 1, \dots, k\} \to \{0, 1, \dots, n-1\}$ such that the image under
$f$ of every edge of $K_{k+1}^{(k)}$ belongs to $E$.

Source: [AIM-COMBINATORICS-0149], aim-combinatorics-notes.json notes[148],
Source item 11.3, Section Complete hypergraphs, Workshop Hypergraph Turan problem,
Source URL http://aimpl.org/hypergraphturan/1/. -/
noncomputable def turanNumber (k n : ℕ) : ℕ :=
  let forb : Finset (Finset (Fin (k + 1))) := completeHypergraphEdges k (k + 1)
  let all : Finset (Finset (Finset (Fin n))) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).powerset
  let free := all.filter (fun E => ¬ ∃ f : Fin (k + 1) ↪ Fin n, ∀ e ∈ forb, Finset.map f e ∈ E)
  free.sup (fun E => E.card)

/-- **Turán density ratio.** For natural numbers $k$ and $n$, the Turán density ratio is the
real number $\mathrm{ex}(n, K_{k+1}^{(k)}) / \binom{n}{k}$, where
$\mathrm{ex}(n, K_{k+1}^{(k)})$ is the Turán number of the complete $k$-uniform hypergraph
$K_{k+1}^{(k)}$ on $k+1$ vertices, the largest number of $k$-element subsets of an $n$-element
set containing no copy of $K_{k+1}^{(k)}$. The ratio is defined to be $0$ when
$\binom{n}{k} = 0$, that is, when $n < k$.

Source: [AIM-COMBINATORICS-0149], aim-combinatorics-notes.json notes[148],
Source item 11.3, Section Complete hypergraphs, Workshop Hypergraph Turan problem,
Source URL http://aimpl.org/hypergraphturan/1/. -/
noncomputable def turanDensityRatio (k n : ℕ) : ℝ :=
  if n.choose k = 0 then 0 else (turanNumber k n : ℝ) / (n.choose k : ℝ)

/-- **Turán density of the complete $k$-graph on $k+1$ vertices.** For a natural number $k$,
the Turán density $\pi(K_{k+1}^{(k)})$ of the complete $k$-uniform hypergraph $K_{k+1}^{(k)}$
on $k+1$ vertices is the limit superior, as $n \to \infty$, of the Turán density ratios
$\mathrm{ex}(n, K_{k+1}^{(k)}) / \binom{n}{k}$, where $\mathrm{ex}(n, K_{k+1}^{(k)})$ is the
Turán number of $K_{k+1}^{(k)}$ and the ratio is taken to be $0$ when $\binom{n}{k} = 0$.

Source: [AIM-COMBINATORICS-0149], aim-combinatorics-notes.json notes[148],
Source item 11.3, Section Complete hypergraphs, Workshop Hypergraph Turan problem,
Source URL http://aimpl.org/hypergraphturan/1/. -/
noncomputable def turanDensityComplete (k : ℕ) : ℝ :=
  Filter.limsup (fun n : ℕ => turanDensityRatio k n) Filter.atTop

/-- **De Caen's conjecture on Turán densities of complete hypergraphs.** For a natural number
$k$, let $\pi(K_{k+1}^{(k)})$ be the Turán density of the complete $k$-uniform hypergraph on
$k+1$ vertices. De Caen's conjecture asserts that $k \, (1 - \pi(K_{k+1}^{(k)})) \to \infty$
as $k \to \infty$.

Source: [AIM-COMBINATORICS-0149], aim-combinatorics-notes.json notes[148],
Source item 11.3, Section Complete hypergraphs, Workshop Hypergraph Turan problem,
Source URL http://aimpl.org/hypergraphturan/1/. -/
noncomputable def conjecture : Prop :=
  Filter.Tendsto (fun k : ℕ => (k : ℝ) * (1 - turanDensityComplete k)) Filter.atTop Filter.atTop

end

open Finset
open scoped BigOperators

section OrderedSets

variable {α : Type*} [LinearOrder α]

/-- The vertices of `V` strictly to the right of every vertex in `P`. -/
private def above (V P : Finset α) : Finset α :=
  V.filter fun z => ∀ x ∈ P, x < z

private theorem mem_above {V P : Finset α} {z : α} :
    z ∈ above V P ↔ z ∈ V ∧ ∀ x ∈ P, x < z := mem_filter

private theorem above_subset (V P : Finset α) : above V P ⊆ V := filter_subset _ _

private theorem disjoint_above {V P Q : Finset α} (h : Q ⊆ above V P) : Disjoint P Q :=
  disjoint_left.mpr fun x hx hxQ => (lt_irrefl x) ((mem_filter.mp (h hxQ)).2 x hx)

/-- Split a finite ordered set into its first `r` vertices and its remaining vertices. -/
private theorem exists_ordered_split (T : Finset α) (r : ℕ) (hr : r ≤ T.card) :
    ∃ P Q, P ⊆ T ∧ P.card = r ∧ Q ⊆ above T P ∧ Q.card = T.card - r := by
  induction r generalizing T with
  | zero => exact ⟨∅, T, empty_subset _, card_empty, by simp [above], by simp⟩
  | succ r ih =>
    have hT : T.Nonempty := card_pos.mp (by omega)
    let a := T.min' hT
    have ha : a ∈ T := min'_mem T hT
    have hcard := card_erase_add_one ha
    obtain ⟨P, Q, hP, hPc, hQ, hQc⟩ := ih (T.erase a) (by omega)
    have hPa : a ∉ P := fun h => notMem_erase a T (hP h)
    refine ⟨insert a P, Q, ?_, by rw [card_insert_of_notMem hPa, hPc], ?_, by omega⟩
    · exact insert_subset ha (hP.trans (erase_subset _ _))
    · intro z hz
      obtain ⟨hzT, hzP⟩ := mem_filter.mp (hQ hz)
      refine mem_filter.mpr ⟨mem_of_mem_erase hzT, ?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact lt_of_le_of_ne (min'_le T z (mem_of_mem_erase hzT)) (ne_of_mem_erase hzT).symm
      · exact hzP x hx

private theorem append_left_unique {V P Q P' Q' : Finset α} (hc : P.card = P'.card)
    (hQ : Q ⊆ above V P) (hQ' : Q' ⊆ above V P') (he : P ∪ Q = P' ∪ Q') : P = P' := by
  by_contra hne
  have hex (X Y : Finset α) (hxy : X.card = Y.card) (hn : X ≠ Y) :
      ∃ x ∈ X, x ∉ Y := by
    by_contra! hall
    exact hn (eq_of_subset_of_card_le hall hxy.ge)
  obtain ⟨x, hx, hx'⟩ := hex P P' hc hne
  obtain ⟨y, hy', hy⟩ := hex P' P hc.symm (Ne.symm hne)
  have hxQ' : x ∈ Q' := (mem_union.mp (he ▸ mem_union_left Q hx)).resolve_left hx'
  have hyQ : y ∈ Q := (mem_union.mp (he.symm ▸ mem_union_left Q' hy')).resolve_left hy
  exact (lt_asymm ((mem_filter.mp (hQ hyQ)).2 x hx)) ((mem_filter.mp (hQ' hxQ')).2 y hy')

/-- Append each of the right-hand sets in `G` to the same prefix. -/
private def appendFamily (P : Finset α) (G : Finset (Finset α)) : Finset (Finset α) :=
  G.image (P ∪ ·)

private theorem appendFamily_subset {V P : Finset α} {G : Finset (Finset α)} {r t : ℕ}
    (hP : P ∈ V.powersetCard r) (hG : G ⊆ (above V P).powersetCard t) :
    appendFamily P G ⊆ V.powersetCard (r + t) := by
  intro X hX
  obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hX
  obtain ⟨hPV, hPc⟩ := mem_powersetCard.mp hP
  obtain ⟨hQa, hQc⟩ := mem_powersetCard.mp (hG hQ)
  exact mem_powersetCard.mpr ⟨union_subset hPV (hQa.trans (above_subset _ _)),
    by rw [card_union_of_disjoint (disjoint_above hQa), hPc, hQc]⟩

/-- An edge has at most one ordered split of any fixed size. Thus the total number of right-hand
extensions, summed over prefixes, does not exceed the number of edges. -/
private theorem sum_card_extensions_le (V : Finset α) (r t : ℕ) :
    ∑ P ∈ V.powersetCard r, ((above V P).powersetCard t).card ≤
      (V.powersetCard (r + t)).card := by
  let G (P : Finset α) := (above V P).powersetCard t
  have hG {P Q : Finset α} (h : Q ∈ G P) : Q ⊆ above V P := (mem_powersetCard.mp h).1
  have hcard (P : Finset α) : (appendFamily P (G P)).card = (G P).card := by
    apply card_image_of_injOn
    intro Q hQ Q' hQ' he
    change P ∪ Q = P ∪ Q' at he
    ext x
    constructor
    · intro hx
      have hxP : x ∉ P := fun h => disjoint_left.mp (disjoint_above (hG hQ)) h hx
      exact (mem_union.mp (he ▸ mem_union_right P hx)).resolve_left hxP
    · intro hx
      have hxP : x ∉ P := fun h => disjoint_left.mp (disjoint_above (hG hQ')) h hx
      exact (mem_union.mp (he.symm ▸ mem_union_right P hx)).resolve_left hxP
  have hd : (↑(V.powersetCard r) : Set (Finset α)).PairwiseDisjoint
      (fun P => appendFamily P (G P)) := by
    intro P hP P' hP' hne
    apply disjoint_left.mpr
    intro X hx hx'
    obtain ⟨Q, hQ, he⟩ := mem_image.mp hx
    obtain ⟨Q', hQ', he'⟩ := mem_image.mp hx'
    exact hne (append_left_unique
      ((mem_powersetCard.mp hP).2.trans (mem_powersetCard.mp hP').2.symm)
      (hG hQ) (hG hQ') (he.trans he'.symm))
  calc
    ∑ P ∈ V.powersetCard r, (G P).card = ∑ P ∈ V.powersetCard r, (appendFamily P (G P)).card :=
      sum_congr rfl fun P _ => (hcard P).symm
    _ = ((V.powersetCard r).biUnion fun P => appendFamily P (G P)).card := (card_biUnion hd).symm
    _ ≤ _ := card_le_card fun X hX => by
      obtain ⟨P, hP, hX⟩ := mem_biUnion.mp hX
      exact appendFamily_subset hP (Subset.refl _) hX

end OrderedSets

section Labelings

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]

/-- The fraction of labelings that take values in `S` on every coordinate in `C`.
The product over all coordinates cancels the unconstrained factors. -/
private theorem labeling_fraction (C : Finset ι) (S : Finset (Fin m)) :
    ((univ.filter (fun f : ι → Fin m => ∀ i ∈ C, f i ∈ S)).card : ℝ) /
      (Fintype.card (ι → Fin m) : ℝ) = ((S.card : ℝ) / m) ^ C.card := by
  classical
  have hfilter : univ.filter (fun f : ι → Fin m => ∀ i ∈ C, f i ∈ S) =
      Fintype.piFinset (fun i : ι => if i ∈ C then S else univ) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hf i
      by_cases hi : i ∈ C <;> simp [hi, hf]
    · intro hf i hi
      simpa [hi] using hf i
  rw [hfilter, Fintype.card_piFinset, Fintype.card_pi]
  push_cast
  rw [← Finset.prod_div_distrib]
  simp only [Fintype.card_fin, apply_ite Finset.card, card_univ, Nat.cast_ite]
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp only [ite_div, div_self hm, Finset.prod_ite_mem, Finset.prod_const, univ_inter]

/-- An average of weighted indicators, computed by summing first over labelings. -/
private theorem mean_sum_labels {β : Type*} (U : Finset β) (C : β → Finset ι)
    (S : Finset (Fin m)) (w : β → ℝ) :
    (∑ f : ι → Fin m, ∑ x ∈ U, if ∀ i ∈ C x, f i ∈ S then w x else 0) /
      (Fintype.card (ι → Fin m) : ℝ) = ∑ x ∈ U, ((S.card : ℝ) / m) ^ (C x).card * w x := by
  classical
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_div_right_comm,
    labeling_fraction]

end Labelings

/-- A block of `2*m` independent labels in `Fin m` misses zero with probability at most `1/4`.
Bernoulli's inequality gives `(1 + 1/m)^m ≥ 2`, while `(1 - 1/m)(1 + 1/m) ≤ 1`. -/
private theorem miss_probability_le (m : ℕ) (hm : 0 < m) :
    (1 - 1 / (m : ℝ)) ^ (2 * m) ≤ 1 / 4 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let p : ℝ := 1 / m
  have hp : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hmR).mpr hm1
  have hmp : (m : ℝ) * p = 1 := mul_one_div_cancel (ne_of_gt hmR)
  have hBern : 2 ≤ (1 + p) ^ m := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ p by linarith) m
    linarith
  have hprod : ((1 - p) * (1 + p)) ^ m ≤ 1 := by
    have h0 : 0 ≤ (1 - p) * (1 + p) := mul_nonneg (sub_nonneg.mpr hp1) (by linarith)
    have h1 : (1 - p) * (1 + p) ≤ 1 := by nlinarith [sq_nonneg p]
    simpa using pow_le_pow_left₀ h0 h1 m
  rw [mul_pow] at hprod
  have hnonneg : 0 ≤ (1 - p) ^ m := pow_nonneg (sub_nonneg.mpr hp1) _
  have hhalf : (1 - p) ^ m ≤ 1 / 2 := by
    linarith [mul_le_mul_of_nonneg_left hBern hnonneg]
  change (1 - p) ^ (2 * m) ≤ 1 / 4
  rw [Nat.mul_comm, pow_mul]
  calc
    ((1 - p) ^ m) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hnonneg hhalf 2
    _ = _ := by norm_num

section DyadicCovers

variable {α : Type*} [LinearOrder α]

/-- The covering property, also allowing the case of too few vertices to have a target set. -/
private def Covers (V : Finset α) (k : ℕ) (G : Finset (Finset α)) : Prop :=
  G ⊆ V.powersetCard k ∧ ∀ T ∈ V.powersetCard (k + 1), ∃ X ∈ G, X ⊆ T

private theorem card_append_union_le {s : Finset (Finset α)} {G : Finset α → Finset (Finset α)}
    (p : Finset α → Prop) [DecidablePred p] :
    (((s.filter p).biUnion fun P => appendFamily P (G P)).card : ℝ) ≤
      ∑ P ∈ s, if p P then ((G P).card : ℝ) else 0 := by
  rw [← sum_filter]
  calc
    _ ≤ ((∑ P ∈ s.filter p, (appendFamily P (G P)).card : ℕ) : ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun P _ => by exact_mod_cast card_image_le

private theorem exists_le_of_mean_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) (b : ℝ)
    (h : (∑ x, f x) / (Fintype.card Ω : ℝ) ≤ b) : ∃ x, f x ≤ b := by
  classical
  by_contra! hn
  have hp : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hlt : (∑ _ : Ω, b) < ∑ x, f x :=
    sum_lt_sum_of_nonempty univ_nonempty fun x _ => hn x
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm] at hlt
  exact (not_lt_of_ge ((div_le_iff₀ hp).mp h)) hlt

/-- The dyadic step of Pikhurko's prefix-and-repair construction. -/
private theorem cover_double [Finite α] (V : Finset α) (h m : ℕ) (hm : 0 < m) (heven : h = 2 * m)
    (ih : ∀ W : Finset α, ∃ G, Covers W (h - 1) G ∧
      (G.card : ℝ) ≤ (8 / (h : ℝ)) * (W.powersetCard (h - 1)).card) :
    ∃ G, Covers V (2 * h - 1) G ∧
      (G.card : ℝ) ≤ (8 / ((2 * h : ℕ) : ℝ)) * (V.powersetCard (2 * h - 1)).card := by
  classical
  let fintypeα := Fintype.ofFinite α
  have hh : 0 < h := by omega
  have hsum₁ : h - 1 + h = 2 * h - 1 := by omega
  have hsum₂ : h + (h - 1) = 2 * h - 1 := by omega
  have : NeZero m := ⟨hm.ne'⟩
  choose repair hrepair hrepair_size using ih
  let Label := Finset α → Fin m
  let prefixes := V.powersetCard (h - 1)
  let middles := V.powersetCard h
  let allowed : Finset (Fin m) := univ.erase 0
  let marked (f : Label) (P : Finset α) := f P = 0
  let missed (f : Label) (Y : Finset α) := ((Y.powersetCard (h - 1)).filter (marked f)) = ∅
  let extensions (P : Finset α) := (above V P).powersetCard h
  let repairs (Y : Finset α) := repair (above V Y)
  let primary (f : Label) := (prefixes.filter (marked f)).biUnion fun P =>
    appendFamily P (extensions P)
  let extra (f : Label) := (middles.filter (missed f)).biUnion fun Y =>
    appendFamily Y (repairs Y)
  let edges (f : Label) := primary f ∪ extra f
  have hcover (f : Label) : Covers V (2 * h - 1) (edges f) := by
    constructor
    · apply union_subset
      · intro X hX
        obtain ⟨P, hP, hX⟩ := mem_biUnion.mp hX
        rw [← hsum₁]
        exact appendFamily_subset (mem_filter.mp hP).1 (Subset.refl _) hX
      · intro X hX
        obtain ⟨Y, hY, hX⟩ := mem_biUnion.mp hX
        rw [← hsum₂]
        exact appendFamily_subset (mem_filter.mp hY).1 (hrepair _).1 hX
    · intro T hT
      obtain ⟨hTV, hTc⟩ := mem_powersetCard.mp hT
      obtain ⟨Y, Z, hYT, hYc, hZa, hZc⟩ := exists_ordered_split T h (by omega)
      have hZV : Z ⊆ above V Y := fun z hz =>
        let ⟨hzT, hzY⟩ := mem_above.mp (hZa hz)
        mem_above.mpr ⟨hTV hzT, hzY⟩
      have hZT : Z ⊆ T := hZa.trans (above_subset _ _)
      have hZc' : Z.card = h := by omega
      by_cases hmiss : missed f Y
      · obtain ⟨Q, hQ, hQZ⟩ := (hrepair (above V Y)).2 Z
          (mem_powersetCard.mpr ⟨hZV, by omega⟩)
        have hY : Y ∈ middles.filter (missed f) :=
          mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hYT.trans hTV, hYc⟩, hmiss⟩
        exact ⟨Y ∪ Q, mem_union_right _ (mem_biUnion.mpr
          ⟨Y, hY, mem_image_of_mem _ hQ⟩), union_subset hYT (hQZ.trans hZT)⟩
      · have hn : (((Y.powersetCard (h - 1)).filter (marked f))).Nonempty :=
          nonempty_iff_ne_empty.mpr hmiss
        obtain ⟨P, hP⟩ := hn
        obtain ⟨hP, hmark⟩ := mem_filter.mp hP
        obtain ⟨hPY, hPc⟩ := mem_powersetCard.mp hP
        have hPf : P ∈ prefixes.filter (marked f) :=
          mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hPY.trans (hYT.trans hTV), hPc⟩, hmark⟩
        have hZ : Z ∈ extensions P := mem_powersetCard.mpr ⟨fun z hz =>
          let ⟨hzV, hzY⟩ := mem_above.mp (hZV hz)
          mem_above.mpr ⟨hzV, fun x hx => hzY x (hPY hx)⟩, hZc'⟩
        exact ⟨P ∪ Z, mem_union_left _ (mem_biUnion.mpr
          ⟨P, hPf, mem_image_of_mem _ hZ⟩), union_subset (hPY.trans hYT) hZT⟩
  let A (f : Label) : ℝ := ∑ P ∈ prefixes, if marked f P then ((extensions P).card : ℝ) else 0
  let B (f : Label) : ℝ := ∑ Y ∈ middles, if missed f Y then ((repairs Y).card : ℝ) else 0
  have hsize (f : Label) : ((edges f).card : ℝ) ≤ A f + B f := by
    have hc : ((edges f).card : ℝ) ≤ (primary f).card + (extra f).card := by
      exact_mod_cast card_union_le (primary f) (extra f)
    exact hc.trans (add_le_add (card_append_union_le (marked f)) (card_append_union_le (missed f)))
  let total : ℝ := (Fintype.card Label : ℝ)
  have hA : (∑ f, A f) / total = (1 / (m : ℝ)) * ∑ P ∈ prefixes, ((extensions P).card : ℝ) := by
    rw [mul_sum]
    simpa [A, marked, total, Label] using
      (mean_sum_labels prefixes (fun P => {P}) ({0} : Finset (Fin m))
        (fun P => ((extensions P).card : ℝ)))
  have hm1 : 1 ≤ m := hm
  have hallowed : (allowed.card : ℝ) / m = 1 - 1 / (m : ℝ) := by
    have hc : allowed.card = m - 1 := by simp [allowed, card_erase_of_mem]
    rw [hc, Nat.cast_sub hm1, Nat.cast_one, sub_div, div_self (Nat.cast_ne_zero.mpr hm.ne')]
  have hB : (∑ f, B f) / total =
      (1 - 1 / (m : ℝ)) ^ h * ∑ Y ∈ middles, ((repairs Y).card : ℝ) := by
    have hsum : (∑ f, B f) = ∑ f : Label, ∑ Y ∈ middles,
        if ∀ P ∈ Y.powersetCard (h - 1), f P ∈ allowed then ((repairs Y).card : ℝ) else 0 := by
      refine sum_congr rfl fun f _ => sum_congr rfl fun Y _ => ?_
      simp only [missed, marked, allowed, filter_eq_empty_iff, mem_erase, mem_univ, and_true]
    rw [hsum, mean_sum_labels, mul_sum, hallowed]
    refine sum_congr rfl fun Y hY => ?_
    have hYc := (mem_powersetCard.mp hY).2
    rw [card_powersetCard, hYc, Nat.choose_symm (show 1 ≤ h by omega), Nat.choose_one_right]
  have hcount₁ : (∑ P ∈ prefixes, ((extensions P).card : ℝ)) ≤
      (V.powersetCard (2 * h - 1)).card := by
    rw [← hsum₁, ← Nat.cast_sum]
    exact_mod_cast sum_card_extensions_le V (h - 1) h
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hcount₂ : (∑ Y ∈ middles, ((repairs Y).card : ℝ)) ≤
      (8 / (h : ℝ)) * (V.powersetCard (2 * h - 1)).card := by
    calc
      _ ≤ ∑ Y ∈ middles, (8 / (h : ℝ)) * ((above V Y).powersetCard (h - 1)).card :=
        sum_le_sum fun Y _ => hrepair_size (above V Y)
      _ ≤ _ := by
        rw [← mul_sum, ← hsum₂, ← Nat.cast_sum]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast sum_card_extensions_le V h (h - 1))
          (by positivity)
  have hmean : (∑ f, (A f + B f)) / total ≤
      (8 / ((2 * h : ℕ) : ℝ)) * (V.powersetCard (2 * h - 1)).card := by
    rw [sum_add_distrib, add_div, hA, hB]
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    let N : ℝ := (V.powersetCard (2 * h - 1)).card
    have hmiss_le : (1 - 1 / (m : ℝ)) ^ h ≤ 1 / 4 := heven ▸ miss_probability_le m hm
    calc
      _ ≤ (1 / (m : ℝ)) * N + (1 / 4) * ((8 / (h : ℝ)) * N) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hcount₁ (by positivity))
          (mul_le_mul hmiss_le hcount₂ (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by norm_num))
      _ = _ := by
        have hevenR : (h : ℝ) = 2 * (m : ℝ) := by exact_mod_cast heven
        simp only [Nat.cast_mul, Nat.cast_ofNat, hevenR]
        field_simp
        ring
  obtain ⟨f, hf⟩ := exists_le_of_mean_le (fun f => A f + B f) _ hmean
  exact ⟨edges f, hcover f, (hsize f).trans hf⟩

/-- On every ordered ground set there is a cover of density at most `8 / (k+1)` whenever
`k + 1` is a positive power of two. -/
private theorem dyadic_cover [Finite α] (j : ℕ) (V : Finset α) :
    ∃ G, Covers V (2 ^ (j + 1) - 1) G ∧
      (G.card : ℝ) ≤ (8 / ((2 ^ (j + 1) : ℕ) : ℝ)) * (V.powersetCard (2 ^ (j + 1) - 1)).card := by
  induction j generalizing V with
  | zero =>
    norm_num
    refine ⟨V.powersetCard 1, ⟨Subset.refl _, ?_⟩, ?_⟩
    · intro T hT
      obtain ⟨hTV, hTc⟩ := mem_powersetCard.mp hT
      obtain ⟨X, hXT, hXc⟩ := exists_subset_card_eq (show 1 ≤ T.card by omega)
      exact ⟨X, mem_powersetCard.mpr ⟨hXT.trans hTV, hXc⟩, hXT⟩
    · rw [card_powersetCard, Nat.choose_one_right]
      linarith [Nat.cast_nonneg (α := ℝ) V.card]
  | succ j ih =>
    have he (i : ℕ) : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ, mul_comm]
    rw [he (j + 1)]
    exact cover_double V (2 ^ (j + 1)) (2 ^ j) (by positivity) (he j) ih

end DyadicCovers

section TuranDensity

open Filter

private theorem turanNumber_le_choose (k n : ℕ) : turanNumber k n ≤ n.choose k := by
  unfold turanNumber
  apply Finset.sup_le_iff.mpr
  intro E hE
  have hsub : E ⊆ completeHypergraphEdges k n := mem_powerset.mp (mem_filter.mp hE).1
  simpa [completeHypergraphEdges, card_powersetCard] using card_le_card hsub

private theorem turanDensityRatio_bounds (k n : ℕ) :
    0 ≤ turanDensityRatio k n ∧ turanDensityRatio k n ≤ 1 := by
  rw [turanDensityRatio]
  split_ifs with h
  · exact ⟨le_rfl, zero_le_one⟩
  · have hp : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.pos_of_ne_zero h
    exact ⟨div_nonneg (Nat.cast_nonneg _) hp.le,
      (div_le_one hp).mpr (by exact_mod_cast turanNumber_le_choose k n)⟩

private theorem card_complement_le_turanNumber {k n : ℕ} {G : Finset (Finset (Fin n))}
    (hG : Covers univ k G) : ((completeHypergraphEdges k n) \ G).card ≤ turanNumber k n := by
  classical
  unfold turanNumber
  apply Finset.le_sup
  refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, ?_⟩
  rintro ⟨f, hf⟩
  let T := (univ : Finset (Fin (k + 1))).map f
  have hT : T ∈ (univ : Finset (Fin n)).powersetCard (k + 1) :=
    mem_powersetCard.mpr ⟨subset_univ _, by simp [T]⟩
  obtain ⟨X, hX, hXT⟩ := hG.2 T hT
  have hX' : X ∈ T.powersetCard k := mem_powersetCard.mpr ⟨hXT, (mem_powersetCard.mp (hG.1 hX)).2⟩
  rw [show T = (univ : Finset (Fin (k + 1))).map f from rfl, powersetCard_map] at hX'
  obtain ⟨e, he, heq⟩ := mem_map.mp hX'
  change e.map f = X at heq
  exact (mem_sdiff.mp (heq ▸ hf e he)).2 hX

private theorem density_lower_of_covers (k : ℕ) (c : ℝ)
    (hc : ∀ n : ℕ, ∃ G : Finset (Finset (Fin n)), Covers univ k G ∧
      (G.card : ℝ) ≤ c * (n.choose k : ℝ)) : 1 - c ≤ turanDensityComplete k := by
  have hbounded : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (turanDensityRatio k) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun n => (turanDensityRatio_bounds k n).2)⟩
  refine le_limsup_of_frequently_le ((eventually_ge_atTop (k + 1)).mono ?_).frequently hbounded
  intro n hn
  have hp : 0 < n.choose k := Nat.choose_pos (by omega)
  have hpR : (0 : ℝ) < n.choose k := by exact_mod_cast hp
  obtain ⟨G, hG, hsize⟩ := hc n
  let E := completeHypergraphEdges k n \ G
  have hcard : E.card + G.card = n.choose k := by
    simpa [E, completeHypergraphEdges, card_powersetCard] using card_sdiff_add_card_eq_card hG.1
  have hcardR : (E.card : ℝ) + G.card = n.choose k := by exact_mod_cast hcard
  have hle : (E.card : ℝ) ≤ turanNumber k n := by exact_mod_cast card_complement_le_turanNumber hG
  rw [turanDensityRatio, ite_eq_right hp.ne', le_div_iff₀ hpR, sub_mul, one_mul]
  linarith

end TuranDensity

/--
**De Caen's conjecture is false.** It is not the case that $k \, (1 - \pi(K_{k+1}^{(k)}))$
tends to $\infty$ as $k \to \infty$, where $\pi(K_{k+1}^{(k)})$ is the Turán density of the
complete $k$-uniform hypergraph $K_{k+1}^{(k)}$ on $k+1$ vertices.

Pikhurko (Adv. Math. 464 (2025) 110148, Theorem 1.1) proves
$T(n, k+1, k) \le \frac{6.239}{k+1} \binom{n}{k}$ for all $n > k \ge 1$, where $T(n, k+1, k)$
is the least number of $k$-element subsets of an $n$-element set such that every
$(k+1)$-element subset contains one of them; hence $k \, (1 - \pi(K_{k+1}^{(k)})) \le 6.239$
for every $k \ge 1$.

For the refutation below, the construction in Lemma 2.1 is specialized to the cofinal
subsequence $k = 2^{j+1} - 1$, where it gives the sufficient defect bound of $8$.

Source: O. Pikhurko, Constructions
of Turán systems that are tight up to a multiplicative constant, Advances in Mathematics 464
(2025), 110148, https://pikhurko.github.io/E/Pikhurko25am.pdf. Moved from
`OpenConjectures/Combinatorics/DeCaenTuranDefectGrowth`.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  intro hc
  obtain ⟨j, hj⟩ := Filter.tendsto_atTop_atTop.mp hc (9 : ℝ)
  let h : ℕ := 2 ^ (j + 1)
  let k : ℕ := h - 1
  have hpos : 0 < h := by dsimp [h]; positivity
  have hjk : j ≤ k := by
    have hlt : j + 1 < h := Nat.lt_pow_self (by decide : 1 < 2)
    dsimp [k]
    omega
  have hlower : 1 - 8 / (h : ℝ) ≤ turanDensityComplete k :=
    density_lower_of_covers k (8 / (h : ℝ)) fun n => by
      simpa [k, h, card_powersetCard] using dyadic_cover j (univ : Finset (Fin n))
  have hk_le : (k : ℝ) ≤ h := by exact_mod_cast Nat.sub_le h 1
  have hposR : 0 < (h : ℝ) := by exact_mod_cast hpos
  have hbound : (k : ℝ) * (1 - turanDensityComplete k) ≤ 8 := calc
    _ ≤ (k : ℝ) * (8 / (h : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ (h : ℝ) * (8 / (h : ℝ)) := mul_le_mul_of_nonneg_right hk_le (by positivity)
    _ = 8 := by field_simp
  linarith [hj k hjk]

end MathlibExt.Combinatorics.DeCaenTuranDefectGrowthWanted
