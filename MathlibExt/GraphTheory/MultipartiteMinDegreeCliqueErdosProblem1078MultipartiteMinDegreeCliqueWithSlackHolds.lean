/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.UniformSpace.Real
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Cliques in balanced multipartite graphs of large minimum degree (Erdős Problem 1078)

We use Haxell's independent-transversal augmentation argument in the graph of missing cross-part
edges. A partial transversal occupies at most `r - 1` parts, so the counting argument still
finds an undominated vertex with a positive slack `ε r = 1 / (4 * (r + 1))`. This slack is
positive for every natural `r` and tends to zero. For `r ≥ 2`, `n ≥ 1`, no edges inside a part,
and minimum degree at least `(r - 3/2 - ε r) n`, the resulting transversal is an `r`-clique.

Haxell and Szabó provide the sharp-threshold context.

Sources:
- T. F. Bloom, Erdős Problems, Problem #1078, https://www.erdosproblems.com/1078.
- P. E. Haxell, A note on vertex list colouring, Combin. Probab. Comput. 10 (2001), 345–347.
- P. E. Haxell and T. Szabó, Odd independent transversals are odd,
  Combin. Probab. Comput. 15 (2006).
-/

@[expose] public section

namespace MathlibExt.GraphTheory.MultipartiteMinDegreeCliqueErdosProblem1078Wanted

open Finset SimpleGraph

/-!
Source: T. F. Bloom, Erdős Problems, Problem #1078, https://www.erdosproblems.com/1078 (status
PROVED). UnsolvedMath record UM-30007155 (`EP-1078`), dataset ulamai/UnsolvedMath v1.8.0.

The vertex set is `Fin r × Fin n` with no edges inside a part, `r ≥ 2` and `n ≥ 1` (for `n = 0` the
hypothesis is vacuous and there is no clique). The page records that Bollobás, Erdős and Szemerédi
proved `r - 3/2` best possible, so the `o(1)` slack tends to `0` as `r → ∞`.
`multipartiteMinDegreeCliqueWithSlack` states the problem with a positive slack `ε r → 0` below
`(r - 3/2) n`; `multipartiteMinDegreeClique` is its slack-free case, Haxell's theorem.
-/

/-- Erdős Problem 1078 with its `o(1)` slack (Bollobás, Erdős and Szemerédi): for some positive
`ε r` tending to `0` as `r → ∞`, every `r`-partite graph with `n ≥ 1` vertices in each part (vertex
set `Fin r × Fin n`, no edges inside a part) and minimum degree at least `(r - 3/2 - ε r) n`
contains a `K_r`. -/
def multipartiteMinDegreeCliqueWithSlack : Prop :=
  ∃ ε : ℕ → ℝ, (∀ r, 0 < ε r) ∧ Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    ∀ r n : ℕ, 2 ≤ r → 0 < n → ∀ G : SimpleGraph (Fin r × Fin n),
      (∀ x y, G.Adj x y → x.1 ≠ y.1) →
      (∀ v, ((r : ℝ) - 3 / 2 - ε r) * n ≤ (G.neighborSet v).ncard) →
      ¬ G.CliqueFree r

open Classical in
private def transversal {I V : Type*} (p : V → I) (G : SimpleGraph V)
    (s : Finset I) (f : I → V) : Prop :=
  (∀ i, p (f i) = i) ∧ ∀ u ∈ s.image f, ∀ v ∈ s.image f, ¬ G.Adj u v

private def touches {V : Type*} (G : SimpleGraph V) (X : Finset V) (v : V) : Prop :=
  ∃ x ∈ X, G.Adj x v

open Classical in
private noncomputable def marked {I V : Type*} (G : SimpleGraph V) (X : Finset V)
    (s : Finset I) (f : I → V) : Finset V := (s.image f).filter (touches G X)

private def minimal {I V : Type*} (p : V → I) (G : SimpleGraph V) (X : Finset V)
    (s : Finset I) (f : I → V) : Prop :=
  ∀ g, transversal p G s g → marked G X s g ⊆ marked G X s f →
    marked G X s g = marked G X s f

private theorem minimize_marked {I V : Type*} [Finite I] [Finite V]
    (p : V → I) (G : SimpleGraph V) (X : Finset V) (s : Finset I)
    (f : I → V) (hf : transversal p G s f) :
    ∃ g, transversal p G s g ∧ marked G X s g ⊆ marked G X s f ∧ minimal p G X s g := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite V
  let T := (univ : Finset (I → V)).filter fun g =>
    transversal p G s g ∧ marked G X s g ⊆ marked G X s f
  have hn : T.Nonempty := ⟨f, mem_filter.mpr ⟨mem_univ _, hf, Subset.rfl⟩⟩
  obtain ⟨g, hg, hmin⟩ := exists_min_image T (fun g => (marked G X s g).card) hn
  obtain ⟨hgt, hgf⟩ := (mem_filter.mp hg).2
  refine ⟨g, hgt, hgf, fun a hat hag => eq_of_subset_of_card_le hag ?_⟩
  exact hmin a (mem_filter.mpr ⟨mem_univ _, hat, hag.trans hgf⟩)

open Classical in
private theorem update_transversal {I V : Type*} {p : V → I} {G : SimpleGraph V}
    {s : Finset I} {f : I → V} {x : V} (hf : transversal p G s f)
    (hx : ¬ touches G (s.image f) x) :
    transversal p G (insert (p x) s) (Function.update f (p x) x) := by
  classical
  have mem (v : V) (hv : v ∈ (insert (p x) s).image (Function.update f (p x) x)) :
      v = x ∨ v ∈ s.image f := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    by_cases he : i = p x
    · exact Or.inl (by simp [he])
    · exact Or.inr (mem_image.mpr ⟨i, (mem_insert.mp hi).resolve_left he,
        (Function.update_of_ne he _ _).symm⟩)
  refine ⟨?_, ?_⟩
  · intro i
    by_cases he : i = p x
    · simp [he]
    · simpa [Function.update_of_ne he] using hf.1 i
  · intro a ha b hb hab
    rcases mem a ha with rfl | ha' <;> rcases mem b hb with rfl | hb'
    · exact G.irrefl hab
    · exact hx ⟨b, hb', hab.symm⟩
    · exact hx ⟨a, ha', hab⟩
    · exact hf.2 _ ha' _ hb' hab

open Classical in
private theorem marked_growth {I V : Type*} [Finite I] [Finite V]
    {p : V → I} {G : SimpleGraph V} {s : Finset I} {root : I}
    (hno : ¬ ∃ f, transversal p G (insert root s) f)
    {X : Finset V} {f : I → V} (hf : transversal p G s f) (hm : minimal p G X s f)
    (x : V) (hc : p x = root ∨ ∃ y ∈ marked G X s f, p y = p x)
    (hX : ¬ touches G X x) (hY : ¬ touches G (marked G X s f) x) :
    ∃ g, transversal p G s g ∧ minimal p G (insert x X) s g ∧
      marked G X s f ⊂ marked G (insert x X) s g := by
  classical
  obtain ⟨g, hg, hsub, hmin⟩ := minimize_marked p G (insert x X) s f hf
  have hold : marked G X s g = marked G X s f := by
    apply hm g hg
    intro v hv
    obtain ⟨hr, z, hz, ha⟩ := mem_filter.mp hv
    have hv' : v ∈ marked G (insert x X) s g :=
      mem_filter.mpr ⟨hr, z, mem_insert_of_mem hz, ha⟩
    exact mem_filter.mpr ⟨(mem_filter.mp (hsub hv')).1, z, hz, ha⟩
  have hsub' : marked G X s f ⊆ marked G (insert x X) s g := by
    rw [← hold]
    intro v hv
    obtain ⟨hr, z, hz, ha⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hr, z, mem_insert_of_mem hz, ha⟩
  refine ⟨g, hg, hmin, Finset.ssubset_iff_subset_ne.mpr ⟨hsub', ?_⟩⟩
  intro heq
  have hn : ¬ touches G (s.image g) x := by
    rintro ⟨v, hv, ha⟩
    have ht : v ∈ marked G (insert x X) s g :=
      mem_filter.mpr ⟨hv, x, mem_insert_self .., ha.symm⟩
    exact hY ⟨v, heq.symm ▸ ht, ha⟩
  have hswap := update_transversal hg hn
  rcases hc with hr | ⟨y, hy, hcol⟩
  · exact hno ⟨_, hr ▸ hswap⟩
  · have hxs : p x ∈ s := by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_filter.mp hy).1
      rw [← hcol, hf.1 i]
      exact hi
    rw [insert_eq_of_mem hxs] at hswap
    have strict : marked G X s (Function.update g (p x) x) ⊂ marked G X s g := by
      have keep (v : V) (hv : v ∈ marked G X s (Function.update g (p x) x)) :
          v ∈ marked G X s g ∧ p v ≠ p x := by
        obtain ⟨hr, ht⟩ := mem_filter.mp hv
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
        by_cases he : i = p x
        · exact (hX (by simpa [he] using ht)).elim
        · rw [Function.update_of_ne he]
          exact ⟨mem_filter.mpr ⟨mem_image.mpr ⟨i, hi, rfl⟩,
            by simpa [Function.update_of_ne he] using ht⟩, by simpa [hg.1 i] using he⟩
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv => (keep v hv).1, ?_⟩
      intro hh
      exact (keep y (hh.symm ▸ (hold.symm ▸ hy))).2 hcol
    exact strict.ne ((hm _ hswap (strict.subset.trans hold.le)).trans hold.symm)

open Classical in
private theorem transversal_of_escape {I V : Type*} [Finite I] [Finite V]
    (p : V → I) (G : SimpleGraph V) (hp : Function.Surjective p)
    (escape : ∀ (s : Finset I) (root : I), root ∉ s → ∀ X f,
      transversal p G s f → X.card ≤ (marked G X s f).card →
      ∃ x : V, (p x = root ∨ ∃ y ∈ marked G X s f, p y = p x) ∧
        ¬ touches G X x ∧ ¬ touches G (marked G X s f) x)
    (s : Finset I) : ∃ f, transversal p G s f := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite V
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun i => Classical.choose (hp i),
      fun i => Classical.choose_spec (hp i), by simp⟩
  | @insert root s hr ih =>
    by_contra hno
    obtain ⟨f₀, h₀⟩ := ih
    let state (q : Finset V × (I → V)) : Prop :=
      transversal p G s q.2 ∧ minimal p G q.1 s q.2 ∧
        q.1.card ≤ (marked G q.1 s q.2).card
    let T := (univ : Finset (Finset V × (I → V))).filter state
    have hn : T.Nonempty := by
      obtain ⟨g, hg, _, hmin⟩ := minimize_marked p G ∅ s f₀ h₀
      exact ⟨(∅, g), mem_filter.mpr ⟨mem_univ _, hg, hmin, by simp⟩⟩
    obtain ⟨⟨X, f⟩, hq, hmax⟩ := exists_max_image T (fun q => (marked G q.1 s q.2).card) hn
    obtain ⟨hf, hm, hxy⟩ := (mem_filter.mp hq).2
    obtain ⟨x, hc, hX, hY⟩ := escape s root hr X f hf hxy
    obtain ⟨g, hg, hm', hlt⟩ := marked_growth hno hf hm x hc hX hY
    have hsmall := card_lt_card hlt
    change (marked G X s f).card < (marked G (insert x X) s g).card at hsmall
    have hi := card_insert_le x X
    have hgood : (insert x X, g) ∈ T :=
      mem_filter.mpr ⟨mem_univ _, hg, hm', by dsimp at hxy ⊢; omega⟩
    exact (Nat.not_le_of_lt hsmall) (hmax _ hgood)

open Classical in
private theorem balanced_escape (r n : ℕ) (hn : 0 < n)
    (H : SimpleGraph (Fin r × Fin n))
    (hd : ∀ v, ((H.neighborFinset v).card : ℝ) ≤
      (1 / 2 + 1 / (4 * ((r : ℝ) + 1))) * n)
    (s : Finset (Fin r)) (root : Fin r) (hr : root ∉ s)
    (X : Finset (Fin r × Fin n)) (f : Fin r → Fin r × Fin n)
    (hf : transversal Prod.fst H s f) (hsize : X.card ≤ (marked H X s f).card) :
    ∃ x : Fin r × Fin n,
      (x.1 = root ∨ ∃ y ∈ marked H X s f, y.1 = x.1) ∧
        ¬ touches H X x ∧ ¬ touches H (marked H X s f) x := by
  classical
  let : DecidableEq (Fin r × Fin n) := Classical.decEq _
  let Y := marked H X s f
  let C := insert root (Y.image Prod.fst)
  let D := X ∪ Y
  have hi : Set.InjOn Prod.fst (↑Y : Set (Fin r × Fin n)) := by
    intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_filter.mp hu).1
    obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_filter.mp hv).1
    exact congrArg f (by simpa [hf.1 i, hf.1 j] using huv)
  have hrc : root ∉ Y.image Prod.fst := by
    rintro h
    obtain ⟨v, hv, he⟩ := mem_image.mp h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_filter.mp hv).1
    exact hr (by simpa [← he, hf.1 i] using hi)
  have hY : Y.card < r := by
    have hy : Y.card ≤ s.card := card_filter_le .. |>.trans (card_image_le ..)
    have hs : s.card < r := by
      have hsu : insert root s ⊆ (univ : Finset (Fin r)) := subset_univ _
      have hc := card_le_card hsu
      have hc' : s.card + 1 ≤ r := by simpa [card_insert_of_notMem hr] using hc
      omega
    exact hy.trans_lt hs
  have hC : C.card = Y.card + 1 := by
    rw [show C = insert root (Y.image Prod.fst) from rfl,
      card_insert_of_notMem hrc, card_image_of_injOn hi]
  have hD : D.card ≤ 2 * Y.card := (card_union_le ..).trans (by dsimp [Y]; omega)
  let T := C ×ˢ (univ : Finset (Fin n))
  let N := D.biUnion (fun v => H.neighborFinset v)
  let δ : ℝ := (1 / 2 + 1 / (4 * ((r : ℝ) + 1))) * n
  have hN : (N.card : ℝ) ≤ (D.card : ℝ) * δ := by
    calc
      _ ≤ ((∑ v ∈ D, (H.neighborFinset v).card : ℕ) : ℝ) := by
        exact_mod_cast (card_biUnion_le : N.card ≤ ∑ v ∈ D, (H.neighborFinset v).card)
      _ = ∑ v ∈ D, ((H.neighborFinset v).card : ℝ) := by rw [Nat.cast_sum]
      _ ≤ ∑ _v ∈ D, δ := sum_le_sum (fun v _ => hd v)
      _ = _ := by simp
  have hT : T.card = (Y.card + 1) * n := by simp [T, hC]
  have he : 2 * (Y.card : ℝ) * (1 / (4 * ((r : ℝ) + 1))) < 1 := by
    rw [mul_one_div, div_lt_iff₀ (by positivity : 0 < 4 * ((r : ℝ) + 1))]
    have hy : (Y.card : ℝ) < r := by exact_mod_cast hY
    have hrr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith only [hy, hrr]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmargin : 2 * (Y.card : ℝ) * δ < ((Y.card : ℝ) + 1) * n := by
    have hm := mul_lt_mul_of_pos_right he hn'
    dsimp [δ]
    nlinarith only [hm]
  have hns : ¬ T ⊆ N := by
    intro h
    have hs : (T.card : ℝ) ≤ N.card := by exact_mod_cast card_le_card h
    have hd' : (D.card : ℝ) ≤ 2 * (Y.card : ℝ) := by exact_mod_cast hD
    have hb := mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ δ)
    have ht : (T.card : ℝ) = ((Y.card : ℝ) + 1) * n := by exact_mod_cast hT
    linarith only [hs, hN, hb, ht, hmargin]
  obtain ⟨x, hx, hnx⟩ := not_subset.mp hns
  have hcol := (mem_product.mp hx).1
  have hfree : ¬ touches H D x := by
    rintro ⟨v, hv, ha⟩
    exact hnx (mem_biUnion.mpr ⟨v, hv, (H.mem_neighborFinset v x).mpr ha⟩)
  refine ⟨x, (mem_insert.mp hcol).imp_right mem_image.mp, ?_, ?_⟩
  · exact fun ⟨v, hv, ha⟩ => hfree ⟨v, mem_union_left _ hv, ha⟩
  · exact fun ⟨v, hv, ha⟩ => hfree ⟨v, mem_union_right _ hv, ha⟩

/--
Resolved true (erdosproblems.com/1078). The slack is `ε r = 1 / (4 (r + 1))`, which is positive
for every natural `r` and tends to `0`. For `r ≥ 2`, `n ≥ 1` and a graph on `Fin r × Fin n` with no
edges inside a part and minimum degree at least `(r - 3/2 - ε r) n`, every vertex has at most
`(1/2 + ε r) n` non-neighbours in the other parts. Haxell's independent-transversal argument then
gives an independent transversal of the graph of missing cross-part edges, which is a `K_r` of the
original graph. Sources: T. F. Bloom, Erdős Problems, Problem #1078,
https://www.erdosproblems.com/1078; P. E. Haxell, A note on vertex list colouring,
Combin. Probab. Comput. 10 (2001), 345–347. Context: P. E. Haxell and T. Szabó, Odd independent
transversals are odd, Combin. Probab. Comput. 15 (2006), determine the sharp threshold
`(r - 1) n - ⌈s n / (2s - 1)⌉`, `s = ⌊r / 2⌋`, for the minimum degree.
-/
public theorem multipartiteMinDegreeCliqueWithSlack_holds :
    multipartiteMinDegreeCliqueWithSlack
    := by
  classical
  refine ⟨fun r => 1 / (4 * ((r : ℝ) + 1)), fun r => by positivity, ?_, ?_⟩
  · have hnat : Filter.Tendsto (fun r : ℕ => (r : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop
    have hadd := Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) hnat
    have hmul := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) hadd
    convert tendsto_inv_atTop_zero.comp hmul using 1
    simp [Function.comp_def, one_div]
  · intro r n hr hn G hpart hmin
    let : DecidableEq (Fin r × Fin n) := Classical.decEq _
    let P : SimpleGraph (Fin r × Fin n) := (⊤ : SimpleGraph (Fin r)).comap Prod.fst
    let H := P \ G
    let : DecidableRel H.Adj := Classical.decRel _
    have hdegree (v : Fin r × Fin n) : ((H.neighborFinset v).card : ℝ) ≤
        (1 / 2 + 1 / (4 * ((r : ℝ) + 1))) * n := by
      have hsub : G.neighborFinset v ⊆ P.neighborFinset v := by
        intro w hw
        exact (P.mem_neighborFinset v w).mpr (hpart v w ((G.mem_neighborFinset v w).mp hw))
      have hP : P.neighborFinset v =
          (univ.erase v.1) ×ˢ (univ : Finset (Fin n)) := by
        ext w
        simp only [mem_neighborFinset, P, comap_adj, top_adj, mem_product,
          mem_erase, mem_univ, and_true]
        exact ne_comm
      have hPc : (P.neighborFinset v).card = (r - 1) * n := by
        rw [hP, card_product, card_erase_of_mem (mem_univ v.1)]
        simp
      have hc : (H.neighborFinset v).card + (G.neighborFinset v).card = (r - 1) * n := by
        rw [neighborFinset_sdiff, card_sdiff_of_subset hsub]
        rw [Nat.sub_add_cancel (card_le_card hsub), hPc]
      have hc' : ((H.neighborFinset v).card : ℝ) + (G.neighborSet v).ncard =
          ((r : ℝ) - 1) * n := by
        rw [← G.coe_neighborFinset, Set.ncard_coe_finset]
        rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ r by omega)]
        exact_mod_cast hc
      linarith only [hc', hmin v]
    have hsur : Function.Surjective (Prod.fst : Fin r × Fin n → Fin r) :=
      fun i => ⟨(i, ⟨0, hn⟩), rfl⟩
    obtain ⟨f, hf⟩ := transversal_of_escape Prod.fst H hsur
      (fun s root hs X f ht hsize => balanced_escape r n hn H hdegree s root hs X f ht hsize)
      univ
    apply (not_cliqueFree_iff_top_isContained r).mpr
    refine ⟨⟨⟨f, ?_⟩, fun i j he => ?_⟩⟩
    · intro i j hij
      by_contra h
      have ha : H.Adj (f i) (f j) := by
        change (f i).1 ≠ (f j).1 ∧ ¬ G.Adj (f i) (f j)
        exact ⟨by simpa [hf.1 i, hf.1 j] using hij, h⟩
      exact hf.2 _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
        _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩) ha
    · simpa [hf.1 i, hf.1 j] using congrArg Prod.fst he

end MathlibExt.GraphTheory.MultipartiteMinDegreeCliqueErdosProblem1078Wanted
