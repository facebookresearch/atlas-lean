/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Erdős Problem 1080

This module preserves `IsBipartition` and the historical proposition `mainPositive`,
and proves `mainPositive_refuted`: there is no `c > 0` such that every finite
nonempty bipartite graph on `n` vertices with `⌊n^(2/3)⌋` vertices on one side
and at least `c * n` edges contains a six-cycle.

The counterexamples are incidence graphs over finite fields of cardinality `r³`,
where `r = 3^(2k + 1)`. The anisotropic form `x² + y²` excludes six-cycles.
Restricting one point coordinate to `r` values gives at least `r¹⁶` edges.
Isolated vertices make the total cardinality `(r⁵ + 1)³` and that of the first
side `(r⁵ + 1)²`, satisfying the exact floor condition. The edge-to-vertex ratio
is unbounded. This construction has edge growth of order `n^(16/15)`, the exponent
attributed to LUW94 in Erdos Problems #1080. The `n^(58/57+o(1))` bound attributed
there to De Caen and Szekely is a separate result.

Source for the `16/15` bound: LUW94, as cited in Erdos Problems #1080,
https://www.erdosproblems.com/1080.
Related formalization: plby/lean-proofs Erdos1080.lean at 8822f7d,
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/v4.24.0/ErdosProblems/Erdos1080.lean;
D. de Caen and L. A. Szekely, The maximum size of 4- and 6-cycle free bipartite graphs on m,n
vertices (1992) 135-142, MR1218188, https://www.erdosproblems.com/bibs/DeSz92.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.ErdosProblem1080Wanted

/-- `IsBipartition G X Y` means `X` and `Y` bipartition the vertices of `G`. -/
def IsBipartition {V : Type*} (G : SimpleGraph V) (X Y : Set V) : Prop :=
  Disjoint X Y ∧ X ∪ Y = Set.univ ∧ ∀ ⦃u v⦄, G.Adj u v → (u ∈ X ↔ v ∈ Y)

/-- The historical claim: bipartite graphs with `⌊n ^ (2/3)⌋` vertices on one
side and linearly many edges contain a `C₆` (disproved). -/
def mainPositive : Prop :=
  ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (X Y : Set V),
    IsBipartition G X Y → X.ncard = ⌊(Fintype.card V : ℝ) ^ (2 / 3 : ℝ)⌋₊ →
    G.edgeSet.ncard ≥ c * Fintype.card V →
      ∃ (v : V) (walk : G.Walk v v), walk.IsCycle ∧ walk.length = 6

private theorem anisotropic {F : Type} [Field F] (hn : ¬ IsSquare (-1 : F))
    (a b : F) (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst b
    simpa using h
  · exfalso
    apply hn
    refine ⟨a / b, ?_⟩
    field_simp
    linear_combination -h

private theorem weighted_norm {F : Type} [Field F]
    (a b c x y z u v w : F) (h0 : a + b + c = 0)
    (h1 : a * x + b * y + c * z = 0)
    (h2 : a * u + b * v + c * w = 0)
    (h3 : a * (x ^ 2 + u ^ 2) + b * (y ^ 2 + v ^ 2) +
      c * (z ^ 2 + w ^ 2) = 0) :
    a * b * ((x - y) ^ 2 + (u - v) ^ 2) = 0 := by
  linear_combination -c * h3 + (c * z - a * x - b * y) * h1 +
    (c * w - a * u - b * v) * h2 +
    (a * (x ^ 2 + u ^ 2) + b * (y ^ 2 + v ^ 2)) * h0

private abbrev Point (A F : Type) := A × F × F × F
private abbrev Line (F : Type) := F × F × F × F × F

private def Inc {A F : Type} [Field F] (e : A ↪ F) (p : Point A F) (l : Line F) : Prop :=
  p.2.1 = e p.1 * l.1 + l.2.2.1 ∧
  p.2.2.1 = e p.1 * l.2.1 + l.2.2.2.1 ∧
  p.2.2.2 = e p.1 * (l.1 ^ 2 + l.2.1 ^ 2) + l.2.2.2.2

private theorem point_eq {A F : Type} [Field F] (e : A ↪ F)
    (p q : Point A F) (l : Line F) (hp : Inc e p l) (hq : Inc e q l)
    (ha : e p.1 = e q.1) : p = q := by
  have h := e.injective ha
  rcases p with ⟨a, x, y, z⟩
  rcases q with ⟨b, u, v, w⟩
  dsimp at h
  subst b
  simp_all [Inc]

private theorem line_eq {A F : Type} [Field F] (e : A ↪ F)
    (p : Point A F) (l m : Line F) (hl : Inc e p l) (hm : Inc e p m)
    (h1 : l.1 = m.1) (h2 : l.2.1 = m.2.1) : l = m := by
  rcases l with ⟨s, t, x, y, z⟩
  rcases m with ⟨u, v, a, b, c⟩
  dsimp at h1 h2
  subst u
  subst v
  simp_all [Inc]

private theorem no_triangle {A F : Type} [Field F] (e : A ↪ F)
    (hn : ¬ IsSquare (-1 : F)) (p q r : Point A F) (l m n : Line F)
    (hp : Inc e p l) (hq : Inc e q l) (hq' : Inc e q m)
    (hr : Inc e r m) (hr' : Inc e r n) (hp' : Inc e p n)
    (hpq : p ≠ q) (hqr : q ≠ r) (hlm : l ≠ m) : False := by
  have ha : e q.1 - e p.1 ≠ 0 := sub_ne_zero.mpr fun h =>
    hpq (point_eq e p q l hp hq h.symm)
  have hb : e r.1 - e q.1 ≠ 0 := sub_ne_zero.mpr fun h =>
    hqr (point_eq e q r m hq' hr h.symm)
  have h0 : (e q.1 - e p.1) + (e r.1 - e q.1) + (e p.1 - e r.1) = 0 := by ring
  have h1 : (e q.1 - e p.1) * l.1 + (e r.1 - e q.1) * m.1 +
      (e p.1 - e r.1) * n.1 = 0 := by
    dsimp [Inc] at hp hq hq' hr hr' hp'
    linear_combination hp.1 - hq.1 + hq'.1 - hr.1 + hr'.1 - hp'.1
  have h2 : (e q.1 - e p.1) * l.2.1 + (e r.1 - e q.1) * m.2.1 +
      (e p.1 - e r.1) * n.2.1 = 0 := by
    dsimp [Inc] at hp hq hq' hr hr' hp'
    linear_combination hp.2.1 - hq.2.1 + hq'.2.1 - hr.2.1 + hr'.2.1 - hp'.2.1
  have h3 : (e q.1 - e p.1) * (l.1 ^ 2 + l.2.1 ^ 2) +
      (e r.1 - e q.1) * (m.1 ^ 2 + m.2.1 ^ 2) +
      (e p.1 - e r.1) * (n.1 ^ 2 + n.2.1 ^ 2) = 0 := by
    dsimp [Inc] at hp hq hq' hr hr' hp'
    linear_combination hp.2.2 - hq.2.2 + hq'.2.2 - hr.2.2 + hr'.2.2 - hp'.2.2
  have h := weighted_norm _ _ _ _ _ _ _ _ _ h0 h1 h2 h3
  have hh := (mul_eq_zero.mp h).resolve_left (mul_ne_zero ha hb)
  obtain ⟨hs, ht⟩ := anisotropic hn _ _ hh
  exact hlm (line_eq e q l m hq hq' (sub_eq_zero.mp hs) (sub_eq_zero.mp ht))

private abbrev Vertex (A F : Type) (x y : ℕ) :=
  (Point A F ⊕ Fin x) ⊕ (Line F ⊕ Fin y)

private def graph {A F : Type} [Field F] (e : A ↪ F) (x y : ℕ) :
    SimpleGraph (Vertex A F x y) where
  Adj
    | .inl (.inl p), .inr (.inl l) => Inc e p l
    | .inr (.inl l), .inl (.inl p) => Inc e p l
    | _, _ => False
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> rename_i u v <;> cases u <;> cases v <;> exact h⟩
  loopless := ⟨by
    intro u
    cases u <;> rename_i u <;> cases u <;> exact id⟩

private theorem adj_point {A F : Type} [Field F] (e : A ↪ F) (x y : ℕ)
    (p : Point A F) (v : Vertex A F x y)
    (h : (graph e x y).Adj (.inl (.inl p)) v) :
    ∃ l, v = .inr (.inl l) ∧ Inc e p l := by
  rcases v with (v | v)
  · rcases v with (v | v) <;> exact False.elim h
  · rcases v with (v | v)
    · exact ⟨v, rfl, h⟩
    · exact False.elim h

private theorem adj_line {A F : Type} [Field F] (e : A ↪ F) (x y : ℕ)
    (l : Line F) (v : Vertex A F x y)
    (h : (graph e x y).Adj (.inr (.inl l)) v) :
    ∃ p, v = .inl (.inl p) ∧ Inc e p l := by
  rcases v with (v | v)
  · rcases v with (v | v)
    · exact ⟨v, rfl, h⟩
    · exact False.elim h
  · rcases v with (v | v) <;> exact False.elim h

private theorem no_hexagon {A F : Type} [Field F] (e : A ↪ F) (x y : ℕ)
    (hn : ¬ IsSquare (-1 : F)) (v0 v1 v2 v3 v4 v5 : Vertex A F x y)
    (h0 : (graph e x y).Adj v0 v1) (h1 : (graph e x y).Adj v1 v2)
    (h2 : (graph e x y).Adj v2 v3) (h3 : (graph e x y).Adj v3 v4)
    (h4 : (graph e x y).Adj v4 v5) (h5 : (graph e x y).Adj v5 v0)
    (h02 : v0 ≠ v2) (h24 : v2 ≠ v4) (h13 : v1 ≠ v3) (h35 : v3 ≠ v5) : False := by
  rcases v0 with ((p | a) | (l | b))
  · obtain ⟨l0, rfl, hp0⟩ := adj_point e x y p v1 h0
    obtain ⟨p1, rfl, hp1⟩ := adj_line e x y l0 v2 h1
    obtain ⟨l1, rfl, hp2⟩ := adj_point e x y p1 v3 h2
    obtain ⟨p2, rfl, hp3⟩ := adj_line e x y l1 v4 h3
    obtain ⟨l2, rfl, hp4⟩ := adj_point e x y p2 v5 h4
    exact no_triangle e hn p p1 p2 l0 l1 l2 hp0 hp1 hp2 hp3 hp4 h5
      (fun h => h02 (congrArg (fun p => Sum.inl (Sum.inl p)) h))
      (fun h => h24 (congrArg (fun p => Sum.inl (Sum.inl p)) h))
      (fun h => h13 (congrArg (fun l => Sum.inr (Sum.inl l)) h))
  · rcases v1 with ((p | a) | (l | b)) <;> exact False.elim h0
  · obtain ⟨p0, rfl, hp0⟩ := adj_line e x y l v1 h0
    obtain ⟨l1, rfl, hp1⟩ := adj_point e x y p0 v2 h1
    obtain ⟨p1, rfl, hp2⟩ := adj_line e x y l1 v3 h2
    obtain ⟨l2, rfl, hp3⟩ := adj_point e x y p1 v4 h3
    obtain ⟨p2, rfl, hp4⟩ := adj_line e x y l2 v5 h4
    exact no_triangle e hn p0 p1 p2 l1 l2 l hp1 hp2 hp3 hp4 h5 hp0
      (fun h => h13 (congrArg (fun p => Sum.inl (Sum.inl p)) h))
      (fun h => h35 (congrArg (fun p => Sum.inl (Sum.inl p)) h))
      (fun h => h24 (congrArg (fun l => Sum.inr (Sum.inl l)) h))
  · rcases v1 with ((p | a) | (l | b)) <;> exact False.elim h0

private theorem no_cycle {A F : Type} [Field F] (e : A ↪ F) (x y : ℕ)
    (hn : ¬ IsSquare (-1 : F)) (v : Vertex A F x y)
    (w : (graph e x y).Walk v v) (hw : w.IsCycle) (hlen : w.length = 6) : False := by
  have hinj : Set.InjOn w.getVert {i | i ≤ 5} := by
    simpa [hlen] using hw.getVert_injOn'
  have hd : ∀ i j, i ≤ 5 → j ≤ 5 → i ≠ j → w.getVert i ≠ w.getVert j :=
    fun i j hi hj hij h => hij (hinj hi hj h)
  have h6 : w.getVert 6 = w.getVert 0 := by simpa [hlen] using w.getVert_length
  apply no_hexagon e x y hn (w.getVert 0) (w.getVert 1) (w.getVert 2)
    (w.getVert 3) (w.getVert 4) (w.getVert 5)
  · exact w.adj_getVert_succ (by omega)
  · exact w.adj_getVert_succ (by omega)
  · exact w.adj_getVert_succ (by omega)
  · exact w.adj_getVert_succ (by omega)
  · exact w.adj_getVert_succ (by omega)
  · simpa only [h6] using w.adj_getVert_succ (i := 5) (by omega)
  · exact hd 0 2 (by decide) (by decide) (by decide)
  · exact hd 2 4 (by decide) (by decide) (by decide)
  · exact hd 1 3 (by decide) (by decide) (by decide)
  · exact hd 3 5 (by decide) (by decide) (by decide)

private def leftSide (A F : Type) (x y : ℕ) : Set (Vertex A F x y) :=
  Set.range Sum.inl

private def rightSide (A F : Type) (x y : ℕ) : Set (Vertex A F x y) :=
  Set.range Sum.inr

private theorem bipartition {A F : Type} [Field F] (e : A ↪ F) (x y : ℕ) :
    IsBipartition (graph e x y) (leftSide A F x y) (rightSide A F x y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro v ⟨a, rfl⟩ ⟨b, h⟩
    cases h
  · ext v
    cases v <;> simp [leftSide, rightSide]
  · intro u v h
    rcases u with ((p | a) | (l | b))
    <;> rcases v with ((q | c) | (m | d))
    <;> simp [graph, leftSide, rightSide] at *

private def pointOn {A F : Type} [Field F] (e : A ↪ F) (a : A) (l : Line F) : Point A F :=
  (a, e a * l.1 + l.2.2.1, e a * l.2.1 + l.2.2.2.1,
    e a * (l.1 ^ 2 + l.2.1 ^ 2) + l.2.2.2.2)

private def edgeFn {A F : Type} [Field F] (e : A ↪ F) (x y : ℕ)
    (t : A × Line F) : (graph e x y).edgeSet :=
  ⟨s(Sum.inl (Sum.inl (pointOn e t.1 t.2)), Sum.inr (Sum.inl t.2)),
    (SimpleGraph.mem_edgeSet _).mpr ⟨rfl, rfl, rfl⟩⟩

private theorem edgeFn_injective {A F : Type} [Field F] (e : A ↪ F) (x y : ℕ) :
    Function.Injective (edgeFn e x y) := by
  intro t u h
  have hv := congrArg Subtype.val h
  change s(Sum.inl (Sum.inl (pointOn e t.1 t.2)), Sum.inr (Sum.inl t.2)) =
    s(Sum.inl (Sum.inl (pointOn e u.1 u.2)), Sum.inr (Sum.inl u.2)) at hv
  simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
    false_and, or_false] at hv
  exact Prod.ext (congrArg (fun p : Point A F => p.1) hv.1) hv.2

private theorem edge_count {A F : Type} [Field F] [Fintype A] [Fintype F]
    (e : A ↪ F) (x y : ℕ) :
    Fintype.card A * Fintype.card F ^ 5 ≤ (graph e x y).edgeSet.ncard := by
  classical
  let : Fintype (graph e x y).edgeSet := Fintype.ofFinite _
  have h := Fintype.card_le_of_injective (edgeFn e x y) (edgeFn_injective e x y)
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  simp only [Fintype.card_prod] at h
  convert h using 1
  ring

private theorem vertex_count {F : Type} [Fintype F] (r : ℕ)
    (hq : Fintype.card F = r ^ 3) :
    Fintype.card (Vertex (Fin r) F (2 * r ^ 5 + 1) (2 * r ^ 10 + r ^ 5)) =
      (r ^ 5 + 1) ^ 3 := by
  simp only [Vertex, Point, Line, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, hq]
  ring

private theorem left_count {F : Type} [Fintype F] (r : ℕ)
    (hq : Fintype.card F = r ^ 3) :
    (leftSide (Fin r) F (2 * r ^ 5 + 1) (2 * r ^ 10 + r ^ 5)).ncard =
      (r ^ 5 + 1) ^ 2 := by
  rw [leftSide, Set.ncard_range_of_injective Sum.inl_injective,
    Nat.card_eq_fintype_card]
  simp only [Point, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hq]
  ring

private theorem floor_cube (n : ℕ) : ⌊((n ^ 3 : ℕ) : ℝ) ^ (2 / 3 : ℝ)⌋₊ = n ^ 2 := by
  have h : ((n : ℝ) ^ 3) ^ (2 / 3 : ℝ) = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _) 3]
    norm_num
  rw [Nat.cast_pow, h, ← Nat.cast_pow, Nat.floor_natCast]

private theorem mod_four (k : ℕ) : 3 ^ (3 * (2 * k + 1)) % 4 = 3 := by
  have h : 3 * (2 * k + 1) = 2 * (3 * k + 1) + 1 := by omega
  rw [h, pow_add, pow_mul]
  norm_num [Nat.mul_mod, Nat.pow_mod]

private theorem density_bound (c : ℝ) (hc : 0 ≤ c) (r : ℕ) (hr : 1 ≤ r)
    (hcr : 8 * c ≤ r) : c * ((r : ℝ) ^ 5 + 1) ^ 3 ≤ (r : ℝ) ^ 16 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : (1 : ℝ) ≤ (r : ℝ) ^ 5 := one_le_pow₀ hr'
  have ht : (r : ℝ) ^ 5 + 1 ≤ 2 * (r : ℝ) ^ 5 := by linarith
  calc
    c * ((r : ℝ) ^ 5 + 1) ^ 3 ≤ c * (2 * (r : ℝ) ^ 5) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 3) hc
    _ = (8 * c) * (r : ℝ) ^ 15 := by ring
    _ ≤ (r : ℝ) * (r : ℝ) ^ 15 :=
      mul_le_mul_of_nonneg_right hcr (by positivity)
    _ = (r : ℝ) ^ 16 := by ring

/--
Resolved false: Local mainPositive is byte-for-byte the erdos_1080 Prop in the pinned plby file,
whose not_erdos_1080 proves its negation (0 sorry; axioms propext/choice/Quot.sound per its
#print). erdosproblems.com/1080: 'The answer is no, as shown by De Caen and Szekely', with f(n,
n^{2/3}) >> n^{58/57+o(1)} for C4/C6-free bipartite graphs (LUW94: n^{16/15+o(1)}). Polarity
refuted. This records external mathematics; no external Lean proof was replayed or imported by
this migration. Source: Erdos Problems #1080 (status disproved (Lean)),
https://www.erdosproblems.com/1080; plby/lean-proofs Erdos1080.lean at 8822f7d,
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/v4.24.0/ErdosProblems/Erdos1080.lean;
D. de Caen and L. A. Szekely, The maximum size of 4- and 6-cycle free bipartite graphs on m,n
vertices (1992) 135-142, MR1218188, https://www.erdosproblems.com/bibs/DeSz92. Moved from
`OpenConjectures/GraphTheory/ErdosProblem1080`.
-/
public theorem mainPositive_refuted : ¬ mainPositive
    := by
  rintro ⟨c, hc, hgraphs⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (8 * c) (by norm_num : 1 < (9 : ℝ))
  let r : ℕ := 3 ^ (2 * k + 1)
  have hrpos : 0 < r := pow_pos (by decide) _
  have hr : 1 ≤ r := hrpos
  have hkr : (r : ℝ) = 3 * (9 : ℝ) ^ k := by
    dsimp [r]
    push_cast
    norm_num [pow_add, pow_mul]
    ring
  have hcr : 8 * c ≤ (r : ℝ) := by
    rw [hkr]
    linarith [pow_pos (by norm_num : 0 < (9 : ℝ)) k]
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let F := GaloisField 3 (3 * (2 * k + 1))
  let : Fintype F := Fintype.ofFinite F
  have hq : Fintype.card F = r ^ 3 := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (GaloisField 3 (3 * (2 * k + 1))) = r ^ 3
    rw [GaloisField.card 3 _ (by omega)]
    dsimp [r]
    rw [← pow_mul]
    congr 1
    omega
  have hn : ¬ IsSquare (-1 : F) := by
    rw [FiniteField.isSquare_neg_one_iff]
    intro h
    apply h
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (GaloisField 3 (3 * (2 * k + 1))) % 4 = 3
    rw [GaloisField.card 3 _ (by omega)]
    exact mod_four k
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card F by
      rw [Fintype.card_fin, hq]
      exact Nat.le_self_pow (by decide) r)
  let x := 2 * r ^ 5 + 1
  let y := 2 * r ^ 10 + r ^ 5
  let V := Vertex (Fin r) F x y
  let : Nonempty V := ⟨Sum.inl (Sum.inr ⟨0, by dsimp [x]; omega⟩)⟩
  have hv : Fintype.card V = (r ^ 5 + 1) ^ 3 := vertex_count r hq
  have hx : (leftSide (Fin r) F x y).ncard =
      ⌊(Fintype.card V : ℝ) ^ (2 / 3 : ℝ)⌋₊ := by
    rw [hv, left_count r hq, floor_cube]
  have he : r ^ 16 ≤ (graph e x y).edgeSet.ncard := by
    have h := edge_count e x y
    rw [Fintype.card_fin, hq] at h
    convert h using 1
    ring
  have hbound : c * (Fintype.card V : ℝ) ≤ ((graph e x y).edgeSet.ncard : ℝ) := by
    calc
      c * (Fintype.card V : ℝ) = c * ((r : ℝ) ^ 5 + 1) ^ 3 := by
        rw [hv]
        push_cast
        rfl
      _ ≤ (r : ℝ) ^ 16 := density_bound c hc.le r hr hcr
      _ ≤ ((graph e x y).edgeSet.ncard : ℝ) := by exact_mod_cast he
  obtain ⟨v, w, hw, hlen⟩ := hgraphs V (graph e x y) (leftSide (Fin r) F x y)
    (rightSide (Fin r) F x y) (bipartition e x y) hx hbound
  exact no_cycle e x y hn v w hw hlen

end MathlibExt.GraphTheory.ErdosProblem1080Wanted
