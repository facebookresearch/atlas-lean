/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonianDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : TriangleFreeIndependentSetInstance) :
    independentSetPlanarRegularHamiltonianDec k (bitEncode i) = true ↔
      WellFormed k i ∧ TriangleFreeIndependentSetFeasible i := by
  simp [independentSetPlanarRegularHamiltonianDec, bitDecode_bitEncode]

/-! A sound checker for straight-line drawings with integer coordinates. -/

/-- The linear functional `p ↦ w.1 * p.1 + w.2 * p.2` on integer points. -/
private def lin (w p : ℤ × ℤ) : ℤ := w.1 * p.1 + w.2 * p.2

/-- A normal vector of the line through `a` and `b`. -/
private def nrm (a b : ℤ × ℤ) : ℤ × ℤ := (a.2 - b.2, b.1 - a.1)

/-- Under the functional `lin w`, both ends of `a b` lie strictly below both ends of `c d`. -/
private def sep (w a b c d : ℤ × ℤ) : Bool :=
  decide (lin w a < lin w c ∧ lin w a < lin w d ∧ lin w b < lin w c ∧ lin w b < lin w d)

/-- `d` lies off the line through `a` and `b`. -/
private def offLine (a b d : ℤ × ℤ) : Bool := lin (nrm a b) d != lin (nrm a b) a

/-- Two segments that pass this test meet at most in a common endpoint. -/
private def pairOK (a b c d : ℤ × ℤ) : Bool :=
  [nrm c d, nrm a b, (1, 0), (0, 1)].any (fun w => sep w a b c d || sep w c d a b) ||
    (a == c && offLine a b d) ||
    (a == d && offLine a b c) || (b == c && offLine b a d) || (b == d && offLine b a c)

/-- The real point of an integer point. -/
private def toR (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

private def linR (w : ℤ × ℤ) (p : ℝ × ℝ) : ℝ := (w.1 : ℝ) * p.1 + (w.2 : ℝ) * p.2

private theorem linR_toR (w p : ℤ × ℤ) : linR w (toR p) = (lin w p : ℝ) := by
  simp [linR, toR, lin]

private theorem linR_seg {w : ℤ × ℤ} {a b : ℝ × ℝ} {p : ℝ × ℝ} (hp : p ∈ SimpleGraph.Segment a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2)) ∧
      linR w p = linR w a + t * (linR w b - linR w a) := by
  obtain ⟨t, h0, h1, hx, hy⟩ := hp
  refine ⟨t, h0, h1, Prod.ext hx hy, ?_⟩
  simp only [linR, hx, hy]
  ring

private theorem lin_nrm (a b : ℤ × ℤ) : lin (nrm a b) b = lin (nrm a b) a := by
  simp [lin, nrm]; ring

private theorem conv_lt {x y z t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hx : x < z) (hy : y < z) :
    x + t * (y - x) < z := by
  rcases le_total x y with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h)]

private theorem seg_sep {w a b c d : ℤ × ℤ} (h : sep w a b c d = true) :
    SimpleGraph.Segment (toR a) (toR b) ∩ SimpleGraph.Segment (toR c) (toR d) = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hab hcd
  obtain ⟨t, ht0, ht1, -, hl⟩ := linR_seg (w := w) hab
  obtain ⟨s, hs0, hs1, -, hl'⟩ := linR_seg (w := w) hcd
  simp only [linR_toR] at hl hl'
  simp only [sep, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 := conv_lt ht0 ht1 (by exact_mod_cast h1 : (lin w a : ℝ) < lin w c)
    (by exact_mod_cast h3 : (lin w b : ℝ) < lin w c)
  have e2 := conv_lt ht0 ht1 (by exact_mod_cast h2 : (lin w a : ℝ) < lin w d)
    (by exact_mod_cast h4 : (lin w b : ℝ) < lin w d)
  rcases le_total (lin w c : ℝ) (lin w d) with h | h
  · nlinarith [mul_nonneg hs0 (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 h)]

private theorem seg_shared {a b d : ℤ × ℤ} (h : offLine a b d = true) :
    SimpleGraph.Segment (toR a) (toR b) ∩ SimpleGraph.Segment (toR a) (toR d) ⊆ {toR a} := by
  rintro p ⟨hab, had⟩
  obtain ⟨t, -, -, -, hl⟩ := linR_seg (w := nrm a b) hab
  obtain ⟨s, -, -, hp, hl'⟩ := linR_seg (w := nrm a b) had
  simp only [linR_toR, lin_nrm] at hl hl'
  simp only [offLine, bne_iff_ne, ne_eq] at h
  have h' : (lin (nrm a b) d : ℝ) - lin (nrm a b) a ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h)
  have hs : s = 0 := by
    have : s * ((lin (nrm a b) d : ℝ) - lin (nrm a b) a) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right h'
  simp [hp, hs]

private theorem seg_comm (a b : ℝ × ℝ) :
    SimpleGraph.Segment a b = SimpleGraph.Segment b a := by
  have key : ∀ a b : ℝ × ℝ, SimpleGraph.Segment a b ⊆ SimpleGraph.Segment b a := by
    rintro a b p ⟨t, h0, h1, hx, hy⟩
    exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩
  exact Set.Subset.antisymm (key a b) (key b a)

private theorem pairOK_sound {a b c d : ℤ × ℤ} (h : pairOK a b c d = true) :
    SimpleGraph.Segment (toR a) (toR b) ∩ SimpleGraph.Segment (toR c) (toR d) ⊆
      ({toR a, toR b} : Set (ℝ × ℝ)) ∩ {toR c, toR d} := by
  simp only [pairOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((((h | ⟨he, h⟩) | ⟨he, h⟩) | ⟨he, h⟩) | ⟨he, h⟩)
  · simp only [List.any_eq_true, Bool.or_eq_true] at h
    obtain ⟨w, -, h | h⟩ := h
    · rw [seg_sep h]; exact Set.empty_subset _
    · rw [Set.inter_comm, seg_sep h]; exact Set.empty_subset _
  · obtain rfl : c = a := he.symm
    intro p hp; have := seg_shared h hp; simp_all
  · obtain rfl : d = a := he.symm
    intro p hp
    rw [seg_comm (toR c)] at hp
    have := seg_shared h hp; simp_all
  · obtain rfl : c = b := he.symm
    intro p hp
    rw [seg_comm (toR a)] at hp
    have := seg_shared h hp; simp_all
  · obtain rfl : d = b := he.symm
    intro p hp
    rw [seg_comm (toR a), seg_comm (toR c)] at hp
    have := seg_shared h hp; simp_all

/-- Each pair of entries of the edge list, taken in list order, passes `pairOK` under `P`. -/
private def drawingOK (P : ℕ → ℤ × ℤ) (E : List (ℕ × ℕ)) : Bool :=
  decide (E.Pairwise fun e e' => pairOK (P e.1) (P e.2) (P e'.1) (P e'.2) = true)

private theorem pairwise_or {α : Type*} {R : α → α → Prop} {l : List α} (hl : l.Pairwise R)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : R a b ∨ R b a := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · subst h1; exact Or.inl (hl.1 _ h2)
    · subst h2; exact Or.inr (hl.1 _ h1)
    · exact ih hl.2 h1 h2

private theorem isPlanar_of_drawing (n : ℕ) (E : List (ℕ × ℕ)) (P : ℕ → ℤ × ℤ)
    (hinj : ∀ u v : Fin n, P u = P v → u = v) (hok : drawingOK P E = true) :
    (Cslib.Complexity.Karp.edgeGraph n E).IsPlanar := by
  have adj : ∀ u v : Fin n, (Cslib.Complexity.Karp.edgeGraph n E).Adj u v →
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ E ∨ ((v : ℕ), (u : ℕ)) ∈ E) :=
    fun u v h => (SimpleGraph.fromRel_adj _ _ _).1 h
  have finj : Function.Injective fun v : Fin n => toR (P v) := by
    intro u v h
    simp only [toR, Prod.mk.injEq, Int.cast_inj] at h
    exact hinj u v (Prod.ext h.1 h.2)
  simp only [drawingOK, decide_eq_true_eq] at hok
  have key : ∀ v w x y : Fin n, ((v : ℕ), (w : ℕ)) ∈ E → ((x : ℕ), (y : ℕ)) ∈ E →
      ({v, w} : Set (Fin n)) ≠ {x, y} →
      SimpleGraph.Segment (toR (P v)) (toR (P w)) ∩ SimpleGraph.Segment (toR (P x)) (toR (P y)) ⊆
        ({toR (P v), toR (P w)} : Set (ℝ × ℝ)) ∩ {toR (P x), toR (P y)} := by
    intro v w x y h1 h2 hne
    have hne' : ((v : ℕ), (w : ℕ)) ≠ ((x : ℕ), (y : ℕ)) := by
      intro h
      simp only [Prod.mk.injEq] at h
      exact hne (by rw [Fin.ext h.1, Fin.ext h.2])
    rcases pairwise_or hok h1 h2 hne' with h | h
    · exact pairOK_sound h
    · rw [Set.inter_comm, Set.inter_comm {toR (P v), _}]
      exact pairOK_sound h
  right
  refine ⟨fun v => toR (P v), finj, fun v w h => finj.ne (adj v w h).1, ?_⟩
  intro v w x y hvw hxy hne
  rcases (adj v w hvw).2 with h1 | h1 <;> rcases (adj x y hxy).2 with h2 | h2
  · exact key v w x y h1 h2 hne
  · rw [seg_comm (toR (P x)), Set.pair_comm (toR (P x))]
    exact key v w y x h1 h2 (by rwa [Set.pair_comm y])
  · rw [seg_comm (toR (P v)), Set.pair_comm (toR (P v))]
    exact key w v x y h1 h2 (by rwa [Set.pair_comm w])
  · rw [seg_comm (toR (P v)), Set.pair_comm (toR (P v)), seg_comm (toR (P x)),
      Set.pair_comm (toR (P x))]
    exact key w v y x h1 h2 (by rwa [Set.pair_comm w, Set.pair_comm y])

private theorem adj_iff (i : TriangleFreeIndependentSetInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

private instance (i : TriangleFreeIndependentSetInstance) : DecidableRel (Graph i).Adj :=
  fun u v => decidable_of_iff _ (adj_iff i u v).symm

/-- A finset with no two adjacent members is independent. -/
private theorem indep_of (i : TriangleFreeIndependentSetInstance) (s : Finset (Fin i.1))
    (h : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬ (Graph i).Adj u v) :
    (Graph i).IsIndepSet (s : Set (Fin i.1)) :=
  fun u hu v hv huv => h u hu v hv huv


/-- The complete graph on four vertices with bound `K = 1`. -/
private abbrev k4 : TriangleFreeIndependentSetInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 1)

/-- The complete graph on four vertices with bound `K = 2`. -/
private abbrev k4Two : TriangleFreeIndependentSetInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 2)

/-- Two disjoint triangles `0, 1, 2` and `3, 4, 5` with bound `K = 2`. -/
private abbrev twoK3 : TriangleFreeIndependentSetInstance :=
  (6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)], 2)

private theorem k4_graph : Graph k4 = ⊤ := by
  ext u w
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases w <;> decide

/-- The complete graph on four vertices is Hamiltonian. -/
private theorem k4_hamiltonian : (Graph k4).IsHamiltonian := by
  rw [k4_graph]
  exact (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simp)).2
    ⟨⟨⟨Fin.cast (Fintype.card_fin _), fun {a b} h => (SimpleGraph.top_adj _ _).2 fun e =>
      h.ne (Fin.cast_injective (Fintype.card_fin _) e)⟩, Fin.cast_injective (Fintype.card_fin _)⟩⟩

private theorem k4_planar : (Graph k4).IsPlanar :=
  isPlanar_of_drawing _ _ (fun v => [(0, 60), (-52, -30), (52, -30), (0, 0)].getD v (0, 0))
    (by decide) (by decide)

private theorem twoK3_planar : (Graph twoK3).IsPlanar :=
  isPlanar_of_drawing _ _
    (fun v => [(0, 0), (5, 0), (0, 5), (20, 0), (25, 0), (20, 5)].getD v (0, 0))
    (by decide) (by decide)

private theorem k4_regular : (Graph k4).IsRegularOfDegree 3 := by
  have h : ∀ v, (Graph k4).degree v = 3 := by decide
  intro v
  convert h v

private theorem twoK3_regular : (Graph twoK3).IsRegularOfDegree 2 := by
  have h : ∀ v, (Graph twoK3).degree v = 2 := by decide
  intro v
  convert h v

/-- No edge joins the two triangles, so the graph is not connected and not Hamiltonian. -/
private theorem twoK3_not_hamiltonian : ¬ (Graph twoK3).IsHamiltonian := by
  intro h
  obtain ⟨p⟩ := h.connected.preconnected 0 3
  have hside : ∀ u w : Fin 6, (Graph twoK3).Adj u w → ((u : ℕ) < 3 ↔ (w : ℕ) < 3) := by decide
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {x | (x : ℕ) < 3} (by decide) (by decide)
  exact h2 ((hside _ _ d.adj).1 h1)

/-- The decision problem with `k = 3` accepts the complete graph on four vertices with `K = 1`. -/
example : independentSetPlanarRegularHamiltonianDec 3 (bitEncode k4) = true := by
  have hw : WellFormed 3 k4 :=
    ⟨by decide, by decide, by decide, k4_planar, by convert k4_regular, k4_hamiltonian⟩
  have hf : TriangleFreeIndependentSetFeasible k4 := ⟨{0}, by decide, indep_of _ _ (by decide)⟩
  simp [independentSetPlanarRegularHamiltonianDec, bitDecode_bitEncode, hw, hf]

/-- With `K = 2` the complete graph is still well formed for `k = 3`, but any two of its vertices
are adjacent: rejected. -/
example : independentSetPlanarRegularHamiltonianDec 3 (bitEncode k4Two) = false := by
  have hr : (Graph k4Two).IsRegularOfDegree 3 := k4_regular
  have hw : WellFormed 3 k4Two :=
    ⟨by decide, by decide, by decide, k4_planar, by convert hr, k4_hamiltonian⟩
  have hf : ¬ TriangleFreeIndependentSetFeasible k4Two := by
    rintro ⟨s, hs, hind⟩
    have h : ∀ s : Finset (Fin 4), 2 ≤ s.card → ∃ u ∈ s, ∃ w ∈ s, (Graph k4Two).Adj u w := by
      decide
    obtain ⟨u, hu, w, hw, huw⟩ := h s hs
    exact hind hu hw huw.ne huw
  simp [independentSetPlanarRegularHamiltonianDec, bitDecode_bitEncode, hw, hf]

/-- The degree `k` is fixed by the problem: the complete graph on four vertices is 3-regular, so
the problem with `k = 2` rejects it. -/
example : independentSetPlanarRegularHamiltonianDec 2 (bitEncode k4) = false := by
  have hw : ¬ WellFormed 2 k4 := by
    rintro ⟨-, -, -, -, h, -⟩
    have h0 : (Graph k4).degree 0 = 2 := by convert h 0
    have : (Graph k4).degree 0 = 3 := by decide
    omega
  simp [independentSetPlanarRegularHamiltonianDec, bitDecode_bitEncode, hw]

/-- Two disjoint triangles are planar and 2-regular and have the independent set `{0, 3}`, but
they are not Hamiltonian: the problem with `k = 2` rejects them. -/
example : (Graph twoK3).IsPlanar ∧ (Graph twoK3).IsRegularOfDegree 2 ∧
    TriangleFreeIndependentSetFeasible twoK3 ∧
    independentSetPlanarRegularHamiltonianDec 2 (bitEncode twoK3) = false := by
  have hw : ¬ WellFormed 2 twoK3 := fun h => twoK3_not_hamiltonian h.2.2.2.2.2
  exact ⟨twoK3_planar, twoK3_regular, ⟨{0, 3}, by decide, indep_of _ _ (by decide)⟩,
    by simp [independentSetPlanarRegularHamiltonianDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (k : ℕ) : independentSetPlanarRegularHamiltonianDec k [true] = false := by
  have h : bitDecode (α := TriangleFreeIndependentSetInstance) [true] = none := rfl
  simp [independentSetPlanarRegularHamiltonianDec, h]

end MetaMathlibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian
