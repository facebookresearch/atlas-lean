/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThicknessDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThickness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitThicknessDec k (bitEncode i) = true ↔
      WellFormed k i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitThicknessDec, bitDecode_bitEncode]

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

/-- The triangle on `0, 1, 2`. -/
private abbrev k3 : HamiltonianCycleUndirectedInstance :=
  (3, [(0, 1), (1, 2), (0, 2)])

/-- The path `0 - 1 - 2`. -/
private abbrev p3 : HamiltonianCycleUndirectedInstance :=
  (3, [(0, 1), (1, 2)])

private theorem k3_graph : Graph k3 = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The cycle `0, 1, 2, 0` visits every vertex of the triangle once. -/
private theorem k3_hamiltonian : (Graph k3).IsHamiltonian := by
  rw [k3_graph]
  exact (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simp)).2
    ⟨⟨⟨Fin.cast (Fintype.card_fin _), fun {a b} h => (SimpleGraph.top_adj _ _).2 fun e =>
      h.ne (Fin.cast_injective (Fintype.card_fin _) e)⟩, Fin.cast_injective (Fintype.card_fin _)⟩⟩

/-- The edge `{0, 1}` of the path is a bridge, so the path is not Hamiltonian. -/
private theorem p3_not_hamiltonian : ¬ (Graph p3).IsHamiltonian := by
  have hadj : ∀ u v : Fin 3, (Graph p3).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2)] ∨ ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2)]) :=
    fun u v => SimpleGraph.fromRel_adj _ _ _
  apply SimpleGraph.IsBridge.not_isHamiltonian (e := s(0, 1))
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  obtain ⟨d, -, h0, h1⟩ := p.exists_boundary_dart {0} rfl (by simp)
  have hd := d.adj
  rw [Set.mem_singleton_iff] at h0
  rw [h0] at hd
  revert hd h1
  generalize d.snd = w
  intro h1 hd
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, hadj] at hd
  fin_cases w <;> simp_all

/-- One layer holding every edge: the triangle has thickness at most `1`. -/
private theorem k3_thickness : GraphThickness.GraphThicknessFeasible (withThickness 1 k3) :=
  ⟨fun _ => ⟨0, by decide⟩, fun c => by
    fin_cases c
    exact isPlanar_of_drawing _ _ (fun v => [(0, 0), (5, 0), (0, 5)].getD v (0, 0)) (by decide)
      (by decide)⟩

/-- One layer holding both edges: the path has thickness at most `1`. -/
private theorem p3_thickness : GraphThickness.GraphThicknessFeasible (withThickness 1 p3) :=
  ⟨fun _ => ⟨0, by decide⟩, fun c => by
    fin_cases c
    exact isPlanar_of_drawing _ _ (fun v => [(0, 0), (5, 1), (10, 0)].getD v (0, 0)) (by decide)
      (by decide)⟩

/-- The decision problem with `k = 1` accepts the triangle: it is planar and Hamiltonian. -/
example : hamiltonianCircuitThicknessDec 1 (bitEncode k3) = true := by
  have hw : WellFormed 1 k3 :=
    ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, k3_thickness⟩
  have hf : HamiltonianCycleUndirectedFeasible k3 := ⟨le_rfl, k3_hamiltonian⟩
  simp [hamiltonianCircuitThicknessDec, bitDecode_bitEncode, hw, hf]

/-- `k` is only an upper bound: with `k = 2` the second layer may stay empty, and the triangle is
still accepted. -/
example : hamiltonianCircuitThicknessDec 2 (bitEncode k3) = true := by
  have ht : GraphThickness.GraphThicknessFeasible (withThickness 2 k3) :=
    ⟨fun _ => ⟨0, by decide⟩, fun c => by
      fin_cases c <;>
      exact isPlanar_of_drawing _ _ (fun v => [(0, 0), (5, 0), (0, 5)].getD v (0, 0))
        (by decide) (by decide)⟩
  have hw : WellFormed 2 k3 := ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, ht⟩
  have hf : HamiltonianCycleUndirectedFeasible k3 := ⟨le_rfl, k3_hamiltonian⟩
  simp [hamiltonianCircuitThicknessDec, bitDecode_bitEncode, hw, hf]

/-- The path `0 - 1 - 2` has thickness `1` but its edge `0 - 1` is a bridge, so it has no
Hamiltonian cycle: the decision problem with `k = 1` rejects it. -/
example : hamiltonianCircuitThicknessDec 1 (bitEncode p3) = false := by
  have hw : WellFormed 1 p3 :=
    ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, p3_thickness⟩
  have hf : ¬ HamiltonianCycleUndirectedFeasible p3 := fun h => p3_not_hamiltonian h.2
  simp [hamiltonianCircuitThicknessDec, bitDecode_bitEncode, hw, hf]

/-- With `k = 0` there are no layers, so a graph with an edge has no thickness witness: the
triangle is a well-formed HAMILTONIAN CIRCUIT instance with a Hamiltonian cycle, but the problem
with `k = 0` rejects it. -/
example : HamiltonianCycleUndirected.WellFormed k3 ∧ HamiltonianCycleUndirectedFeasible k3 ∧
    hamiltonianCircuitThicknessDec 0 (bitEncode k3) = false := by
  have hw : ¬ WellFormed 0 k3 := by
    rintro ⟨-, f, -⟩
    exact (f ⟨0, by decide⟩).elim0
  exact ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, ⟨le_rfl, k3_hamiltonian⟩,
    by simp [hamiltonianCircuitThicknessDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (k : ℕ) : hamiltonianCircuitThicknessDec k [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitThicknessDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThickness
