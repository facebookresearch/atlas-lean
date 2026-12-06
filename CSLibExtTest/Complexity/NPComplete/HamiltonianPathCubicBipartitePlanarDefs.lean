/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianPathCubicBipartitePlanarDefs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubicBipartitePlanar

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance Graph HamiltonianPathUndirectedFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianPathUndirectedInstance) :
    hamiltonianPathCubicBipartitePlanarDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianPathUndirectedFeasible i := by
  simp [hamiltonianPathCubicBipartitePlanarDec, bitDecode_bitEncode]

private theorem adj_iff (i : HamiltonianPathUndirectedInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

private instance (i : HamiltonianPathUndirectedInstance) : DecidableRel (Graph i).Adj :=
  fun u v => decidable_of_iff _ (adj_iff i u v).symm

/-- In a well-formed instance the degree of `v` is the number of listed edges at `v`. -/
private theorem degree_eq (i : HamiltonianPathUndirectedInstance)
    (hw : HamiltonianPathUndirected.WellFormed i)
    (v : Fin i.1) :
    (Graph i).degree v = i.2.countP (fun e => e.1 == (v : ℕ) || e.2 == (v : ℕ)) := by
  obtain ⟨-, hnd, hE⟩ := hw
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
  symm
  have mem : ∀ e, e ∈ (i.2.filter fun e => e.1 == (v : ℕ) || e.2 == (v : ℕ)).toFinset ↔
      e ∈ i.2 ∧ (e.1 = v ∨ e.2 = v) := by
    intro e; simp [List.mem_toFinset]
  refine Finset.card_bij (fun e he => ⟨if e.1 = v then e.2 else e.1, ?_⟩) ?_ ?_ ?_
  · have := hE e ((mem e).1 he).1
    split_ifs <;> omega
  · intro e he
    obtain ⟨hm, h⟩ := (mem e).1 he
    obtain ⟨-, -, hne, -⟩ := hE e hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, adj_iff, ne_eq, Fin.ext_iff]
    by_cases h1 : e.1 = v
    · simp only [h1, ↓reduceIte]
      exact ⟨by omega, Or.inl (by rw [← h1]; exact hm)⟩
    · have h2 : e.2 = v := h.resolve_left h1
      simp only [h1, ↓reduceIte]
      exact ⟨by omega, Or.inr (by rw [← h2]; exact hm)⟩
  · intro e he e' he' heq
    obtain ⟨hm, h⟩ := (mem e).1 he
    obtain ⟨hm', h'⟩ := (mem e').1 he'
    obtain ⟨-, -, -, hr⟩ := hE e hm
    have heq' := congrArg Fin.val heq
    simp only at heq'
    by_cases h1 : e.1 = v <;> by_cases h1' : e'.1 = v <;>
      simp only [h1, h1', ↓reduceIte] at heq'
    · exact Prod.ext (by omega) heq'
    · have : e' = (e.2, e.1) := Prod.ext heq'.symm (by omega)
      exact (hr (this ▸ hm')).elim
    · have : e' = (e.2, e.1) := Prod.ext (by omega) heq'.symm
      exact (hr (this ▸ hm')).elim
    · exact Prod.ext heq' (by omega)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, adj_iff] at hw
    obtain ⟨hne, h | h⟩ := hw
    · refine ⟨_, (mem _).2 ⟨h, Or.inl rfl⟩, ?_⟩
      simp
    · refine ⟨_, (mem _).2 ⟨h, Or.inr rfl⟩, ?_⟩
      have : (w : ℕ) ≠ v := fun e => hne (Fin.ext e.symm)
      simp [this]


/-- A graph whose vertices split into two nonempty sides with no edge between them has no
Hamiltonian path. -/
private theorem not_feasible_of_split (i : HamiltonianPathUndirectedInstance)
    (s : Fin i.1 → Bool) (hs : ∀ u v, (Graph i).Adj u v → s u = s v) (a b : Fin i.1)
    (hab : s a ≠ s b) : ¬ HamiltonianPathUndirectedFeasible i := by
  rintro ⟨path, -, -, hall, hadj⟩
  obtain ⟨ja, hja, ea⟩ := List.getElem_of_mem (hall a)
  obtain ⟨jb, hjb, eb⟩ := List.getElem_of_mem (hall b)
  have h0 : 0 < path.length := by omega
  have key : ∀ j (h : j < path.length), s path[j] = s (path[0]'h0) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro h; rw [← ih (by omega)]; exact (hs _ _ (hadj j h)).symm
  exact hab (by rw [← ea, ← eb, key ja hja, key jb hjb])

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

/-- The cube graph (3-bit numbers, adjacent when they differ in one bit). -/
private abbrev cube : HamiltonianPathUndirectedInstance :=
  (8, [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7),
    (6, 7)])

/-- A straight-line drawing of the cube graph (3-bit numbers, adjacent when they differ in one
bit). -/
private def cubeP : ℕ → ℤ × ℤ := fun v =>
  [(0, 60), (-59, 2), (62, 4), (3, -54), (4, 28), (-15, 10), (26, 12), (7, -6)].getD v (0, 0)

private theorem cube_base : HamiltonianPathUndirected.WellFormed cube := by
  unfold HamiltonianPathUndirected.WellFormed; decide +kernel

private theorem cube_planar : (Graph cube).IsPlanar :=
  isPlanar_of_drawing _ _ cubeP (by decide +kernel) (by decide +kernel)

/-- Two disjoint copies of the cube graph. -/
private abbrev twoCube : HamiltonianPathUndirectedInstance :=
  (16, [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7),
    (6, 7), (8, 9), (8, 10), (8, 12), (9, 11), (9, 13), (10, 11), (10, 14), (11, 15), (12, 13),
    (12, 14), (13, 15), (14, 15)])

/-- A straight-line drawing of two disjoint copies of the cube graph. -/
private def twoCubeP : ℕ → ℤ × ℤ := fun v =>
  [(0, 60), (-59, 2), (62, 4), (3, -54), (4, 28), (-15, 10), (26, 12), (7, -6),
    (630, 67), (571, 9), (692, 11), (633, -47), (634, 35), (615, 17), (656, 19),
    (637, 1)].getD v (0, 0)

private theorem twoCube_base : HamiltonianPathUndirected.WellFormed twoCube := by
  unfold HamiltonianPathUndirected.WellFormed; decide +kernel

private theorem twoCube_planar : (Graph twoCube).IsPlanar :=
  isPlanar_of_drawing _ _ twoCubeP (by decide +kernel) (by decide +kernel)

/-- The complete graph on four vertices. -/
private abbrev k4 : HamiltonianPathUndirectedInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

/-- A straight-line drawing of the complete graph on four vertices. -/
private def k4P : ℕ → ℤ × ℤ := fun v =>
  [(0, 60), (-52, -30), (52, -30), (0, 0)].getD v (0, 0)

private theorem k4_base : HamiltonianPathUndirected.WellFormed k4 := by
  unfold HamiltonianPathUndirected.WellFormed; decide +kernel

private theorem k4_planar : (Graph k4).IsPlanar :=
  isPlanar_of_drawing _ _ k4P (by decide +kernel) (by decide +kernel)

/-- The path `0 - 1 - 2`. -/
private abbrev p3 : HamiltonianPathUndirectedInstance :=
  (3, [(0, 1), (1, 2)])

/-- A straight-line drawing of the path `0 - 1 - 2`. -/
private def p3P : ℕ → ℤ × ℤ := fun v =>
  [(0, 0), (5, 1), (10, 0)].getD v (0, 0)

private theorem p3_base : HamiltonianPathUndirected.WellFormed p3 := by
  unfold HamiltonianPathUndirected.WellFormed; decide +kernel

private theorem p3_planar : (Graph p3).IsPlanar :=
  isPlanar_of_drawing _ _ p3P (by decide +kernel) (by decide +kernel)

/-- The side of a vertex in a 2-coloring. -/
private def cube_bipartiteSide (u : ℕ) : Bool :=
  decide (u ∈ [1, 2, 4, 7])

private theorem cube_bipartite : (Graph cube).IsBipartite := by
  have h : ∀ u v : Fin cube.1, (Graph cube).Adj u v →
      cube_bipartiteSide u ≠ cube_bipartiteSide v := by
    decide +kernel
  exact ⟨SimpleGraph.Coloring.mk (fun v => if cube_bipartiteSide v then 1 else 0)
    fun {u v} huv => by
      have := h u v huv
      cases hu : cube_bipartiteSide u <;> cases hv : cube_bipartiteSide v <;> simp_all⟩

/-- The side of a vertex in a 2-coloring. -/
private def twoCube_bipartiteSide (u : ℕ) : Bool :=
  decide (u ∈ [1, 2, 4, 7, 9, 10, 12, 15])

private theorem twoCube_bipartite : (Graph twoCube).IsBipartite := by
  have h : ∀ u v : Fin twoCube.1, (Graph twoCube).Adj u v →
      twoCube_bipartiteSide u ≠ twoCube_bipartiteSide v := by
    decide +kernel
  exact ⟨SimpleGraph.Coloring.mk (fun v => if twoCube_bipartiteSide v then 1 else 0)
    fun {u v} huv => by
      have := h u v huv
      cases hu : twoCube_bipartiteSide u <;> cases hv : twoCube_bipartiteSide v <;> simp_all⟩

/-- The side of a vertex in a 2-coloring. -/
private def p3_bipartiteSide (u : ℕ) : Bool :=
  decide (u ∈ [1])

private theorem p3_bipartite : (Graph p3).IsBipartite := by
  have h : ∀ u v : Fin p3.1, (Graph p3).Adj u v →
      p3_bipartiteSide u ≠ p3_bipartiteSide v := by
    decide +kernel
  exact ⟨SimpleGraph.Coloring.mk (fun v => if p3_bipartiteSide v then 1 else 0)
    fun {u v} huv => by
      have := h u v huv
      cases hu : p3_bipartiteSide u <;> cases hv : p3_bipartiteSide v <;> simp_all⟩

private theorem cube_regular : (Graph cube).IsRegularOfDegree 3 := by
  have h : ∀ v : Fin cube.1,
      cube.2.countP (fun e => e.1 == (v : ℕ) || e.2 == (v : ℕ)) = 3 := by
    decide +kernel
  intro v
  convert (degree_eq cube cube_base v).trans (h v)

private theorem twoCube_regular : (Graph twoCube).IsRegularOfDegree 3 := by
  have h : ∀ v : Fin twoCube.1,
      twoCube.2.countP (fun e => e.1 == (v : ℕ) || e.2 == (v : ℕ)) = 3 := by
    decide +kernel
  intro v
  convert (degree_eq twoCube twoCube_base v).trans (h v)

private theorem k4_regular : (Graph k4).IsRegularOfDegree 3 := by
  have h : ∀ v : Fin k4.1,
      k4.2.countP (fun e => e.1 == (v : ℕ) || e.2 == (v : ℕ)) = 3 := by
    decide +kernel
  intro v
  convert (degree_eq k4 k4_base v).trans (h v)

/-- A Hamiltonian path of the cube graph (a Gray code). -/
private theorem cube_feasible : HamiltonianPathUndirectedFeasible cube := by
  refine ⟨[0, 1, 3, 2, 6, 4, 5, 7], by decide, rfl, by decide, ?_⟩
  intro j h
  have hj : j < 7 := by simp at h; omega
  interval_cases j <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> decide

/-- A Hamiltonian path of the complete graph on four vertices. -/
private theorem k4_feasible : HamiltonianPathUndirectedFeasible k4 := by
  refine ⟨[0, 1, 2, 3], by decide, rfl, by decide, ?_⟩
  intro j h
  have hj : j < 3 := by simp at h; omega
  interval_cases j <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> decide

/-- The path `0, 1, 2` is a Hamiltonian path of `p3`. -/
private theorem p3_feasible : HamiltonianPathUndirectedFeasible p3 := by
  refine ⟨[0, 1, 2], by decide, rfl, by decide, ?_⟩
  intro j h
  have hj : j < 2 := by simp at h; omega
  interval_cases j <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> decide

/-- The decision problem accepts the cube graph: bipartite, cubic and planar, with a Hamiltonian
path. -/
example : hamiltonianPathCubicBipartitePlanarDec (bitEncode cube) = true := by
  have hw : WellFormed cube :=
    ⟨cube_base, cube_bipartite, by convert cube_regular, cube_planar⟩
  simp [hamiltonianPathCubicBipartitePlanarDec, bitDecode_bitEncode, hw, cube_feasible]

/-- Two disjoint copies of the cube graph form a well-formed bipartite cubic planar instance with
no Hamiltonian path, since no edge joins the copies: the decision problem rejects it. -/
example : hamiltonianPathCubicBipartitePlanarDec (bitEncode twoCube) = false := by
  have hw : WellFormed twoCube :=
    ⟨twoCube_base, twoCube_bipartite, by convert twoCube_regular, twoCube_planar⟩
  have hf : ¬ HamiltonianPathUndirectedFeasible twoCube :=
    not_feasible_of_split _ (fun v => decide ((v : ℕ) < 8)) (by decide +kernel) 0 8
      (by decide)
  simp [hamiltonianPathCubicBipartitePlanarDec, bitDecode_bitEncode, hw, hf]

/-- The complete graph on four vertices is cubic and planar, with a Hamiltonian path, but its
triangle `0, 1, 2` cannot be 2-colored: the problem rejects it. -/
example : HamiltonianPathUndirected.WellFormed k4 ∧ (Graph k4).IsRegularOfDegree 3 ∧
    (Graph k4).IsPlanar ∧ HamiltonianPathUndirectedFeasible k4 ∧
    hamiltonianPathCubicBipartitePlanarDec (bitEncode k4) = false := by
  have hb : ¬ (Graph k4).IsBipartite := by
    rintro ⟨col⟩
    have h01 : col 0 ≠ col 1 := col.valid (by decide)
    have h12 : col 1 ≠ col 2 := col.valid (by decide)
    have h02 : col 0 ≠ col 2 := col.valid (by decide)
    revert h01 h12 h02
    generalize col 0 = x; generalize col 1 = y; generalize col 2 = z
    revert x y z
    decide
  have hw : ¬ WellFormed k4 := fun h => hb h.2.1
  exact ⟨k4_base, k4_regular, k4_planar, k4_feasible,
    by simp [hamiltonianPathCubicBipartitePlanarDec, bitDecode_bitEncode, hw]⟩

/-- The path `0 - 1 - 2` is bipartite and planar, with a Hamiltonian path, but vertex `0` has
degree `1`, not `3`: the problem rejects it. -/
example : HamiltonianPathUndirected.WellFormed p3 ∧ (Graph p3).IsBipartite ∧ (Graph p3).IsPlanar ∧
    HamiltonianPathUndirectedFeasible p3 ∧
    hamiltonianPathCubicBipartitePlanarDec (bitEncode p3) = false := by
  have hw : ¬ WellFormed p3 := by
    intro h
    have h0 : (Graph p3).degree 0 = 3 := by convert h.2.2.1 0
    have : (Graph p3).degree 0 = 1 := (degree_eq p3 p3_base 0).trans (by decide)
    omega
  exact ⟨p3_base, p3_bipartite, p3_planar, p3_feasible,
    by simp [hamiltonianPathCubicBipartitePlanarDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : hamiltonianPathCubicBipartitePlanarDec [true] = false := by
  have h : bitDecode (α := HamiltonianPathUndirectedInstance) [true] = none := rfl
  simp [hamiltonianPathCubicBipartitePlanarDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubicBipartitePlanar
