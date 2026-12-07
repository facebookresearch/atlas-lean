/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianPathFiveRegularPlanarDefs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFiveRegularPlanar

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance Graph HamiltonianPathUndirectedFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianPathUndirectedInstance) :
    hamiltonianPathFiveRegularPlanarDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianPathUndirectedFeasible i := by
  simp [hamiltonianPathFiveRegularPlanarDec, bitDecode_bitEncode]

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

/-- The icosahedron. -/
private abbrev ico : HamiltonianPathUndirectedInstance :=
  (12, [(0, 1), (0, 2), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 7), (1, 8), (2, 4), (2, 6),
    (2, 8), (3, 7), (3, 8), (3, 9), (3, 11), (4, 6), (4, 8), (4, 9), (4, 10), (5, 6), (5, 7),
    (5, 10), (5, 11), (6, 10), (7, 11), (8, 9), (9, 10), (9, 11), (10, 11)])

/-- A straight-line drawing of the icosahedron. -/
private def icoP : ℕ → ℤ × ℤ := fun v =>
  [(0, 2000), (-1732, -1000), (1732, -1000), (-472, -273), (472, -273), (0, 545),
    (472, 273), (-472, 273), (0, -545), (0, -182), (157, 91), (-157, 91)].getD v (0, 0)

/-- Two disjoint copies of the icosahedron. -/
private abbrev twoIco : HamiltonianPathUndirectedInstance :=
  (24, [(0, 1), (0, 2), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 7), (1, 8), (2, 4), (2, 6),
    (2, 8), (3, 7), (3, 8), (3, 9), (3, 11), (4, 6), (4, 8), (4, 9), (4, 10), (5, 6), (5, 7),
    (5, 10), (5, 11), (6, 10), (7, 11), (8, 9), (9, 10), (9, 11), (10, 11), (12, 13), (12, 14),
    (12, 17), (12, 18), (12, 19), (13, 14), (13, 15), (13, 19), (13, 20), (14, 16), (14, 18),
    (14, 20), (15, 19), (15, 20), (15, 21), (15, 23), (16, 18), (16, 20), (16, 21), (16, 22),
    (17, 18), (17, 19), (17, 22), (17, 23), (18, 22), (19, 23), (20, 21), (21, 22), (21, 23),
    (22, 23)])

/-- A straight-line drawing of two disjoint copies of the icosahedron. -/
private def twoIcoP : ℕ → ℤ × ℤ := fun v =>
  [(0, 2000), (-1732, -1000), (1732, -1000), (-472, -273), (472, -273), (0, 545),
    (472, 273), (-472, 273), (0, -545), (0, -182), (157, 91), (-157, 91),
    (17330, 2007), (15598, -993), (19062, -993), (16858, -266), (17802, -266),
    (17330, 552), (17802, 280), (16858, 280), (17330, -538), (17330, -175),
    (17487, 98), (17173, 98)].getD v (0, 0)

/-- The complete graph on four vertices. -/
private abbrev k4 : HamiltonianPathUndirectedInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

/-- A straight-line drawing of the complete graph on four vertices. -/
private def k4P : ℕ → ℤ × ℤ := fun v =>
  [(0, 60), (-52, -30), (52, -30), (0, 0)].getD v (0, 0)

private theorem ico_base : HamiltonianPathUndirected.WellFormed ico := by
  unfold HamiltonianPathUndirected.WellFormed; decide +kernel

private theorem twoIco_base : HamiltonianPathUndirected.WellFormed twoIco := by
  unfold HamiltonianPathUndirected.WellFormed; decide +kernel

private theorem k4_base : HamiltonianPathUndirected.WellFormed k4 := by
  unfold HamiltonianPathUndirected.WellFormed; decide +kernel

private theorem ico_planar : (Graph ico).IsPlanar :=
  isPlanar_of_drawing _ _ icoP (by decide +kernel) (by decide +kernel)

private theorem twoIco_planar : (Graph twoIco).IsPlanar :=
  isPlanar_of_drawing _ _ twoIcoP (by decide +kernel) (by decide +kernel)

private theorem k4_planar : (Graph k4).IsPlanar :=
  isPlanar_of_drawing _ _ k4P (by decide +kernel) (by decide +kernel)

private theorem ico_regular : (Graph ico).IsRegularOfDegree 5 := by
  have h : ∀ v : Fin ico.1,
      ico.2.countP (fun e => e.1 == (v : ℕ) || e.2 == (v : ℕ)) = 5 := by
    decide +kernel
  intro v
  convert (degree_eq ico ico_base v).trans (h v)

private theorem twoIco_regular : (Graph twoIco).IsRegularOfDegree 5 := by
  have h : ∀ v : Fin twoIco.1,
      twoIco.2.countP (fun e => e.1 == (v : ℕ) || e.2 == (v : ℕ)) = 5 := by
    decide +kernel
  intro v
  convert (degree_eq twoIco twoIco_base v).trans (h v)

/-- A Hamiltonian path of the icosahedron. -/
private theorem ico_feasible : HamiltonianPathUndirectedFeasible ico := by
  refine ⟨[0, 1, 2, 4, 6, 5, 7, 3, 8, 9, 10, 11], by decide, rfl, by decide, ?_⟩
  intro j h
  have hj : j < 11 := by simp at h; omega
  interval_cases j <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> decide

/-- A Hamiltonian path of the complete graph on four vertices. -/
private theorem k4_feasible : HamiltonianPathUndirectedFeasible k4 := by
  refine ⟨[0, 1, 2, 3], by decide, rfl, by decide, ?_⟩
  intro j h
  have hj : j < 3 := by simp at h; omega
  interval_cases j <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> decide

/-- The decision problem accepts the icosahedron: it is planar and 5-regular, with a Hamiltonian
path. -/
example : hamiltonianPathFiveRegularPlanarDec (bitEncode ico) = true := by
  have hw : WellFormed ico :=
    ⟨ico_base, ico_planar, by convert ico_regular⟩
  simp [hamiltonianPathFiveRegularPlanarDec, bitDecode_bitEncode, hw, ico_feasible]

/-- Two disjoint copies of the icosahedron form a well-formed planar 5-regular instance with no
Hamiltonian path, since no edge joins the copies: the decision problem rejects it. -/
example : hamiltonianPathFiveRegularPlanarDec (bitEncode twoIco) = false := by
  have hw : WellFormed twoIco :=
    ⟨twoIco_base, twoIco_planar, by convert twoIco_regular⟩
  have hf : ¬ HamiltonianPathUndirectedFeasible twoIco :=
    not_feasible_of_split _ (fun v => decide ((v : ℕ) < 12)) (by decide +kernel) 0 12
      (by decide)
  simp [hamiltonianPathFiveRegularPlanarDec, bitDecode_bitEncode, hw, hf]

/-- The complete graph on four vertices is planar, with a Hamiltonian path, but its vertices have
degree 3, not 5: the problem rejects it. -/
example : HamiltonianPathUndirected.WellFormed k4 ∧ (Graph k4).IsPlanar ∧
    HamiltonianPathUndirectedFeasible k4 ∧
    hamiltonianPathFiveRegularPlanarDec (bitEncode k4) = false := by
  have hw : ¬ WellFormed k4 := by
    intro h
    have h0 : (Graph k4).degree 0 = 5 := by convert h.2.2 0
    have : (Graph k4).degree 0 = 3 := (degree_eq k4 k4_base 0).trans (by decide)
    omega
  exact ⟨k4_base, k4_planar, k4_feasible,
    by simp [hamiltonianPathFiveRegularPlanarDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : hamiltonianPathFiveRegularPlanarDec [true] = false := by
  have h : bitDecode (α := HamiltonianPathUndirectedInstance) [true] = none := rfl
  simp [hamiltonianPathFiveRegularPlanarDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFiveRegularPlanar
