/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ChromosomeConformationMetricFiltering
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Tests for metric filtering of chromosome conformation graphs

Concrete checks of every definition of
`Domains.Biology.Omics.ChromosomeConformationMetricFiltering`: ConsT and ConsP on a four-cycle
with one long edge (ConsT holds, ConsP fails) and on triangles; the set-cover instance of ConsT on
the triangle with lengths $5, 1, 1$; and the encoded decision problems on the same triangle, which
has a $2$-consistent edge set of reward $2$ but not $3$, while every edge set is $1$-consistent.
-/

@[expose] public section

open Domains.Biology.Omics.ChromosomeConformationMetricFiltering
  MathlibExt.Combinatorics.SimpleGraph.PathConsistency
  Cslib.Algorithms.Lean.Approximation.PrimalDualSetCover SimpleGraph Finset MetaMathlibExt

namespace DomainsTest.Biology.Omics.ChromosomeConformationMetricFiltering

theorem walkLength_cons' {V : Type*} {G : SimpleGraph V} (d : Sym2 V → ℝ) {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) :
    walkLength d (Walk.cons h p) = d s(u, v) + walkLength d p := by
  simp [walkLength]

theorem walkLength_nonneg' {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℝ}
    (hd : ∀ e, 0 ≤ d e) {u v : V} (p : G.Walk u v) : 0 ≤ walkLength d p := by
  induction p with
  | nil => simp [walkLength]
  | @cons x y z h p ih =>
    simp only [walkLength, Walk.edges_cons, List.map_cons, List.sum_cons] at ih ⊢
    linarith [hd s(x, y)]

/-- Every graph is $1$-consistent: a path with at most one edge between adjacent vertices is the
edge itself. -/
theorem isPathConsistent_one {V : Type*} (H : SimpleGraph V) (d : Sym2 V → ℝ) :
    IsPathConsistent H d 1 := by
  intro u v huv p _ hk
  cases p with
  | nil => exact absurd huv H.irrefl
  | cons h q =>
    cases q with
    | nil => simp [walkLength]
    | cons h' q' =>
      simp only [Walk.length_cons] at hk
      omega

/-- A graph whose edges all have length $1$, for a nonnegative length, is $k$-consistent for
every $k$. -/
theorem isPathConsistent_of_edge_one {V : Type*} {H : SimpleGraph V} {d : Sym2 V → ℝ}
    (hd : ∀ e, 0 ≤ d e) (h1 : ∀ u v, H.Adj u v → d s(u, v) = 1) (k : ℕ) :
    IsPathConsistent H d k := by
  intro u v huv p _ _
  cases p with
  | nil => exact absurd huv H.irrefl
  | @cons _ x _ h q =>
    rw [walkLength_cons', h1 _ _ huv, h1 _ _ h]
    linarith [walkLength_nonneg' hd q]

/-! ### ConsT and ConsP -/

/-- Lengths on `Fin 4`: $5$ on $\{0, 3\}$ and $1$ on every other pair. -/
def d₄ : Sym2 (Fin 4) → ℝ :=
  Sym2.lift ⟨fun a b => if a.val + b.val = 3 ∧ a.val * b.val = 0 then 5 else 1, fun a b => by
    dsimp only
    rw [Nat.add_comm, Nat.mul_comm]⟩

/-- The four-cycle $0 - 1 - 2 - 3 - 0$. -/
def C₄ : SimpleGraph (Fin 4) := fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}

theorem C₄_adj (u v : Fin 4) : C₄.Adj u v ↔
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∨ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) ∨
      ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)) ∨ ((u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)) := by
  rw [C₄, fromEdgeSet_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
  fin_cases u <;> fin_cases v <;> simp

/-- The four-cycle with one edge of length $5$ satisfies ConsT: it has no triangles. -/
example : IsConsT C₄ d₄ := by
  unfold IsConsT
  rw [isPathConsistent_two_iff]
  intro u v w huv huw hwv
  rw [C₄_adj] at huv huw hwv
  fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all

/-- The four-cycle with one edge of length $5$ fails ConsP: the path $0 - 1 - 2 - 3$ has length
$3 < 5$. -/
example : ¬ IsConsP C₄ d₄ := by
  unfold IsConsP
  intro h
  have a01 : C₄.Adj 0 1 := (C₄_adj 0 1).mpr (by simp)
  have a12 : C₄.Adj 1 2 := (C₄_adj 1 2).mpr (by simp)
  have a23 : C₄.Adj 2 3 := (C₄_adj 2 3).mpr (by simp)
  have a03 : C₄.Adj 0 3 := (C₄_adj 0 3).mpr (by simp)
  have hp : (Walk.cons a01 (Walk.cons a12 (Walk.cons a23 Walk.nil))).IsPath := by
    rw [Walk.isPath_def]
    simp
  have := h a03 _ hp (by simp)
  simp only [walkLength, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, d₄, Sym2.lift_mk] at this
  norm_num at this

/-- Lengths on `Fin 3`: $5$ on $\{0, 1\}$ and $1$ on every other pair. -/
def d₀ : Sym2 (Fin 3) → ℝ :=
  Sym2.lift ⟨fun a b => if a.val + b.val = 1 then 5 else 1, fun a b => by
    dsimp only
    rw [Nat.add_comm]⟩

/-- Rewards on `Fin 3`: $3$ on $\{0, 1\}$ and $1$ on every other pair. -/
def r₀ : Sym2 (Fin 3) → ℝ :=
  Sym2.lift ⟨fun a b => if a.val + b.val = 1 then 3 else 1, fun a b => by
    dsimp only
    rw [Nat.add_comm]⟩

/-- The complete graph on `Fin 3`. -/
abbrev K₃ : SimpleGraph (Fin 3) := ⊤

/-- The triangle with lengths $5, 1, 1$ fails ConsT. -/
example : ¬ IsConsT K₃ d₀ := by
  unfold IsConsT
  intro h
  have hp : (Walk.cons (by decide : K₃.Adj 0 2) (Walk.cons (by decide : K₃.Adj 2 1)
      Walk.nil)).IsPath := by
    rw [Walk.isPath_def]
    simp
  have := h (by decide : K₃.Adj 0 1) _ hp (by simp)
  simp only [walkLength, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, d₀, Sym2.lift_mk] at this
  norm_num at this

/-- The triangle with unit lengths satisfies ConsP. -/
example : IsConsP K₃ (fun _ => 1) := by
  unfold IsConsP
  exact isPathConsistent_of_edge_one (fun _ => zero_le_one) (fun _ _ _ => rfl) _

/-! ### The set-cover instance of ConsT -/

theorem violated₀ : IsViolatedTriangle K₃ d₀ {0, 1, 2} :=
  ⟨0, 1, 2, rfl, by decide, by decide, by decide, by simp [d₀]; norm_num⟩

/-- The violated triangle $\{0, 1, 2\}$ as an element of the cover instance. -/
def t₀ : {t : Finset (Fin 3) // IsViolatedTriangle K₃ d₀ t} := ⟨{0, 1, 2}, violated₀⟩

/-- The set of the edge $\{0, 1\}$ contains the violated triangle. -/
example : t₀ ∈ (consTCover K₃ d₀ r₀).family s(0, 1) := by
  simp [consTCover, t₀]

/-- The set of the diagonal pair $\{1, 1\}$ does not contain it. -/
example : t₀ ∉ (consTCover K₃ d₀ r₀).family s(1, 1) := by
  simp [consTCover]

/-- The set of the edge $\{0, 1\}$ has weight $r_0(\{0, 1\}) = 3$. -/
example : (consTCover K₃ d₀ r₀).weight s(0, 1) = 3 := by
  simp [consTCover, r₀]

/-- Removing the edge $\{0, 1\}$ covers every violated triangle of the triangle. -/
example : (consTCover K₃ d₀ r₀).Covers {s(0, 1)} := by
  rintro ⟨t, u, v, w, rfl, huv, huw, hwv, -⟩
  refine ⟨s(0, 1), Finset.mem_singleton_self _, ?_⟩
  simp only [consTCover, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mk_mem_sym2_iff,
    Finset.mem_insert, Finset.mem_singleton, Sym2.mk_isDiag_iff]
  have := K₃.ne_of_adj huv
  have := K₃.ne_of_adj huw
  have := K₃.ne_of_adj hwv
  fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all

/-- Removing nothing covers nothing. -/
example : ¬ (consTCover K₃ d₀ r₀).Covers ∅ := by
  intro h
  obtain ⟨j, hj, -⟩ := h t₀
  simp at hj

/-- Removing only a diagonal pair covers nothing. -/
example : ¬ (consTCover K₃ d₀ r₀).Covers {s(2, 2)} := by
  intro h
  obtain ⟨j, hj, hmem⟩ := h t₀
  rw [Finset.mem_singleton] at hj
  subst hj
  simp [consTCover] at hmem

/-! ### The decision problems -/

/-- The triangle on the vertices $0, 1, 2$ with lengths $5, 1, 1$ and unit rewards. -/
def L₃ : List (ℕ × ℕ × ℕ × ℕ) := [(0, 1, 5, 1), (0, 2, 1, 1), (1, 2, 1, 1)]

/-- The two short edges of `L₃`. -/
def L₂ : List (ℕ × ℕ × ℕ × ℕ) := [(0, 2, 1, 1), (1, 2, 1, 1)]

theorem edgeLength_L₃_01 : CPInstance.edgeLength L₃ s(0, 1) = 5 := by
  simp [CPInstance.edgeLength, L₃]

theorem edgeLength_L₃_02 : CPInstance.edgeLength L₃ s(0, 2) = 1 := by
  simp [CPInstance.edgeLength, L₃]

theorem edgeLength_L₃_21 : CPInstance.edgeLength L₃ s(2, 1) = 1 := by
  simp [CPInstance.edgeLength, L₃]

/-- The lengths are read in either order of the ends: $\{1, 0\}$ has length $5$. -/
example : CPInstance.edgeLength L₃ s(1, 0) = 5 := by
  simp [CPInstance.edgeLength, L₃]

/-- A pair that is no edge has length $0$. -/
example : CPInstance.edgeLength L₃ s(0, 3) = 0 := by
  simp [CPInstance.edgeLength, L₃]

theorem edgeLength_nonneg (L : List (ℕ × ℕ × ℕ × ℕ)) (e : Sym2 ℕ) :
    0 ≤ CPInstance.edgeLength L e := by
  unfold CPInstance.edgeLength
  cases L.find? (fun x => s(x.1, x.2.1) = e) <;> simp

/-- The ends of an edge of the list are adjacent in its graph. -/
example : (CPInstance.edgeGraph L₃).Adj 2 1 := by
  rw [CPInstance.edgeGraph, fromEdgeSet_adj]
  exact ⟨⟨(1, 2, 1, 1), by simp [L₃], Sym2.eq_swap⟩, by decide⟩

/-- Two vertices joined by no edge of the list are not adjacent. -/
example : ¬ (CPInstance.edgeGraph [(0, 1, 5, 1)]).Adj 0 2 := by
  rw [CPInstance.edgeGraph, fromEdgeSet_adj]
  rintro ⟨⟨x, hx, he⟩, -⟩
  simp only [List.mem_singleton] at hx
  subst hx
  simp at he

/-- The triangle instance is well formed. -/
example : CPInstance.WellFormed (3, L₃, 2) := by
  unfold CPInstance.WellFormed
  decide

/-- An edge listed with its larger end first is malformed. -/
example : ¬ CPInstance.WellFormed (3, [(1, 0, 5, 1)], 0) := by
  unfold CPInstance.WellFormed
  decide

/-- An end beyond the number of vertices is malformed. -/
example : ¬ CPInstance.WellFormed (2, [(0, 2, 1, 1)], 0) := by
  unfold CPInstance.WellFormed
  decide

/-- A zero reward is malformed. -/
example : ¬ CPInstance.WellFormed (3, [(0, 1, 5, 0)], 0) := by
  unfold CPInstance.WellFormed
  decide

/-- A repeated pair is malformed. -/
example : ¬ CPInstance.WellFormed (3, [(0, 1, 5, 1), (0, 1, 2, 1)], 0) := by
  unfold CPInstance.WellFormed
  decide

theorem L₂_consistent (k : ℕ) :
    IsPathConsistent (CPInstance.edgeGraph L₂) (CPInstance.edgeLength L₃) k := by
  refine isPathConsistent_of_edge_one (edgeLength_nonneg L₃) (fun u v h => ?_) k
  rw [CPInstance.edgeGraph, fromEdgeSet_adj] at h
  obtain ⟨⟨x, hx, he⟩, -⟩ := h
  simp only [L₂, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · rw [he]
    exact edgeLength_L₃_02
  · rw [he, Sym2.eq_swap]
    exact edgeLength_L₃_21

theorem feasible_two : CPInstance.Feasible (fun _ => 2) (3, L₃, 2) :=
  ⟨L₂, by decide, L₂_consistent 2, by decide⟩

theorem not_feasible_three : ¬ CPInstance.Feasible (fun _ => 2) (3, L₃, 3) := by
  rintro ⟨S, hsub, hcons, hθ⟩
  dsimp only at hsub hcons hθ
  have hone : ∀ x ∈ S, x.2.2.2 = 1 := by
    intro x hx
    have := hsub.subset hx
    simp only [L₃, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl <;> rfl
  have hsum : (S.map fun x => x.2.2.2).sum = S.length := by
    rw [List.map_congr_left hone]
    simp
  have hlen : S.length ≤ 3 := by simpa [L₃] using hsub.length_le
  have hS : S = L₃ := hsub.eq_of_length (by simp [L₃]; omega)
  subst hS
  have a01 : (CPInstance.edgeGraph L₃).Adj 0 1 := by
    rw [CPInstance.edgeGraph, fromEdgeSet_adj]
    exact ⟨⟨(0, 1, 5, 1), by simp [L₃], rfl⟩, by decide⟩
  have a02 : (CPInstance.edgeGraph L₃).Adj 0 2 := by
    rw [CPInstance.edgeGraph, fromEdgeSet_adj]
    exact ⟨⟨(0, 2, 1, 1), by simp [L₃], rfl⟩, by decide⟩
  have a21 : (CPInstance.edgeGraph L₃).Adj 2 1 := by
    rw [CPInstance.edgeGraph, fromEdgeSet_adj]
    exact ⟨⟨(1, 2, 1, 1), by simp [L₃], Sym2.eq_swap⟩, by decide⟩
  have hp : (Walk.cons a02 (Walk.cons a21 Walk.nil)).IsPath := by
    rw [Walk.isPath_def]
    simp
  have := hcons a01 _ hp (by simp)
  simp only [walkLength, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, edgeLength_L₃_01, edgeLength_L₃_02, edgeLength_L₃_21] at this
  norm_num at this

theorem feasible_three_one : CPInstance.Feasible (fun _ => 1) (3, L₃, 3) :=
  ⟨L₃, List.Sublist.refl _, isPathConsistent_one _ _, by decide⟩

/-- The triangle on the vertices $0, 1, 2$ with lengths $5, 1, 1$ and rewards $3, 1, 1$. -/
def L₃w : List (ℕ × ℕ × ℕ × ℕ) := [(0, 1, 5, 3), (0, 2, 1, 1), (1, 2, 1, 1)]

/-- Rewards are summed, not edges counted: the two edges $\{0, 1\}$ and $\{0, 2\}$ have total
reward $4$ and form a $2$-consistent edge set. -/
example : CPInstance.Feasible (fun _ => 2) (3, L₃w, 4) := by
  refine ⟨[(0, 1, 5, 3), (0, 2, 1, 1)], by decide, ?_, by decide⟩
  rw [isPathConsistent_two_iff]
  intro u v w huv huw hwv
  simp [CPInstance.edgeGraph, fromEdgeSet_adj] at huv huw hwv
  omega

/-- Some edges of the triangle of total reward $2$ form a $2$-consistent edge set. -/
example : CPInstance.Feasible (fun _ => 2) (3, L₃, 2) := feasible_two

/-- No $2$-consistent edge set of the triangle has reward $3$. -/
example : ¬ CPInstance.Feasible (fun _ => 2) (3, L₃, 3) := not_feasible_three

/-- Reward $3$ is reached when only $1$-consistency is required. -/
example : CPInstance.Feasible (fun _ => 1) (3, L₃, 3) := feasible_three_one

open Classical in
/-- The decision problem accepts the encoded triangle with threshold $2$. -/
example : consistentPathsDec (fun _ => 2) (BitstringEncoding.bitEncode ((3, L₃, 2) : CPInstance)) =
    true := by
  simp only [consistentPathsDec, BitstringEncoding.bitDecode_bitEncode]
  exact decide_eq_true ⟨by unfold CPInstance.WellFormed; decide, feasible_two⟩

open Classical in
/-- The decision problem rejects the encoded triangle with threshold $3$. -/
example : consistentPathsDec (fun _ => 2) (BitstringEncoding.bitEncode ((3, L₃, 3) : CPInstance)) =
    false := by
  simp only [consistentPathsDec, BitstringEncoding.bitDecode_bitEncode]
  exact decide_eq_false fun h => not_feasible_three h.2

open Classical in
/-- The decision problem rejects an encoded malformed instance even when it is feasible. -/
example : consistentPathsDec (fun _ => 1)
    (BitstringEncoding.bitEncode ((3, [(1, 0, 5, 1)], 0) : CPInstance)) = false := by
  simp only [consistentPathsDec, BitstringEncoding.bitDecode_bitEncode]
  exact decide_eq_false fun h => absurd h.1 (by unfold CPInstance.WellFormed; decide)

/-- A unit-reward instance gets reward $1$ on every edge. -/
example : CPUnitInstance.toInstance (3, [(0, 1, 5), (0, 2, 1), (1, 2, 1)], 2) = (3, L₃, 2) :=
  rfl

open Classical in
/-- The unit-reward problem accepts the encoded unit triangle with threshold $2$ and rejects it
with threshold $3$. -/
example : consistentPathsUnitDec (fun _ => 2)
      (BitstringEncoding.bitEncode ((3, [(0, 1, 5), (0, 2, 1), (1, 2, 1)], 2) : CPUnitInstance)) =
      true ∧
    consistentPathsUnitDec (fun _ => 2)
      (BitstringEncoding.bitEncode ((3, [(0, 1, 5), (0, 2, 1), (1, 2, 1)], 3) : CPUnitInstance)) =
      false := by
  simp only [consistentPathsUnitDec, BitstringEncoding.bitDecode_bitEncode]
  have e2 : CPUnitInstance.toInstance (3, [(0, 1, 5), (0, 2, 1), (1, 2, 1)], 2) = (3, L₃, 2) := rfl
  have e3 : CPUnitInstance.toInstance (3, [(0, 1, 5), (0, 2, 1), (1, 2, 1)], 3) = (3, L₃, 3) := rfl
  rw [e2, e3]
  exact ⟨decide_eq_true ⟨by unfold CPInstance.WellFormed; decide, feasible_two⟩,
    decide_eq_false fun h => not_feasible_three h.2⟩

/-- A quadruple whose two ends coincide is malformed: the smaller end must come strictly first. -/
example : ¬ CPInstance.WellFormed (3, [(1, 1, 5, 1)], 0) := by
  unfold CPInstance.WellFormed
  decide

/-- With $\kappa(n) = n - 2$, the triangle on $3$ vertices needs only $1$-consistency, so reward
$3$ is feasible. -/
example : CPInstance.Feasible (fun n => n - 2) (3, L₃, 3) := feasible_three_one

/-- With $\kappa(n) = n - 2$ and a fourth, isolated vertex, $2$-consistency is required, so reward
$3$ is not feasible. -/
example : ¬ CPInstance.Feasible (fun n => n - 2) (4, L₃, 3) := fun h => not_feasible_three h

open Classical in
/-- The decision problems read $\kappa$ at the number of vertices: with $\kappa(n) = n - 2$ they
accept the triangle on $3$ vertices with threshold $3$, and reject the same edges on $4$
vertices. -/
example : consistentPathsDec (fun n => n - 2)
      (BitstringEncoding.bitEncode ((3, L₃, 3) : CPInstance)) = true ∧
    consistentPathsDec (fun n => n - 2)
      (BitstringEncoding.bitEncode ((4, L₃, 3) : CPInstance)) = false ∧
    consistentPathsUnitDec (fun n => n - 2)
      (BitstringEncoding.bitEncode ((3, [(0, 1, 5), (0, 2, 1), (1, 2, 1)], 3) : CPUnitInstance)) =
      true := by
  simp only [consistentPathsDec, consistentPathsUnitDec, BitstringEncoding.bitDecode_bitEncode]
  have e3 : CPUnitInstance.toInstance (3, [(0, 1, 5), (0, 2, 1), (1, 2, 1)], 3) = (3, L₃, 3) := rfl
  rw [e3]
  exact ⟨decide_eq_true ⟨by unfold CPInstance.WellFormed; decide, feasible_three_one⟩,
    decide_eq_false fun h => not_feasible_three h.2,
    decide_eq_true ⟨by unfold CPInstance.WellFormed; decide, feasible_three_one⟩⟩

/-- The empty bitstring decodes to no instance, and both decision problems reject it. -/
example (κ : ℕ → ℕ) : consistentPathsDec κ [] = false ∧ consistentPathsUnitDec κ [] = false :=
  ⟨rfl, rfl⟩

end DomainsTest.Biology.Omics.ChromosomeConformationMetricFiltering
