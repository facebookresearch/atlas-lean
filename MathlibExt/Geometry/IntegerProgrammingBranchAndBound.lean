/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Branch and bound and Chvátal–Gomory cuts

A signed integer box has a finite set of lattice points. A fractional coordinate of an optimizer
of its real relaxation gives two strictly smaller boxes partitioning those lattice points. For
maximization, a certified relaxation can discard an infeasible box, prune a box whose upper bound
is no better than the incumbent, install an integral optimizer, or split a box. The search uses a
list of open boxes and a decreasing natural-number measure. It returns an integer maximizer or
reports that the boxed problem is infeasible. A separate rounding argument proves validity of
Chvátal–Gomory cuts for integer points.

## References

* M. Chiarandini, *Linear and Integer Programming*, Lecture 11: *Cutting Plane Algorithms,
  Branch and Bound*, University of Southern Denmark, 2012, PDF pp. 6, 15, 16, 23
  (printed pp. 7, 16, 17, 24), for rounding, decomposition, bounds and pruning.
  <https://imada.sdu.dk/u/march/Teaching/AY2012-2013/DM545/Slides/dm545-lec11.pdf>
  For signed variables we only round the right-hand side, once the aggregate row is integral.
  The finite-box search with a decreasing list measure is derived here.
-/

public section

namespace MathlibExt.Geometry.IntegerProgramming

open scoped BigOperators

variable {n : ℕ}

/-- A box with signed integer endpoints. Reversed endpoints are allowed, giving an empty box. -/
structure Box (n : ℕ) where
  /-- The coordinatewise lower endpoint. -/
  lower : Fin n → ℤ
  /-- The coordinatewise upper endpoint. -/
  upper : Fin n → ℤ

/-- Embed an integer point into the real coordinate space. -/
@[expose] def toReal (x : Fin n → ℤ) : Fin n → ℝ := fun j ↦ x j

/-- The real points satisfying the box's coordinate bounds. -/
@[expose] def Box.Contains (B : Box n) (x : Fin n → ℝ) : Prop :=
  ∀ j, (B.lower j : ℝ) ≤ x j ∧ x j ≤ (B.upper j : ℝ)

/-- The finite set of lattice points satisfying the box's coordinate bounds. -/
def Box.points (B : Box n) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun j ↦ Finset.Icc (B.lower j) (B.upper j)

/-- Lattice point membership is equivalent to satisfying the real box bounds after casting. -/
theorem Box.mem_points_iff {B : Box n} {x : Fin n → ℤ} :
    x ∈ B.points ↔ B.Contains (toReal x) := by
  simp [Box.points, Box.Contains, toReal, Fintype.mem_piFinset]

/-- Replace the upper endpoint at coordinate `j` by `k`. -/
@[expose] def Box.splitLE (B : Box n) (j : Fin n) (k : ℤ) : Box n :=
  ⟨B.lower, Function.update B.upper j k⟩

/-- Replace the lower endpoint at coordinate `j` by `k + 1`. -/
@[expose] def Box.splitGE (B : Box n) (j : Fin n) (k : ℤ) : Box n :=
  ⟨Function.update B.lower j (k + 1), B.upper⟩

private theorem mem_points_int {B : Box n} {x : Fin n → ℤ} :
    x ∈ B.points ↔ ∀ j, B.lower j ≤ x j ∧ x j ≤ B.upper j := by
  simp [Box.points, Fintype.mem_piFinset]

private theorem mem_splitLE {B : Box n} {x : Fin n → ℤ} {j : Fin n} {k : ℤ}
    (hk : k ≤ B.upper j) :
    x ∈ (B.splitLE j k).points ↔ x ∈ B.points ∧ x j ≤ k := by
  simp only [mem_points_int, Box.splitLE]
  constructor
  · intro h
    have hj : x j ≤ k := by simpa using (h j).2
    refine ⟨fun i ↦ ⟨(h i).1, ?_⟩, hj⟩
    by_cases hi : i = j
    · subst i
      exact hj.trans hk
    · simpa [Function.update_of_ne hi] using (h i).2
  · rintro ⟨hx, hj⟩ i
    refine ⟨(hx i).1, ?_⟩
    by_cases hi : i = j
    · subst i
      simpa using hj
    · simpa [Function.update_of_ne hi] using (hx i).2

private theorem mem_splitGE {B : Box n} {x : Fin n → ℤ} {j : Fin n} {k : ℤ}
    (hk : B.lower j ≤ k + 1) :
    x ∈ (B.splitGE j k).points ↔ x ∈ B.points ∧ k + 1 ≤ x j := by
  simp only [mem_points_int, Box.splitGE]
  constructor
  · intro h
    have hj : k + 1 ≤ x j := by simpa using (h j).1
    refine ⟨fun i ↦ ⟨?_, (h i).2⟩, hj⟩
    by_cases hi : i = j
    · subst i
      exact hk.trans hj
    · simpa [Function.update_of_ne hi] using (h i).1
  · rintro ⟨hx, hj⟩ i
    refine ⟨?_, (hx i).2⟩
    by_cases hi : i = j
    · subst i
      simpa using hj
    · simpa [Function.update_of_ne hi] using (hx i).1

private theorem floor_cut_bounds {B : Box n} {v : Fin n → ℝ} (hv : B.Contains v)
    {j : Fin n} (hf : (⌊v j⌋ : ℝ) ≠ v j) : B.lower j ≤ ⌊v j⌋ ∧ ⌊v j⌋ < B.upper j :=
  ⟨Int.le_floor.mpr (hv j).1,
    Int.cast_lt.mp ((lt_of_le_of_ne (Int.floor_le _) hf).trans_le (hv j).2)⟩

/-- At a fractional coordinate `j` of a real point `v` in the box, the floor and ceiling
children partition the parent lattice points. Each child is a strict subset of the parent. -/
theorem Box.split_fractional {B : Box n} {v : Fin n → ℝ} (hv : B.Contains v)
    {j : Fin n} (hf : (⌊v j⌋ : ℝ) ≠ v j) :
    let L := B.splitLE j ⌊v j⌋
    let R := B.splitGE j ⌊v j⌋
    ⌈v j⌉ = ⌊v j⌋ + 1 ∧ Disjoint L.points R.points ∧ L.points ∪ R.points = B.points ∧
      L.points ⊂ B.points ∧ R.points ⊂ B.points := by
  dsimp only
  obtain ⟨hl, hu⟩ := floor_cut_bounds hv hf
  have hL (x : Fin n → ℤ) : x ∈ (B.splitLE j ⌊v j⌋).points ↔
      x ∈ B.points ∧ x j ≤ ⌊v j⌋ := mem_splitLE hu.le
  have hR (x : Fin n → ℤ) : x ∈ (B.splitGE j ⌊v j⌋).points ↔
      x ∈ B.points ∧ ⌊v j⌋ + 1 ≤ x j := mem_splitGE (by omega)
  have horder (i : Fin n) : B.lower i ≤ B.upper i :=
    Int.cast_le.mp ((hv i).1.trans (hv i).2)
  have hlo : B.lower ∈ B.points := mem_points_int.mpr fun i ↦ ⟨le_rfl, horder i⟩
  have hhi : B.upper ∈ B.points := mem_points_int.mpr fun i ↦ ⟨horder i, le_rfl⟩
  refine ⟨le_antisymm (Int.ceil_le_floor_add_one _) ?_, Finset.disjoint_left.mpr ?_, ?_, ?_, ?_⟩
  · have hlt := Int.lt_ceil.mpr (lt_of_le_of_ne (Int.floor_le _) hf)
    omega
  · intro x hxL hxR
    have h₁ := (hL x).mp hxL |>.2
    have h₂ := (hR x).mp hxR |>.2
    omega
  · ext x
    rw [Finset.mem_union, hL x, hR x]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_cases hh : x j ≤ ⌊v j⌋
      · exact Or.inl ⟨hx, hh⟩
      · exact Or.inr ⟨hx, by omega⟩
  · refine (Finset.ssubset_iff_of_subset fun x hx ↦ ((hL x).mp hx).1).mpr
      ⟨B.upper, hhi, fun hx ↦ hu.not_ge ((hL B.upper).mp hx).2⟩
  · refine (Finset.ssubset_iff_of_subset fun x hx ↦ ((hR x).mp hx).1).mpr
      ⟨B.lower, hlo, fun hx ↦ ?_⟩
    have hb := ((hR B.lower).mp hx).2
    omega

/-- A certificate for the maximization of `c · x` over `s` intersected with the real box `B`.
The feasible constructor supplies a real maximizer, not an integer maximizer. -/
inductive Relaxation (s : Set (Fin n → ℝ)) (c : Fin n → ℝ) (B : Box n) where
  | infeasible (empty : ∀ x ∈ s, ¬ B.Contains x)
  | optimal (v : Fin n → ℝ) (feasible : v ∈ s) (bounded : B.Contains v)
      (maximal : ∀ x ∈ s, B.Contains x → dotProduct c x ≤ dotProduct c v)

/-- The specification of a boxed maximization result: `none` means there is no feasible lattice
point; `some y` supplies a feasible lattice point dominating all others. -/
@[expose] def IsOptimum (s : Set (Fin n → ℝ)) (c : Fin n → ℝ) (B : Box n)
    (result : Option (Fin n → ℤ)) : Prop :=
  match result with
  | none => ∀ x ∈ B.points, toReal x ∉ s
  | some y => y ∈ B.points ∧ toReal y ∈ s ∧
      ∀ x ∈ B.points, toReal x ∈ s → dotProduct c (toReal x) ≤ dotProduct c (toReal y)

private structure Frontier (n : ℕ) where
  todo : List (Box n)
  best : Option (Fin n → ℤ)

private def Dominated (c : Fin n → ℝ) (best : Option (Fin n → ℤ)) (x : Fin n → ℤ) : Prop :=
  ∃ y, best = some y ∧ dotProduct c (toReal x) ≤ dotProduct c (toReal y)

private def Valid (s : Set (Fin n → ℝ)) (c : Fin n → ℝ) (root : Box n) (state : Frontier n) :
    Prop :=
  (∀ y, state.best = some y → y ∈ root.points ∧ toReal y ∈ s) ∧
  (∀ B ∈ state.todo, B.points ⊆ root.points) ∧
  ∀ x ∈ root.points, toReal x ∈ s →
    Dominated c state.best x ∨ ∃ B ∈ state.todo, x ∈ B.points

-- This is 2m - 1 for a box of m > 0 lattice points, and 1 for an empty box.
private def weight (B : Box n) : ℕ := 2 * B.points.card - 2 + 1

private def mass : List (Box n) → ℕ
  | [] => 0
  | B :: rest => weight B + mass rest

private theorem mass_split_lt {B : Box n} {v : Fin n → ℝ} (hv : B.Contains v) {j : Fin n}
    (hf : (⌊v j⌋ : ℝ) ≠ v j) (rest : List (Box n)) :
    mass (B.splitLE j ⌊v j⌋ :: B.splitGE j ⌊v j⌋ :: rest) < mass (B :: rest) := by
  obtain ⟨_, hdisjoint, hunion, hL, hR⟩ := B.split_fractional hv hf
  have hsum := Finset.card_union_of_disjoint hdisjoint
  rw [hunion] at hsum
  have hLlt := Finset.card_lt_card hL
  have hRlt := Finset.card_lt_card hR
  simp only [mass, weight]
  omega

private theorem valid_replace {s : Set (Fin n → ℝ)} {c : Fin n → ℝ} {root B : Box n}
    {rest children : List (Box n)} {best best' : Option (Fin n → ℤ)}
    (h : Valid s c root ⟨B :: rest, best⟩)
    (hbest : ∀ y, best' = some y → y ∈ root.points ∧ toReal y ∈ s)
    (hmono : ∀ x, Dominated c best x → Dominated c best' x)
    (hsub : ∀ C ∈ children, C.points ⊆ B.points)
    (hcover : ∀ x ∈ B.points, toReal x ∈ s →
      Dominated c best' x ∨ ∃ C ∈ children, x ∈ C.points) :
    Valid s c root ⟨children ++ rest, best'⟩ := by
  refine ⟨hbest, ?_, ?_⟩
  · intro C hC
    rcases List.mem_append.mp hC with hc | hc
    · exact (hsub C hc).trans (h.2.1 B (by simp))
    · exact h.2.1 C (List.mem_cons_of_mem _ hc)
  · intro x hx hs
    rcases h.2.2 x hx hs with hd | ⟨C, hC, hxC⟩
    · exact Or.inl (hmono x hd)
    · rcases List.mem_cons.mp hC with rfl | hc
      · rcases hcover x hxC hs with hd | ⟨D, hD, hxD⟩
        · exact Or.inl hd
        · exact Or.inr ⟨D, List.mem_append_left _ hD, hxD⟩
      · exact Or.inr ⟨C, List.mem_append_right _ hc, hxC⟩

private theorem valid_remove {s : Set (Fin n → ℝ)} {c : Fin n → ℝ} {root B : Box n}
    {rest : List (Box n)} {best : Option (Fin n → ℤ)}
    (h : Valid s c root ⟨B :: rest, best⟩)
    (hcover : ∀ x ∈ B.points, toReal x ∈ s → Dominated c best x) :
    Valid s c root ⟨rest, best⟩ :=
  valid_replace (children := []) h h.1 (fun _ hx ↦ hx) (by simp) fun x hx hs ↦
    Or.inl (hcover x hx hs)

private noncomputable def advance {s : Set (Fin n → ℝ)} {c : Fin n → ℝ} (root : Box n)
    {B : Box n} (r : Relaxation s c B) (rest : List (Box n)) (best : Option (Fin n → ℤ))
    (h : Valid s c root ⟨B :: rest, best⟩) :
    {next : Frontier n // mass next.todo < mass (B :: rest) ∧ Valid s c root next} := by
  classical
  have hdrop : mass rest < mass (B :: rest) := by
    simp only [mass, weight]
    omega
  cases r with
  | infeasible he =>
      exact ⟨⟨rest, best⟩, hdrop, valid_remove h fun x hx hs ↦
        (he (toReal x) hs (Box.mem_points_iff.mp hx)).elim⟩
  | optimal v hs hv hmax =>
      by_cases hprune : ∃ y, best = some y ∧ dotProduct c v ≤ dotProduct c (toReal y)
      · refine ⟨⟨rest, best⟩, hdrop, valid_remove h ?_⟩
        intro x hx hxs
        obtain ⟨y, hy, hle⟩ := hprune
        exact ⟨y, hy, (hmax _ hxs (Box.mem_points_iff.mp hx)).trans hle⟩
      · by_cases hfrac : ∃ j, (⌊v j⌋ : ℝ) ≠ v j
        · let j := hfrac.choose
          have hf : (⌊v j⌋ : ℝ) ≠ v j := hfrac.choose_spec
          obtain ⟨_, _, hunion, hL, hR⟩ := B.split_fractional hv hf
          refine ⟨⟨B.splitLE j ⌊v j⌋ :: B.splitGE j ⌊v j⌋ :: rest, best⟩,
            mass_split_lt hv hf rest, ?_⟩
          apply valid_replace (children := [B.splitLE j ⌊v j⌋, B.splitGE j ⌊v j⌋]) h h.1
            (fun _ hx ↦ hx)
          · intro C hC
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
            rcases hC with rfl | rfl
            · exact hL.subset
            · exact hR.subset
          · intro x hx _
            rw [← hunion, Finset.mem_union] at hx
            rcases hx with hx | hx
            · exact Or.inr ⟨_, by simp, hx⟩
            · exact Or.inr ⟨_, by simp, hx⟩
        · let y : Fin n → ℤ := fun i ↦ ⌊v i⌋
          have hy : toReal y = v := funext fun i ↦ by
            by_contra hi
            exact hfrac ⟨i, hi⟩
          have hys : toReal y ∈ s := hy ▸ hs
          have hyB : y ∈ B.points := Box.mem_points_iff.mpr (hy ▸ hv)
          refine ⟨⟨rest, some y⟩, hdrop, ?_⟩
          apply valid_replace (children := []) h
          · intro z hz
            cases Option.some.inj hz
            exact ⟨h.2.1 B (by simp) hyB, hys⟩
          · rintro x ⟨z, hz, hle⟩
            refine ⟨y, rfl, hle.trans ?_⟩
            rw [hy]
            exact le_of_lt (lt_of_not_ge fun hzy ↦ hprune ⟨z, hz, hzy⟩)
          · simp
          · intro x hx hxs
            exact Or.inl ⟨y, rfl, hy ▸ hmax _ hxs (Box.mem_points_iff.mp hx)⟩

private theorem optimum_of_done {s : Set (Fin n → ℝ)} {c : Fin n → ℝ} {root : Box n}
    {best : Option (Fin n → ℤ)} (h : Valid s c root ⟨[], best⟩) : IsOptimum s c root best := by
  have hdom (x : Fin n → ℤ) (hx : x ∈ root.points) (hs : toReal x ∈ s) : Dominated c best x := by
    simpa using h.2.2 x hx hs
  cases best with
  | none =>
      intro x hx hs
      obtain ⟨y, hy, _⟩ := hdom x hx hs
      cases hy
  | some y =>
      obtain ⟨hy, hys⟩ := h.1 y rfl
      refine ⟨hy, hys, fun x hx hs ↦ ?_⟩
      obtain ⟨z, hz, hle⟩ := hdom x hx hs
      cases Option.some.inj hz
      exact hle

private noncomputable def run {s : Set (Fin n → ℝ)} {c : Fin n → ℝ}
    (oracle : ∀ B : Box n, Relaxation s c B) (root : Box n)
    (todo : List (Box n)) (best : Option (Fin n → ℤ)) (h : Valid s c root ⟨todo, best⟩) :
    {result // IsOptimum s c root result} :=
  match todo with
  | [] => ⟨best, optimum_of_done h⟩
  | B :: rest =>
    let next := advance root (oracle B) rest best h
    run oracle root next.1.todo next.1.best next.2.2
termination_by mass todo
decreasing_by exact next.2.1

/-- Run branch and bound from a single root box and no incumbent, using certified real relaxation
outcomes. Process the head of the open list and prepend both children when splitting. -/
noncomputable def branchAndBound {s : Set (Fin n → ℝ)} {c : Fin n → ℝ}
    (root : Box n) (oracle : ∀ B : Box n, Relaxation s c B) : Option (Fin n → ℤ) :=
  (run oracle root [root] none (by
    refine ⟨by simp, ?_, fun x hx _ ↦ Or.inr ⟨root, by simp, hx⟩⟩
    intro B hB
    have hB' : B = root := by simpa using hB
    subst B
    exact fun _ hx ↦ hx)).1

/-- **Correctness of boxed branch and bound.** With certified outcomes for the real relaxations,
the finite-box search returns an optimal feasible lattice point, or reports infeasibility when
there is none. The region need not be a polyhedron if the same certificates are available. -/
theorem branchAndBound_correct {s : Set (Fin n → ℝ)} {c : Fin n → ℝ} (root : Box n)
    (oracle : ∀ B : Box n, Relaxation s c B) :
    IsOptimum s c root (branchAndBound root oracle) := by
  unfold branchAndBound
  exact Subtype.property _

/-- **Chvátal–Gomory validity.** Suppose the real row inequalities `Aᵢ · x ≤ bᵢ` hold at the
integer point `x`. If nonnegative weights `u` give integral aggregate coefficients `a`, then
`a · x` satisfies the rounded-down aggregate right-hand side. -/
theorem chvatalGomory_valid {m : ℕ} (A : Fin m → Fin n → ℝ) (b u : Fin m → ℝ)
    (a x : Fin n → ℤ) (hu : ∀ i, 0 ≤ u i) (hx : ∀ i, dotProduct (A i) (toReal x) ≤ b i)
    (ha : ∀ j, (a j : ℝ) = ∑ i, u i * A i j) :
    dotProduct a x ≤ ⌊dotProduct u b⌋ := by
  apply Int.le_floor.mpr
  calc
    ((dotProduct a x : ℤ) : ℝ) = ∑ j, (∑ i, u i * A i j) * toReal x j := by
      simp only [dotProduct, Int.cast_sum, Int.cast_mul, toReal, ha]
    _ = ∑ i, u i * dotProduct (A i) (toReal x) := by
      simp only [dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ ≤ dotProduct u b := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i) (hu i)

end MathlibExt.Geometry.IntegerProgramming
