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
list of open boxes and a decreasing natural-number measure, independently of which open box and
which fractional coordinate are chosen. It records the boxes examined and returns an integer
maximizer or reports that the boxed problem is infeasible. A separate rounding argument proves
validity of Chvátal–Gomory cuts for integer points.

## References

* M. Chiarandini, *Linear and Integer Programming*, Lecture 11: *Cutting Plane Algorithms,
  Branch and Bound*, University of Southern Denmark, 2012, PDF pp. 6, 15, 16, 23, 24
  (printed pp. 7, 16, 17, 24, 25), for rounding, decomposition, bounds, pruning and branching.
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
def toReal (x : Fin n → ℤ) : Fin n → ℝ := fun j ↦ x j

/-- Embedding casts each coordinate separately. -/
@[simp] theorem toReal_apply (x : Fin n → ℤ) (j : Fin n) : toReal x j = (x j : ℝ) := by
  simp only [toReal]

/-- The real points satisfying the box's coordinate bounds. -/
def Box.Contains (B : Box n) (x : Fin n → ℝ) : Prop :=
  ∀ j, (B.lower j : ℝ) ≤ x j ∧ x j ≤ (B.upper j : ℝ)

/-- A real point lies in the box exactly when it satisfies each coordinate bound. -/
theorem Box.contains_iff {B : Box n} {x : Fin n → ℝ} :
    B.Contains x ↔ ∀ j, (B.lower j : ℝ) ≤ x j ∧ x j ≤ (B.upper j : ℝ) := by
  simp only [Box.Contains]

/-- The finite set of lattice points satisfying the box's coordinate bounds. -/
def Box.points (B : Box n) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun j ↦ Finset.Icc (B.lower j) (B.upper j)

/-- Lattice point membership is equivalent to satisfying the real box bounds after casting. -/
theorem Box.mem_points_iff {B : Box n} {x : Fin n → ℤ} :
    x ∈ B.points ↔ B.Contains (toReal x) := by
  simp [Box.points, Box.Contains, toReal, Fintype.mem_piFinset]

/-- Replace the upper endpoint at coordinate `j` by `k`. -/
def Box.splitLE (B : Box n) (j : Fin n) (k : ℤ) : Box n :=
  ⟨B.lower, Function.update B.upper j k⟩

/-- Replace the lower endpoint at coordinate `j` by `k + 1`. -/
def Box.splitGE (B : Box n) (j : Fin n) (k : ℤ) : Box n :=
  ⟨Function.update B.lower j (k + 1), B.upper⟩

/-- Endpoint formula for the lower child of a split. -/
theorem Box.splitLE_eq (B : Box n) (j : Fin n) (k : ℤ) :
    B.splitLE j k = ⟨B.lower, Function.update B.upper j k⟩ := by
  simp only [Box.splitLE]

/-- Endpoint formula for the upper child of a split. -/
theorem Box.splitGE_eq (B : Box n) (j : Fin n) (k : ℤ) :
    B.splitGE j k = ⟨Function.update B.lower j (k + 1), B.upper⟩ := by
  simp only [Box.splitGE]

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
def IsOptimum (s : Set (Fin n → ℝ)) (c : Fin n → ℝ) (B : Box n)
    (result : Option (Fin n → ℤ)) : Prop :=
  match result with
  | none => ∀ x ∈ B.points, toReal x ∉ s
  | some y => y ∈ B.points ∧ toReal y ∈ s ∧
      ∀ x ∈ B.points, toReal x ∈ s → dotProduct c (toReal x) ≤ dotProduct c (toReal y)

/-- A `none` result certifies that no lattice point in the box is feasible. -/
theorem isOptimum_none_iff {s : Set (Fin n → ℝ)} {c : Fin n → ℝ} {B : Box n} :
    IsOptimum s c B none ↔ ∀ x ∈ B.points, toReal x ∉ s := by
  simp only [IsOptimum]

/-- A `some` result certifies box membership, feasibility and objective optimality. -/
theorem isOptimum_some_iff {s : Set (Fin n → ℝ)} {c : Fin n → ℝ} {B : Box n} {y : Fin n → ℤ} :
    IsOptimum s c B (some y) ↔ y ∈ B.points ∧ toReal y ∈ s ∧
      ∀ x ∈ B.points, toReal x ∈ s → dotProduct c (toReal x) ≤ dotProduct c (toReal y) := by
  simp only [IsOptimum]

/-- A selection policy for a nonempty list of open boxes and a point with some fractional
coordinate. The selected box and the remaining list must be a permutation of the input, so an
occurrence is removed even when boxes appear more than once. -/
structure Policy (n : ℕ) where
  /-- Choose one occurrence from the open list, returning it with the remaining boxes. -/
  selectNode (B : Box n) (rest : List (Box n)) :
    {p : Box n × List (Box n) // (p.1 :: p.2).Perm (B :: rest)}
  /-- Choose a fractional coordinate whenever at least one exists. -/
  selectCoord (v : Fin n → ℝ) (h : ∃ j, (⌊v j⌋ : ℝ) ≠ v j) :
    {j : Fin n // (⌊v j⌋ : ℝ) ≠ v j}

/-- An open list of subproblems and the best feasible lattice point found so far, if any. -/
structure Frontier (n : ℕ) where
  /-- Boxes still to be examined. -/
  todo : List (Box n)
  /-- The current incumbent. -/
  best : Option (Fin n → ℤ)

/-- The boxes examined in order, followed by the final incumbent if one was found. -/
structure SearchResult (n : ℕ) where
  /-- One entry per examined box, including discarded boxes. -/
  examined : List (Box n)
  /-- The final incumbent. -/
  best : Option (Fin n → ℤ)

/-- Update the frontier using the certificate for a selected box. Pruning by bound takes
precedence over installing an integral maximizer or splitting at a fractional coordinate. -/
noncomputable def advance {s : Set (Fin n → ℝ)} {c : Fin n → ℝ} (policy : Policy n)
    {B : Box n} (r : Relaxation s c B) (rest : List (Box n)) (best : Option (Fin n → ℤ)) :
    Frontier n := by
  classical
  exact match r with
  | .infeasible _ => ⟨rest, best⟩
  | .optimal v _ _ _ =>
    if ∃ y, best = some y ∧ dotProduct c v ≤ dotProduct c (toReal y) then ⟨rest, best⟩
    else if h : ∃ j, (⌊v j⌋ : ℝ) ≠ v j then
      let j := (policy.selectCoord v h).1
      ⟨B.splitLE j ⌊v j⌋ :: B.splitGE j ⌊v j⌋ :: rest, best⟩
    else ⟨rest, some fun j ↦ ⌊v j⌋⟩

/-- An infeasible relaxation discards the box without changing the incumbent. -/
theorem advance_infeasible {s : Set (Fin n → ℝ)} {c : Fin n → ℝ} (policy : Policy n)
    {B : Box n} (he : ∀ x ∈ s, ¬ B.Contains x) (rest : List (Box n))
    (best : Option (Fin n → ℤ)) :
    advance policy (Relaxation.infeasible (c := c) he) rest best = ⟨rest, best⟩ := by
  simp only [advance]

variable {s : Set (Fin n → ℝ)} {c : Fin n → ℝ} {B : Box n} {v : Fin n → ℝ}
  {hv : v ∈ s} {hb : B.Contains v}
  {hm : ∀ x ∈ s, B.Contains x → dotProduct c x ≤ dotProduct c v}

/-- A box whose upper bound is no better than the incumbent is discarded. -/
theorem advance_prune (policy : Policy n) (rest : List (Box n)) {best : Option (Fin n → ℤ)}
    (h : ∃ y, best = some y ∧ dotProduct c v ≤ dotProduct c (toReal y)) :
    advance policy (.optimal v hv hb hm) rest best = ⟨rest, best⟩ := by
  simp [advance, h]

/-- When an unpruned optimizer has a fractional coordinate, install the policy's two children
in place of the selected box. -/
theorem advance_split (policy : Policy n) (rest : List (Box n)) {best : Option (Fin n → ℤ)}
    (h : ¬ ∃ y, best = some y ∧ dotProduct c v ≤ dotProduct c (toReal y))
    (hf : ∃ j, (⌊v j⌋ : ℝ) ≠ v j) :
    let j := (policy.selectCoord v hf).1
    advance policy (.optimal v hv hb hm) rest best =
      ⟨B.splitLE j ⌊v j⌋ :: B.splitGE j ⌊v j⌋ :: rest, best⟩ := by
  simp [advance, h, hf]

/-- An unpruned integral optimizer replaces the incumbent and the selected box is discarded. -/
theorem advance_integral (policy : Policy n) (rest : List (Box n)) {best : Option (Fin n → ℤ)}
    (h : ¬ ∃ y, best = some y ∧ dotProduct c v ≤ dotProduct c (toReal y))
    (hi : ∀ j, (⌊v j⌋ : ℝ) = v j) :
    advance policy (.optimal v hv hb hm) rest best = ⟨rest, some fun j ↦ ⌊v j⌋⟩ := by
  have hf : ¬ ∃ j, (⌊v j⌋ : ℝ) ≠ v j := fun ⟨j, hj⟩ ↦ hj (hi j)
  simp [advance, h, hf]

/-- Select and process one box, returning the box examined and the new frontier. An empty
open list has no next step. -/
noncomputable def step (policy : Policy n) (oracle : ∀ B : Box n, Relaxation s c B)
    (state : Frontier n) : Option (Box n × Frontier n) :=
  match state.todo with
  | [] => none
  | B :: rest =>
    let p := (policy.selectNode B rest).1
    some (p.1, advance policy (oracle p.1) p.2 state.best)

/-- An empty open list stops the search. -/
theorem step_nil (policy : Policy n) (oracle : ∀ B : Box n, Relaxation s c B)
    (best : Option (Fin n → ℤ)) : step policy oracle ⟨[], best⟩ = none := by
  simp only [step]

/-- A nonempty step processes exactly the policy's selected box. -/
theorem step_cons (policy : Policy n) (oracle : ∀ B : Box n, Relaxation s c B)
    (B : Box n) (rest : List (Box n)) (best : Option (Fin n → ℤ)) :
    let p := (policy.selectNode B rest).1
    step policy oracle ⟨B :: rest, best⟩ = some (p.1, advance policy (oracle p.1) p.2 best) := by
  simp only [step]

private def Dominated (c : Fin n → ℝ) (best : Option (Fin n → ℤ)) (x : Fin n → ℤ) : Prop :=
  ∃ y, best = some y ∧ dotProduct c (toReal x) ≤ dotProduct c (toReal y)

-- Every feasible root point is still open or is dominated by a feasible incumbent.
private def Valid (s : Set (Fin n → ℝ)) (c : Fin n → ℝ) (root : Box n) (state : Frontier n) :
    Prop :=
  (∀ y, state.best = some y → y ∈ root.points ∧ toReal y ∈ s) ∧
  (∀ B ∈ state.todo, B.points ⊆ root.points) ∧
  ∀ x ∈ root.points, toReal x ∈ s →
    Dominated c state.best x ∨ ∃ B ∈ state.todo, x ∈ B.points

private theorem valid_perm {root : Box n} {todo todo' : List (Box n)}
    {best : Option (Fin n → ℤ)} (h : Valid s c root ⟨todo, best⟩) (hp : todo'.Perm todo) :
    Valid s c root ⟨todo', best⟩ := by
  refine ⟨h.1, fun D hD ↦ h.2.1 D (hp.mem_iff.mp hD), ?_⟩
  intro x hx hs
  rcases h.2.2 x hx hs with hd | ⟨D, hD, hxD⟩
  · exact Or.inl hd
  · exact Or.inr ⟨D, hp.mem_iff.mpr hD, hxD⟩

-- This is 2m - 1 for a box of m > 0 lattice points, and 1 for an empty box.
private def weight (B : Box n) : ℕ := 2 * B.points.card - 2 + 1

private def mass : List (Box n) → ℕ
  | [] => 0
  | B :: rest => weight B + mass rest

private theorem mass_perm {todo todo' : List (Box n)} (h : todo.Perm todo') :
    mass todo = mass todo' := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [mass, ih]
  | swap => simp [mass, Nat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem mass_split_lt (hv : B.Contains v) {j : Fin n}
    (hf : (⌊v j⌋ : ℝ) ≠ v j) (rest : List (Box n)) :
    mass (B.splitLE j ⌊v j⌋ :: B.splitGE j ⌊v j⌋ :: rest) < mass (B :: rest) := by
  obtain ⟨_, hdisjoint, hunion, hL, hR⟩ := B.split_fractional hv hf
  have hsum := Finset.card_union_of_disjoint hdisjoint
  rw [hunion] at hsum
  have hLlt := Finset.card_lt_card hL
  have hRlt := Finset.card_lt_card hR
  simp only [mass, weight]
  omega

private theorem valid_replace {root B : Box n} {rest children : List (Box n)}
    {best best' : Option (Fin n → ℤ)} (h : Valid s c root ⟨B :: rest, best⟩)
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

private theorem valid_remove {root B : Box n} {rest : List (Box n)} {best : Option (Fin n → ℤ)}
    (h : Valid s c root ⟨B :: rest, best⟩)
    (hcover : ∀ x ∈ B.points, toReal x ∈ s → Dominated c best x) :
    Valid s c root ⟨rest, best⟩ :=
  valid_replace (children := []) h h.1 (fun _ hx ↦ hx) (by simp) fun x hx hs ↦
    Or.inl (hcover x hx hs)

private theorem advance_spec (policy : Policy n) (root : Box n) {B : Box n}
    (r : Relaxation s c B) (rest : List (Box n)) (best : Option (Fin n → ℤ)) :
    let next := advance policy r rest best
    mass next.todo < mass (B :: rest) ∧
      (Valid s c root ⟨B :: rest, best⟩ → Valid s c root next) := by
  dsimp only
  have hdrop : mass rest < mass (B :: rest) := by
    simp only [mass, weight]
    omega
  cases r with
  | infeasible he =>
      rw [advance_infeasible]
      exact ⟨hdrop, fun h ↦ valid_remove h fun x hx hs ↦
        (he (toReal x) hs (Box.mem_points_iff.mp hx)).elim⟩
  | optimal v hs hv hmax =>
      by_cases hprune : ∃ y, best = some y ∧ dotProduct c v ≤ dotProduct c (toReal y)
      · rw [advance_prune policy rest hprune]
        refine ⟨hdrop, fun h ↦ valid_remove h ?_⟩
        intro x hx hxs
        obtain ⟨y, hy, hle⟩ := hprune
        exact ⟨y, hy, (hmax _ hxs (Box.mem_points_iff.mp hx)).trans hle⟩
      · by_cases hfrac : ∃ j, (⌊v j⌋ : ℝ) ≠ v j
        · rw [advance_split policy rest hprune hfrac]
          let j := (policy.selectCoord v hfrac).1
          have hf : (⌊v j⌋ : ℝ) ≠ v j := (policy.selectCoord v hfrac).2
          obtain ⟨_, _, hunion, hL, hR⟩ := B.split_fractional hv hf
          refine ⟨mass_split_lt hv hf rest, fun h ↦ ?_⟩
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
        · have hi (i : Fin n) : (⌊v i⌋ : ℝ) = v i := by
            by_contra hn
            exact hfrac ⟨i, hn⟩
          rw [advance_integral policy rest hprune hi]
          let y : Fin n → ℤ := fun i ↦ ⌊v i⌋
          have hy : toReal y = v := funext hi
          have hys : toReal y ∈ s := hy ▸ hs
          have hyB : y ∈ B.points := Box.mem_points_iff.mpr (hy ▸ hv)
          refine ⟨hdrop, fun h ↦ ?_⟩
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

private theorem step_spec (policy : Policy n) (oracle : ∀ B : Box n, Relaxation s c B)
    (root : Box n) {state next : Frontier n} {examined : Box n}
    (h : step policy oracle state = some (examined, next)) :
    mass next.todo < mass state.todo ∧ (Valid s c root state → Valid s c root next) := by
  obtain ⟨todo, best⟩ := state
  cases todo with
  | nil => rw [step_nil] at h; cases h
  | cons B rest =>
      rw [step_cons] at h
      let p := policy.selectNode B rest
      have hs := advance_spec policy root (oracle p.1.1) p.1.2 best
      cases (Option.some.inj h).symm
      exact ⟨hs.1.trans_eq (mass_perm p.2), fun hinv ↦ hs.2 (valid_perm hinv p.2)⟩

private theorem optimum_of_done {root : Box n} {best : Option (Fin n → ℤ)}
    (h : Valid s c root ⟨[], best⟩) : IsOptimum s c root best := by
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

/-- Run the search from a given frontier, recording each box selected. Recursion decreases the
sum of the positive weights of the open boxes; no bound or fairness assumption is needed on the
policy. Use `branchAndBound` to start from a single root with no incumbent. -/
noncomputable def runFrom (policy : Policy n) (oracle : ∀ B : Box n, Relaxation s c B)
    (state : Frontier n) : SearchResult n :=
  match _h : step policy oracle state with
  | none => ⟨[], state.best⟩
  | some (B, next) =>
    let suffix := runFrom policy oracle next
    ⟨B :: suffix.examined, suffix.best⟩
termination_by mass state.todo
decreasing_by exact (step_spec policy oracle B _h).1

/-- On an empty frontier the search records no more boxes and returns the incumbent. -/
theorem runFrom_done (policy : Policy n) (oracle : ∀ B : Box n, Relaxation s c B)
    (best : Option (Fin n → ℤ)) :
    runFrom policy oracle ⟨[], best⟩ = ⟨[], best⟩ := by
  rw [runFrom, step_nil]

/-- A search step records its selected box, then continues on the new frontier. -/
theorem runFrom_step (policy : Policy n) (oracle : ∀ B : Box n, Relaxation s c B)
    {state next : Frontier n} {B : Box n} (h : step policy oracle state = some (B, next)) :
    runFrom policy oracle state =
      let suffix := runFrom policy oracle next
      ⟨B :: suffix.examined, suffix.best⟩ := by
  rw [runFrom, h]

private theorem runFrom_correct (policy : Policy n) (oracle : ∀ B : Box n, Relaxation s c B)
    (root : Box n) (state : Frontier n) (h : Valid s c root state) :
    IsOptimum s c root (runFrom policy oracle state).best := by
  cases he : step policy oracle state with
  | none =>
      obtain ⟨todo, best⟩ := state
      cases todo with
      | nil => rw [runFrom_done]; exact optimum_of_done h
      | cons B rest => rw [step_cons] at he; cases he
  | some p =>
      obtain ⟨B, next⟩ := p
      rw [runFrom_step policy oracle he]
      exact runFrom_correct policy oracle root next ((step_spec policy oracle root he).2 h)
termination_by mass state.todo
decreasing_by exact (step_spec policy oracle root he).1

/-- Run branch and bound from a single root box and no incumbent, with a legal selection policy.
The oracle supplies a certificate for every box, including boxes outside the root: each real
relaxation must be empty or have an attained maximum. The trace lists only the boxes actually
examined. -/
noncomputable def branchAndBound (root : Box n) (policy : Policy n)
    (oracle : ∀ B : Box n, Relaxation s c B) : SearchResult n :=
  runFrom policy oracle ⟨[root], none⟩

/-- Branch and bound starts with exactly the root on its open list and no incumbent. -/
theorem branchAndBound_start (root : Box n) (policy : Policy n)
    (oracle : ∀ B : Box n, Relaxation s c B) :
    branchAndBound root policy oracle = runFrom policy oracle ⟨[root], none⟩ := by
  simp only [branchAndBound]

/-- **Correctness of boxed branch and bound.** For every legal node and coordinate policy and
an oracle certifying emptiness or an attained real maximum on every box, the finite search returns
an optimal feasible lattice point in the root or reports that there is none. The premise ranges
over all boxes, not just the root and its subboxes. The region need not be a polyhedron if these
certificates are available. -/
theorem branchAndBound_correct (root : Box n) (policy : Policy n)
    (oracle : ∀ B : Box n, Relaxation s c B) :
    IsOptimum s c root (branchAndBound root policy oracle).best := by
  rw [branchAndBound_start]
  apply runFrom_correct
  refine ⟨by simp, ?_, fun x hx _ ↦ Or.inr ⟨root, by simp, hx⟩⟩
  intro D hD
  have hD' : D = root := by simpa using hD
  subst D
  exact fun _ hx ↦ hx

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

/-- **Correctness of branch and bound and validity of Chvátal–Gomory cuts.** For a real point
lying in a signed integer box and a fractional coordinate of that point, the ceiling of the
coordinate is its floor plus one, and the two children of the box at the floor (the upper endpoint
lowered to the floor, or the lower endpoint raised to the floor plus one) split the box's lattice
points into disjoint strict subsets. For every legal selection policy and every oracle certifying
emptiness or an attained real maximum on every box, the finite search returns a global integer
maximizer in the root or reports integer infeasibility there. Independently, nonnegative
aggregation of valid real rows with integral aggregate coefficients can round the aggregate
right-hand side down without excluding any feasible integer point.

Source: M. Chiarandini, *Linear and Integer Programming*, Lecture 11, University of Southern
Denmark, slides 7, 16, 17, 24 and 25, for Chvátal–Gomory rounding of nonnegative integer points
and for the decomposition, bounding, pruning and branching of branch and bound; the finite-box
search, its correctness for every policy and the signed rounding are derived here. -/
theorem branchAndBound_and_chvatalGomory :
    (∀ (B : Box n) (v : Fin n → ℝ), B.Contains v → ∀ j, (⌊v j⌋ : ℝ) ≠ v j →
      let L := B.splitLE j ⌊v j⌋
      let R := B.splitGE j ⌊v j⌋
      ⌈v j⌉ = ⌊v j⌋ + 1 ∧ Disjoint L.points R.points ∧ L.points ∪ R.points = B.points ∧
        L.points ⊂ B.points ∧ R.points ⊂ B.points) ∧
    (∀ (S : Set (Fin n → ℝ)) (obj : Fin n → ℝ) (root : Box n) (policy : Policy n)
      (oracle : ∀ B : Box n, Relaxation S obj B),
      IsOptimum S obj root (branchAndBound root policy oracle).best) ∧
    (∀ (m : ℕ) (A : Fin m → Fin n → ℝ) (b u : Fin m → ℝ) (a x : Fin n → ℤ),
      (∀ i, 0 ≤ u i) → (∀ i, dotProduct (A i) (toReal x) ≤ b i) →
      (∀ j, (a j : ℝ) = ∑ i, u i * A i j) → dotProduct a x ≤ ⌊dotProduct u b⌋) :=
  ⟨fun _ _ hb _ hf ↦ Box.split_fractional hb hf,
    fun _ _ root policy oracle ↦ branchAndBound_correct root policy oracle,
    fun _ A b u a x ↦ chvatalGomory_valid A b u a x⟩

end MathlibExt.Geometry.IntegerProgramming
