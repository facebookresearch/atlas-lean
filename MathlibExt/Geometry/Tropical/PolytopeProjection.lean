/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Max-plus projection and the tropical principal-polytope objective

Coordinates are real representatives modulo addition of a constant. The residuated projection
is the greatest representative in the max-plus hull lying below its argument. This gives both
nearest-point optimality and nonexpansiveness for the oscillation distance. The vertex-dependent
loss has an affine formula on each active cell, not a global supporting hyperplane in general.
-/

@[expose] public section

namespace TropicalPolytope

variable {I K : Type*} [Fintype I] [Nonempty I] [Fintype K] [Nonempty K]

private noncomputable abbrev hi (f : I → ℝ) := Finset.univ.sup' Finset.univ_nonempty f
private noncomputable abbrev lo (f : I → ℝ) := Finset.univ.inf' Finset.univ_nonempty f

private lemma le_hi (f : I → ℝ) (i : I) : f i ≤ hi f := Finset.le_sup' f (Finset.mem_univ i)
private lemma lo_le (f : I → ℝ) (i : I) : lo f ≤ f i := Finset.inf'_le f (Finset.mem_univ i)
private lemma hi_le {f : I → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : hi f ≤ a :=
  (Finset.sup'_le_iff ..).mpr fun i _ => h i
private lemma le_lo {f : I → ℝ} {a : ℝ} (h : ∀ i, a ≤ f i) : a ≤ lo f :=
  (Finset.le_inf'_iff ..).mpr fun i _ => h i

/-- For a finite nonempty coordinate set, the tropical projective distance on real representatives
is the maximum coordinate difference minus the minimum coordinate difference.
Sources: R. Yoshida, *Mathematics* 13 (2025), 1776, Definition 3, equation (1). -/
noncomputable def distance (x y : I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (x - y) - Finset.univ.inf' Finset.univ_nonempty (x - y)

/-- On a finite nonempty coordinate set, the distance of two real representatives is at most `r`
exactly when each ordered pair of coordinate differences has spread at most `r`.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, equations (1) and (9). -/
theorem distance_le_iff (x y : I → ℝ) (r : ℝ) :
    distance x y ≤ r ↔ ∀ i j, (x i - y i) - (x j - y j) ≤ r := by
  constructor
  · intro h i j
    exact (sub_le_sub (le_hi (x - y) i) (lo_le (x - y) j)).trans h
  · intro h
    apply sub_le_iff_le_add.mpr
    apply hi_le
    intro i
    have h' : (x - y) i - r ≤ lo (x - y) := le_lo fun j => by
      change x i - y i - r ≤ x j - y j
      linarith [h i j]
    linarith

private lemma spread_le (x y : I → ℝ) (i j : I) :
    (x i - y i) - (x j - y j) ≤ distance x y := (distance_le_iff ..).mp le_rfl i j

/-- On a finite nonempty set of real coordinates the tropical projective distance is nonnegative.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, Definition 3 and Remark 2. -/
theorem distance_nonneg (x y : I → ℝ) : 0 ≤ distance x y := by
  obtain ⟨i⟩ := ‹Nonempty I›
  simpa using spread_le x y i i

/-- On a finite nonempty set of real coordinates, distance vanishes exactly when one
representative is obtained from the other by adding a constant in every coordinate.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, §2, Definition 3 and Remark 2. -/
theorem distance_eq_zero_iff (x y : I → ℝ) :
    distance x y = 0 ↔ ∃ c : ℝ, ∀ i, x i = y i + c := by
  obtain ⟨j⟩ := ‹Nonempty I›
  constructor
  · intro h
    refine ⟨x j - y j, fun i => ?_⟩
    linarith [spread_le x y i j, spread_le x y j i]
  · rintro ⟨c, hc⟩
    refine le_antisymm ((distance_le_iff ..).mpr fun i j => ?_) (distance_nonneg ..)
    rw [hc i, hc j]
    linarith

/-- On a finite nonempty set of real coordinates the tropical projective distance is symmetric.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, Definition 3 and Remark 2. -/
theorem distance_comm (x y : I → ℝ) : distance x y = distance y x := by
  suffices h : ∀ a b : I → ℝ, distance a b ≤ distance b a from le_antisymm (h x y) (h y x)
  intro a b
  exact (distance_le_iff ..).mpr fun i j => by linarith [spread_le b a j i]

/-- For three real representatives on a finite nonempty coordinate set, tropical projective
 distance satisfies the triangle inequality.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, Definition 3 and Remark 2. -/
theorem distance_triangle (x y z : I → ℝ) : distance x z ≤ distance x y + distance y z :=
  (distance_le_iff ..).mpr fun i j => by linarith [spread_le x y i j, spread_le y z i j]

/-- For a finite nonempty coordinate set, adding arbitrary real constants independently to two
real representatives leaves their tropical projective distance unchanged.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, §2 and equation (1). -/
theorem distance_add_constants (x y : I → ℝ) (a b : ℝ) :
    distance (fun i => x i + a) (fun i => y i + b) = distance x y := by
  apply le_antisymm <;> apply (distance_le_iff ..).mpr <;> intro i j
  · linarith [spread_le x y i j]
  · linarith [spread_le (fun t => x t + a) (fun t => y t + b) i j]

/-- For two real vectors on finitely many nonempty coordinates, if `p` and `q` attain the
maximum and minimum of `x - u`, respectively, the contrast `e_p - e_q` supports the distance
to `u` at `x` against every `y`, including at ties.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, Lemma 1; supporting inequality derived here. -/
theorem distance_support (u x y : I → ℝ) (p q : I)
    (hp : ∀ i, x i - u i ≤ x p - u p) (hq : ∀ i, x q - u q ≤ x i - u i) :
    distance x u + (y p - x p) - (y q - x q) ≤ distance y u := by
  have h : distance x u ≤ (x p - u p) - (x q - u q) :=
    (distance_le_iff ..).mpr fun i j => sub_le_sub (hp i) (hq j)
  linarith [spread_le y u p q]

/-- Given a finite nonempty family of real vectors, their max-plus combination with real
weights `a` has coordinates `max_k (a_k + V_ki)`.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, Definitions 2 and 4. -/
noncomputable def combination (V : K → I → ℝ) (a : K → ℝ) (i : I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k => a k + V k i

/-- The max-plus hull of a finite nonempty family of real vectors consists of all its max-plus
combinations with real weights, on representatives before quotienting by constant shifts.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, Definition 4. -/
noncomputable def hull (V : K → I → ℝ) : Set (I → ℝ) := Set.range (combination V)

/-- For real vectors on a finite nonempty coordinate set, the residuated weight is
`min_i (x_i - v_i)`.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, equation (8). -/
noncomputable def weight (x v : I → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (x - v)

/-- For a finite nonempty family of generators on finite nonempty real coordinates, project `x`
by taking their max-plus combination with weights `min_i (x_i - V_ki)`.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, Problem 1, equation (8). -/
noncomputable def project (V : K → I → ℝ) (x : I → ℝ) : I → ℝ :=
  combination V fun k => weight x (V k)

/-- For finite nonempty real coordinates and generators, the projected point is the greatest
member of the max-plus hull that lies coordinatewise below the input.
Sources: derived from Yoshida, *Mathematics* 13 (2025), 1776, Definition 4 and equation (8). -/
theorem project_greatest (V : K → I → ℝ) (x : I → ℝ) :
    IsGreatest {y ∈ hull V | y ≤ x} (project V x) := by
  refine ⟨⟨⟨_, rfl⟩, fun i => hi_le fun k => ?_⟩, ?_⟩
  · exact (le_sub_iff_add_le.mp (lo_le (x - V k) i))
  · rintro y ⟨⟨a, rfl⟩, hx⟩ i
    apply hi_le
    intro k
    have h : a k ≤ weight x (V k) := le_lo fun j => by
      have h' := (le_hi (fun l => a l + V l j) k).trans (hx j)
      exact le_sub_iff_add_le.mpr h'
    calc a k + V k i ≤ weight x (V k) + V k i := by linarith
      _ ≤ project V x i := le_hi (fun l => weight x (V l) + V l i) k

private lemma weight_shift_le (x y v : I → ℝ) {c : ℝ} (h : ∀ i, x i ≤ y i + c) :
    weight x v ≤ weight y v + c := by
  have hw : weight x v - c ≤ weight y v := le_lo fun j => by
    have hj : weight x v ≤ x j - v j := lo_le (x - v) j
    change weight x v - c ≤ y j - v j
    linarith [h j]
  linarith

private lemma project_shift_le (V : K → I → ℝ) (x y : I → ℝ) {c : ℝ}
    (h : ∀ i, x i ≤ y i + c) (i : I) : project V x i ≤ project V y i + c := by
  apply hi_le
  intro k
  have hk : weight y (V k) + V k i ≤ project V y i :=
    le_hi (fun l => weight y (V l) + V l i) k
  linarith [weight_shift_le x y (V k) h]

/-- On finite nonempty real coordinate sets, if every upper and lower coordinate bound on
`x - y` also bounds `u - v` on the same side, then the projective distance between `u,v` is
at most that between `x,y`.
Sources: derived from Yoshida, *Mathematics* 13 (2025), 1776, Definition 3. -/
theorem distance_le_of_shift_bounds (x y : I → ℝ) (u v : K → ℝ)
    (hxy : ∀ c : ℝ, (∀ i, x i ≤ y i + c) → ∀ j, u j ≤ v j + c)
    (hyx : ∀ c : ℝ, (∀ i, y i ≤ x i + c) → ∀ j, v j ≤ u j + c) :
    distance u v ≤ distance x y := by
  apply (distance_le_iff ..).mpr
  intro i j
  have h₁ := hxy (hi (x - y)) (fun t => by
    have ht : x t - y t ≤ hi (x - y) := le_hi (x - y) t
    linarith) i
  have h₂ := hyx (-lo (x - y)) (fun t => by
    have ht : lo (x - y) ≤ x t - y t := lo_le (x - y) t
    linarith) j
  unfold distance
  linarith

/-- With finite nonempty coordinates and generators, projection to a fixed real max-plus hull
is nonexpansive in the tropical projective distance.
Sources: derived from Yoshida, *Mathematics* 13 (2025), 1776, equations (1) and (8). -/
theorem distance_project_le (V : K → I → ℝ) (x y : I → ℝ) :
    distance (project V x) (project V y) ≤ distance x y :=
  distance_le_of_shift_bounds x y _ _ (fun _ => project_shift_le V x y)
    (fun _ => project_shift_le V y x)

/-- For finite nonempty coordinates and generators, the tropical projection realizes a nearest
point: its distance to `x` is no greater than that of any representative in the max-plus hull.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, Definition 14 and equation (8); derived here. -/
theorem project_nearest (V : K → I → ℝ) (x : I → ℝ) {y : I → ℝ} (hy : y ∈ hull V) :
    distance x (project V x) ≤ distance x y := by
  have hfix : project V y = y := le_antisymm (project_greatest V y).1.2
    ((project_greatest V y).2 ⟨hy, le_rfl⟩)
  apply (distance_le_iff ..).mpr
  intro i j
  have h₁ := project_shift_le V y x (c := -lo (x - y)) (fun t => by
    have ht : lo (x - y) ≤ x t - y t := lo_le (x - y) t
    linarith) i
  rw [hfix] at h₁
  have h₂ : x i - y i ≤ hi (x - y) := le_hi (x - y) i
  have h₃ := (project_greatest V x).1.2 j
  change (x i - project V x i) - (x j - project V x j) ≤ hi (x - y) - lo (x - y)
  linarith

/-- On finite nonempty coordinates and generators, the fitting loss for a finite list of real
data vectors is the sum of their distances to their projections to the generated polytope.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, Definition 14 and Problem 1. -/
noncomputable def fittingLoss (sample : List (I → ℝ)) (V : K → I → ℝ) : ℝ :=
  (sample.map fun u => distance u (project V u)).sum

/-- On finite nonempty coordinates a real weight is at most the residuated weight exactly when
its translate of the generator lies coordinatewise below the input.
Sources: derived from Yoshida, *Mathematics* 13 (2025), 1776, equation (8). -/
theorem le_weight_iff (x v : I → ℝ) (a : ℝ) :
    a ≤ weight x v ↔ ∀ i, a + v i ≤ x i :=
  ⟨fun h i => le_sub_iff_add_le.mp (h.trans (lo_le (x - v) i)),
    fun h => le_lo fun i => le_sub_iff_add_le.mpr (h i)⟩

/-- With finite nonempty coordinates and generators, each generator of a real max-plus hull
is fixed by the canonical projection, as an equality of representatives.
Sources: derived from Yoshida, *Mathematics* 13 (2025), 1776, equation (8). -/
theorem project_generator (V : K → I → ℝ) (k : K) : project V (V k) = V k := by
  apply le_antisymm (project_greatest V (V k)).1.2
  intro i
  have h₀ : 0 ≤ weight (V k) (V k) := (le_weight_iff ..).mpr fun j => by simp
  have h := le_hi (fun l => weight (V k) (V l) + V l i) k
  change weight (V k) (V k) + V k i ≤ project V (V k) i at h
  change V k i ≤ project V (V k) i
  linarith

/-- On finite nonempty coordinates and generators, indices `p,q,k` are active when `p` maximizes
the residual, `k` maximizes the weighted vertex at `p`, and `q` minimizes the offset of that
vertex. Any maximizing or minimizing index is allowed at a tie.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, equations (8), (11) and (12). -/
def ActiveAt (V : K → I → ℝ) (u : I → ℝ) (p q : I) (k : K) : Prop :=
  (∀ i, u i - project V u i ≤ u p - project V u p) ∧
    (∀ l, weight u (V l) + V l p ≤ weight u (V k) + V k p) ∧
    ∀ i, u q - V k q ≤ u i - V k i

/-- On finite nonempty coordinates and generators every real observation has an active triple.
Sources: derived from Yoshida, *Mathematics* 13 (2025), 1776, equation (8). -/
theorem exists_activeAt (V : K → I → ℝ) (u : I → ℝ) : ∃ p q k, ActiveAt V u p q k := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (u - project V u)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun l => weight u (V l) + V l p)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (u - V k)
  exact ⟨p, q, k, fun i => (le_hi _ i).trans_eq hp, fun l => (le_hi _ l).trans_eq hk,
    fun i => hq.ge.trans (lo_le _ i)⟩

/-- For finite nonempty coordinates and generators, on the region with fixed active indices
`p,q,k`, the residual distance is affine in the vertices, with signed coordinate contrast
`V_kq - V_kp`. This is an active-cell formula, not a global convex subgradient assertion.
Sources: derived from Yoshida, *Mathematics* 13 (2025), 1776, equations (8)–(12). -/
theorem distance_eq_activeAffine {V : K → I → ℝ} {u : I → ℝ} {p q : I} {k : K}
    (h : ActiveAt V u p q k) :
    distance u (project V u) = (u p - u q) - (V k p - V k q) := by
  obtain ⟨hp, hk, hq⟩ := h
  have hweight : weight u (V k) = u q - V k q := le_antisymm (lo_le (u - V k) q) (le_lo hq)
  have hproj : project V u p = weight u (V k) + V k p :=
    le_antisymm (hi_le hk) (le_hi (fun l => weight u (V l) + V l p) k)
  have hcontact : project V u q = u q := by
    apply le_antisymm ((project_greatest V u).1.2 q)
    have hle := le_hi (fun l => weight u (V l) + V l q) k
    change weight u (V k) + V k q ≤ project V u q at hle
    linarith
  apply le_antisymm
  · apply (distance_le_iff ..).mpr
    intro i j
    have hle := (project_greatest V u).1.2 j
    linarith [hp i]
  · linarith [spread_le u (project V u) p q]

/-- For finite nonempty coordinates and generators, if two vertex configurations share active
indices at an observation, the exact change in its loss is the signed change of those two
coordinates of the active vertex; it is not just a first-order estimate.
Sources: derived from Yoshida, *Mathematics* 13 (2025), 1776, equations (8)–(12). -/
theorem distance_change_on_cell {V W : K → I → ℝ} {u : I → ℝ} {p q : I} {k : K}
    (hV : ActiveAt V u p q k) (hW : ActiveAt W u p q k) :
    distance u (project W u) - distance u (project V u) =
      (W k q - V k q) - (W k p - V k p) := by
  rw [distance_eq_activeAffine hV, distance_eq_activeAffine hW]
  linarith

/-- For a finite sample on finite nonempty coordinates, if both finite nonempty vertex families
share a specified active triple at each observation, the change of total fitting loss is the
sum of the corresponding signed changes in the selected vertex coordinates.
Sources: derived from Yoshida, *Mathematics* 13 (2025), 1776, Problem 1 and equations (8)–(12). -/
theorem fittingLoss_change_on_cell (sample : List (I → ℝ)) (V W : K → I → ℝ)
    (p q : (I → ℝ) → I) (k : (I → ℝ) → K)
    (hV : ∀ u ∈ sample, ActiveAt V u (p u) (q u) (k u))
    (hW : ∀ u ∈ sample, ActiveAt W u (p u) (q u) (k u)) :
    fittingLoss sample W - fittingLoss sample V = (sample.map fun u =>
      (W (k u) (q u) - V (k u) (q u)) - (W (k u) (p u) - V (k u) (p u))).sum := by
  induction sample with
  | nil => simp [fittingLoss]
  | cons u us ih =>
    have hu := distance_change_on_cell (hV u (by simp)) (hW u (by simp))
    have hs := ih (fun v hv => hV v (List.mem_cons_of_mem _ hv))
      (fun v hv => hW v (List.mem_cons_of_mem _ hv))
    simp only [fittingLoss, List.map_cons, List.sum_cons] at hs ⊢
    linarith

end TropicalPolytope
