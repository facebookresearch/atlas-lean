/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TreeFStatistics
import MathlibExt.LinearAlgebra.AffineEvaluation

/-!
# Two-way mixtures with moving split points

Orient the path through the two distinct candidate edges from left to right. Its four endpoints
have coordinates `-u, 0, L, L+v`; the split points have coordinates `-a` and `L+b`. Thus `a,b`
are measured from the ends facing one another. Reversing the orientation of a single edge just
replaces its coordinate by its complement in that edge. Subdivide both edges at the split points
before taking root-to-vertex lineages. A scaffold reference meets this path at an outer endpoint
or on the middle segment; its remaining pendant path adds a known offset to its observation.

The existing admixed-branch identity handles the three private drift edges. Here the varying
path lengths give explicit affine fitting rows, and two distinct middle attachment coordinates
are exactly what separates their four coefficients once both outer sides are sampled.
-/

@[expose] public section

open MeasureTheory MathlibExt.Biology.PopulationGenetics.FStatistics
  MathlibExt.Biology.PopulationGenetics.TreeFStatistics
open scoped symmDiff

namespace MathlibExt.Biology.PopulationGenetics.TwoWayMixtureScaffold

/-- The projection of a scaffold reference onto the path crossing two distinct candidate edges:
`left` and `right` are the far endpoints, and `middle t` is an attachment at coordinate `t`
measured from the near end of the left edge. A geometric middle attachment has `0 ≤ t ≤ L`,
where `L` is the length between the near ends; the algebraic rows also allow arbitrary real `t`.

Sources: Lipson et al. (2013), “Two-Way Admixture Fitting”, doi:10.1093/molbev/mst099;
these coordinates describe the paths in Figure 2A. -/
inductive ScaffoldSite where
  /-- The reference is beyond the left candidate edge.
Sources: Lipson et al. (2013), Figure 2A, doi:10.1093/molbev/mst099. -/
  | left
  /-- The reference attaches to the connecting segment at distance `t` from its left endpoint.
Sources: Lipson et al. (2013), “Two-Way Admixture Fitting”, doi:10.1093/molbev/mst099. -/
  | middle (t : ℝ)
  /-- The reference is beyond the right candidate edge.
Sources: Lipson et al. (2013), Figure 2A, doi:10.1093/molbev/mst099. -/
  | right

/-- With outer edge lengths `u,v` and connecting length `L`, the coordinate of the projection
is `-u`, `t`, or `L+v` for a left, middle, or right reference. Defined for all real lengths.

Sources: Lipson et al. (2013), Figure 2A, doi:10.1093/molbev/mst099;
path coordinates derived here. -/
def ScaffoldSite.foot (s : ScaffoldSite) (u v L : ℝ) : ℝ :=
  match s with
  | .left => -u
  | .middle t => t
  | .right => L + v

/-- Four observable coefficients for split distances `a,b`, mixture weight `α`, mixed drift `D`
and gap `L`. Put `β = 1-α`, `s = 2α-1`, `c = α²a + β²(b+L) + D`. The first pair gives the
corrected outer observations `(c-2αa, sL+c-2βb)`; the second gives the middle slope and
intercept `(s,c)`. Defined for arbitrary real parameters; proportions have `0 ≤ α ≤ 1`.

Sources: Lipson et al. (2013), “Two-Way Admixture Fitting”, doi:10.1093/molbev/mst099;
this change of coordinates is derived here. -/
def fitCoefficients (L α a b D : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  let c := α ^ 2 * a + (1 - α) ^ 2 * (b + L) + D
  let slope := 2 * α - 1
  ((c - 2 * α * a, slope * L + c - 2 * (1 - α) * b), (slope, c))

/-- For outer lengths `u,v` and coefficients `((l,r),(s,c))`, the row is `u+l`, `s*t+c`, or
`v+r` according to the reference attachment. Add the distance from the reference to its foot
to obtain its prediction. The evaluation is defined for all real arguments.

Sources: Lipson et al. (2013), “Two-Way Admixture Fitting”, doi:10.1093/molbev/mst099;
the three explicit rows are derived here. -/
def ScaffoldSite.row (s : ScaffoldSite) (u v : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  match s with
  | .left => u + q.1.1
  | .middle t => q.2.1 * t + q.2.2
  | .right => v + q.1.2

private theorem path_eq_row (s : ScaffoldSite) {u v L α a b D h : ℝ}
    (ha : a ∈ Set.Icc 0 u) (hb : b ∈ Set.Icc 0 v) (hL : 0 ≤ L)
    (ht : ∀ t, s = .middle t → t ∈ Set.Icc 0 L) :
    α * (h + |s.foot u v L + a|) + (1 - α) * (h + |s.foot u v L - (L + b)|) -
        α * (1 - α) * (a + L + b) + D = h + s.row u v (fitCoefficients L α a b D) := by
  obtain ⟨ha₀, hau⟩ := ha
  obtain ⟨hb₀, hbv⟩ := hb
  cases s with
  | left =>
    simp only [ScaffoldSite.foot, ScaffoldSite.row, fitCoefficients]
    rw [abs_of_nonpos (by linarith : -u + a ≤ 0), abs_of_nonpos (by linarith : -u - (L + b) ≤ 0)]
    ring
  | middle t =>
    obtain ⟨ht₀, htL⟩ := ht t rfl
    simp only [ScaffoldSite.foot, ScaffoldSite.row, fitCoefficients]
    rw [abs_of_nonneg (by linarith : 0 ≤ t + a), abs_of_nonpos (by linarith : t - (L + b) ≤ 0)]
    ring
  | right =>
    simp only [ScaffoldSite.foot, ScaffoldSite.row, fitCoefficients]
    rw [abs_of_nonneg (by linarith : 0 ≤ L + v + a),
      abs_of_nonneg (by linarith : 0 ≤ L + v - (L + b))]
    ring

/-- **Squared drift from a two-way mixture to a scaffold reference.** Let a drift model on a
measure space have finitely many edges (pairwise orthogonal square-integrable increments of
second moments `M.len`). The scaffold populations `pop i` have binary edge loadings; hence
`d i j`, the sum of lengths on the symmetric difference of their lineages, is their path length
on a tree. Take split points `A,B` in the subdivided scaffold and reference `X`. Three distinct
private edges `x,y,z` are absent from all scaffold lineages. The admixed population `Mx` loads
the first two split lineages extended by `x,y` with weights `α,1-α`, then traverses `z`.

For `0 ≤ a ≤ u`, `0 ≤ b ≤ v`, `0 ≤ L`, the split points on the oriented path are at `-a,L+b`;
the foot of `X` has coordinate `r = s.foot u v L` (a middle `t` lies in `[0,L]`). Assume the
three scaffold path lengths are `h+|r+a|`, `h+|r-(L+b)|`, and `a+L+b` respectively. Then the
squared drift is `α d(A,X) + (1-α) d(B,X) - α(1-α)d(A,B) + D`, and is also the explicit row
plus `h`. Here `D = α² len(x) + (1-α)² len(y) + len(z)`. The algebra holds for every real `α`,
including both endpoints of the proportion interval, without a positive-length assumption.

Sources: Lipson et al. (2013), “Model Assumptions and f-Statistics”, “Two-Way Admixture Fitting”
and Figure 2A, doi:10.1093/molbev/mst099; the symmetric path formula and rows are derived here. -/
theorem f2_eq_scaffoldRow {Ω E P I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype E] [DecidableEq E] (M : DriftModel μ E P) (pop : I → P) (A B X : I)
    {Mx : P} {x y z : E} {α u v L a b h : ℝ} (s : ScaffoldSite)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hw : M.weight Mx = α • (M.weight (pop A) + Pi.single x 1) +
      (1 - α) • (M.weight (pop B) + Pi.single y 1) + Pi.single z 1)
    (hbinary : ∀ i e, M.weight (pop i) e = 0 ∨ M.weight (pop i) e = 1)
    (hfree : ∀ i e, e ∈ ({x, y, z} : Finset E) → M.weight (pop i) e = 0)
    (ha : a ∈ Set.Icc 0 u) (hb : b ∈ Set.Icc 0 v) (hL : 0 ≤ L)
    (ht : ∀ t, s = .middle t → t ∈ Set.Icc 0 L) :
    let d := fun i j => ∑ e ∈ M.lineage (pop i) ∆ M.lineage (pop j), M.len e
    let D := mixedDrift α (M.len x) (M.len y) (M.len z)
    d A X = h + |s.foot u v L + a| → d B X = h + |s.foot u v L - (L + b)| →
    d A B = a + L + b →
    f2 μ M.freq Mx (pop X) = α * d A X + (1 - α) * d B X - α * (1 - α) * d A B + D ∧
      f2 μ M.freq Mx (pop X) = h + s.row u v (fitCoefficients L α a b D) := by
  intro d D hAX hBX hAB
  let N : DriftModel μ E I := { M with weight := fun i => M.weight (pop i) }
  have hd (i j : I) : f2 μ M.freq (pop i) (pop j) = d i j :=
    N.f2_eq_sum_symmDiff hbinary i j
  have hm := f2_admixedBranch M hxy hxz hyz hw (hfree A) (hfree B) (hfree X)
  rw [hd A X, hd B X, hd A B] at hm
  refine ⟨hm, ?_⟩
  rw [hm, hAX, hBX, hAB]
  exact path_eq_row s ha hb hL ht

/-- For any fixed split-edge lengths `u,v`, connecting length `L`, real mixture weight `α`
and reference site, the predicted row preserves affine combinations of `(a,b,D)`. This is an
identity on all real triples; imposing the split-location bounds and `D ≥ 0` restricts the
same affine rows to the constrained least-squares fitting region.

Sources: Lipson et al. (2013), “Two-Way Admixture Fitting”, doi:10.1093/molbev/mst099. -/
theorem row_affine (s : ScaffoldSite) (u v L α a b D a' b' D' r : ℝ) :
    s.row u v (fitCoefficients L α ((1 - r) * a + r * a') ((1 - r) * b + r * b')
      ((1 - r) * D + r * D')) = (1 - r) * s.row u v (fitCoefficients L α a b D) +
      r * s.row u v (fitCoefficients L α a' b' D') := by
  cases s <;> dsimp [ScaffoldSite.row, fitCoefficients] <;> ring

/-- With the gap `L` fixed and `α ≠ 0,1`, equality of the four fitting coefficients for two
real parameter tuples is equivalent to equality of `α,a,b,D` separately. No individual private
drift length is recovered in place of `D`. The two exclusions matter: an absent parental
lineage has no observable split position.

Sources: Lipson et al. (2013), “Two-Way Admixture Fitting” and Figure 2A,
doi:10.1093/molbev/mst099; the coefficient inversion is derived here. -/
theorem fitCoefficients_eq_iff {L α a b D α' a' b' D' : ℝ} (hα : α ≠ 0) (hβ : 1 - α ≠ 0) :
    fitCoefficients L α a b D = fitCoefficients L α' a' b' D' ↔
      α = α' ∧ a = a' ∧ b = b' ∧ D = D' := by
  constructor
  · intro he
    have hs := congrArg (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.1) he
    have hc := congrArg (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.2) he
    have hl := congrArg (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1) he
    have hr := congrArg (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.2) he
    dsimp only [fitCoefficients] at hs hc hl hr
    have hα' : α = α' := by linarith only [hs]
    subst α'
    have ha : a = a' := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hα)
      linarith only [hl, hc]
    have hb : b = b' := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hβ)
      linarith only [hr, hc]
    subst a'; subst b'
    exact ⟨rfl, rfl, rfl, by linarith only [hc]⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- **Independent scaffold constraints.** Suppose each outer side supplies an observation, and
`position i` gives each middle reference's attachment coordinate. After removing the known
pendant and outer lengths, the data separate all four real row coefficients if and only if two
middle references attach at different coordinates. The index type may be empty. Algebraically
no bounds on its coordinates are needed; for a scaffold they belong to the connecting segment.

Sources: Lipson et al. (2013), “Two-Way Admixture Fitting”, doi:10.1093/molbev/mst099;
the slope-intercept formulation below is derived here. -/
theorem scaffoldRows_injective_iff {I : Type*} (position : I → ℝ) :
    Function.Injective (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      ((ScaffoldSite.left.row 0 0 q, ScaffoldSite.right.row 0 0 q),
        fun i => (ScaffoldSite.middle (position i)).row 0 0 q)) ↔
      ∃ i j, position i ≠ position j := by
  change Function.Injective (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
    ((0 + q.1.1, 0 + q.1.2), fun i => q.2.1 * position i + q.2.2)) ↔ _
  simp only [zero_add, Prod.mk.eta]
  constructor
  · intro hinj
    by_contra h
    obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ i, position i = c := by
      by_cases hi : Nonempty I
      · obtain ⟨i⟩ := hi
        exact ⟨position i, fun j => Classical.not_not.mp (fun hn => h ⟨j, i, hn⟩)⟩
      · exact ⟨0, fun i => (hi ⟨i⟩).elim⟩
    have he : (((0, 0), (1, -c)) : (ℝ × ℝ) × (ℝ × ℝ)) = ((0, 0), (0, 0)) := by
      apply hinj
      apply Prod.ext rfl
      funext i
      simp [hc i]
    have := congrArg (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.1) he
    norm_num at this
  · rintro ⟨i, j, hij⟩ q q' h
    refine Prod.ext (congrArg Prod.fst h) ?_
    apply (LinearEquiv.affineEvaluation (position i) (position j) hij).injective
    exact Prod.ext (congrFun (congrArg Prod.snd h) i) (congrFun (congrArg Prod.snd h) j)

end MathlibExt.Biology.PopulationGenetics.TwoWayMixtureScaffold
