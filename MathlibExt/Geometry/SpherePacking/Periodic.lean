/-
Copyright (c) 2024 Gareth Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gareth Ma

Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted from
`SpherePacking/Basic/PeriodicPacking.lean` and, for the periodic packing structure and its scaling,
`SpherePacking/Basic/SpherePacking.lean` (Copyright (c) 2024 Sidharth Hariharan; authors: Sidharth
Hariharan, Gareth Ma) of `thefundamentaltheor3m/Sphere-Packing-Lean` at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef, licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Changes made: ported to Lean 4.36 and Mathlib
v4.36.0; periodic packings extend `MathlibExt.Geometry.EuclideanPacking` and use its upper density;
moved the declarations into the `MathlibExt.Geometry.SpherePacking` namespace, renamed several of
them, and made general helpers private; replaced the source's copies of Mathlib's `CompleteLattice`
sum lemmas by those lemmas; counted the lattice orbits with `Nat.card` instead of a `Fintype`
instance; stated the covolume form of the density with `ENNReal.ofReal`.

`enat_tsum_const` and `enat_tsum_set_const` are adapted from mathlib4 pull request #23503
(https://github.com/leanprover-community/mathlib4/pull/23503) by Peter Nelson, released under the
Apache License, Version 2.0.
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Instances.ENat
public import MathlibExt.Geometry.SpherePacking.Basic
public import MathlibExt.Geometry.SpherePacking.PoissonLattice
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.T5

/-!
# Periodic sphere packings and their density

A periodic packing is a Euclidean packing whose center set is invariant under translation by a
full-rank discrete `ℤ`-lattice `Λ ⊆ ℝ^d`. This file proves the density formula for periodic
packings: the upper density of a periodic packing of separation `s` in positive dimension is
`numReps * vol(ball 0 (s / 2)) / covolume Λ`, where `numReps` is the number of orbits of `Λ` on
the centers (`PeriodicPacking.upperDensity_eq'`). In particular a lattice packing, whose centers
are the lattice itself, has density `vol(ball 0 (s / 2)) / covolume Λ`
(`PeriodicPacking.upperDensity_eq_of_centers_eq_lattice`).

## References

* `thefundamentaltheor3m/Sphere-Packing-Lean`, `SpherePacking/Basic/PeriodicPacking.lean`
-/

noncomputable section

open MeasureTheory Metric Filter Module
open scoped BigOperators ENNReal Pointwise

namespace MathlibExt.Geometry.SpherePacking

/-- **Periodic sphere packing.** For $d \in \mathbb{N}$, a periodic packing in $\mathbb{R}^d$ is a
Euclidean packing in $\mathbb{R}^d$, that is, a set of centers $C$ and a separation $s > 0$ with
$\lVert x - y \rVert \ge s$ for all distinct $x, y \in C$, together with a $\mathbb{Z}$-submodule
$\Lambda \subseteq \mathbb{R}^d$, its lattice of periods, that is discrete and spans $\mathbb{R}^d$
over $\mathbb{R}$, such that $\lambda + x \in C$ for all $\lambda \in \Lambda$ and $x \in C$. -/
public structure PeriodicPacking (d : ℕ) extends EuclideanPacking d where
  /-- The lattice of periods $\Lambda$ of a periodic packing in $\mathbb{R}^d$, a
  $\mathbb{Z}$-submodule of $\mathbb{R}^d$. -/
  lattice : Submodule ℤ (EuclideanSpace ℝ (Fin d))
  /-- The set of centers $C$ of a periodic packing is invariant under its lattice of periods
  $\Lambda$: $\lambda + x \in C$ for all $\lambda \in \Lambda$ and $x \in C$. -/
  lattice_action : ∀ ⦃x y⦄, x ∈ lattice → y ∈ centers → x + y ∈ centers
  /-- The lattice of periods of a periodic packing in $\mathbb{R}^d$ is discrete in the subspace
  topology. -/
  lattice_discrete : DiscreteTopology lattice := by infer_instance
  /-- The lattice of periods of a periodic packing in $\mathbb{R}^d$ spans $\mathbb{R}^d$ over
  $\mathbb{R}$. -/
  lattice_isZLattice : IsZLattice ℝ lattice := by infer_instance

variable {d : ℕ}

attribute [instance] PeriodicPacking.lattice_discrete PeriodicPacking.lattice_isZLattice

/-- **Lattice action on the centers.** For a periodic packing with set of centers $C$ and lattice of
periods $\Lambda$, the action of $\Lambda$ on $C$ by translation, $\lambda \cdot x = \lambda + x$.
-/
public instance PeriodicPacking.addAction (S : PeriodicPacking d) :
    AddAction S.lattice S.centers where
  vadd x y := ⟨↑x + ↑y, S.lattice_action x.prop y.prop⟩
  zero_vadd y := Subtype.ext (zero_add y.val)
  add_vadd _ _ _ := Subtype.ext (add_assoc ..)

/-- **The lattice action is translation.** For a periodic packing with set of centers $C$ and
lattice of periods $\Lambda$, the action of $\lambda \in \Lambda$ sends $x \in C$ to $\lambda + x$.
-/
@[simp]
public theorem PeriodicPacking.addAction_vadd (S : PeriodicPacking d) {x : S.lattice}
    {y : S.centers} : x +ᵥ y = ⟨x.val + y.val, S.lattice_action x.prop y.prop⟩ := rfl

/-- **A lattice basis spans the lattice.** For a periodic packing in $\mathbb{R}^d$ with lattice of
periods $\Lambda$ and a $\mathbb{Z}$-basis $(b_i)_{i \in \iota}$ of $\Lambda$, the $\mathbb{Z}$-span
of the vectors $b_i \in \mathbb{R}^d$ is $\Lambda$. -/
public theorem PeriodicPacking.span_ofZLatticeBasis_eq (S : PeriodicPacking d) {ι : Type*}
    (b : Basis ι ℤ S.lattice) : Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ _)) = S.lattice :=
  Basis.ofZLatticeBasis_span ℝ S.lattice b

/-- **Membership in the span of a lattice basis.** For a periodic packing in $\mathbb{R}^d$ with
lattice of periods $\Lambda$, a $\mathbb{Z}$-basis $(b_i)_{i \in \iota}$ of $\Lambda$ and
$v \in \mathbb{R}^d$, $v$ lies in the $\mathbb{Z}$-span of the vectors $b_i$ if and only if
$v \in \Lambda$. -/
public theorem PeriodicPacking.mem_span_ofZLatticeBasis_iff (S : PeriodicPacking d) {ι : Type*}
    (b : Basis ι ℤ S.lattice) (v) :
    v ∈ Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ _)) ↔ v ∈ S.lattice :=
  SetLike.ext_iff.mp (S.span_ofZLatticeBasis_eq b) v

/-- **Scaling a periodic packing.** For a periodic packing with set of centers $C$, separation $s$
and lattice of periods $\Lambda$, and for $c > 0$, the periodic packing with set of centers
$cC = \{c x : x \in C\}$, separation $c s$ and lattice of periods $c \Lambda$. -/
@[expose] public def PeriodicPacking.scale (S : PeriodicPacking d) {c : ℝ} (hc : 0 < c) :
    PeriodicPacking d := {
  S.toEuclideanPacking.scale hc with
  lattice := c • S.lattice
  lattice_action := fun x y hx hy ↦ by
    simp_all only [EuclideanPacking.scale, Set.mem_smul_set]
    obtain ⟨x, hx, rfl⟩ := hx; obtain ⟨y, hy, rfl⟩ := hy
    exact ⟨x + y, S.lattice_action hx hy, smul_add ..⟩
  lattice_discrete := by
    have hd := S.lattice_discrete
    rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_singleton_iff] at hd ⊢
    obtain ⟨ε, hε, hε'⟩ := hd; refine ⟨c * ε, mul_pos hc hε, ?_⟩
    rintro ⟨y, hy⟩ hy'
    obtain ⟨z, hz, rfl⟩ := hy
    have hz' : dist (⟨z, hz⟩ : S.lattice) 0 < ε := by
      rw [Subtype.dist_eq] at hy' ⊢
      simp only [Submodule.coe_zero, dist_zero_right] at hy' ⊢
      simp only [DistribSMul.toLinearMap_apply] at hy'
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_lt_mul_iff_right₀ hc] at hy'
    have := hε' ⟨z, hz⟩ hz'
    rw [Submodule.mk_eq_zero] at this
    simp [this]
  lattice_isZLattice := by
    use ?_; rw [← S.lattice_isZLattice.span_top]
    ext v; simp_rw [Submodule.mem_span]; refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
    · simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using
        Submodule.smul_mem_pointwise_smul _ c⁻¹ _ (Submodule.smul_mem (c • p) c (h _ <| by
          rw [Submodule.coe_pointwise_smul]; exact Set.smul_set_mono hp))
    · simpa [smul_smul, mul_inv_cancel₀ hc.ne'] using
        Submodule.smul_mem_pointwise_smul _ c _ (Submodule.smul_mem (c⁻¹ • p) c⁻¹ (h _ <| by
          rw [Submodule.coe_pointwise_smul] at *
          simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using Set.smul_set_mono (a := c⁻¹) hp))
}

/-- **Periodic sphere-packing constant.** For $d \in \mathbb{N}$, the supremum in $[0, \infty]$ of
the upper densities of all periodic packings in $\mathbb{R}^d$. -/
@[expose] public def periodicPackingDensity (d : ℕ) : ℝ≥0∞ :=
  ⨆ S : PeriodicPacking d, S.upperDensity

/-! `enat_tsum_const` and `enat_tsum_set_const` are from mathlib4 PR #23503 by Peter Nelson. -/

section ENatHelpers

open Function Set

private theorem enat_tsum_const {α : Type*} (c : ENat) :
    ∑' (_ : α), c = ENat.card α * c := by
  obtain rfl | hc := eq_or_ne c 0
  · simp
  obtain hfin | hinf := fintypeOrInfinite α
  · simp [tsum_fintype]
  simp only [ENat.card_eq_top_of_infinite]
  refine HasSum.tsum_eq (by
    change Filter.Tendsto _ _ _
    simp only [Finset.sum_const, nsmul_eq_mul, ne_eq, hc, not_false_eq_true, ENat.top_mul]
    refine (ENat.tendsto_nhds_top_iff_natCast_lt.2 fun n => ?_)
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq α (n + 1)
    filter_upwards [Filter.eventually_ge_atTop s] with t ht
    exact lt_of_lt_of_le (lt_of_lt_of_le
      (by simp only [Nat.cast_lt, hs, Nat.lt_succ_self n] : (n : ℕ∞) < s.card)
      (by simpa using Finset.card_le_card ht))
      (le_mul_of_one_le_right' (Order.one_le_iff_ne_zero.2 hc)))

private theorem enat_tsum_set_const {α : Type*} (s : Set α) (c : ENat) :
    ∑' (_ : s), c = s.encard * c := by rw [enat_tsum_const, Set.encard]

/-- `encard` is additive on pairwise disjoint unions. -/
private theorem encard_iUnion_of_pairwiseDisjoint {ι α : Type*} {s : ι → Set α}
    (hs : Set.PairwiseDisjoint Set.univ s) : (⋃ i, s i).encard = ∑' i, (s i).encard := by
  simpa [enat_tsum_set_const, mul_one] using tsum_iUnion (f := fun _ : α => (1 : ℕ∞)) hs

end ENatHelpers

open scoped ENNReal
open EuclideanSpace MeasureTheory Metric ZSpan Bornology Module

section ZLattice_helpers

variable {E ι K : Type*} [NormedField K] [LinearOrder K] [IsStrictOrderedRing K]
  [NormedAddCommGroup E] [NormedSpace K E] (b : Module.Basis ι K E) [FloorRing K] [Fintype ι]

/-- A point is in the fundamental domain iff its `floor` vector is zero. -/
private theorem floor_eq_zero_iff_mem (v : E) : v ∈ fundamentalDomain b ↔ floor b v = 0 := by
  simp_rw [mem_fundamentalDomain, ← Int.floor_eq_zero_iff]
  constructor <;> intro h
  · simp [floor, h]
  · intro i
    exact_mod_cast (by simpa [h] using (repr_floor_apply b v i).symm)

end ZLattice_helpers

section aux_lemmas

variable {d : ℕ} (S : PeriodicPacking d) (D : Set (EuclideanSpace ℝ (Fin d)))

private theorem finite_of_bounded_iUnion_of_volume_lower_bound
    {ι τ : Type*} {s : Set ι} {f : ι → Set (EuclideanSpace ℝ τ)} {c : ℝ≥0∞} (hc : 0 < c)
    [Fintype τ] [NullSingletonClass (volume : Measure (EuclideanSpace ℝ τ))]
    (h_measurable : ∀ x ∈ s, MeasurableSet (f x))
    (h_bounded : IsBounded (⋃ x ∈ s, f x))
    (h_volume : ∀ x ∈ s, c ≤ volume (f x))
    (h_disjoint : s.PairwiseDisjoint f) :
    s.Finite := by
  classical
  let As : ι → Set (EuclideanSpace ℝ τ) := fun i ↦ if i ∈ s then f i else ∅
  have As_disj : Pairwise fun i j ↦ Disjoint (As i) (As j) := fun i j hij ↦ by
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · simpa [As, hi, hj] using h_disjoint hi hj hij
    all_goals simp [As, hi, hj]
  obtain ⟨L, hL⟩ := (h_bounded.subset (Set.iUnion_subset fun i x hi ↦ by
    by_cases hs : i ∈ s <;> [exact Set.mem_iUnion₂.2 ⟨i, hs, by simpa [As, hs] using hi⟩;
      simp [As, hs] at hi] : (⋃ i, As i) ⊆ _)).subset_ball 0
  exact (Measure.finite_const_le_meas_of_disjoint_iUnion (μ := volume) hc
    (fun i ↦ by by_cases hi : i ∈ s <;> [simpa [As, hi] using h_measurable i hi; simp [As, hi]])
    As_disj (ne_top_of_le_ne_top measure_ball_lt_top.ne (volume.mono hL))).subset fun i hi ↦ by
    simpa [As, hi] using h_volume i hi

/-- **Finitely many centers in a bounded set.** For $d > 0$, a periodic packing in $\mathbb{R}^d$
with set of centers $C$ and a bounded set $D \subseteq \mathbb{R}^d$, the set $C \cap D$ is finite.
-/
public lemma finite_centers_inter_of_isBounded (hD_isBounded : IsBounded D) (hd : 0 < d) :
    Finite ↑(S.centers ∩ D) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  obtain ⟨L, hL⟩ := isBounded_iff_forall_norm_le.1 hD_isBounded
  have hbounded : IsBounded (⋃ x ∈ S.centers ∩ D, ball x (S.separation / 2)) :=
    isBounded_iff_forall_norm_le.2 ⟨L + S.separation / 2, fun x hx ↦
      let ⟨y, hy, hx⟩ := Set.mem_iUnion₂.1 hx
      (norm_le_norm_add_norm_sub' x y).trans (add_le_add (hL y hy.2)
        (by simpa [mem_ball, dist_eq_norm] using hx.le))⟩
  refine Set.finite_coe_iff.2 <| finite_of_bounded_iUnion_of_volume_lower_bound
      (c := volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2)))
      (by simpa using Metric.measure_ball_pos volume _ (by linarith [S.separation_pos]))
      (fun _ _ => measurableSet_ball) hbounded
      (fun _ _ => by simp [Measure.addHaar_ball_center])
      fun _ hx _ hy hxy ↦ ball_disjoint_ball <| by
        simpa [add_halves] using S.separated hx.1 hy.1 hxy

end aux_lemmas

section Pointwise

open scoped Pointwise

variable {d : ℕ}

/-- Let $\Lambda$ be a $\mathbb{Z}$-submodule of $\mathbb{R}^d$ and $D \subseteq \mathbb{R}^d$ a set
such that for every $x \in \mathbb{R}^d$ there is exactly one $g \in \Lambda$ with $g + x \in D$.
Then for all distinct $g, h \in \Lambda$ the translates $g + D$ and $h + D$ are disjoint. -/
public lemma disjoint_vadd_of_unique_covers {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_unique_covers : ∀ x, ∃! g : Λ, g +ᵥ x ∈ D)
    {g h : Λ} (hgh : g ≠ h) : Disjoint (g +ᵥ D) (h +ᵥ D) := by
  refine Set.disjoint_left.2 fun x hxg hxh ↦ hgh <| neg_injective <|
    (hD_unique_covers x).unique ?_ ?_
  · obtain ⟨y, hy, rfl⟩ := hxg
    change (-g : ↥Λ).val + (↑g + y) ∈ D
    simpa using hy
  · obtain ⟨y, hy, rfl⟩ := hxh
    change (-h : ↥Λ).val + (↑h + y) ∈ D
    simpa using hy

variable (S : PeriodicPacking d)

noncomputable def PeriodicPacking.addActionOrbitRelEquiv
    (D : Set (EuclideanSpace ℝ (Fin d))) (hD_unique_covers : ∀ x, ∃! g : S.lattice, g +ᵥ x ∈ D) :
    Quotient S.addAction.orbitRel ≃ ↑(S.centers ∩ D) where
  toFun := Quotient.lift (fun s ↦ ⟨(Classical.choose (hD_unique_covers s.val)).val + s.val,
      S.lattice_action (Classical.choose (hD_unique_covers s.val)).prop s.prop,
      (Classical.choose_spec (hD_unique_covers s.val)).1⟩) <| by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ ⟨⟨y, hy⟩, hy'⟩
    obtain rfl : y + v = u := Subtype.ext_iff.mp hy'
    have hv' := (Classical.choose_spec (hD_unique_covers v)).2
    simp only [Subtype.forall] at hv'
    simp_rw [Subtype.forall, Submodule.vadd_def, vadd_eq_add, Subtype.mk.injEq, ← add_assoc]
    exact congrArg (· + _) <| Subtype.ext_iff.mp <| hv' _ (add_mem (SetLike.coe_mem _) hy) <| by
      simpa [Subtype.forall, Submodule.vadd_def, add_assoc] using
        (Classical.choose_spec (hD_unique_covers (y + v))).1
  invFun := fun x ↦ ⟦⟨x.1, Set.mem_of_mem_inter_left x.2⟩⟧
  left_inv := Quotient.ind fun _ ↦ Quotient.eq.2 <| by
    simp [AddAction.orbitRel_apply, AddAction.orbit, Set.mem_range, addAction_vadd]
  right_inv := fun ⟨x, hx⟩ ↦ by
    obtain ⟨g, _, hg'⟩ := hD_unique_covers x
    have hzero : (0 : ↥S.lattice) +ᵥ x ∈ D := by
      change (0 : EuclideanSpace ℝ (Fin d)) + x ∈ D
      simpa using Set.mem_of_mem_inter_right hx
    have h1 := hg' _ (Classical.choose_spec (hD_unique_covers x)).1
    have h2 := hg' 0 hzero
    refine Subtype.ext ?_
    change ((Classical.choose (hD_unique_covers x) : S.lattice) : EuclideanSpace ℝ (Fin d)) + x = x
    rw [h1, ← h2, ZeroMemClass.coe_zero, zero_add]

noncomputable def PeriodicPacking.addActionOrbitRelEquiv'
    {ι : Type*} [Finite ι] (b : Basis ι ℤ S.lattice) :
    Quotient S.addAction.orbitRel ≃ ↑(S.centers ∩ (fundamentalDomain (b.ofZLatticeBasis ℝ _))) :=
  S.addActionOrbitRelEquiv _ fun x ↦
    let ⟨v, hv, hv'⟩ := exist_unique_vadd_mem_fundamentalDomain (b.ofZLatticeBasis ℝ _) x
    ⟨⟨v.val, (S.mem_span_ofZLatticeBasis_iff b _).1 v.prop⟩, by simpa [Submodule.vadd_def] using hv,
      fun s hs => by rw [← hv' ⟨s, (S.mem_span_ofZLatticeBasis_iff b _).2 s.prop⟩ hs]⟩

noncomputable def PeriodicPacking.addActionOrbitRelEquiv''
    {ι : Type*} [Finite ι] (b : Basis ι ℤ S.lattice) (v : EuclideanSpace ℝ (Fin d)) :
    Quotient S.addAction.orbitRel ≃
      ↑(S.centers ∩ (v +ᵥ fundamentalDomain (b.ofZLatticeBasis ℝ _))) := by
  letI : Fintype ι := Fintype.ofFinite ι
  set b' := b.ofZLatticeBasis ℝ _
  have hact (w u : EuclideanSpace ℝ (Fin d)) (hu : u ∈ S.centers) :
      u - floor b' w ∈ S.centers := by
    rw [sub_eq_neg_add]; exact S.lattice_action (Submodule.neg_mem _ <|
      (mem_span_ofZLatticeBasis_iff ..).mp <| Submodule.coe_mem _) hu
  refine (S.addActionOrbitRelEquiv' b).trans {
    toFun := fun u ↦ ⟨u.1 - floor b' (u.1 - v),
      Set.mem_inter (hact _ u.1 (Set.mem_of_mem_inter_left u.2)) (Set.mem_vadd_set.2
        ⟨fract b' (u.1 - v), fract_mem_fundamentalDomain _ _, by rw [fract, vadd_eq_add]; abel⟩)⟩
    invFun := fun u ↦ ⟨fract b' u.1, Set.mem_inter
      (by rw [fract]; exact hact _ u.1 (Set.mem_of_mem_inter_left u.2))
      (fract_mem_fundamentalDomain _ _)⟩
    left_inv := fun u ↦ by
      refine Subtype.ext ?_
      change fract b' (u.1 - floor b' (u.1 - v)) = u.1
      rw [sub_eq_add_neg, fract_add_ZSpan _ _ (neg_mem (Submodule.coe_mem _))]
      exact fract_eq_self.mpr (Set.mem_of_mem_inter_right u.2)
    right_inv := fun u ↦ by
      have hu_fd : u.1 - v ∈ fundamentalDomain b' := by
        have h := Set.mem_of_mem_inter_right u.2
        rwa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at h
      refine Subtype.ext ?_
      change fract b' u.1 - floor b' (fract b' u.1 - v) = u.1
      rw [← EmbeddingLike.apply_eq_iff_eq b'.repr, map_sub]
      ext i
      calc _ = b'.repr (fract b' u.1) i - b'.repr (floor b' (u.1 - floor b' u.1 - v)) i := rfl
        _ = b'.repr u.1 i - ⌊b'.repr u.1 i⌋ - (⌊b'.repr (u.1 - v) i⌋ - ⌊b'.repr u.1 i⌋) := by
          rw [show u.1 - floor b' u.1 - v = u.1 - v - floor b' u.1 by abel]; simp
        _ = b'.repr u.1 i := by
          rw [show b'.repr u.1 i - ⌊b'.repr u.1 i⌋ - (⌊b'.repr (u.1 - v) i⌋ - ⌊b'.repr u.1 i⌋) =
            b'.repr u.1 i - ⌊b'.repr (u.1 - v) i⌋ by abel_nf, sub_eq_self, ← repr_floor_apply,
            (floor_eq_zero_iff_mem ..).mp hu_fd]
          simp }

/-- **Finitely many orbits.** For a periodic packing with set of centers $C$ and lattice of periods
$\Lambda$, the translation action of $\Lambda$ on $C$ has finitely many orbits. -/
public noncomputable instance PeriodicPacking.finiteOrbitRelQuotient :
    Finite (Quotient S.addAction.orbitRel) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Quotient.finite _
  let b : Basis _ ℤ S.lattice := (ZLattice.module_free ℝ S.lattice).chooseBasis
  have := finite_centers_inter_of_isBounded S _ (ZSpan.fundamentalDomain_isBounded
    (b.ofZLatticeBasis ℝ _)) hd
  exact .of_equiv _ (S.addActionOrbitRelEquiv' b).symm

open Finset Set
variable (D : Set (EuclideanSpace ℝ (Fin d)))

/-- **Number of orbit representatives.** For a periodic packing with set of centers $C$ and lattice
of periods $\Lambda$, the number of orbits of the translation action of $\Lambda$ on $C$, a natural
number since there are finitely many (`PeriodicPacking.finiteOrbitRelQuotient`). -/
@[expose] public noncomputable def PeriodicPacking.numReps : ℕ :=
  Nat.card (Quotient S.addAction.orbitRel)

/-- **Lattice packings have one orbit.** If the set of centers of a periodic packing equals its
lattice of periods $\Lambda$, then the number `numReps` of orbits of $\Lambda$ on the centers is
$1$. -/
public theorem PeriodicPacking.numReps_eq_one (hS : S.centers = S.lattice) :
    S.numReps = 1 :=
  haveI : Subsingleton (Quotient S.addAction.orbitRel) :=
    (AddAction.pretransitive_iff_subsingleton_quotient _ _).mp ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦
      ⟨⟨y - x, by rw [hS] at hx hy; exact sub_mem hy hx⟩, by simp [addAction_vadd]⟩⟩
  Nat.card_eq_one_iff_exists.2 ⟨⟦(⟨0, by simp [hS]⟩ : S.centers)⟧, (Subsingleton.elim · _)⟩

/-- **Centers in a fundamental domain.** Let $d > 0$, let $P$ be a periodic packing in
$\mathbb{R}^d$ with set of centers $C$ and lattice of periods $\Lambda$, and let
$D \subseteq \mathbb{R}^d$ be a bounded set such that for every $x \in \mathbb{R}^d$ there is
exactly one $g \in \Lambda$ with $g + x \in D$. Then the finite set $C \cap D$ has `numReps`
elements, the number of orbits of $\Lambda$ on $C$. -/
public theorem PeriodicPacking.card_centers_inter_isFundamentalDomain
    (hD_isBounded : IsBounded D) (hD_unique_covers : ∀ x, ∃! g : S.lattice, g +ᵥ x ∈ D)
    (hd : 0 < d) :
    haveI := @Fintype.ofFinite _ <| finite_centers_inter_of_isBounded S D hD_isBounded hd
    (S.centers ∩ D).toFinset.card = S.numReps := by
  let := @Fintype.ofFinite _ <| finite_centers_inter_of_isBounded S D hD_isBounded hd
  rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (S.addActionOrbitRelEquiv D hD_unique_covers).symm

/-- **Centers in a fundamental domain, as a cardinal.** Let $d > 0$, let $P$ be a periodic packing
in $\mathbb{R}^d$ with set of centers $C$ and lattice of periods $\Lambda$, and let
$D \subseteq \mathbb{R}^d$ be a bounded set such that for every $x \in \mathbb{R}^d$ there is
exactly one $g \in \Lambda$ with $g + x \in D$. Then the cardinality of $C \cap D$ in
$\mathbb{N} \cup \{\infty\}$ is `numReps`, the number of orbits of $\Lambda$ on $C$. -/
public theorem PeriodicPacking.encard_centers_inter_isFundamentalDomain
    (hD_isBounded : IsBounded D) (hD_unique_covers : ∀ x, ∃! g : S.lattice, g +ᵥ x ∈ D)
    (hd : 0 < d) : (S.centers ∩ D).encard = S.numReps := by
  rw [← S.card_centers_inter_isFundamentalDomain D hD_isBounded hD_unique_covers hd]
  convert Set.encard_eq_coe_toFinset_card _

theorem PeriodicPacking.card_centers_inter_vadd_fundamentalDomain (hd : 0 < d)
    {ι : Type*} [Finite ι] (b : Basis ι ℤ S.lattice) (v : EuclideanSpace ℝ (Fin d)) :
    haveI := @Fintype.ofFinite _ <| finite_centers_inter_of_isBounded S _
      ((ZSpan.fundamentalDomain_isBounded (b.ofZLatticeBasis ℝ _)).vadd v) hd
    (S.centers ∩ (v +ᵥ fundamentalDomain (b.ofZLatticeBasis ℝ _))).toFinset.card = S.numReps := by
  let := @Fintype.ofFinite _ <| finite_centers_inter_of_isBounded S _
    ((ZSpan.fundamentalDomain_isBounded (b.ofZLatticeBasis ℝ _)).vadd v) hd
  rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (S.addActionOrbitRelEquiv'' b v).symm

theorem PeriodicPacking.encard_centers_inter_vadd_fundamentalDomain (hd : 0 < d)
    {ι : Type*} [Finite ι] (b : Basis ι ℤ S.lattice) (v : EuclideanSpace ℝ (Fin d)) :
    (S.centers ∩ (v +ᵥ fundamentalDomain (b.ofZLatticeBasis ℝ _))).encard = S.numReps := by
  rw [← S.card_centers_inter_vadd_fundamentalDomain hd b]; convert Set.encard_eq_coe_toFinset_card _

/-- For $d > 0$, a periodic packing in $\mathbb{R}^d$ with set of centers $C$ and a bounded set
$D \subseteq \mathbb{R}^d$, the `Fintype` structure on $C \cap D$ given by its finiteness
(`finite_centers_inter_of_isBounded`). -/
public noncomputable abbrev PeriodicPacking.fintypeCentersInter
    (S : PeriodicPacking d) (hd : 0 < d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_isBounded : IsBounded D) :
    Fintype ↑(S.centers ∩ D) := @Fintype.ofFinite _ <|
  finite_centers_inter_of_isBounded S D hD_isBounded hd

/-- **Number of centers in a bounded set.** For $d > 0$, a periodic packing in $\mathbb{R}^d$ with
set of centers $C$ and a bounded set $D \subseteq \mathbb{R}^d$, the number of elements of the
finite set $C \cap D$. -/
@[expose] public noncomputable def PeriodicPacking.numReps'
    (S : PeriodicPacking d) (hd : 0 < d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_isBounded : IsBounded D) : ℕ :=
  haveI := S.fintypeCentersInter hd hD_isBounded; Fintype.card ↑(S.centers ∩ D)

/-- **Counting orbits in a fundamental domain.** Let $d > 0$, let $P$ be a periodic packing in
$\mathbb{R}^d$ with lattice of periods $\Lambda$, and let $D \subseteq \mathbb{R}^d$ be a bounded
set such that for every $x \in \mathbb{R}^d$ there is exactly one $g \in \Lambda$ with
$g + x \in D$. Then the number `numReps` of orbits of $\Lambda$ on the centers equals the number
`numReps'` of centers in $D$. -/
public theorem PeriodicPacking.numReps_eq_numReps' (S : PeriodicPacking d) (hd : 0 < d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_isBounded : IsBounded D)
    (hD_unique_covers : ∀ x, ∃! g : S.lattice, g +ᵥ x ∈ D) :
    S.numReps = S.numReps' hd hD_isBounded := by
  simpa [PeriodicPacking.numReps', Set.toFinset_card] using
    (S.card_centers_inter_isFundamentalDomain (D := D) hD_isBounded hD_unique_covers hd).symm

private theorem disjoint_vadd_fundamentalDomain
    {ι : Type*} [Finite ι] (b : Basis ι ℤ S.lattice)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.lattice) (hy : y ∈ S.lattice) (hxy : x ≠ y) :
    Disjoint (x +ᵥ fundamentalDomain (b.ofZLatticeBasis ℝ _))
      (y +ᵥ fundamentalDomain (b.ofZLatticeBasis ℝ _)) := by
  simpa [Submodule.vadd_def] using disjoint_vadd_of_unique_covers
    (Λ := Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ _)))
    (D := fundamentalDomain (b.ofZLatticeBasis ℝ _))
    (fun u ↦ by simpa using exist_unique_vadd_mem_fundamentalDomain _ u)
    fun h ↦ hxy <| congrArg Subtype.val
      (h : (⟨x, by simpa [S.span_ofZLatticeBasis_eq] using hx⟩ :
          Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ _))) =
        ⟨y, by simpa [S.span_ofZLatticeBasis_eq] using hy⟩)

private lemma pairwiseDisjoint_centers_inter_vadd
    {ι : Type*} [Finite ι] (b : Basis ι ℤ S.lattice) {C : Set (EuclideanSpace ℝ (Fin d))} :
    Set.univ.PairwiseDisjoint fun i : (↑S.lattice ∩ C : Set _) ↦
      S.centers ∩ (i.val +ᵥ fundamentalDomain (b.ofZLatticeBasis ℝ _)) := fun ⟨_, hx⟩ _ ⟨_, hy⟩ _
  hxy ↦ Set.disjoint_left.2 fun _ hux huy ↦ Set.disjoint_left.1
    (disjoint_vadd_fundamentalDomain S b hx.1 hy.1 fun h ↦ hxy (Subtype.ext h)) hux.right huy.right

/-- Theorem 2.3, lower bound. -/
theorem PeriodicPacking.encard_centers_inter_ball_ge
    (hd : 0 < d) {ι : Type*} [Finite ι] (b : Basis ι ℤ S.lattice)
    {L : ℝ} (hL : ∀ x ∈ fundamentalDomain (b.ofZLatticeBasis ℝ _), ‖x‖ ≤ L) (R : ℝ) :
    (↑S.centers ∩ ball 0 R).encard ≥
      S.numReps • (↑S.lattice ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (R - L)).encard := by
  have henc := Set.encard_mono <| Set.inter_subset_inter_right S.centers
    (show ⋃ x ∈ ↑S.lattice ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (R - L),
        x +ᵥ (fundamentalDomain (b.ofZLatticeBasis ℝ _) : Set (EuclideanSpace ℝ (Fin d)))
          ⊆ ball 0 R from fun x hx => by
      obtain ⟨y, ⟨_, hy⟩, z, hz, rfl⟩ := by simpa using hx
      simp only [mem_ball, dist_zero_right, vadd_eq_add] at hy ⊢
      linarith [norm_add_le y z, hL z hz])
  simp_rw [Set.biUnion_eq_iUnion, Set.inter_iUnion,
    encard_iUnion_of_pairwiseDisjoint (pairwiseDisjoint_centers_inter_vadd S b),
    S.encard_centers_inter_vadd_fundamentalDomain hd] at henc
  simpa [nsmul_eq_mul, enat_tsum_set_const, mul_comm] using henc.ge

/-- Theorem 2.3, upper bound. -/
theorem PeriodicPacking.encard_centers_inter_ball_le
    (hd : 0 < d) {ι : Type*} [Finite ι] (b : Basis ι ℤ S.lattice)
    {L : ℝ} (hL : ∀ x ∈ fundamentalDomain (b.ofZLatticeBasis ℝ _), ‖x‖ ≤ L) (R : ℝ) :
    (↑S.centers ∩ ball 0 R).encard
      ≤ S.numReps • (↑S.lattice ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (R + L)).encard := by
  let : Fintype ι := Fintype.ofFinite ι
  have henc := Set.encard_mono <| Set.inter_subset_inter_right S.centers
    (fun x hx ↦ Set.mem_iUnion₂.2 ⟨floor (b.ofZLatticeBasis ℝ _) x,
      ⟨(S.mem_span_ofZLatticeBasis_iff b _).mp (Submodule.coe_mem _),
        mem_ball_zero_iff.2 <| ((show ‖floor (b.ofZLatticeBasis ℝ _) x‖ =
              ‖x - fract (b.ofZLatticeBasis ℝ _) x‖ by simp [fract]).le.trans
            (norm_sub_le _ _)).trans_lt (add_lt_add_of_lt_of_le (mem_ball_zero_iff.1 hx)
              (hL _ (fract_mem_fundamentalDomain _ _)))⟩,
      by simpa [Set.mem_vadd_set_iff_neg_vadd_mem, neg_add_eq_sub] using
        fract_mem_fundamentalDomain (b.ofZLatticeBasis ℝ _) x⟩ :
      ball 0 R ⊆ ⋃ x ∈ ↑S.lattice ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (R + L),
        x +ᵥ (fundamentalDomain (b.ofZLatticeBasis ℝ _) : Set (EuclideanSpace ℝ (Fin d))))
  simp_rw [Set.biUnion_eq_iUnion, Set.inter_iUnion,
    encard_iUnion_of_pairwiseDisjoint (pairwiseDisjoint_centers_inter_vadd S b),
    S.encard_centers_inter_vadd_fundamentalDomain hd] at henc
  simpa [nsmul_eq_mul, enat_tsum_set_const, mul_comm] using henc

end Pointwise

section DensityFormula

/-- Cancel a common numerator in a ratio of `ENNReal` divisions.
If `a` is nonzero and finite, and `c` is finite, then `(a / b) / (a / c) = c / b`. -/
private theorem ennreal_div_div_div_cancel_left {a b c : ENNReal} (ha : a ≠ 0) (ha' : a ≠ ⊤)
    (hc : c ≠ ⊤) : (a / b) / (a / c) = c / b := by
  by_cases hb : b = 0
  · subst hb
    rcases eq_or_ne c 0 with rfl | hc0
    · simp [ENNReal.div_zero ha]
    · rw [ENNReal.div_zero ha, ENNReal.div_zero hc0,
        ENNReal.top_div_of_ne_top (ENNReal.div_ne_top ha' hc0)]
  · rw [← ENNReal.toReal_eq_toReal_iff', ENNReal.toReal_div, ENNReal.toReal_div,
      ENNReal.toReal_div, ENNReal.toReal_div]
    · rw [div_div_div_cancel_left₀]
      rw [ne_eq, ENNReal.toReal_eq_zero_iff, not_or]; tauto
    · simp [*, ne_eq, ENNReal.div_eq_top]
    · simp [*, ne_eq, ENNReal.div_eq_top]

section DensityBounds

open scoped Pointwise
variable {d : ℕ} (S : PeriodicPacking d) {ι : Type*} [Finite ι]
  (D : Set (EuclideanSpace ℝ (Fin d))) {L : ℝ} (R : ℝ)

theorem isAddFundamentalDomain_of_unique_covers
    (hD_unique_covers : ∀ x, ∃! g : S.lattice, g +ᵥ x ∈ D)
    (hD_measurable : MeasurableSet D) : IsAddFundamentalDomain S.lattice D :=
  .mk' (μ := volume) hD_measurable.nullMeasurableSet hD_unique_covers

/-- Let $E$ be an additive commutative group with a $\mathbb{Z}$-module structure and a measurable
structure in which addition is measurable, and let $\mu$ be a left-invariant measure on $E$. Then
$\mu$ is invariant under translation by every $\mathbb{Z}$-submodule $s$ of $E$:
$\mu(\{x : g + x \in A\}) = \mu(A)$ for every $g \in s$ and every measurable $A \subseteq E$. -/
public instance instVAddInvariantMeasureSubmodule (E : Type*) [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd E] [Module ℤ E] (μ : Measure E) [μ.IsAddLeftInvariant] (s : Submodule ℤ E) :
    VAddInvariantMeasure s E μ :=
  inferInstanceAs (VAddInvariantMeasure s.toAddSubgroup E μ)

private lemma measure_biUnion_lattice_inter_ball_vadd
    (hD_unique_covers : ∀ x, ∃! g : S.lattice, g +ᵥ x ∈ D) (hD_measurable : MeasurableSet D) :
    volume (⋃ x ∈ ↑S.lattice ∩ ball (0 : EuclideanSpace ℝ (Fin d)) R, (x +ᵥ D)) =
      (↑S.lattice ∩ ball (0 : EuclideanSpace ℝ (Fin d)) R).encard * volume D := by
  have : Countable ↑(↑S.lattice ∩ ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
    Set.Countable.mono Set.inter_subset_left (inferInstance : Countable ↑S.lattice)
  rw [Set.biUnion_eq_iUnion, measure_iUnion]
  · rw [tsum_congr fun i ↦ measure_vadd .., ENNReal.tsum_set_const]
  · exact fun i j hij => by
      simpa [Submodule.vadd_def] using
        disjoint_vadd_of_unique_covers (d := d) (Λ := S.lattice) (D := D)
        hD_unique_covers (fun h => hij <|
          Subtype.ext <| congrArg (fun u : S.lattice => (u : EuclideanSpace ℝ (Fin d))) h :
          (⟨i.1, i.2.1⟩ : S.lattice) ≠ ⟨j.1, j.2.1⟩)
  · exact fun i => hD_measurable.const_vadd i.1

variable (b : Basis ι ℤ S.lattice)

private lemma fundamentalDomain_unique_covers (x : EuclideanSpace ℝ (Fin d)) :
    ∃! g : S.lattice, g +ᵥ x ∈ fundamentalDomain (b.ofZLatticeBasis ℝ _) :=
  let ⟨⟨v, hv⟩, hvD, hvuniq⟩ := exist_unique_vadd_mem_fundamentalDomain (b.ofZLatticeBasis ℝ _) x
  ⟨⟨v, by simpa [S.span_ofZLatticeBasis_eq] using hv⟩, hvD, fun ⟨y, hy⟩ hyD => Subtype.ext <| by
    simpa using
      congrArg Subtype.val (hvuniq ⟨y, by simpa [S.span_ofZLatticeBasis_eq] using hy⟩ hyD)⟩

/-- Theorem 2.2 lower bound, in terms of fundamental domain of Z-lattice. -/
theorem PeriodicPacking.encard_lattice_inter_ball_ge
    (hL : ∀ x ∈ fundamentalDomain (b.ofZLatticeBasis ℝ _), ‖x‖ ≤ L) (hd : 0 < d) :
    (↑S.lattice ∩ ball (0 : EuclideanSpace ℝ (Fin d)) R).encard
      ≥ volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R - L))
        / volume (fundamentalDomain (b.ofZLatticeBasis ℝ _)) := by
  have ⟨_⟩ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  set D : Set (EuclideanSpace ℝ (Fin d)) := fundamentalDomain (b.ofZLatticeBasis ℝ _)
  have hD_unique_covers := fundamentalDomain_unique_covers S b
  have hD_measurable : MeasurableSet D := fundamentalDomain_measurableSet _
  have hμ_ne : volume D ≠ 0 := by
    have h : IsAddFundamentalDomain S.lattice.toAddSubgroup D volume :=
      isAddFundamentalDomain_of_unique_covers S D hD_unique_covers hD_measurable
    have : Countable S.lattice.toAddSubgroup := inferInstanceAs (Countable S.lattice)
    exact h.measure_ne_zero (NeZero.ne volume)
  rw [ge_iff_le, ENNReal.div_le_iff hμ_ne
    (Bornology.IsBounded.measure_lt_top (isBounded_iff_forall_norm_le.mpr ⟨L, hL⟩)).ne,
    ← measure_biUnion_lattice_inter_ball_vadd S D R hD_unique_covers hD_measurable]
  refine volume.mono fun x hx => ?_
  obtain ⟨g, hg, -⟩ := hD_unique_covers x
  simp_rw [Set.mem_iUnion, exists_prop, Set.mem_inter_iff]
  refine ⟨-g.val, ⟨⟨by simp, ?_⟩, Set.mem_vadd_set_iff_neg_vadd_mem.2
    (by simpa only [neg_neg, Submodule.vadd_def, vadd_eq_add] using hg)⟩⟩
  simpa [mem_ball_zero_iff, norm_neg] using lt_of_le_of_lt
    (by simpa [sub_eq_add_neg, add_assoc] using norm_sub_le (a := g.val + x) (b := x) :
      ‖g.val‖ ≤ ‖g.val + x‖ + ‖x‖) (by
    linarith [hL _ (by simpa only [Submodule.vadd_def, vadd_eq_add] using hg : g.val + x ∈ D),
      mem_ball_zero_iff.mp hx])

/-- Theorem 2.2 upper bound, in terms of fundamental domain of Z-lattice. -/
theorem PeriodicPacking.encard_lattice_inter_ball_le
    (hL : ∀ x ∈ fundamentalDomain (b.ofZLatticeBasis ℝ _), ‖x‖ ≤ L) (hd : 0 < d) :
    (↑S.lattice ∩ ball (0 : EuclideanSpace ℝ (Fin d)) R).encard
      ≤ volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + L))
        / volume (fundamentalDomain (b.ofZLatticeBasis ℝ _)) := by
  have ⟨_⟩ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  set D : Set (EuclideanSpace ℝ (Fin d)) := fundamentalDomain (b.ofZLatticeBasis ℝ _)
  have hD_unique_covers := fundamentalDomain_unique_covers S b
  have hD_measurable : MeasurableSet D := fundamentalDomain_measurableSet _
  have hμ_ne : volume D ≠ 0 := by
    have h : IsAddFundamentalDomain S.lattice.toAddSubgroup D volume :=
      isAddFundamentalDomain_of_unique_covers S D hD_unique_covers hD_measurable
    have : Countable S.lattice.toAddSubgroup := inferInstanceAs (Countable S.lattice)
    exact h.measure_ne_zero (NeZero.ne volume)
  rw [ENNReal.le_div_iff_mul_le (.inl hμ_ne) (.inl <| (Bornology.IsBounded.measure_lt_top
      (isBounded_iff_forall_norm_le.mpr ⟨L, hL⟩)).ne),
    ← measure_biUnion_lattice_inter_ball_vadd S D R hD_unique_covers hD_measurable]
  refine volume.mono fun x hx => ?_
  simp_rw [Set.mem_iUnion, exists_prop, Set.mem_inter_iff, mem_ball_zero_iff] at hx ⊢
  obtain ⟨i, ⟨-, hi_ball⟩, hi_mem⟩ := hx
  exact lt_of_le_of_lt ((show ‖x‖ = ‖i + (-i + x)‖ by congr; abel).le.trans (norm_add_le _ _))
    (add_lt_add_of_lt_of_le hi_ball (hL _ (Set.mem_vadd_set_iff_neg_vadd_mem.mp hi_mem)))

section finiteDensity_limit

variable {d : ℕ} {S : PeriodicPacking d}
  {ι : Type*} [Finite ι] (b : Basis ι ℤ S.lattice) {L : ℝ} (R : ℝ)

/-- Upper bound for `S.densityAtRadius R` in terms of a fundamental domain. -/
theorem densityAtRadius_le_of_fundamentalDomain
    (hL : ∀ x ∈ fundamentalDomain (b.ofZLatticeBasis ℝ _), ‖x‖ ≤ L) (hd : 0 < d) :
    S.densityAtRadius R ≤
      S.numReps
        * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2))
          / volume (fundamentalDomain (b.ofZLatticeBasis ℝ _))
            * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + S.separation / 2 + L * 2))
              / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)) := calc
  _ ≤ (S.centers ∩ ball 0 (R + S.separation / 2)).encard
      * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2))
        / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
    S.densityAtRadius_le R
  _ ≤ S.numReps
        • (↑S.lattice ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (R + S.separation / 2 + L)).encard
          * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2))
            / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
    gcongr; simpa using ENat.toENNReal_le.mpr (S.encard_centers_inter_ball_le hd b hL _)
  _ ≤ S.numReps
        * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + S.separation / 2 + L + L))
          / volume (fundamentalDomain (b.ofZLatticeBasis ℝ _)))
            * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2))
              / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
    rw [nsmul_eq_mul]; gcongr; exact S.encard_lattice_inter_ball_le _ b hL hd
  _ = S.numReps
        * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2))
          / volume (fundamentalDomain (b.ofZLatticeBasis ℝ _))
            * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + S.separation / 2 + L * 2))
              / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)) := by
    rw [← mul_div_assoc, ← mul_div_assoc, mul_two, ← add_assoc, ← ENNReal.mul_div_right_comm,
      ← ENNReal.mul_div_right_comm, mul_assoc, mul_assoc, mul_comm (volume _) (volume _)]

/-- Lower bound for `S.densityAtRadius R` in terms of a fundamental domain. -/
theorem densityAtRadius_ge_of_fundamentalDomain
    (hL : ∀ x ∈ fundamentalDomain (b.ofZLatticeBasis ℝ _), ‖x‖ ≤ L) (hd : 0 < d) :
    S.densityAtRadius R ≥
      S.numReps
        * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2))
          / volume (fundamentalDomain (b.ofZLatticeBasis ℝ _))
            * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R - S.separation / 2 - L * 2))
              / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)) := calc
  _ ≥ (S.centers ∩ ball 0 (R - S.separation / 2)).encard
      * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2))
        / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
    S.le_densityAtRadius R
  _ ≥ S.numReps
        • (↑S.lattice ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (R - S.separation / 2 - L)).encard
          * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2))
            / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
    gcongr; simpa using ENat.toENNReal_le.mpr (S.encard_centers_inter_ball_ge hd b hL _)
  _ ≥ S.numReps
        * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R - S.separation / 2 - L - L))
          / volume (fundamentalDomain (b.ofZLatticeBasis ℝ _)))
            * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2))
              / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
    rw [nsmul_eq_mul]; gcongr; exact S.encard_lattice_inter_ball_ge _ b hL hd
  _ = S.numReps
        * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2))
          / volume (fundamentalDomain (b.ofZLatticeBasis ℝ _))
            * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R - S.separation / 2 - L * 2))
              / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)) := by
    rw [← mul_div_assoc, ← mul_div_assoc, mul_two, ← sub_sub, ← ENNReal.mul_div_right_comm,
      ← ENNReal.mul_div_right_comm, mul_assoc, mul_assoc, mul_comm (volume _) (volume _)]

open Filter Topology

section VolumeBallRatio

open ENNReal

/-- For $d > 0$ and real $C \ge 0$,
$\operatorname{vol}(B(0, R)) / \operatorname{vol}(B(0, R + C)) \to 1$ in $[0, \infty]$ as
$R \to \infty$, where $B(0, r)$ is the open ball of radius $r$ about the origin of $\mathbb{R}^d$
and $\operatorname{vol}$ is Lebesgue measure. -/
public theorem volume_ball_ratio_tendsto_nhds_one {C : ℝ} (hd : 0 < d) (hC : 0 ≤ C) :
    Tendsto (fun R ↦ volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)
      / volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + C))) atTop (𝓝 1) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rcases le_iff_eq_or_lt.mp hC with (rfl | hC)
  · exact Tendsto.congr' (f₁ := 1) (eventually_atTop.mpr ⟨1, fun b hb => by
      simp [add_zero, ENNReal.div_self (Metric.measure_ball_pos volume _
        (by linarith)).ne.symm (MeasureTheory.measure_ball_lt_top (μ := volume)).ne]⟩)
      tendsto_const_nhds
  have hfmt (R : ℝ) (hR : 0 ≤ R) : volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)
      / volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + C))
        = ENNReal.ofReal (R ^ d / (R + C) ^ d) := by
    rw [volume_ball, volume_ball, Fintype.card_fin, ← ENNReal.ofReal_pow, ← ENNReal.ofReal_mul,
      ← ENNReal.ofReal_pow, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_div_of_pos,
      mul_div_mul_right] <;> positivity
  rw [ENNReal.tendsto_atTop (by decide)]
  intro ε hε
  obtain ⟨k, _, hk₂⟩ : ∃ k : ℝ, k ≥ 0 ∧ ∀ k' ≥ k,
      ENNReal.ofReal ((k' / (k' + 1)) ^ d) ∈ Set.Icc (1 - ε) (1 + ε) := by
    obtain ⟨k, hk⟩ := (ENNReal.tendsto_atTop (by simp)).mp
      (Tendsto.ennrpow_const (d : ℝ) <| tendsto_ofReal <| Tendsto.const_sub 1 <|
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_id) :
        Filter.Tendsto (fun k => (ENNReal.ofReal (1 - (k + 1)⁻¹) ^ (d : ℝ))) atTop
          (𝓝 (ENNReal.ofReal (1 - 0) ^ (d : ℝ)))) ε hε
    refine ⟨max 0 k, by simp, fun k' hk' => ?_⟩
    obtain ⟨_, hk₁⟩ := max_le_iff.mp hk'
    have := hk k' hk₁
    simpa using show
        ENNReal.ofReal ((k' / (k' + 1)) ^ (d : ℝ)) ∈ Set.Icc (1 - ε) (1 + ε) by
      rwa [sub_zero, ofReal_one, one_rpow, ← one_div, one_sub_div, add_sub_cancel_right,
        ENNReal.ofReal_rpow_of_nonneg] at this <;> positivity
  refine ⟨k * C, fun n hn => ?_⟩
  rw [hfmt _ ((by positivity : 0 ≤ k * C).trans hn)]
  convert hk₂ (n / C) ((le_div_iff₀ hC).mpr hn)
  rw [div_add_one, div_div_div_cancel_right₀, div_pow] <;> positivity

/-- For $d > 0$ and real $C, C' \ge 0$,
$\operatorname{vol}(B(0, R + C)) / \operatorname{vol}(B(0, R + C')) \to 1$ in $[0, \infty]$ as
$R \to \infty$, where $B(0, r)$ is the open ball of radius $r$ about the origin of $\mathbb{R}^d$
and $\operatorname{vol}$ is Lebesgue measure. -/
public theorem volume_ball_ratio_tendsto_nhds_one'
    {d : ℕ} {C C' : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (hC' : 0 ≤ C') :
      Tendsto (fun R ↦ volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + C))
        / volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + C'))) atTop (𝓝 1) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  refine Tendsto.congr' (f₁ := fun R ↦
    volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)
      / volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + C'))
        / (volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)
          / volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + C))))
    (eventually_atTop.mpr ⟨1, fun R hR => ennreal_div_div_div_cancel_left
      (Metric.measure_ball_pos volume _ (lt_of_lt_of_le zero_lt_one hR)).ne.symm
      measure_ball_lt_top.ne measure_ball_lt_top.ne⟩) ?_
  convert ENNReal.Tendsto.div (volume_ball_ratio_tendsto_nhds_one hd hC') ?_
    (volume_ball_ratio_tendsto_nhds_one hd hC) ?_ <;> simp

/-- Shifting the argument by a constant does not change convergence to `atTop`. -/
private theorem tendsto_atTop_iff_comp_add_const {β : Type*} {f : ℝ → β} (C : ℝ) (α : Filter β) :
    Tendsto f atTop α ↔ Tendsto (fun x ↦ f (x + C)) atTop α :=
  have hmap : Filter.map (fun x : ℝ => x + C) atTop = atTop := by
    simpa using Filter.map_add_atTop_eq (α := ℝ) (k := C)
  ⟨fun hf => tendsto_map'_iff.mp (by simpa [hmap]),
    fun hf => by simpa [hmap] using tendsto_map'_iff.mpr hf⟩

/-- For $d > 0$ and all real $C$ and $C'$,
$\operatorname{vol}(B(0, R + C)) / \operatorname{vol}(B(0, R + C')) \to 1$ in $[0, \infty]$ as
$R \to \infty$, where $B(0, r)$ is the open ball of radius $r$ about the origin of $\mathbb{R}^d$
and $\operatorname{vol}$ is Lebesgue measure. -/
public theorem volume_ball_ratio_tendsto_nhds_one'' {d : ℕ} {C C' : ℝ} (hd : 0 < d) :
    Tendsto (fun R ↦ volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + C))
      / volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + C'))) atTop (𝓝 1) := by
  refine (tendsto_atTop_iff_comp_add_const (f := fun R ↦
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + C)) /
        volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + C'))) (max (-C) (-C')) _).mpr ?_
  simpa [add_assoc] using volume_ball_ratio_tendsto_nhds_one' (d := d)
    (C := max (-C) (-C') + C) (C' := max (-C) (-C') + C') hd
    (by linarith [le_max_left (-C) (-C')]) (by linarith [le_max_right (-C) (-C')])

end VolumeBallRatio
end finiteDensity_limit
end DensityBounds

open scoped Pointwise Topology
open Filter

variable {d : ℕ}

section DensityEqFdDensity

variable
  {S : PeriodicPacking d}
  {ι : Type*} [Finite ι] (b : Basis ι ℤ S.lattice) {L : ℝ} (R : ℝ)

/-- **Density of a periodic packing.** Let $d > 0$, let $P$ be a periodic packing in $\mathbb{R}^d$
with separation $s$ and lattice of periods $\Lambda$, let $(b_i)_{i \in \iota}$ be a
$\mathbb{Z}$-basis of $\Lambda$ indexed by a finite type, and let
$F = \{\sum_i t_i b_i : t_i \in [0, 1)\}$ be its fundamental parallelepiped. If
$\lVert x \rVert \le L$ for every $x \in F$, then the upper density of $P$ is, in $[0, \infty]$,

$$
\frac{n \cdot \operatorname{vol}(B(0, s/2))}{\operatorname{vol}(F)},
$$

where $n$ (`numReps`) is the number of orbits of $\Lambda$ on the centers, $B(0, r)$ is the open
ball of radius $r$ about the origin and $\operatorname{vol}$ is Lebesgue measure. -/
public theorem PeriodicPacking.upperDensity_eq
    (hL : ∀ x ∈ fundamentalDomain (b.ofZLatticeBasis ℝ _), ‖x‖ ≤ L) (hd : 0 < d) :
    S.upperDensity
      = S.numReps * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2))
        / volume (fundamentalDomain (b.ofZLatticeBasis ℝ _)) := by
  refine limsSup_eq_of_le_nhds ?_
  have hmul_one : ∀ a : ENNReal, 𝓝 a = 𝓝 (a * 1) := fun _ => by rw [mul_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_
      (densityAtRadius_ge_of_fundamentalDomain b · hL hd)
      (densityAtRadius_le_of_fundamentalDomain b · hL hd) <;>
    rw [hmul_one] <;> refine ENNReal.Tendsto.const_mul ?_ (Or.inl one_ne_zero)
  · simp_rw [sub_sub, sub_eq_add_neg]
    convert volume_ball_ratio_tendsto_nhds_one'' hd (C := -(S.separation / 2 + L * 2))
    rw [add_zero]
  · simp_rw [add_assoc]
    convert volume_ball_ratio_tendsto_nhds_one'' hd (C := S.separation / 2 + L * 2)
    rw [add_zero]

end DensityEqFdDensity

/-- **The periodic sphere-packing constant over packings of separation one.** For every
$d \in \mathbb{N}$, the periodic sphere-packing constant `periodicPackingDensity d` equals the
supremum in $[0, \infty]$ of the upper densities of the periodic packings in $\mathbb{R}^d$ of
separation $1$. -/
public theorem periodicPackingDensity_eq_iSup_separation_eq_one :
    periodicPackingDensity d = ⨆ (S : PeriodicPacking d) (_ : S.separation = 1),
    S.upperDensity := by
  rw [iSup_subtype', periodicPackingDensity]
  refine le_antisymm (iSup_le fun S => ?_) (iSup_le fun ⟨S, _⟩ =>
    le_iSup (fun S : PeriodicPacking d => S.upperDensity) S)
  rw [← EuclideanPacking.upperDensity_scale S.toEuclideanPacking (inv_pos.mpr S.separation_pos)]
  exact le_iSup (fun x : { x : PeriodicPacking d // x.separation = 1 } ↦ x.val.upperDensity)
    ⟨S.scale (inv_pos.mpr S.separation_pos), inv_mul_cancel₀ S.separation_pos.ne.symm⟩

section Fundamental_Domains_in_terms_of_Basis

open Submodule

variable (S : PeriodicPacking d) (b : Basis (Fin d) ℤ S.lattice)

/-- For a periodic packing in $\mathbb{R}^d$ with lattice of periods $\Lambda$ and a
$\mathbb{Z}$-basis $(b_i)_{i < d}$ of $\Lambda$, every $x \in \mathbb{R}^d$ has exactly one
$g \in \Lambda$ with $g + x \in F$, where $F = \{\sum_i t_i b_i : t_i \in [0, 1)\}$ is the
fundamental parallelepiped of the basis. -/
public theorem PeriodicPacking.unique_covers_fundamentalDomain :
    ∀ x, ∃! g : S.lattice, g +ᵥ x ∈ fundamentalDomain (b.ofZLatticeBasis ℝ _) := fun x =>
  have hspan : S.lattice = span ℤ (Set.range (b.ofZLatticeBasis ℝ _)) :=
    (Basis.ofZLatticeBasis_span ℝ S.lattice b).symm
  let ⟨g, hg, hguniq⟩ := exist_unique_vadd_mem_fundamentalDomain (b.ofZLatticeBasis ℝ _) x
  ⟨⟨(g : EuclideanSpace ℝ (Fin d)), by simp [hspan]⟩, hg, fun y hy => Subtype.ext <|
    congrArg (fun z : span ℤ (Set.range (b.ofZLatticeBasis ℝ _)) => (z : EuclideanSpace ℝ (Fin d)))
      (hguniq ⟨(y : EuclideanSpace ℝ (Fin d)), by simpa [hspan] using y.property⟩ hy)⟩

end Fundamental_Domains_in_terms_of_Basis

noncomputable def PeriodicPacking.defaultBasis (S : PeriodicPacking d) :
    Basis (Fin d) ℤ ↥S.lattice :=
  ((ZLattice.module_free ℝ S.lattice).chooseBasis).reindex
    (MathlibExt.EuclideanLattice.latticeBasisIndexEquiv S.lattice)

/-- **Density of a periodic packing, via the covolume.** For $d > 0$, a periodic packing in
$\mathbb{R}^d$ with separation $s$ and lattice of periods $\Lambda$ has upper density

$$
\frac{n \cdot \operatorname{vol}(B(0, s/2))}{\operatorname{covol}(\Lambda)}
$$

in $[0, \infty]$, where $n$ (`numReps`) is the number of orbits of $\Lambda$ on the centers,
$\operatorname{covol}(\Lambda)$ is the covolume of $\Lambda$, $B(0, r)$ is the open ball of radius
$r$ about the origin and $\operatorname{vol}$ is Lebesgue measure. -/
public theorem PeriodicPacking.upperDensity_eq'
    (S : PeriodicPacking d) (hd : 0 < d) : S.upperDensity =
    (ENat.toENNReal (S.numReps : ENat)) *
    volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2)) /
    ENNReal.ofReal (ZLattice.covolume S.lattice) := by
  rw [show ENNReal.ofReal (ZLattice.covolume S.lattice volume) =
    (Real.toNNReal (ZLattice.covolume S.lattice volume) : ℝ≥0∞) from rfl]
  let b : Basis (Fin d) ℤ ↥S.lattice := S.defaultBasis
  obtain ⟨L, hL⟩ := isBounded_iff_forall_norm_le.1
    (fundamentalDomain_isBounded (Basis.ofZLatticeBasis ℝ S.lattice b))
  rw [Real.toNNReal_of_nonneg (ZLattice.covolume_pos S.lattice volume).le,
    S.upperDensity_eq b hL hd, ENat.toENNReal_coe]
  refine congrArg _ ((ENNReal.toReal_eq_toReal_iff' (IsBounded.measure_lt_top
      (fundamentalDomain_isBounded (Basis.ofZLatticeBasis ℝ S.lattice b))).ne
    ENNReal.coe_ne_top).mp ?_)
  rw [ENNReal.coe_toReal, NNReal.coe_mk]
  exact (ZLattice.covolume_eq_measure_fundamentalDomain S.lattice volume
    (ZLattice.isAddFundamentalDomain b volume)).symm

/-- **Empty periodic packings have density zero.** For $d > 0$, a periodic packing in $\mathbb{R}^d$
with no centers has upper density $0$. -/
public theorem PeriodicPacking.upperDensity_of_centers_empty (S : PeriodicPacking d)
    (hd : 0 < d) [instEmpty : IsEmpty S.centers] : S.upperDensity = 0 := by
  let b := S.defaultBasis; let D := fundamentalDomain (Basis.ofZLatticeBasis ℝ S.lattice b)
  have : IsEmpty (↥(S.centers ∩ D)) := ⟨fun x => instEmpty.false ⟨x.1, x.2.1⟩⟩
  rw [S.upperDensity_eq' hd, ← S.card_centers_inter_isFundamentalDomain D
    (fundamentalDomain_isBounded (Basis.ofZLatticeBasis ℝ S.lattice b))
    (S.unique_covers_fundamentalDomain b) hd]
  simp

end DensityFormula

section LatticePacking

/-- **Upper density of a packing whose centers form its lattice.** For $d > 0$, a periodic packing
in $\mathbb{R}^d$ with separation $s$ whose set of centers equals its lattice of periods $\Lambda$
has upper density $\operatorname{vol}(B(0, s/2)) / \operatorname{covol}(\Lambda)$ in $[0, \infty]$,
where $\operatorname{covol}(\Lambda)$ is the covolume of $\Lambda$, $B(0, r)$ is the open ball of
radius $r$ about the origin and $\operatorname{vol}$ is Lebesgue measure. -/
public theorem PeriodicPacking.upperDensity_eq_of_centers_eq_lattice (S : PeriodicPacking d)
    (hS : S.centers = S.lattice) (hd : 0 < d) :
    S.upperDensity = volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2)) /
      ENNReal.ofReal (ZLattice.covolume S.lattice) := by
  rw [S.upperDensity_eq' hd, S.numReps_eq_one hS]
  simp

/-- **Lattice packing.** Let $\Lambda$ be a discrete $\mathbb{Z}$-submodule of $\mathbb{R}^d$ that
spans $\mathbb{R}^d$ over $\mathbb{R}$, and let $r > 0$ be such that $\lVert v \rVert \ge r$ for
every nonzero $v \in \Lambda$. The periodic packing with set of centers $\Lambda$, separation $r$
and lattice of periods $\Lambda$. -/
@[expose] public def latticePacking (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {r : ℝ} (hr : 0 < r) (hΛ : ∀ v ∈ Λ, v ≠ 0 → r ≤ ‖v‖) :
    PeriodicPacking d where
  centers := (Λ : Set (EuclideanSpace ℝ (Fin d)))
  separation := r
  separation_pos := hr
  separated := fun x hx y hy hxy ↦ by
    change r ≤ dist x y
    rw [dist_eq_norm]; exact hΛ _ (sub_mem hx hy) (sub_ne_zero.mpr hxy)
  lattice := Λ
  lattice_action := fun _ _ hx hy ↦ add_mem hx hy

/-- **Density of a lattice packing.** Let $d > 0$, let $\Lambda$ be a discrete
$\mathbb{Z}$-submodule of $\mathbb{R}^d$ that spans $\mathbb{R}^d$ over $\mathbb{R}$, and let
$r > 0$ be such that $\lVert v \rVert \ge r$ for every nonzero $v \in \Lambda$. Then the lattice
packing with set of centers $\Lambda$ and separation $r$ has upper density
$\operatorname{vol}(B(0, r/2)) / \operatorname{covol}(\Lambda)$ in $[0, \infty]$, where
$\operatorname{covol}(\Lambda)$ is the covolume of $\Lambda$, $B(0, r/2)$ is the open ball of radius
$r/2$ about the origin and $\operatorname{vol}$ is Lebesgue measure. -/
public theorem upperDensity_latticePacking (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {r : ℝ} (hr : 0 < r) (hΛ : ∀ v ∈ Λ, v ≠ 0 → r ≤ ‖v‖)
    (hd : 0 < d) :
    (latticePacking Λ hr hΛ).upperDensity =
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2)) /
        ENNReal.ofReal (ZLattice.covolume Λ) :=
  (latticePacking Λ hr hΛ).upperDensity_eq_of_centers_eq_lattice rfl hd

end LatticePacking

end MathlibExt.Geometry.SpherePacking
