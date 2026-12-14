/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Set.Density
public import Mathlib.Topology.Bases
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Nat.Sqrt

/-!
# Realizing statistical cluster sets by keeping indices of density one

A countable union of sets of natural density zero may be all of $\mathbb N$. Discarding a
finite initial part of each set first makes it possible to cover what remains by one set of
density zero. Applied to visits to basic neighborhoods, this gives a single thinning that
retains precisely the statistical cluster points, even for countably many sequences at once.
-/

public section

open Set Filter Topology TopologicalSpace

namespace Set

private noncomputable abbrev frac (s : Set ℕ) (n : ℕ) : ℝ := ((s ∩ Iio n).ncard : ℝ) / n

private lemma frac_le {s t : Set ℕ} {n : ℕ} (h : s ∩ Iio n ⊆ t ∩ Iio n) : frac s n ≤ frac t n :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_le_ncard h ((finite_Iio n).inter_of_right _)))
    (Nat.cast_nonneg _)

private lemma null_sub {s t : Set ℕ} (h : s ⊆ t) (ht : t.HasDensity 0) : s.HasDensity 0 := by
  apply hasDensity_nat_iff.mpr; apply squeeze_zero' (.of_forall fun _ ↦ by positivity)
    (.of_forall fun n ↦ frac_le (inter_subset_inter_left _ h)) (hasDensity_nat_iff.mp ht)

private lemma null_union {s t : Set ℕ} (hs : s.HasDensity 0) (ht : t.HasDensity 0) :
    (s ∪ t).HasDensity 0 := by
  apply hasDensity_nat_iff.mpr
  have h (n : ℕ) : frac (s ∪ t) n ≤ frac s n + frac t n := by
    unfold frac; rw [← add_div, ← Nat.cast_add, union_inter_distrib_right]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_union_le ..)) (Nat.cast_nonneg _)
  apply squeeze_zero' (.of_forall fun _ ↦ by positivity) (.of_forall h)
  simpa using (hasDensity_nat_iff.mp hs).add (hasDensity_nat_iff.mp ht)

private lemma density_compl {s : Set ℕ} {r : ℝ} (hs : s.HasDensity r) : sᶜ.HasDensity (1-r) := by
  apply hasDensity_nat_iff.mpr; apply ((hasDensity_nat_iff.mp hs).const_sub 1).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := ncard_sdiff_add_ncard_of_subset
    (inter_subset_right (s := s) (t := Iio n)) (finite_Iio n)
  have he : Iio n \ (s ∩ Iio n) = sᶜ ∩ Iio n := by ext; simp; tauto
  rw [he, ncard_Iio_nat] at h; have H := congrArg (fun a : ℕ ↦ (a:ℝ)) h
  simp only [Nat.cast_add] at H
  field_simp; linarith

/-- **One density-zero set almost contains every member of a countable null family.**
Given a sequence of subsets of the nonnegative integers, each of natural density zero,
there is a single set of natural density zero containing all but finitely many elements
of each one. The finite exceptions may depend on the member.

Source: proved here. -/
theorem exists_hasDensity_zero_almost_superset (S : ℕ → Set ℕ) (hs : ∀ k, (S k).HasDensity 0) :
    ∃ E : Set ℕ, E.HasDensity 0 ∧ ∀ k, (S k \ E).Finite := by
  classical
  let U : ℕ → Set ℕ := Nat.rec (S 0) (fun k s ↦ s ∪ S (k+1))
  have hu (k : ℕ) : (U k).HasDensity 0 := by
    induction k with
    | zero => exact hs 0
    | succ k ih => exact null_union ih (hs _)
  have mono : Monotone U := monotone_nat_of_le_succ (fun k ↦ subset_union_left)
  have sub (k : ℕ) : S k ⊆ U k := by cases k with
    | zero => exact Subset.rfl
    | succ k => exact subset_union_right
  have cut (k : ℕ) : ∃ N, ∀ n ≥ N, frac (U k) n < 1 / ((k:ℝ)+1) :=
    eventually_atTop.mp ((hasDensity_nat_iff.mp (hu k)).eventually_lt_const (by positivity))
  choose N hN using cut
  let E := {n : ℕ | ∃ k, max k (N k) ≤ n ∧ n ∈ U k}
  refine ⟨E,?_,fun k ↦ (finite_Iio (max k (N k))).subset (fun n hn ↦ ?_)⟩
  · apply hasDensity_nat_iff.mpr; apply Metric.tendsto_nhds.mpr; intro ε hε
    obtain ⟨K,hK⟩ := eventually_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε)
    filter_upwards [eventually_ge_atTop (max K (N K))] with n hn
    let m := Nat.findGreatest (fun k ↦ max k (N k) ≤ n) n
    have hm : K ≤ m := Nat.le_findGreatest ((le_max_left ..).trans hn) hn
    have hn' : max m (N m) ≤ n := Nat.findGreatest_spec (P := fun k ↦ max k (N k) ≤ n)
      ((le_max_left ..).trans hn) hn
    have H : E ∩ Iio n ⊆ U m ∩ Iio n := by
      rintro z ⟨⟨i,hi,hz⟩,hzn⟩
      have he := hi.trans (show z ≤ n from le_of_lt hzn)
      exact ⟨mono (Nat.le_findGreatest ((le_max_left ..).trans he) he) hz,hzn⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact (frac_le H).trans_lt ((hN m n ((le_max_right ..).trans hn')).trans (hK m hm))
  · change n < max k (N k); by_contra! h; exact hn.2 ⟨k,h,sub k hn.1⟩

private lemma infinite_hit {A S : Set ℕ} (hA : A.HasDensity 1) (hS : ¬ S.HasDensity 0) :
    (A ∩ S).Infinite := by
  intro hf; apply hS
  have hc : Aᶜ.HasDensity 0 := by simpa using density_compl hA
  exact null_sub (show S ⊆ Aᶜ ∪ (A ∩ S) by intro n hn; by_cases h : n ∈ A <;> simp [hn,h])
    (null_union hc (Nat.hasDensity_zero_of_finite hf))

/-- **A single density-one thinning detects all non-null members of a countable family.**
For any countable family of sets of nonnegative integers one can keep a set $A$ of
natural density one such that a member meets $A$ infinitely often exactly when it does
not have natural density zero. Members need not have an asymptotic density.

Source: proved here. -/
theorem exists_hasDensity_one_realizing_hits (C : Set (Set ℕ)) (hc : C.Countable) :
    ∃ A : Set ℕ, A.HasDensity 1 ∧ ∀ S ∈ C, (A ∩ S).Infinite ↔ ¬ S.HasDensity 0 := by
  let Z := insert (∅ : Set ℕ) {S ∈ C | S.HasDensity 0}
  have hz : Z.Countable := (hc.mono (s₁ := {S ∈ C | S.HasDensity 0}) (fun _ h ↦ h.1)).insert _
  obtain ⟨s,he⟩ := hz.exists_eq_range (insert_nonempty ..)
  have hnull (k : ℕ) : (s k).HasDensity 0 := by
    have hh : s k ∈ Z := he ▸ mem_range_self k
    rcases hh with h | h
    · rw [h]; exact HasDensity.empty _
    · exact h.2
  obtain ⟨E,hE,hf⟩ := exists_hasDensity_zero_almost_superset s hnull
  have hA : Eᶜ.HasDensity 1 := by simpa using density_compl hE
  refine ⟨Eᶜ,hA,fun S hS ↦ ⟨?_,infinite_hit hA⟩⟩
  intro H hn; have hh : S ∈ Z := Or.inr ⟨hS,hn⟩
  rw [he] at hh; obtain ⟨k,rfl⟩ := hh
  exact H ((hf k).subset fun _ hz ↦ ⟨hz.2,hz.1⟩)

private lemma sparse_range {s : ℕ → ℕ} (hs : ∀ k, k * k ≤ s k) : (range s).HasDensity 0 := by
  have bound (n : ℕ) : (range s ∩ Iio n).ncard ≤ n.sqrt + 1 := by
    have h : range s ∩ Iio n ⊆ s '' Iio (n.sqrt + 1) := by
      rintro x ⟨⟨k,rfl⟩,hk⟩
      exact ⟨k,Nat.lt_succ_of_le (Nat.le_sqrt.mpr ((hs k).trans (le_of_lt hk))),rfl⟩
    exact (ncard_le_ncard h ((finite_Iio _).image _)).trans
      ((ncard_image_le (finite_Iio _)).trans_eq (ncard_Iio_nat _))
  have ht : Tendsto Nat.sqrt atTop atTop := tendsto_atTop.mpr fun k ↦
    (eventually_ge_atTop (k * k)).mono fun _ hk ↦ Nat.le_sqrt.mpr hk
  apply hasDensity_nat_iff.mpr; apply squeeze_zero' (.of_forall fun _ ↦ by positivity)
    (g := fun n : ℕ ↦ 2 / (n.sqrt : ℝ)) _ ((tendsto_const_div_atTop_nhds_zero_nat _).comp ht)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : 1 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have hsq := Nat.sqrt_le n
  apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast (show 0 < n.sqrt by omega))).mpr
  have h₂ : ((range s ∩ Iio n).ncard : ℝ) ≤ (n.sqrt : ℝ) + 1 := by exact_mod_cast bound n
  have hb : (n.sqrt : ℝ) * n.sqrt ≤ (n:ℝ) := by exact_mod_cast hsq
  nlinarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg n.sqrt),
    show (1:ℝ) ≤ n.sqrt by exact_mod_cast h1]

/-- **Every infinite set of indices contains an infinite set of natural density zero.**
Inside any infinite subset of the nonnegative integers one can choose an infinite
subset of natural density zero.

Source: proved here. -/
theorem Infinite.exists_infinite_subset_hasDensity_zero {A : Set ℕ} (hA : A.Infinite) :
    ∃ S ⊆ A, S.Infinite ∧ S.HasDensity 0 := by
  choose s hs hgt using fun k : ℕ ↦ hA.exists_gt (k * k)
  refine ⟨range s,range_subset_iff.mpr hs,?_,sparse_range fun k ↦ (hgt k).le⟩
  intro hf; obtain ⟨M,hM⟩ := hf.bddAbove
  have hb := hM (mem_range_self (M+1)); have hh := hgt (M+1); nlinarith

variable {X : Type*} [TopologicalSpace X]

/-- **Statistical cluster set of a sequence.**
A point belongs to the statistical cluster set of $u$ if, for each of its neighborhoods,
the indices at which $u$ visits that neighborhood do not have natural density zero. In
particular the visit sets are not required to have a natural density.

Source: defined here. -/
@[expose] def statisticalClusterSet (u : ℕ → X) : Set X :=
  {x | ∀ V ∈ 𝓝 x, ¬ (u ⁻¹' V).HasDensity 0}

private lemma cluster_hits {u : ℕ → X} {x : X} {A : Set ℕ} :
    MapClusterPt x (atTop ⊓ 𝓟 A) u ↔ ∀ V ∈ 𝓝 x, (A ∩ u ⁻¹' V).Infinite := by
  simp only [mapClusterPt_iff_frequently, frequently_inf_principal,
    Nat.frequently_atTop_iff_infinite]
  rfl

private lemma tendsto_misses {u : ℕ → X} {x : X} {A : Set ℕ} :
    Tendsto u (atTop ⊓ 𝓟 A) (𝓝 x) ↔ ∀ V ∈ 𝓝 x, (A ∩ (u ⁻¹' V)ᶜ).Finite := by
  rw [tendsto_def]; apply forall_congr'; intro V; apply forall_congr'; intro _
  change (∀ᶠ n in atTop ⊓ 𝓟 A, u n ∈ V) ↔ _
  apply not_iff_not.mp
  simp only [not_eventually, frequently_inf_principal, Nat.frequently_atTop_iff_infinite,
    not_finite]
  rfl

/-- **Simultaneous realization of statistical cluster sets and statistical convergence.**
For a countable sequence of sequences in a second-countable topological space, one can
keep the same set $A$ of indices of natural density one for all of them. For each sequence,
its cluster points along $A$ are exactly its statistical cluster points. It converges
along $A$ to $x$ exactly when the visits outside every neighborhood of $x$ have density
zero. No compactness or separation axiom on the space is assumed.

Source: proved here. -/
theorem exists_hasDensity_one_cluster_core [SecondCountableTopology X] (u : ℕ → ℕ → X) :
    ∃ A : Set ℕ, A.HasDensity 1 ∧ ∀ j, {x | MapClusterPt x (atTop ⊓ 𝓟 A) (u j)} =
      statisticalClusterSet (u j) ∧ ∀ x, Tendsto (u j) (atTop ⊓ 𝓟 A) (𝓝 x) ↔
        ∀ V ∈ 𝓝 x, ((u j ⁻¹' V)ᶜ).HasDensity 0 := by
  let B := countableBasis X
  have hb := isBasis_countableBasis X
  let C := ⋃ j, (fun V : Set X ↦ u j ⁻¹' V) '' B
  have hc : C.Countable := countable_iUnion fun j ↦ (countable_countableBasis X).image _
  obtain ⟨A,hA,H⟩ := exists_hasDensity_one_realizing_hits _ (hc.union (hc.image (·ᶜ)))
  have hv (j : ℕ) {V : Set X} (hV : V ∈ B) : u j ⁻¹' V ∈ C := mem_iUnion.mpr ⟨j,V,hV,rfl⟩
  refine ⟨A,hA,fun j ↦ ⟨?_,?_⟩⟩
  · ext x; change MapClusterPt x _ _ ↔ _; rw [cluster_hits]; constructor
    · intro h V hV hnull
      obtain ⟨W,hW,hx,hw⟩ := hb.mem_nhds_iff.mp hV
      have hh := h W ((hb.isOpen hW).mem_nhds hx)
      exact (H _ (Or.inl (hv j hW))).mp hh (null_sub (preimage_mono hw) hnull)
    · intro h V hV; exact infinite_hit hA (h V hV)
  · intro x; rw [tendsto_misses]; constructor
    · intro h V hV
      by_contra hn; exact infinite_hit hA hn (h V hV)
    · intro h V hV; obtain ⟨W,hW,hx,hw⟩ := hb.mem_nhds_iff.mp hV
      have hh := h W ((hb.isOpen hW).mem_nhds hx)
      have hfin : (A ∩ (u j ⁻¹' W)ᶜ).Finite := by
        by_contra! hi; exact (H _ (Or.inr ⟨_,hv j hW,rfl⟩)).mp hi hh
      exact hfin.subset (inter_subset_inter_right _ (compl_subset_compl.mpr (preimage_mono hw)))

/-- **The statistical cluster set is the attained least cluster set under density-one thinning.**
In a second-countable space, the statistical cluster set of $u$ is contained in the
ordinary cluster set along every set of indices of natural density one. One such set of
indices attains equality, including when the least cluster set is empty.

Source: proved here. -/
theorem isLeast_density_one_cluster_set [SecondCountableTopology X] (u : ℕ → X) :
    IsLeast {K : Set X | ∃ A : Set ℕ, A.HasDensity 1 ∧ K = {x | MapClusterPt x (atTop ⊓ 𝓟 A) u}}
      (statisticalClusterSet u) := by
  obtain ⟨A,hA,h⟩ := exists_hasDensity_one_cluster_core (fun _ ↦ u)
  refine ⟨⟨A,hA,(h 0).1.symm⟩,?_⟩
  rintro _ ⟨B,hB,rfl⟩ x hx; exact cluster_hits.mpr (fun V hV ↦ infinite_hit hB (hx V hV))

end Set
