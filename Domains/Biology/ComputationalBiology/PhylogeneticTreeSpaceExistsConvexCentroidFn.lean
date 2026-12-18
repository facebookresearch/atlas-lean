/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.PhylogeneticTreeSpaceDefs
public import MathlibExt.Geometry.CATZeroSpaceSharedDefs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.RingNF

/-!
# Centroids in CAT(0) spaces

`exists_convex_centroidFn` proves existence and the average-distance bound for iterated-midpoint
centroids (Billera, Holmes and Vogtmann, 2001, Theorem 4.1).
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted

open MathlibExt.Geometry.CATZeroSpaceShared
open Filter Topology

section Centroid

variable {X : Type*} [MetricSpace X]

private lemma exists_midpoint (h : IsGeodesicSpace X) (x y : X) :
    ∃ m, IsMidpoint x y m := by
  obtain ⟨γ, h₀, h₁, hγ⟩ := h x y
  have hd : 0 ≤ dist x y := dist_nonneg
  have hm : dist x y / 2 ∈ Set.Icc 0 (dist x y) := ⟨by linarith, by linarith⟩
  refine ⟨γ (dist x y / 2), ?_, ?_⟩
  · calc
      dist x (γ (dist x y / 2)) = dist (γ 0) (γ (dist x y / 2)) :=
        congrArg (fun p => dist p _) h₀.symm
      _ = _ := by
        rw [hγ 0 ⟨le_rfl, hd⟩ _ hm, abs_of_nonpos (by linarith)]
        linarith
  · calc
      dist (γ (dist x y / 2)) y = dist (γ (dist x y / 2)) (γ (dist x y)) :=
        congrArg (dist (γ (dist x y / 2))) h₁.symm
      _ = _ := by
        rw [hγ _ hm _ ⟨hd, le_rfl⟩, abs_of_nonpos (by linarith)]
        linarith

private lemma midpoint_comm {x y m : X} (h : IsMidpoint x y m) : IsMidpoint y x m := by
  exact ⟨by rw [dist_comm y m, dist_comm y x, h.2],
    by rw [dist_comm m x, dist_comm y x, h.1]⟩

private lemma midpoint_unique (h : IsCAT0FourPoint X) {x y a b : X}
    (ha : IsMidpoint x y a) (hb : IsMidpoint x y b) : a = b := by
  have hq := h x a y b
  rw [ha.1, ha.2, dist_comm y b, hb.2, dist_comm b x, hb.1] at hq
  apply dist_eq_zero.mp
  have hd : 0 ≤ dist a b := dist_nonneg
  nlinarith only [hq, hd]

-- The next estimates follow Takashi Sato, "An alternative proof of Berg and Nikolaev's
-- characterization of CAT(0)-spaces via quadrilateral inequality", Lemmas 2.1 and 2.2.
private lemma dist_midpoints_le (h : IsCAT0FourPoint X) {x y z a b : X}
    (ha : IsMidpoint x y a) (hb : IsMidpoint x z b) : dist a b ≤ dist y z := by
  have h₁ := h x a y b
  have h₂ := h x b z a
  have h₃ := h y z b a
  rw [ha.1, ha.2, dist_comm b x, hb.1] at h₁
  rw [hb.1, hb.2, dist_comm a x, ha.1, dist_comm b a] at h₂
  rw [dist_comm z a, dist_comm z b, hb.2, dist_comm b a, ha.2] at h₃
  rw [dist_comm z a] at h₂
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  nlinarith only [h₁, h₂, h₃]

private lemma subdivide_fourPoint (h : IsCAT0FourPoint X) {w x y z v : X}
    (hv : IsMidpoint y z v) :
    dist w y ^ 2 + dist x z ^ 2 ≤
      2 * dist w x ^ 2 + dist x y ^ 2 + dist y z ^ 2 / 2 + dist z w ^ 2 := by
  have h₁ := h w x y v
  have h₂ := h w x v z
  rw [hv.1, dist_comm v w] at h₁
  rw [hv.2] at h₂
  nlinarith only [h₁, h₂]

/-- Four times the difference of the squared comparison distance and the squared metric distance. -/
private def midpointDefect (y z m x : X) : ℝ :=
  2 * dist x y ^ 2 + 2 * dist x z ^ 2 - dist y z ^ 2 - 4 * dist x m ^ 2

private lemma midpointDefect_half (h : IsCAT0FourPoint X) {x y z m a b : X}
    (hm : IsMidpoint y z m) (ha : IsMidpoint y x a) (hb : IsMidpoint x z b) :
    2 * midpointDefect y z m a ≤ midpointDefect y z m x := by
  have hq := subdivide_fourPoint (w := m) (x := a) h hb
  rw [ha.2, dist_comm y x] at hq
  rw [dist_comm m x, dist_comm m a, dist_comm z m, hm.2] at hq
  have hay := ha.1
  rw [dist_comm y a, dist_comm y x] at hay
  unfold midpointDefect
  rw [hay]
  nlinarith only [hq]

private lemma midpoint_comparison (hG : IsGeodesicSpace X) (h : IsCAT0FourPoint X)
    {y z m : X} (hm : IsMidpoint y z m) (x : X) :
    dist x m ^ 2 ≤ (dist x y ^ 2 + dist x z ^ 2) / 2 - dist y z ^ 2 / 4 := by
  have hbound (k : ℕ) (u : X) :
      -((1 / 2 : ℝ) ^ k * (4 * dist u y ^ 2)) ≤ midpointDefect y z m u := by
    induction k generalizing u with
    | zero =>
      obtain ⟨v, hv⟩ := exists_midpoint hG z u
      obtain ⟨b, hb⟩ := exists_midpoint hG u y
      have hhalf := midpointDefect_half h (midpoint_comm hm) hv hb
      simp only [midpointDefect, dist_comm z y] at hhalf
      have hweak := h y v z m
      rw [dist_comm z m, hm.2, dist_comm m y, hm.1, dist_comm y v] at hweak
      have hd := dist_midpoints_le h hv (midpoint_comm hm)
      have hd₂ := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hd
      simp only [pow_zero, one_mul, midpointDefect]
      nlinarith only [hhalf, hweak, hd₂]
    | succ k ih =>
      obtain ⟨a, ha⟩ := exists_midpoint hG y u
      obtain ⟨b, hb⟩ := exists_midpoint hG u z
      calc
        _ = 2 * (-((1 / 2 : ℝ) ^ k * (4 * dist a y ^ 2))) := by
          rw [dist_comm a y, ha.1, dist_comm y u, pow_succ]
          ring
        _ ≤ 2 * midpointDefect y z m a := by linarith only [ih a]
        _ ≤ midpointDefect y z m u := midpointDefect_half h hm ha hb
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const
      (4 * dist x y ^ 2)
  have hlim : 0 ≤ midpointDefect y z m x :=
    le_of_tendsto' (by simpa only [zero_mul, neg_zero] using ht.neg) (fun k => hbound k x)
  unfold midpointDefect at hlim
  linarith only [hlim]

private lemma dist_midpoints_le_half (hG : IsGeodesicSpace X) (h : IsCAT0FourPoint X)
    {x y z a b : X} (ha : IsMidpoint x y a) (hb : IsMidpoint x z b) :
    dist a b ≤ dist y z / 2 := by
  have h₁ := midpoint_comparison hG h ha z
  have h₂ := midpoint_comparison hG h hb a
  rw [dist_comm z a, dist_comm z x, dist_comm z y] at h₁
  rw [dist_comm a x, ha.1] at h₂
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  nlinarith only [h₁, h₂]

private lemma dist_midpoints_le_average (hG : IsGeodesicSpace X) (h : IsCAT0FourPoint X)
    {x y x' y' a b : X} (ha : IsMidpoint x y a) (hb : IsMidpoint x' y' b) :
    dist a b ≤ (dist x x' + dist y y') / 2 := by
  obtain ⟨m, hm⟩ := exists_midpoint hG x y'
  have h₁ := dist_midpoints_le_half hG h ha hm
  have h₂ := dist_midpoints_le_half hG h (midpoint_comm hm) (midpoint_comm hb)
  linarith only [dist_triangle a m b, h₁, h₂]

/-- A centroid is contractive for the average of the coordinate distances. -/
private def AverageContractive {n : ℕ} (c : (Fin (n + 2) → X) → X) : Prop :=
  ∀ Y Y', dist (c Y) (c Y') ≤ (∑ i, dist (Y i) (Y' i)) / (n + 2)

/-- A centroid is invariant under reindexing the family. -/
private def PermutationInvariant {m : ℕ} (c : (Fin m → X) → X) : Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) (Y : Fin m → X), c (Y ∘ σ) = c Y

omit [MetricSpace X] in
private lemma centroidStep_comp_perm {n : ℕ} {c : (Fin (n + 2) → X) → X}
    (hc : PermutationInvariant c) (σ : Equiv.Perm (Fin (n + 3))) (Y : Fin (n + 3) → X) :
    centroidStep c (Y ∘ σ) = centroidStep c Y ∘ σ := by
  funext i
  let e : {j // j ≠ i} ≃ {j // j ≠ σ i} :=
    σ.subtypeEquiv (fun _ => not_congr σ.injective.eq_iff.symm)
  let τ := (finSuccAboveEquiv i).trans (e.trans (finSuccAboveEquiv (σ i)).symm)
  have hτ (j : Fin (n + 2)) : (σ i).succAbove (τ j) = σ (i.succAbove j) :=
    congrArg Subtype.val ((finSuccAboveEquiv (σ i)).apply_symm_apply
      (e (finSuccAboveEquiv i j)))
  change c (fun j => Y (σ (i.succAbove j))) = c (fun j => Y ((σ i).succAbove j))
  simp_rw [← hτ]
  exact hc τ (fun j => Y ((σ i).succAbove j))

private lemma dist_centroidStep_le {n : ℕ} {c : (Fin (n + 2) → X) → X}
    (hc : AverageContractive c) (hs : PermutationInvariant c) (Y : Fin (n + 3) → X)
    (i j : Fin (n + 3)) : dist (centroidStep c Y i) (centroidStep c Y j) ≤
      dist (Y i) (Y j) / (n + 2) := by
  classical
  have hswap : centroidStep c (Y ∘ Equiv.swap i j) i = centroidStep c Y j := by
    rw [centroidStep_comp_perm hs, Function.comp_apply, Equiv.swap_apply_left]
  -- After swapping, the two omitted subfamilies differ at just one surviving index.
  rw [← hswap]
  calc
    _ ≤ (∑ k : Fin (n + 2), dist (Y (i.succAbove k)) (Y (Equiv.swap i j (i.succAbove k)))) /
          (n + 2) := hc _ _
    _ ≤ dist (Y i) (Y j) / (n + 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      let f (k : Fin (n + 3)) := dist (Y k) (Y (Equiv.swap i j k))
      change (∑ k : Fin (n + 2), f (i.succAbove k)) ≤ dist (Y i) (Y j)
      rw [eq_sub_of_add_eq' (Fin.sum_univ_succAbove f i).symm]
      by_cases hij : i = j
      · subst j
        simp [f]
      · have hsum : ∑ k, f k = f i + f j := by
          rw [← Finset.sum_pair hij]
          exact (Finset.sum_subset (Finset.subset_univ _) (by
            intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [f, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2])).symm
        rw [hsum, add_sub_cancel_left]
        simp [f, dist_comm]

private lemma sum_dist_centroidStep_le {n : ℕ} {c : (Fin (n + 2) → X) → X}
    (hc : AverageContractive c) (Y Y' : Fin (n + 3) → X) :
    ∑ i, dist (centroidStep c Y i) (centroidStep c Y' i) ≤ ∑ i, dist (Y i) (Y' i) := by
  let f (i : Fin (n + 3)) := dist (Y i) (Y' i)
  let S : ℝ := ∑ i, f i
  calc
    _ ≤ ∑ i, (S - f i) / (n + 2) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := hc (fun j => Y (i.succAbove j)) (fun j => Y' (i.succAbove j))
      change dist (centroidStep c Y i) (centroidStep c Y' i) ≤
        (∑ j : Fin (n + 2), f (i.succAbove j)) / (n + 2) at hi
      rwa [eq_sub_of_add_eq' (Fin.sum_univ_succAbove f i).symm] at hi
    _ = S := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [← div_eq_mul_inv]
      apply (div_eq_iff (by positivity : (n : ℝ) + 2 ≠ 0)).mpr
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, Fintype.card_fin]
      change ((n + 3 : ℕ) : ℝ) * S - S = S * (n + 2)
      push_cast
      ring

private lemma exists_centroidStep_limit [CompleteSpace X] {n : ℕ} {c : (Fin (n + 2) → X) → X}
    (hc : AverageContractive c) (hs : PermutationInvariant c) (hconst : ∀ x, c (fun _ => x) = x)
    (Y : Fin (n + 3) → X) :
    ∃ x, ∀ i, Tendsto (fun k => (centroidStep c)^[k] Y i) atTop (𝓝 x) := by
  let q : ℝ := 1 / (n + 2)
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q < 1 := (div_lt_one (by positivity : (0 : ℝ) < n + 2)).mpr (by
    have hn : (0 : ℝ) ≤ n := by positivity
    linarith)
  let D := ∑ i, ∑ j, dist (Y i) (Y j)
  have hD (i j : Fin (n + 3)) : dist (Y i) (Y j) ≤ D := by
    calc
      _ ≤ ∑ k, dist (Y i) (Y k) :=
        Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ j)
      _ ≤ D := Finset.single_le_sum (f := fun l => ∑ k, dist (Y l) (Y k))
        (fun _ _ => Finset.sum_nonneg (fun _ _ => dist_nonneg)) (Finset.mem_univ i)
  -- The diameter decreases geometrically, so the coordinate increments are summable.
  have hdiam (k : ℕ) (i j : Fin (n + 3)) :
      dist ((centroidStep c)^[k] Y i) ((centroidStep c)^[k] Y j) ≤ q ^ k * D := by
    induction k with
    | zero => simpa using hD i j
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ, mul_right_comm]
      have hh := mul_le_mul_of_nonneg_right ih hq₀
      exact (dist_centroidStep_le hc hs _ i j).trans (by simpa [q, div_eq_mul_inv] using hh)
  have hcauchy (i : Fin (n + 3)) : CauchySeq (fun k => (centroidStep c)^[k] Y i) := by
    apply cauchySeq_of_dist_le_of_summable (fun k => q ^ k * D) _
      ((summable_geometric_of_lt_one hq₀ hq₁).mul_right D)
    intro k
    let Z := (centroidStep c)^[k] Y
    rw [Function.iterate_succ_apply']
    have hi := hc (fun _ => Z i) (fun j => Z (i.succAbove j))
    rw [hconst] at hi
    refine hi.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    calc
      (∑ j : Fin (n + 2), dist (Z i) (Z (i.succAbove j))) ≤
          ∑ _ : Fin (n + 2), q ^ k * D :=
        Finset.sum_le_sum fun j _ => hdiam k i (i.succAbove j)
      _ = q ^ k * D * (n + 2) := by
        simp [nsmul_eq_mul, Nat.cast_add, mul_comm]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (hcauchy 0)
  refine ⟨x, fun i => ?_⟩
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hcauchy i)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).mul_const D
  have hxy : dist y x ≤ 0 :=
    le_of_tendsto_of_tendsto (hy.dist hx) (by simpa only [zero_mul] using ht)
      (Eventually.of_forall fun k => hdiam k i 0)
  have hyx : y = x := dist_eq_zero.mp (le_antisymm hxy dist_nonneg)
  simpa only [hyx] using hy

private lemma exists_symmetric_centroid [CompleteSpace X] (hX : IsCATZero X) (n : ℕ) :
    ∃ c : (Fin (n + 2) → X) → X,
      IsCentroidFn n c ∧ AverageContractive c ∧ PermutationInvariant c ∧
        ∀ x, c (fun _ => x) = x := by
  classical
  induction n with
  | zero =>
    let c (Y : Fin 2 → X) := (exists_midpoint hX.2.1 (Y 0) (Y 1)).choose
    have hc (Y : Fin 2 → X) : IsMidpoint (Y 0) (Y 1) (c Y) :=
      (exists_midpoint hX.2.1 (Y 0) (Y 1)).choose_spec
    refine ⟨c, hc, ?_, ?_, ?_⟩
    · intro Y Y'
      simpa [Fin.sum_univ_two] using dist_midpoints_le_average hX.2.1 hX.2.2 (hc Y) (hc Y')
    · intro σ Y
      have hσ : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      have h := hc (Y ∘ σ)
      change IsMidpoint (Y (σ 0)) (Y (σ 1)) (c (Y ∘ σ)) at h
      have hor : ∀ i : Fin 2, i = 0 ∨ i = 1 := Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩
      rcases hor (σ 0) with h₀ | h₀ <;> rcases hor (σ 1) with h₁ | h₁
      · exact (hσ (h₀.trans h₁.symm)).elim
      · rw [h₀, h₁] at h
        exact midpoint_unique hX.2.2 h (hc Y)
      · rw [h₀, h₁] at h
        exact midpoint_unique hX.2.2 (midpoint_comm h) (hc Y)
      · exact (hσ (h₀.trans h₁.symm)).elim
    · intro x
      have h := (hc (fun _ => x)).2
      simpa using h
  | succ n ih =>
    obtain ⟨c', hc', hdist, hperm, hconst⟩ := ih
    choose c hlim using exists_centroidStep_limit hdist hperm hconst
    refine ⟨c, ⟨c', hc', hlim⟩, ?_, ?_, ?_⟩
    · intro Y Y'
      have hsum (k : ℕ) : ∑ i, dist ((centroidStep c')^[k] Y i) ((centroidStep c')^[k] Y' i) ≤
          ∑ i, dist (Y i) (Y' i) := by
        induction k with
        | zero => exact le_rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact (sum_dist_centroidStep_le hdist _ _).trans ih
      have ht : Tendsto (fun k => ∑ i, dist ((centroidStep c')^[k] Y i)
          ((centroidStep c')^[k] Y' i)) atTop (𝓝 (∑ _ : Fin (n + 3), dist (c Y) (c Y'))) :=
        tendsto_finsetSum _ fun i _ => (hlim Y i).dist (hlim Y' i)
      have h := le_of_tendsto' ht hsum
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_ofNat] at h
      apply (le_div_iff₀ (by positivity)).mpr
      rw [Nat.cast_succ, show (n : ℝ) + 1 + 2 = n + 3 by ring, mul_comm]
      exact h
    · intro σ Y
      have hiter (k : ℕ) : (centroidStep c')^[k] (Y ∘ σ) = (centroidStep c')^[k] Y ∘ σ := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
            centroidStep_comp_perm hperm]
      exact tendsto_nhds_unique_of_forall (hlim (Y ∘ σ) 0) (hlim Y (σ 0))
        (fun k => congrFun (hiter k) 0)
    · intro x
      have hiter (k : ℕ) : (centroidStep c')^[k] (fun _ => x) = fun _ => x := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih]
          funext i
          exact hconst x
      exact tendsto_nhds_unique_of_forall (hlim (fun _ => x) 0) tendsto_const_nhds
        (fun k => congrFun (hiter k) 0)

/-- **Centroids in CAT(0) spaces** (Billera, Holmes and Vogtmann 2001, Theorem 4.1): in a complete
CAT(0) space, iterated-midpoint centroids exist for every finite family of at least two points,
and the centroid function is convex:
`d(c(Y), c(Y')) ≤ (1 / |Y|) ∑ᵢ d(yᵢ, y'ᵢ)`.

Source: Billera, Holmes and Vogtmann (2001), Theorem 4.1. -/
public theorem exists_convex_centroidFn [CompleteSpace X] (hX : IsCATZero X) (n : ℕ) :
    ∃ c : (Fin (n + 2) → X) → X, IsCentroidFn n c ∧
      ∀ Y Y' : Fin (n + 2) → X, dist (c Y) (c Y') ≤ (∑ i, dist (Y i) (Y' i)) / (n + 2)
    := by
  obtain ⟨c, hc, hdist, _, _⟩ := exists_symmetric_centroid hX n
  exact ⟨c, hc, hdist⟩

end Centroid

end WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted
