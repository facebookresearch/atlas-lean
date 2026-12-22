/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Topology.Order.Compact
import MathlibExt.Analysis.Convex.BrouwerFixedPoint

/-!
# An eigenvector witness for nonterminating homogeneous linear loops

For the real homogeneous loop `while (Bx > 0) {x := Ax}`, a run that never leaves the guard
forces `A` to have an eigenvector `v` for a positive eigenvalue with `Bv ≥ 0` componentwise.

The proof applies Brouwer's fixed-point theorem for compact convex sets after two reductions
that make the fixed-point set compact and the normalised map well defined. A nonterminating
state is first pushed by a power `A ^ p` into the range of `A ^ p`, on which `A` is injective
(Fitting decomposition). States are then recorded by the guard values `B A^k x` for `k < K`,
where `K` is chosen so that the common kernel of these maps is `A`-invariant; in these
coordinates the closure of the image of the nonterminating states in that range is a convex cone
in the nonnegative orthant, and its slice of coordinate sum `1` is compact and convex. A fixed
point of the induced map normalised to that slice is an eigenvector up to an element of the
kernel, which is then removed.

## Main results

* `HomogeneousLinearLoop.nonterminating_eigenvector_witness`: nontermination gives an
  eigenvector witness; under a strictness condition it is equivalent to an infinite run from an
  eigenvector.

## References

* Ashish Tiwari, *Termination of Linear Programs*, Computer Aided Verification (CAV 2004),
  Lecture Notes in Computer Science 3114, Springer, 2004, pp. 70–82,
  Section 2, Theorems 1–2 and Corollary 2.
  <https://www.csl.sri.com/users/tiwari/papers/cav04.pdf>
-/

set_option autoImplicit false

namespace HomogeneousLinearLoop

/-- The simultaneous update `x := Ax` satisfies every strict guard inequality at every
iteration, including iteration zero. -/
@[expose] public def RunsForever {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ k : ℕ, ∀ i : Fin m, 0 < (B.mulVec ((A.toLin' ^ k) x)) i

/-- Failure of termination from every initial state: some initial state runs forever. -/
public def Nonterminating {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ x : Fin n → ℝ, RunsForever A B x

/-- A state that runs forever yields an eigenvector for a positive eigenvalue with nonnegative
guard values. -/
private theorem exists_eigenvector_of_runsForever {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m) (x : Fin n → ℝ) (hx : RunsForever A B x) :
    ∃ (μ : ℝ) (v : Fin n → ℝ),
      0 < μ ∧ Module.End.HasEigenvector A.toLin' μ v ∧ (∀ i : Fin m, 0 ≤ (B.mulVec v) i) := by
  classical
  set f : Module.End ℝ (Fin n → ℝ) := A.toLin'
  -- Runs forever: stable under `f`, its powers and positive scaling.
  have hrun_f : ∀ y, RunsForever A B y → RunsForever A B (f y) := by
    intro y hy k i
    have := hy (k + 1) i
    rwa [pow_succ, mul_apply_eq_comp] at this
  have hrun_pow : ∀ p y, RunsForever A B y → RunsForever A B ((f ^ p) y) := by
    intro p
    induction p with
    | zero => intro y hy; simpa using hy
    | succ p ih =>
      intro y hy
      rw [pow_succ', mul_apply_eq_comp]
      exact hrun_f _ (ih y hy)
  have hrun_smul : ∀ (c : ℝ) y, 0 < c → RunsForever A B y → RunsForever A B (c • y) := by
    intro c y hc hy k i
    rw [map_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_pos hc (hy k i)
  -- Fitting decomposition: `f` is injective on the range of `f ^ p`.
  obtain ⟨p, hpc, hp1⟩ :=
    (f.eventually_isCompl_ker_pow_range_pow.and (Filter.eventually_ge_atTop 1)).exists
  set R := LinearMap.range (f ^ p)
  have hR_inv : ∀ z ∈ R, f z ∈ R := by
    rintro _ ⟨w, rfl⟩
    refine ⟨f w, ?_⟩
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ, ← pow_succ']
  have hinj_R : ∀ z ∈ R, f z = 0 → z = 0 := by
    intro z hzR hz
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    refine Submodule.disjoint_def.1 hpc.disjoint z ?_ hzR
    rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp, hz, map_zero]
  -- An `f`-invariant common kernel of finitely many guard maps.
  let Nk : ℕ → Submodule ℝ (Fin n → ℝ) := fun K =>
    ⨅ (k : ℕ) (_ : k < K), LinearMap.ker (B.toLin' ∘ₗ f ^ k)
  have mem_Nk : ∀ K y, y ∈ Nk K ↔ ∀ k < K, B.mulVec ((f ^ k) y) = 0 := by
    intro K y
    simp [Nk, Submodule.mem_iInf, Matrix.toLin'_apply]
  have Nk_anti : Antitone Nk := fun K K' h y hy =>
    (mem_Nk _ _).2 fun k hk => (mem_Nk _ _).1 hy k (lt_of_lt_of_le hk h)
  obtain ⟨K0, hK0⟩ := IsArtinian.monotone_stabilizes
    (⟨fun K => OrderDual.toDual (Nk K), fun _ _ h => Nk_anti h⟩ :
      ℕ →o (Submodule ℝ (Fin n → ℝ))ᵒᵈ)
  have hstab : ∀ K', K0 ≤ K' → Nk K' = Nk K0 := fun K' h => (hK0 K' h).symm
  set K := K0 + 1
  set N := Nk K
  have hN_inv : ∀ y ∈ N, f y ∈ N := by
    intro y hy
    have hy' : y ∈ Nk (K + 1) := by
      rw [hstab _ (by omega), ← hstab K (by omega)]
      exact hy
    refine (mem_Nk _ _).2 fun k hk => ?_
    have := (mem_Nk _ _).1 hy' (k + 1) (by omega)
    rwa [pow_succ, mul_apply_eq_comp] at this
  -- Guard coordinates.
  let Φ : (Fin n → ℝ) →ₗ[ℝ] (Fin K → Fin m → ℝ) :=
    LinearMap.pi fun k : Fin K => B.toLin' ∘ₗ f ^ (k : ℕ)
  have hΦ_apply : ∀ y (k : Fin K), Φ y k = B.mulVec ((f ^ (k : ℕ)) y) := by
    intro y k
    simp [Φ, Matrix.toLin'_apply]
  have hΦ_ker : ∀ y, Φ y = 0 ↔ y ∈ N := by
    intro y
    constructor
    · intro h
      refine (mem_Nk _ _).2 fun k hk => ?_
      have := congrFun h ⟨k, hk⟩
      rwa [hΦ_apply] at this
    · intro h
      funext k
      rw [hΦ_apply, Pi.zero_apply]
      exact (mem_Nk _ _).1 h k k.2
  have hΦ_zero : ∀ y (k : Fin K), (k : ℕ) = 0 → Φ y k = B.mulVec y := by
    intro y k hk
    rw [hΦ_apply, hk, pow_zero, one_apply_eq_self]
  have hΦf : ∀ y y', Φ y = Φ y' → Φ (f y) = Φ (f y') := by
    intro y y' h
    have h1 : y - y' ∈ N := (hΦ_ker _).1 (by rw [map_sub, h, sub_self])
    have h2 := (hΦ_ker _).2 (hN_inv _ h1)
    rwa [map_sub, map_sub, sub_eq_zero] at h2
  -- The induced linear map `T` on guard coordinates.
  obtain ⟨g, hg⟩ := Φ.rangeRestrict.exists_rightInverse_of_surjective Φ.range_rangeRestrict
  obtain ⟨π, hπ⟩ :=
    (LinearMap.range Φ).subtype.exists_leftInverse_of_injective (LinearMap.range Φ).ker_subtype
  let T : (Fin K → Fin m → ℝ) →ₗ[ℝ] (Fin K → Fin m → ℝ) := Φ ∘ₗ f ∘ₗ g ∘ₗ π
  have hT : ∀ y, T (Φ y) = Φ (f y) := by
    intro y
    apply hΦf
    have h1 : π (Φ y) = Φ.rangeRestrict y :=
      LinearMap.congr_fun hπ (Φ.rangeRestrict y)
    have h2 : (Φ.rangeRestrict (g (Φ.rangeRestrict y)) : Fin K → Fin m → ℝ) =
        Φ.rangeRestrict y := by
      rw [← LinearMap.comp_apply, hg, LinearMap.id_apply]
    simpa [T, h1] using h2
  have hT_cont : Continuous T := LinearMap.continuous_of_finiteDimensional T
  -- The closed cone `D` of nonterminating states in guard coordinates.
  let C' : Set (Fin n → ℝ) := {y | RunsForever A B y ∧ y ∈ R}
  let P : Set (Fin K → Fin m → ℝ) := Φ '' C'
  let D := closure P
  let pos : Set (Fin K → Fin m → ℝ) := {y | ∀ k i, 0 ≤ y k i}
  have hpos_closed : IsClosed pos := by
    simp only [pos, Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun i =>
      isClosed_le continuous_const ((continuous_apply i).comp (continuous_apply k))
  have hD_pos : D ⊆ pos := by
    refine closure_minimal ?_ hpos_closed
    rintro _ ⟨y, ⟨hy, -⟩, rfl⟩ k i
    rw [hΦ_apply]
    exact (hy k i).le
  have hD_range : D ⊆ (R.map Φ : Set (Fin K → Fin m → ℝ)) := by
    refine closure_minimal ?_ (Submodule.isClosed_of_finiteDimensional _)
    rintro _ ⟨y, ⟨-, hyR⟩, rfl⟩
    exact ⟨y, hyR, rfl⟩
  have hTD : ∀ y ∈ D, T y ∈ D := by
    intro y hy
    have hsub : T '' P ⊆ P := by
      rintro _ ⟨_, ⟨y, ⟨hy, hyR⟩, rfl⟩, rfl⟩
      exact ⟨f y, ⟨hrun_f y hy, hR_inv y hyR⟩, (hT y).symm⟩
    exact closure_mono hsub (image_closure_subset_closure_image hT_cont ⟨y, hy, rfl⟩)
  have hsmulD : ∀ c : ℝ, 0 < c → ∀ y ∈ D, c • y ∈ D := by
    intro c hc y hy
    have hsub : (fun z => c • z) '' P ⊆ P := by
      rintro _ ⟨_, ⟨y, ⟨hy, hyR⟩, rfl⟩, rfl⟩
      exact ⟨c • y, ⟨hrun_smul c y hc hy, R.smul_mem c hyR⟩, map_smul Φ c y⟩
    exact closure_mono hsub
      (image_closure_subset_closure_image (continuous_const_smul c) ⟨y, hy, rfl⟩)
  have hC'_convex : Convex ℝ C' := by
    intro y hy z hz a b ha hb hab
    refine ⟨fun k i => ?_, R.add_mem (R.smul_mem a hy.2) (R.smul_mem b hz.2)⟩
    rw [map_add, map_smul, map_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have h1 := hy.1 k i
    have h2 := hz.1 k i
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab
      rw [hab, zero_mul, zero_add, one_mul]
      exact h2
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' h1) (mul_nonneg hb h2.le)
  have hD_convex : Convex ℝ D := (hC'_convex.linear_image Φ).closure
  -- The compact convex slice `S` of coordinate sum one.
  let σ : (Fin K → Fin m → ℝ) → ℝ := fun y => ∑ k, ∑ i, y k i
  have hσ_cont : Continuous σ :=
    continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp (continuous_apply k)
  have hσ_add : ∀ y z, σ (y + z) = σ y + σ z := by
    intro y z
    simp [σ, Finset.sum_add_distrib]
  have hσ_smul : ∀ (c : ℝ) y, σ (c • y) = c * σ y := by
    intro c y
    simp [σ, Finset.mul_sum]
  have hσ_nonneg : ∀ y ∈ pos, ∀ k i, y k i ≤ σ y := by
    intro y hy k i
    calc y k i ≤ ∑ i', y k i' :=
          Finset.single_le_sum (fun i' _ => hy k i') (Finset.mem_univ i)
      _ ≤ σ y := Finset.single_le_sum (f := fun k' => ∑ i', y k' i')
          (fun k' _ => Finset.sum_nonneg fun i' _ => hy k' i') (Finset.mem_univ k)
  have hσ_eq_zero : ∀ y ∈ pos, σ y = 0 → y = 0 := by
    intro y hy h
    funext k i
    exact le_antisymm (by simpa [h] using hσ_nonneg y hy k i) (hy k i)
  let S := D ∩ {y | σ y = 1}
  have hS_closed : IsClosed S := isClosed_closure.inter (isClosed_eq hσ_cont continuous_const)
  have hS_compact : IsCompact S := by
    refine (isCompact_Icc (a := (0 : Fin K → Fin m → ℝ)) (b := 1)).of_isClosed_subset
      hS_closed ?_
    intro y hy
    have hyp := hD_pos hy.1
    have hy1 : σ y = 1 := hy.2
    exact ⟨fun k i => hyp k i, fun k i => by simpa [hy1] using hσ_nonneg y hyp k i⟩
  have hS_convex : Convex ℝ S :=
    hD_convex.inter (convex_hyperplane ⟨hσ_add, hσ_smul⟩ 1)
  have hS_ne : S.Nonempty := by
    have hx1 : (f ^ p) x ∈ C' := ⟨hrun_pow p x hx, LinearMap.mem_range_self _ _⟩
    have hpos1 : 0 < σ (Φ ((f ^ p) x)) := by
      refine Finset.sum_pos (fun k _ => Finset.sum_pos (fun i _ => ?_)
        ⟨⟨0, hm⟩, Finset.mem_univ _⟩) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      rw [hΦ_apply]
      exact hx1.1 k i
    refine ⟨(σ (Φ ((f ^ p) x)))⁻¹ • Φ ((f ^ p) x),
      hsmulD _ (inv_pos.2 hpos1) _ (subset_closure ⟨_, hx1, rfl⟩), ?_⟩
    change σ _ = 1
    rw [hσ_smul, inv_mul_cancel₀ hpos1.ne']
  -- `T` does not vanish on `D \ {0}`.
  set NR := N ⊓ R
  have hNR_inv : ∀ y ∈ NR, f y ∈ NR := fun y hy => ⟨hN_inv y hy.1, hR_inv y hy.2⟩
  have hfr_surj : Function.Surjective (f.restrict hNR_inv) := by
    refine LinearMap.injective_iff_surjective.1 fun a b hab => ?_
    have h := congrArg Subtype.val hab
    simp only [LinearMap.restrict_apply] at h
    have h0 : (a : Fin n → ℝ) - b = 0 :=
      hinj_R _ (R.sub_mem a.2.2 b.2.2) (by rw [map_sub, h, sub_self])
    exact Subtype.ext (sub_eq_zero.1 h0)
  have hTy_ne : ∀ y ∈ D, T y = 0 → y = 0 := by
    intro y hy hTy
    obtain ⟨z, hzR, rfl⟩ := hD_range hy
    rw [hT] at hTy
    have hfz : f z ∈ NR := ⟨(hΦ_ker _).1 hTy, hR_inv z hzR⟩
    obtain ⟨w, hw⟩ := hfr_surj ⟨f z, hfz⟩
    have hw' : f w = f z := congrArg Subtype.val hw
    have h0 : z - w = 0 :=
      hinj_R _ (R.sub_mem hzR w.2.2) (by rw [map_sub, hw', sub_self])
    rw [sub_eq_zero] at h0
    rw [h0]
    exact (hΦ_ker _).2 w.2.1
  have hσT_pos : ∀ y ∈ S, 0 < σ (T y) := by
    intro y hy
    refine lt_of_le_of_ne ?_ fun h => ?_
    · exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => hD_pos (hTD y hy.1) k i
    · have h0 := hTy_ne y hy.1 (hσ_eq_zero _ (hD_pos (hTD y hy.1)) h.symm)
      have hy1 : σ y = 1 := hy.2
      rw [h0] at hy1
      simp [σ] at hy1
  -- Brouwer's fixed-point theorem for the normalised map.
  let F : (Fin K → Fin m → ℝ) → (Fin K → Fin m → ℝ) := fun y => (σ (T y))⁻¹ • T y
  have hF_cont : ContinuousOn F S :=
    ((hσ_cont.comp hT_cont).continuousOn.inv₀ fun y hy => (hσT_pos y hy).ne').smul
      hT_cont.continuousOn
  have hF_maps : Set.MapsTo F S S := by
    intro y hy
    refine ⟨hsmulD _ (inv_pos.2 (hσT_pos y hy)) _ (hTD y hy.1), ?_⟩
    change σ _ = 1
    rw [hσ_smul, inv_mul_cancel₀ (hσT_pos y hy).ne']
  obtain ⟨y, hyS, hFy⟩ :=
    MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint hS_compact hS_convex hS_ne
      hF_cont hF_maps
  set μ := σ (T y)
  have hμ : 0 < μ := hσT_pos y hyS
  have hTy : T y = μ • y := (inv_smul_eq_iff₀ hμ.ne').1 hFy
  have hy_pos : y ∈ pos := hD_pos hyS.1
  have hy_ne : y ≠ 0 := by
    intro h
    have hy1 : σ y = 1 := hyS.2
    rw [h] at hy1
    simp [σ] at hy1
  -- Lift the fixed point to an eigenvector of `f`.
  obtain ⟨z, -, rfl⟩ := hD_range hyS.1
  have hzN : f z - μ • z ∈ N := (hΦ_ker _).1 (by rw [map_sub, map_smul, ← hT, hTy, sub_self])
  let G : Module.End ℝ (Fin n → ℝ) := f - μ • 1
  have hG : ∀ u, G u = f u - μ • u := fun u => by simp [G]
  have hgN : ∀ u ∈ N, G u ∈ N := by
    intro u hu
    simpa [hG] using N.sub_mem (hN_inv u hu) (N.smul_mem μ hu)
  have hB0 : ∀ v, B.mulVec v = Φ v ⟨0, by omega⟩ := fun v => (hΦ_zero v _ rfl).symm
  by_cases hinj : Function.Injective (G.restrict hgN)
  · obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨f z - μ • z, hzN⟩
    have hu' : f u - μ • (u : Fin n → ℝ) = f z - μ • z := by
      simpa [hG] using congrArg Subtype.val hu
    have hΦu : Φ u = 0 := (hΦ_ker _).2 u.2
    have hΦv : Φ (z - u) = Φ z := by rw [map_sub, hΦu, sub_zero]
    refine ⟨μ, z - u, hμ, Module.End.hasEigenvector_iff.2 ⟨?_, ?_⟩, fun i => ?_⟩
    · rw [Module.End.mem_eigenspace_iff, map_sub, smul_sub, sub_eq_sub_iff_sub_eq_sub]
      exact hu'.symm
    · intro h
      exact hy_ne (by rw [← hΦv, h, map_zero])
    · rw [hB0, hΦv]
      exact hy_pos _ i
  · rw [injective_iff_map_eq_zero] at hinj
    push Not at hinj
    obtain ⟨u, hu, hu0⟩ := hinj
    have hu' : f u - μ • (u : Fin n → ℝ) = 0 := by
      simpa [hG] using congrArg Subtype.val hu
    refine ⟨μ, u, hμ, Module.End.hasEigenvector_iff.2 ⟨?_, ?_⟩, fun i => ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      exact sub_eq_zero.1 hu'
    · exact fun h => hu0 (Subtype.ext h)
    · rw [hB0, (hΦ_ker _).2 u.2]
      rfl

/-- For the real homogeneous loop `while (Bx > 0) {x := Ax}`, nontermination yields a
nonzero real eigenvector for a positive eigenvalue whose guard components are nonnegative.
If every such eigenvector has strictly positive guard components, nontermination is
equivalent to an infinite run starting from an eigenvector.

The guard conjunction is nonempty (`0 < m`); with an empty guard, even `A = 0` runs forever
and need not have a positive eigenvalue.

Source: A. Tiwari, "Termination of linear programs", CAV 2004, LNCS 3114, pp. 70–82,
Section 2, Theorems 1–2 and Corollary 2. In Section 2.1 the guard matrix `B` has rational entries;
here `A` and `B` are real matrices. -/
public theorem nonterminating_eigenvector_witness {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m) :
    (Nonterminating A B →
      ∃ (μ : ℝ) (v : Fin n → ℝ),
        0 < μ ∧ Module.End.HasEigenvector A.toLin' μ v ∧ (∀ i : Fin m, 0 ≤ (B.mulVec v) i)) ∧
    ((∀ (μ : ℝ) (v : Fin n → ℝ),
        0 < μ → Module.End.HasEigenvector A.toLin' μ v →
          (∀ i : Fin m, 0 ≤ (B.mulVec v) i) → (∀ i : Fin m, 0 < (B.mulVec v) i)) →
      (Nonterminating A B ↔
        ∃ (μ : ℝ) (v : Fin n → ℝ), Module.End.HasEigenvector A.toLin' μ v ∧ RunsForever A B v)) :=
    by
  refine ⟨fun ⟨x, hx⟩ => exists_eigenvector_of_runsForever A B hm x hx, fun hpos => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨μ, v, hμ, hv, hBv⟩ := exists_eigenvector_of_runsForever A B hm x hx
    refine ⟨μ, v, hv, fun k i => ?_⟩
    rw [hv.pow_apply k, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (pow_pos hμ k) (hpos μ v hμ hv hBv i)
  · rintro ⟨μ, v, -, hv⟩
    exact ⟨v, hv⟩

end HomogeneousLinearLoop
