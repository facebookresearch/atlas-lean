/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Control.LinearControllability
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.RingTheory.SimpleModule.Isotypic

import Mathlib.RepresentationTheory.Maschke

/-!
# Permutation symmetry obstructs controllability and observability

`WantedExt.Biology.PermutationSymmetryWanted.nodePermutation` and
`WantedExt.Biology.PermutationSymmetryWanted.nodeRepresentation` describe the orthogonal
node action. `WantedExt.Biology.PermutationSymmetryWanted.isotypicSpaces` describes its
nonzero isotypic components. `WantedExt.Biology.PermutationSymmetryWanted.unobservableSubspace`
and `WantedExt.Biology.PermutationSymmetryWanted.IsObservable` describe observability.

## Main results

* `permutationSymmetry_obstructs_controllability_and_observability`, in the namespace
  `WantedExt.Biology.PermutationSymmetryWanted`,
  proves the individual permutation obstructions and the orthogonal, invariant isotypic
  decomposition with its input and output block obstructions.

The private proof helpers are:

* `WantedExt.Biology.PermutationSymmetryWanted.nodePermutation_ne_id`
* `WantedExt.Biology.PermutationSymmetryWanted.kalman_le_invariant`
* `WantedExt.Biology.PermutationSymmetryWanted.equivariantEnd`
* `WantedExt.Biology.PermutationSymmetryWanted.isotypic_invariant`
* `WantedExt.Biology.PermutationSymmetryWanted.component_map_eq`
* `WantedExt.Biology.PermutationSymmetryWanted.isotypic_orthogonal`
* `WantedExt.Biology.PermutationSymmetryWanted.adapted_span`
* `WantedExt.Biology.PermutationSymmetryWanted.isotypic_decomposition`
* `WantedExt.Biology.PermutationSymmetryWanted.orthogonal_of_rows`
* `WantedExt.Biology.PermutationSymmetryWanted.block_obstructions`

## References

A. J. Whalen, S. N. Brennan, T. D. Sauer and S. J. Schiff, "Observability and
controllability of nonlinear networks: the role of symmetry", Physical Review X 5 (2015),
011005, Sections II and V, Equations (19)–(29), https://doi.org/10.1103/PhysRevX.5.011005;
H. Rubin and H. E. Meadows, "Controllability and observability in linear time-variable
networks with arbitrary symmetry groups", Bell System Technical Journal 51 (1972), 507–542.
-/

@[expose] public section

namespace WantedExt.Biology.PermutationSymmetryWanted

open MathlibExt.Analysis.Control

/-- The orthogonal node action, with `(P x) i = x (σ⁻¹ i)`. -/
noncomputable def nodePermutation (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ

/-- The natural real representation of a group of node permutations. -/
noncomputable def nodeRepresentation (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) :
    Representation ℝ G (EuclideanSpace ℝ (Fin n)) where
  toFun g := (nodePermutation n g.val).toLinearMap
  map_one' := by
    ext x i
    rfl
  map_mul' g h := by
    ext x i
    simp [nodePermutation, Equiv.piCongrLeft', Equiv.Perm.mul_def]

/-- The nonzero real isotypic components, transported from the group-algebra module. -/
noncomputable def isotypicSpaces (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) :
    Set (Submodule ℝ (EuclideanSpace ℝ (Fin n))) :=
  let ρ := nodeRepresentation n G
  (fun S : Submodule (MonoidAlgebra ℝ G) ρ.asModule =>
    (Subrepresentation.ofSubmodule' (ρ := ρ) S).toSubmodule) ''
      isotypicComponents (MonoidAlgebra ℝ G) ρ.asModule

/-- The states invisible to the first `n` output derivatives, including the output itself. -/
def unobservableSubspace (n q : ℕ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin q)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  ⨅ k : Fin n, LinearMap.ker (C.toLinearMap.comp (A ^ k.val).toLinearMap)

/-- `(A, C)` is observable when its unobservable subspace `unobservableSubspace n q A C`
is zero. -/
def IsObservable (n q : ℕ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin q)) : Prop :=
  unobservableSubspace n q A C = ⊥

private theorem nodePermutation_ne_id (n : ℕ) (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) :
    (nodePermutation n σ).toLinearMap ≠ LinearMap.id := by
  intro h
  apply hσ
  apply Equiv.ext
  intro i
  have hi := congrArg (fun f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) =>
    f (EuclideanSpace.single i 1) (σ i)) h
  simpa [nodePermutation, EuclideanSpace.piLpCongrLeft_single, PiLp.single_apply] using hi

private theorem kalman_le_invariant (n p : ℕ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hB : ∀ u, B u ∈ W) (hA : ∀ x ∈ W, A x ∈ W) : kalmanSubspace A B ≤ W := by
  apply Submodule.span_le.mpr
  rintro x ⟨k, hk, u, rfl⟩
  clear hk
  induction k with
  | zero => simpa using hB u
  | succ k ih => simpa [pow_succ', mul_apply_eq_comp] using hA _ ih

private noncomputable def equivariantEnd (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hf : ∀ g : G, ∀ x, f (nodeRepresentation n G g x) = nodeRepresentation n G g (f x)) :
    Module.End (MonoidAlgebra ℝ G) (nodeRepresentation n G).asModule :=
  MonoidAlgebra.equivariantOfLinearOfComm
    ((nodeRepresentation n G).asModuleEquiv.symm.toLinearMap.comp
      (f.comp (nodeRepresentation n G).asModuleEquiv.toLinearMap)) (by
        intro g x
        apply (nodeRepresentation n G).asModuleEquiv.injective
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
          Representation.asAlgebraHom_single, LinearMap.smul_apply, one_smul] using
          hf g ((nodeRepresentation n G).asModuleEquiv x))

private theorem isotypic_invariant (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n)))
    (S : Submodule (MonoidAlgebra ℝ G) (nodeRepresentation n G).asModule)
    (hS : S ∈ isotypicComponents (MonoidAlgebra ℝ G) (nodeRepresentation n G).asModule)
    (f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hf : ∀ g : G, ∀ x, f (nodeRepresentation n G g x) = nodeRepresentation n G g (f x))
    (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ (Subrepresentation.ofSubmodule' S).toSubmodule) :
    f x ∈ (Subrepresentation.ofSubmodule' S).toSubmodule :=
  Submodule.IsFullyInvariant.of_mem_isotypicComponents hS (equivariantEnd n G f hf) hx

private theorem component_map_eq (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n)))
    (S : Submodule (MonoidAlgebra ℝ G) (nodeRepresentation n G).asModule) (g : G) :
    (Subrepresentation.ofSubmodule' S).toSubmodule.map (nodePermutation n g.val).toLinearMap =
      (Subrepresentation.ofSubmodule' S).toSubmodule := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    exact (Subrepresentation.ofSubmodule' S).apply_mem_toSubmodule g
  · intro x hx
    refine Submodule.mem_map.mpr ⟨nodeRepresentation n G g⁻¹ x,
      (Subrepresentation.ofSubmodule' S).apply_mem_toSubmodule g⁻¹ hx, ?_⟩
    change nodeRepresentation n G g (nodeRepresentation n G g⁻¹ x) = x
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

private theorem isotypic_orthogonal (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n)))
    (S U : Submodule (MonoidAlgebra ℝ G) (nodeRepresentation n G).asModule)
    (hS : S ∈ isotypicComponents (MonoidAlgebra ℝ G) (nodeRepresentation n G).asModule)
    (hU : U ∈ isotypicComponents (MonoidAlgebra ℝ G) (nodeRepresentation n G).asModule)
    (hne : S ≠ U) :
    (Subrepresentation.ofSubmodule' S).toSubmodule ≤
      (Subrepresentation.ofSubmodule' U).toSubmoduleᗮ := by
  let V := (Subrepresentation.ofSubmodule' U).toSubmodule
  have hproj : ∀ g : G, ∀ x, V.starProjection (nodeRepresentation n G g x) =
      nodeRepresentation n G g (V.starProjection x) := by
    intro g x
    have h := (nodePermutation n g.val).toLinearIsometry.map_starProjection V x
    change nodeRepresentation n G g (V.starProjection x) =
      (V.map (nodePermutation n g.val).toLinearMap).starProjection
        (nodeRepresentation n G g x) at h
    dsimp only [V] at h ⊢
    simpa only [component_map_eq n G U g] using h.symm
  have hdis : Disjoint S U :=
    (sSupIndep_isotypicComponents (MonoidAlgebra ℝ G)
      (nodeRepresentation n G).asModule).pairwiseDisjoint hS hU hne
  intro x hx
  apply V.starProjection_apply_eq_zero_iff.mp
  have hs := isotypic_invariant n G S hS V.starProjection.toLinearMap hproj x hx
  have hu := V.starProjection_apply_mem x
  have hreal : (Subrepresentation.ofSubmodule' S).toSubmodule ⊓ V = ⊥ := by
    change (S ⊓ U).restrictScalars ℝ = ⊥
    rw [hdis.eq_bot]
    rfl
  have hz : V.starProjection x ∈ (Subrepresentation.ofSubmodule' S).toSubmodule ⊓ V := ⟨hs, hu⟩
  rw [hreal] at hz
  exact (Submodule.mem_bot ℝ).mp hz

private theorem adapted_span (n r : ℕ)
    (W : Fin r → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (α : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (block : Fin n → Fin r)
    (horth : Pairwise (fun j k => W j ≤ (W k)ᗮ))
    (hα : ∀ i, α i ∈ W (block i)) (j : Fin r) :
    W j = Submodule.span ℝ (α '' {i | block i = j}) := by
  classical
  apply le_antisymm
  · intro x hx
    rw [← α.sum_repr' x]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : block i = j
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have hz : inner ℝ (α i) x = 0 := horth (Ne.symm hi) hx (α i) (hα i)
      simp only [hz, zero_smul, Submodule.zero_mem]
  · apply Submodule.span_le.mpr
    rintro x ⟨i, hi, rfl⟩
    change block i = j at hi
    rw [← hi]
    exact hα i

private theorem isotypic_decomposition (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : ∀ g : G, (nodePermutation n g.val).toContinuousLinearMap * A =
      A * (nodePermutation n g.val).toContinuousLinearMap) :
    ∃ (r : ℕ) (W : Fin r → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
      (α : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (block : Fin n → Fin r),
      Set.range W = isotypicSpaces n G ∧ Function.Injective W ∧
      (⨆ j, W j) = ⊤ ∧ Pairwise (fun j k => W j ≤ (W k)ᗮ) ∧
      (∀ j, W j ≠ ⊥ ∧ ∀ x, x ∈ W j → A x ∈ W j) ∧
      (∀ j, W j = Submodule.span ℝ (α '' {i | block i = j})) ∧
      (∀ i j, block i ≠ block j → inner ℝ (α i) (A (α j)) = 0) := by
  classical
  let ρ := nodeRepresentation n G
  let : NeZero (Nat.card G : ℝ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  let : IsNoetherian (MonoidAlgebra ℝ G) ρ.asModule := isNoetherian_of_tower ℝ inferInstance
  let ι := isotypicComponents (MonoidAlgebra ℝ G) ρ.asModule
  let : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let W : Fin (Fintype.card ι) → Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun j => (Subrepresentation.ofSubmodule' (e.symm j).val).toSubmodule
  have hrange : Set.range W = isotypicSpaces n G := by
    ext V
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨(e.symm j).val, (e.symm j).property, rfl⟩
    · rintro ⟨S, hS, rfl⟩
      exact ⟨e ⟨S, hS⟩, by simp [W]⟩
  have hinj : Function.Injective W := by
    intro j k hjk
    apply e.symm.injective
    apply Subtype.ext
    exact Submodule.restrictScalars_injective ℝ (MonoidAlgebra ℝ G) ρ.asModule hjk
  have htop : (⨆ j, W j) = ⊤ := by
    have hraw : (⨆ c : ι, c.val) = ⊤ :=
      (sSup_eq_iSup' _).symm.trans (sSup_isotypicComponents (MonoidAlgebra ℝ G) ρ.asModule)
    change (⨆ j, (e.symm j).val.restrictScalars ℝ) = ⊤
    calc
      _ = ⨆ c : ι, c.val.restrictScalars ℝ := e.symm.iSup_comp
      _ = ⊤ := by rw [← Submodule.restrictScalars_iSup, hraw]; rfl
  have horth : Pairwise (fun j k => W j ≤ (W k)ᗮ) := by
    intro j k hjk
    exact isotypic_orthogonal n G _ _ (e.symm j).property (e.symm k).property
      (fun h => hjk (e.symm.injective (Subtype.ext h)))
  have hnonzero (j : Fin (Fintype.card ι)) : W j ≠ ⊥ := by
    intro hj
    have hs : (e.symm j).val = ⊥ := by
      apply Submodule.restrictScalars_injective ℝ (MonoidAlgebra ℝ G) ρ.asModule
      exact hj
    exact (bot_lt_isotypicComponents (e.symm j).property).ne' hs
  have hinvar (j : Fin (Fintype.card ι)) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ W j) :
      A x ∈ W j := by
    apply isotypic_invariant n G _ (e.symm j).property A.toLinearMap _ x hx
    intro g y
    exact (congrArg (fun f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => f y)
      (hA g)).symm
  have hfamily : OrthogonalFamily ℝ (fun j => W j) (fun j => (W j).subtypeₗᵢ) :=
    OrthogonalFamily.of_pairwise horth
  have hinternal : DirectSum.IsInternal W :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hfamily.independent htop
  let α : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    hinternal.subordinateOrthonormalBasis (by simp) hfamily
  let block := fun i : Fin n => hinternal.subordinateOrthonormalBasisIndex (by simp) i hfamily
  have hα (i : Fin n) : α i ∈ W (block i) :=
    hinternal.subordinateOrthonormalBasis_subordinate (by simp) i hfamily
  refine ⟨Fintype.card ι, W, α, block, hrange, hinj, htop, horth,
    fun j => ⟨hnonzero j, hinvar j⟩, adapted_span n _ W α block horth hα, ?_⟩
  intro i j hij
  exact horth hij.symm (hinvar _ _ (hα j)) (α i) (hα i)

private theorem orthogonal_of_rows (n r : ℕ)
    (W : Fin r → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (α : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (block : Fin n → Fin r)
    (hspan : ∀ j, W j = Submodule.span ℝ (α '' {i | block i = j})) (j : Fin r)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ∀ i, block i = j → inner ℝ (α i) x = 0) :
    x ∈ (W j)ᗮ := by
  rw [hspan j]
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨i, hi, rfl⟩ := hy; exact hx i hi
  | zero => simp
  | add y z hy hz ihy ihz => simp only [inner_add_left, ihy, ihz, add_zero]
  | smul a y hy ih => simp only [inner_smul_left, ih, mul_zero]

private theorem block_obstructions (n p q r : ℕ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (T : ℝ) (hT : 0 < T)
    (W : Fin r → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (α : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (block : Fin n → Fin r)
    (horth : Pairwise (fun j k => W j ≤ (W k)ᗮ))
    (hinvar : ∀ j, W j ≠ ⊥ ∧ ∀ x, x ∈ W j → A x ∈ W j)
    (hspan : ∀ j, W j = Submodule.span ℝ (α '' {i | block i = j})) (j : Fin r) :
    ((∀ i, block i = j → ∀ u, inner ℝ (α i) (B u) = 0) →
      kalmanSubspace A B ≤ (W j)ᗮ ∧ ¬ IsControllableOn A B T) ∧
    ((∀ i, block i = j → C (α i) = 0) →
      W j ≤ unobservableSubspace n q A C ∧ ¬ IsObservable n q A C) := by
  classical
  have hα (i : Fin n) : α i ∈ W (block i) := by
    rw [hspan]
    exact Submodule.subset_span ⟨i, rfl, rfl⟩
  constructor
  · intro hrows
    have hperp : ∀ x, x ∈ (W j)ᗮ → A x ∈ (W j)ᗮ := by
      intro x hx
      rw [← α.sum_repr' x, map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul]
      by_cases hi : block i = j
      · have hz : inner ℝ (α i) x = 0 := hx (α i) (hi ▸ hα i)
        simp only [hz, zero_smul, Submodule.zero_mem]
      · exact Submodule.smul_mem _ _ (horth hi ((hinvar _).2 _ (hα i)))
    have hle := kalman_le_invariant n p A B ((W j)ᗮ)
      (fun u => orthogonal_of_rows n r W α block hspan j (B u) (fun i hi => hrows i hi u)) hperp
    refine ⟨hle, ?_⟩
    intro hc
    have ht := (isControllableOn_iff_kalman A B hT).mp hc
    exact (hinvar j).1 ((Submodule.orthogonal_eq_top_iff (W j)).mp (top_le_iff.mp (ht ▸ hle)))
  · intro hcols
    have hC : ∀ x, x ∈ W j → C x = 0 := by
      intro x hx
      have hle : W j ≤ LinearMap.ker C.toLinearMap := by
        rw [hspan]
        apply Submodule.span_le.mpr
        rintro x ⟨i, hi, rfl⟩
        exact hcols i hi
      exact hle hx
    have hle : W j ≤ unobservableSubspace n q A C := by
      intro x hx
      rw [unobservableSubspace]
      apply (Submodule.mem_iInf _).mpr
      intro k
      apply hC
      have hp (m : ℕ) : (A ^ m) x ∈ W j := by
        induction m with
        | zero => simpa using hx
        | succ m ih => simpa [pow_succ', mul_apply_eq_comp] using (hinvar j).2 _ ih
      exact hp k.val
    exact ⟨hle, fun hobs => (hinvar j).1 (le_bot_iff.mp (hobs ▸ hle))⟩

/-- For the real system `ẋ = A x + B u`, `y = C x`, a nonidentity node permutation `P`
commuting with `A` obstructs controllability when `P B = B`: the Kalman subspace lies in the
proper fixed space of `P`. It obstructs observability when `C P = C`: the nonzero range of
`P - I` lies in the unobservable subspace. Controllability uses continuous controls on a
positive horizon `T`, as in `isControllableOn_iff_kalman`.

For any group of node permutations commuting with `A`, the nonzero real isotypic components
form an orthogonal direct sum and are `A`-invariant. Such a group is finite because there are
finitely many nodes. An adapted orthonormal basis `α`, partitioned by `block`, gives
`Âᵢⱼ = ⟪α i, A (α j)⟫`, with entries zero between distinct blocks; these are the entries of
`α† A α`. The input rows are `B̂ᵢ u = ⟪α i, B u⟫`, and the output columns are `Ĉᵢ = C (α i)`.
A block with all input rows zero is unreachable, and a block with all output columns zero
is unobservable; either nonzero block prevents the corresponding whole-system property.

Sources: A. J. Whalen, S. N. Brennan, T. D. Sauer and S. J. Schiff, "Observability and
controllability of nonlinear networks: the role of symmetry", Physical Review X 5 (2015),
011005, Sections II and V, Equations (19)–(29), https://doi.org/10.1103/PhysRevX.5.011005;
H. Rubin and H. E. Meadows, "Controllability and observability in linear time-variable
networks with arbitrary symmetry groups", Bell System Technical Journal 51 (1972), 507–542. -/
public theorem permutationSymmetry_obstructs_controllability_and_observability
    (n p q : ℕ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (T : ℝ) (hT : 0 < T) :
    (∀ σ : Equiv.Perm (Fin n), σ ≠ 1 →
      let P := (nodePermutation n σ).toContinuousLinearMap
      P * A = A * P →
        (P.comp B = B →
          kalmanSubspace A B ≤ Module.End.eigenspace P.toLinearMap 1 ∧
          Module.End.eigenspace P.toLinearMap 1 ≠ ⊤ ∧ ¬ IsControllableOn A B T) ∧
        (C.comp P = C →
          LinearMap.range (P.toLinearMap - LinearMap.id) ≠ ⊥ ∧
          LinearMap.range (P.toLinearMap - LinearMap.id) ≤ unobservableSubspace n q A C ∧
          ¬ IsObservable n q A C)) ∧
    (∀ G : Subgroup (Equiv.Perm (Fin n)),
      (∀ g : G, (nodePermutation n g.val).toContinuousLinearMap * A =
        A * (nodePermutation n g.val).toContinuousLinearMap) →
      ∃ (r : ℕ) (W : Fin r → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
        (α : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
        (block : Fin n → Fin r),
        Set.range W = isotypicSpaces n G ∧ Function.Injective W ∧
        (⨆ j : Fin r, W j) = ⊤ ∧
        Pairwise (fun j k : Fin r => W j ≤ (W k)ᗮ) ∧
        (∀ j : Fin r, W j ≠ ⊥ ∧
          ∀ x : EuclideanSpace ℝ (Fin n), x ∈ W j → A x ∈ W j) ∧
        (∀ j : Fin r, W j = Submodule.span ℝ (α '' {i : Fin n | block i = j})) ∧
        (∀ i j : Fin n, block i ≠ block j → inner ℝ (α i) (A (α j)) = 0) ∧
        (∀ j : Fin r,
          ((∀ i : Fin n, block i = j →
              ∀ u : EuclideanSpace ℝ (Fin p), inner ℝ (α i) (B u) = 0) →
            kalmanSubspace A B ≤ (W j)ᗮ ∧ ¬ IsControllableOn A B T) ∧
          ((∀ i : Fin n, block i = j → C (α i) = 0) →
            W j ≤ unobservableSubspace n q A C ∧ ¬ IsObservable n q A C)))
    := by
  constructor
  · intro σ hσ P hPA
    have hP : P.toLinearMap ≠ LinearMap.id := by
      simpa [P] using nodePermutation_ne_id n σ hσ
    have hcomm : Commute P A := hPA
    have hpow (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : P ((A ^ k) x) = (A ^ k) (P x) := by
      simpa only [mul_apply_eq_comp] using
        congrArg (fun f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => f x)
          (hcomm.pow_right k).eq
    constructor
    · intro hPB
      have hle : kalmanSubspace A B ≤ Module.End.eigenspace P.toLinearMap 1 := by
        apply kalman_le_invariant n p A B
        · intro u
          rw [Module.End.mem_eigenspace_iff, one_smul]
          exact congrArg
            (fun f : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n) => f u) hPB
        · intro x hx
          rw [Module.End.mem_eigenspace_iff, one_smul] at hx ⊢
          change P x = x at hx
          change P (A x) = A x
          simpa [hx] using hpow 1 x
      have hproper : Module.End.eigenspace P.toLinearMap 1 ≠ ⊤ := by
        intro htop
        apply hP
        apply LinearMap.ext
        intro x
        have hx : x ∈ Module.End.eigenspace P.toLinearMap 1 := htop ▸ Submodule.mem_top
        simpa only [Module.End.mem_eigenspace_iff, one_smul, LinearMap.id_apply] using hx
      refine ⟨hle, hproper, ?_⟩
      intro hcontrol
      have htop := (isControllableOn_iff_kalman A B hT).mp hcontrol
      exact hproper (top_le_iff.mp (htop ▸ hle))
    · intro hCP
      have hrange : LinearMap.range (P.toLinearMap - LinearMap.id) ≠ ⊥ := by
        intro hzero
        apply hP
        exact sub_eq_zero.mp (LinearMap.range_eq_bot.mp hzero)
      have hle : LinearMap.range (P.toLinearMap - LinearMap.id) ≤ unobservableSubspace n q A C := by
        rintro x ⟨y, rfl⟩
        rw [unobservableSubspace]
        refine (Submodule.mem_iInf _).mpr ?_
        intro k
        change C ((A ^ k.val) (P y - y)) = 0
        rw [map_sub, map_sub, ← hpow]
        have h := congrArg (fun f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin q) =>
          f ((A ^ k.val) y)) hCP
        change C (P ((A ^ k.val) y)) = C ((A ^ k.val) y) at h
        rw [h, sub_self]
      refine ⟨hrange, hle, ?_⟩
      intro hobs
      exact hrange (le_bot_iff.mp (hobs ▸ hle))
  · intro G hG
    obtain ⟨r, W, α, block, hrange, hinj, htop, horth, hinvar, hspan, hcross⟩ :=
      isotypic_decomposition n G A hG
    exact ⟨r, W, α, block, hrange, hinj, htop, horth, hinvar, hspan, hcross,
      block_obstructions n p q r A B C T hT W α block horth hinvar hspan⟩

end WantedExt.Biology.PermutationSymmetryWanted
