/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# A continuous representation of a compact group stabilizes a lattice

* `MetaMathlibExt.StableLattice.exists_conj_mem_integralGL`: for an open subring `O` of a
  topological field `K` that is a principal ideal domain with fraction field `K`, a continuous
  homomorphism from a compact group to `GL_n(K)` is conjugate in `GL_n(K)` to one with values in
  `GL_n(O)`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, §6.12, p. 523.
-/

@[expose] public section

set_option autoImplicit false

open Matrix
open scoped Pointwise

namespace MetaMathlibExt.StableLattice

variable {K : Type*} [Field K] (O : Subring K) {n : Type*} [Fintype n] [DecidableEq n]

-- The matrices `A ∈ GL_n(K)` with `A` and `A⁻¹` in `M_n(O)`: `GL_n(O)` inside `GL_n(K)`.
def integralGL : Subgroup (GL n K) where
  carrier := {A | (∀ i j, (A : Matrix n n K) i j ∈ O) ∧
    ∀ i j, ((A⁻¹ : GL n K) : Matrix n n K) i j ∈ O}
  mul_mem' := by
    rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [Units.val_mul, Matrix.mul_apply]
      exact O.sum_mem fun k _ => O.mul_mem (hA i k) (hB k j)
    · rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply]
      exact O.sum_mem fun k _ => O.mul_mem (hB' i k) (hA' k j)
  one_mem' := by
    refine ⟨fun i j => ?_, fun i j => ?_⟩ <;>
    · simp only [inv_one, Units.val_one, Matrix.one_apply]
      split_ifs
      · exact O.one_mem
      · exact O.zero_mem
  inv_mem' := by
    rintro A ⟨hA, hA'⟩
    exact ⟨hA', by simpa using hA⟩

-- `GL_n(O)` is open in `GL_n(K)` when `O` is open in `K`.
theorem isOpen_integralGL [TopologicalSpace K] (hO : IsOpen (O : Set K)) :
    IsOpen (integralGL O (n := n) : Set (GL n K)) := by
  have h1 : ∀ i j, IsOpen {A : GL n K | (A : Matrix n n K) i j ∈ O} := fun i j =>
    hO.preimage (show Continuous fun A : GL n K => (A : Matrix n n K) i j from
      (Units.continuous_val (M := Matrix n n K)).matrix_elem i j)
  have h2 : ∀ i j, IsOpen {A : GL n K | ((A⁻¹ : GL n K) : Matrix n n K) i j ∈ O} := fun i j =>
    hO.preimage (show Continuous fun A : GL n K => ((A⁻¹ : GL n K) : Matrix n n K) i j from
      (Units.continuous_coe_inv (M := Matrix n n K)).matrix_elem i j)
  have : (integralGL O (n := n) : Set (GL n K)) =
      (⋂ i, ⋂ j, {A : GL n K | (A : Matrix n n K) i j ∈ O}) ∩
        ⋂ i, ⋂ j, {A : GL n K | ((A⁻¹ : GL n K) : Matrix n n K) i j ∈ O} := by
    ext A
    simp [integralGL]
  rw [this]
  exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => h1 i j).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => h2 i j)

/-- **A continuous representation of a compact group stabilizes a lattice.** Let `K` be a field
with a topology and `O ⊆ K` an open subring that is a principal ideal domain with field of fractions
`K`; for instance a finite extension of `ℚ_ℓ` and its valuation ring, or a field complete for a
discrete valuation and its valuation ring. Let `Φ` be a compact group whose multiplication is
separately continuous (for instance a compact topological group, such as `Gal(ℚ̄/ℚ)` with its Krull
topology), and `ρ : Φ →* GL_n(K)` a continuous homomorphism. Then there is `P ∈ GL_n(K)` such that
`P⁻¹ ρ(s) P ∈ GL_n(O)` (`integralGL O`: the matrix and its inverse have entries in `O`) for every
`s ∈ Φ`. Equivalently, the columns of `P` are a basis of a `Φ`-stable `O`-lattice.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
(1974), 507–530, §6.12, p. 523, for the `λ`-adic representation of an eigenform, and Remarque 6.4,
p. 521, for the compactness of its image. -/
theorem exists_conj_mem_integralGL [TopologicalSpace K] (hO : IsOpen (O : Set K))
    [IsPrincipalIdealRing O] [IsFractionRing O K] {Φ : Type*} [Group Φ] [TopologicalSpace Φ]
    [CompactSpace Φ] [SeparatelyContinuousMul Φ] (ρ : Φ →* GL n K) (hρ : Continuous ρ) :
    ∃ P : GL n K, ∀ s : Φ, P⁻¹ * ρ s * P ∈ integralGL O := by
  -- Proof: the open subgroup `H = ρ⁻¹(GL_n(O))` has finitely many cosets `s_i H` covering `Φ`.
  -- The `O`-span `L` of the columns of the `ρ(s_i)` is a `Φ`-stable lattice, and the proof takes
  -- for `P` a basis of `L`. This is the proof's choice of witness; the theorem asserts only the
  -- conjugacy, which other matrices `P` may satisfy as well.
  classical
  set H : Subgroup Φ := (integralGL O (n := n)).comap ρ with hHdef
  have hH : IsOpen (H : Set Φ) := (isOpen_integralGL O hO).preimage hρ
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun g : Φ => g • (H : Set Φ))
    (fun g => hH.leftCoset g) (fun x _ => Set.mem_iUnion.2 ⟨x, ⟨1, H.one_mem, mul_one x⟩⟩)
  -- the columns of the `ρ g`, `g ∈ t`
  set col : Φ → n → n → K := fun g j i => (ρ g : Matrix n n K) i j with hcol
  set S : Set (n → K) := (fun gj : Φ × n => col gj.1 gj.2) '' ((t : Set Φ) ×ˢ Set.univ) with hS
  set L : Submodule O (n → K) := Submodule.span O S with hL
  have hsmul : ∀ (c : O) (v : n → K), c • v = (c : K) • v := fun c v => rfl
  have hcolL : ∀ (x : Φ) (j : n), col x j ∈ L := by
    intro x j
    obtain ⟨g, hg, hx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    obtain ⟨h, hhH, rfl⟩ := hx
    have hh : ρ h ∈ integralGL O := hhH
    have hexp : col (g • h) j = ∑ k, (⟨(ρ h : Matrix n n K) k j, hh.1 k j⟩ : O) • col g k := by
      ext i
      simp only [hcol, smul_eq_mul, map_mul, Units.val_mul, Matrix.mul_apply, Finset.sum_apply,
        Pi.smul_apply, hsmul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hexp]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨(g, k), ⟨hg, Set.mem_univ _⟩, rfl⟩
  have hstab : ∀ (x : Φ) (v : n → K), v ∈ L → (ρ x : Matrix n n K) *ᵥ v ∈ L := by
    intro x v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨g, j⟩, -, rfl⟩ := hv
      have : (ρ x : Matrix n n K) *ᵥ col g j = col (x * g) j := by
        ext i
        simp only [hcol, map_mul, Units.val_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [this]
      exact hcolL _ _
    | zero => simp
    | add v w _ _ hv hw => rw [Matrix.mulVec_add]; exact L.add_mem hv hw
    | smul c v _ hv =>
      rw [hsmul, Matrix.mulVec_smul, ← hsmul]
      exact L.smul_mem c hv
  have hstd : ∀ j : n, (Pi.single j 1 : n → K) ∈ L := by
    intro j
    have := hcolL 1 j
    have he : col 1 j = Pi.single j 1 := by
      ext i
      simp only [hcol, map_one, Units.val_one, Matrix.one_apply, Pi.single_apply]
    rwa [he] at this
  -- a basis of `L`
  have : Module.Finite O L := Module.Finite.of_fg (Submodule.fg_span
    (((t.finite_toSet).prod Set.finite_univ).image _))
  have : Module.IsTorsionFree O L := ⟨fun r hr x y hxy => by
    have hr0 : (r : K) ≠ 0 := fun h => hr.ne_zero (Subtype.ext h)
    ext i
    have := congrArg (fun z : L => (z : n → K) i) hxy
    simp only [Submodule.coe_smul, Pi.smul_apply] at this
    exact mul_left_cancel₀ hr0 this⟩
  have : Module.Free O L := Module.free_of_finite_type_torsion_free'
  set b := Module.Free.chooseBasis O L with hb
  have : Fintype (Module.Free.ChooseBasisIndex O L) := Fintype.ofFinite _
  set v : Module.Free.ChooseBasisIndex O L → n → K := fun i => (b i : n → K) with hv
  have hliO : LinearIndependent O v := b.linearIndependent.map' L.subtype (by simp)
  have hliK : LinearIndependent K v := (LinearIndependent.iff_fractionRing O K).1 hliO
  have hspanO : Submodule.span O (Set.range v) = L := by
    have := congrArg (Submodule.map L.subtype) b.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at this
    exact this
  have hspK : ⊤ ≤ Submodule.span K (Set.range v) := by
    rintro w -
    rw [← (Pi.basisFun K n).sum_repr w]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    rw [Pi.basisFun_apply]
    exact Submodule.span_le_restrictScalars O K _ (by rw [hspanO]; exact hstd j)
  set BK := Module.Basis.mk hliK hspK with hBK
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex O L) = Fintype.card n := by
    rw [← Module.finrank_eq_card_basis BK, Module.finrank_fintype_fun_eq_card]
  set B := BK.reindex (Fintype.equivOfCardEq hcard) with hB
  have hBL : ∀ j, B j ∈ L := by
    intro j
    simp only [hB, Module.Basis.reindex_apply, hBK, Module.Basis.mk_apply, hv]
    exact (b _).2
  have hrepr : ∀ w ∈ L, ∀ i, B.repr w i ∈ O := by
    intro w hw i
    obtain ⟨c, hc⟩ : ∃ c, c = b.repr ⟨w, hw⟩ := ⟨_, rfl⟩
    have hw' : w = ∑ k, ((c k : O) : K) • BK k := by
      have := congrArg L.subtype (b.sum_repr ⟨w, hw⟩)
      simp only [map_sum, map_smul, Submodule.subtype_apply] at this
      rw [← this, hc]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hBK, Module.Basis.mk_apply, hsmul]
    rw [hB, Module.Basis.repr_reindex_apply, hw', BK.repr_sum_self]
    exact (c _).2
  -- the change of basis
  set std := Pi.basisFun K n with hstd'
  refine ⟨⟨std.toMatrix B, B.toMatrix std, std.toMatrix_mul_toMatrix_flip B,
    B.toMatrix_mul_toMatrix_flip std⟩, ?_⟩
  have hent : ∀ s : Φ, ∀ i j,
      ((⟨std.toMatrix B, B.toMatrix std, std.toMatrix_mul_toMatrix_flip B,
        B.toMatrix_mul_toMatrix_flip std⟩ : GL n K)⁻¹ * ρ s *
        ⟨std.toMatrix B, B.toMatrix std, std.toMatrix_mul_toMatrix_flip B,
          B.toMatrix_mul_toMatrix_flip std⟩ : GL n K) i j ∈ O := by
    intro s i j
    have hconj := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix B std B std
      (Matrix.toLin' (ρ s : Matrix n n K))
    rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at hconj
    have : ((⟨std.toMatrix B, B.toMatrix std, std.toMatrix_mul_toMatrix_flip B,
        B.toMatrix_mul_toMatrix_flip std⟩ : GL n K)⁻¹ * ρ s *
        ⟨std.toMatrix B, B.toMatrix std, std.toMatrix_mul_toMatrix_flip B,
          B.toMatrix_mul_toMatrix_flip std⟩ : GL n K) =
        LinearMap.toMatrix B B (Matrix.toLin' (ρ s : Matrix n n K)) := by
      rw [← hconj]
      rfl
    rw [this, LinearMap.toMatrix_apply, Matrix.toLin'_apply]
    exact hrepr _ (hstab s _ (hBL j)) i
  intro s
  refine ⟨hent s, fun i j => ?_⟩
  have : (⟨std.toMatrix B, B.toMatrix std, std.toMatrix_mul_toMatrix_flip B,
      B.toMatrix_mul_toMatrix_flip std⟩⁻¹ * ρ s *
      ⟨std.toMatrix B, B.toMatrix std, std.toMatrix_mul_toMatrix_flip B,
        B.toMatrix_mul_toMatrix_flip std⟩ : GL n K)⁻¹ =
      ⟨std.toMatrix B, B.toMatrix std, std.toMatrix_mul_toMatrix_flip B,
        B.toMatrix_mul_toMatrix_flip std⟩⁻¹ * ρ s⁻¹ *
      ⟨std.toMatrix B, B.toMatrix std, std.toMatrix_mul_toMatrix_flip B,
        B.toMatrix_mul_toMatrix_flip std⟩ := by
    rw [map_inv]
    group
  rw [this]
  exact hent s⁻¹ i j

end MetaMathlibExt.StableLattice
