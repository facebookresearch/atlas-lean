/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.HypercubicLattice
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.FinRange

/-!
# Translation-invariant nearest-neighbour lattice Hamiltonians

In the configuration basis, a local matrix acts only between configurations that agree outside
its support. This realizes the same local interactions on chains and squares of all sizes, with
no bonds across the boundary.

To prove convergence of the square ground energy per site, first shift the local terms to be
positive. A square of side `n` contains `(n / m)²` disjoint full squares of side `m`. Embedding
the smaller Hamiltonians preserves their scalar lower bounds, and every omitted term is positive.
For each fixed `m`, the tiles occupy an asymptotic fraction one of the large square. The shifted
energy density thus tends to the supremum of its finite-volume values. Undoing the shift subtracts
a convergent scalar density, since the square has `n²` sites and `2n(n − 1)` bonds.

## References

- [T. Cubitt, D. Perez-Garcia and M. M. Wolf, *Undecidability of the Spectral Gap*
  (§1.1, (1.3))][cubitt2022gap].
- [T. Cubitt, D. Perez-Garcia and M. M. Wolf, *Undecidability of the Spectral Gap (full version)*
  (arXiv v5)][cubitt2022gapv5].
- [J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, *Undecidability of the Spectral Gap in
  One Dimension*][bausch2020gap].
- [J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, *Undecidability of the Spectral Gap in
  One Dimension* (arXiv v2, introduction, (1))][bausch2020gapv2].
-/

open Filter Topology
open scoped ComplexOrder

namespace WantedExt.Physics

namespace LatticeHamiltonian

noncomputable section

@[expose] public section

/-- Coordinates of `{1, …, L}^r`, with `Fin L` shifted by one in `position`. -/
abbrev FiniteSite (r L : ℕ) := Fin r → Fin L

/-- Inclusion of the finite system into the existing integer lattice. -/
def position {r L : ℕ} (k : FiniteSite r L) : StatMech.Lattice.Site r :=
  fun a => (k a : ℕ) + (1 : ℤ)

/-- Each open-boundary bond is oriented in its increasing coordinate direction and counted once. -/
def bonds {r L : ℕ} (a : Fin r) : Finset (FiniteSite r L × FiniteSite r L) := by
  classical
  exact Finset.univ.filter fun p =>
    (StatMech.Lattice.hypercubicLattice r).Adj (position p.1) (position p.2) ∧
      (p.1 a : ℕ) + 1 = (p.2 a : ℕ) ∧ ∀ b, b ≠ a → p.1 b = p.2 b

/-- A local site carries `ℂ^d` with its Euclidean inner product. -/
abbrev LocalHilbert (d : ℕ) := EuclideanSpace ℂ (Fin d)

/-- Product-basis labels, one local basis index per site. -/
abbrev Configuration (d r L : ℕ) := FiniteSite r L → Fin d

/-- The many-site Hilbert space in its orthonormal product basis. -/
abbrev SystemHilbert (d r L : ℕ) := EuclideanSpace ℂ (Configuration d r L)

/-- The tensor product of the copies of the local Hilbert space. -/
abbrev TensorHilbert (d r L : ℕ) :=
  PiTensorProduct ℂ (fun _ : FiniteSite r L => LocalHilbert d)

/-- The standard tensor-product basis identifies the tensor product with configuration vectors. -/
def tensorCoordinates (d r L : ℕ) : TensorHilbert d r L ≃ₗ[ℂ] SystemHilbert d r L :=
  (Basis.piTensorProduct (fun _ : FiniteSite r L =>
    (EuclideanSpace.basisFun (Fin d) ℂ).toBasis)).equivFun.trans
      (WithLp.linearEquiv 2 ℂ (Configuration d r L → ℂ)).symm

abbrev OnSiteMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

abbrev TwoSiteMatrix (d : ℕ) := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

abbrev SystemMatrix (d r L : ℕ) := Matrix (Configuration d r L) (Configuration d r L) ℂ

/-- The local matrix on `k`, tensored with the identity on every other site. -/
def onSite {d r L : ℕ} (A : OnSiteMatrix d) (k : FiniteSite r L) : SystemMatrix d r L := by
  classical
  exact fun s t => A (s k) (t k) *
    ∏ x ∈ Finset.univ.erase k, (if s x = t x then (1 : ℂ) else 0)

/-- The ordered two-site matrix on `k, l`, tensored with the identity off these sites. -/
def onBond {d r L : ℕ} (A : TwoSiteMatrix d) (k l : FiniteSite r L) :
    SystemMatrix d r L := by
  classical
  exact fun s t => A (s k, s l) (t k, t l) *
    ∏ x ∈ (Finset.univ.erase k).erase l, (if s x = t x then (1 : ℂ) else 0)

/-- Fixed on-site and directional matrices repeated at every site and open-boundary bond. -/
def hamiltonian {d r : ℕ} (L : ℕ) (h₁ : OnSiteMatrix d)
    (h₂ : Fin r → TwoSiteMatrix d) : SystemMatrix d r L :=
  (∑ a : Fin r, ∑ p ∈ bonds (L := L) a, onBond (h₂ a) p.1 p.2) +
    ∑ k : FiniteSite r L, onSite h₁ k

/-- The square-lattice Hamiltonian: `hRow` on every bond within a row, `hCol` on every bond within
a column, and `h₁` on every site. Coordinate `0` varies the column within a row; coordinate `1`
varies the row within a column. -/
def squareHamiltonian {d : ℕ} (L : ℕ) (h₁ : OnSiteMatrix d)
    (hRow hCol : TwoSiteMatrix d) : SystemMatrix d 2 L :=
  hamiltonian L h₁ ![hRow, hCol]

/-- The chain Hamiltonian: `h₂` on every pair of consecutive sites `(i, i + 1)` for
`i = 1, …, N - 1`, plus `h₁` on every site. -/
def chainHamiltonian {d : ℕ} (N : ℕ) (h₁ : OnSiteMatrix d)
    (h₂ : TwoSiteMatrix d) : SystemMatrix d 1 N :=
  hamiltonian N h₁ (fun _ => h₂)

/-- The square-lattice local interaction strength: the maximum of the Euclidean operator norms of
`hRow`, `hCol` and `h₁`. -/
def localInteractionStrength {d : ℕ} (h₁ : OnSiteMatrix d)
    (hRow hCol : TwoSiteMatrix d) : ℝ :=
  max ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d × Fin d) hRow‖
    (max ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d × Fin d) hCol‖
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) h₁‖)

/-- Real parts of characteristic roots sorted increasingly, retaining their multiplicities.
For the Hermitian Hamiltonians below these are precisely the real eigenvalues. -/
def energyLevels {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) : List ℝ :=
  (H.charpoly.roots.map Complex.re).sort (· ≤ ·)

/-- The lowest eigenvalue; the default is unused for the permitted nonempty systems. -/
def groundEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) : ℝ :=
  (energyLevels H).getD 0 0

/-- Difference of the two lowest eigenvalues, counted with multiplicity.
The defaults are unused when `d ≥ 2` and the size is permitted. -/
def spectralGap {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) : ℝ :=
  (energyLevels H).getD 1 0 - groundEnergy H

/-- Frustration-freeness of a finite system: every summand is positive semidefinite and
its ground-state energy vanishes. -/
def IsFrustrationFree {d r : ℕ} (L : ℕ) (h₁ : OnSiteMatrix d)
    (h₂ : Fin r → TwoSiteMatrix d) : Prop :=
  (∀ k : FiniteSite r L, (onSite h₁ k).PosSemidef) ∧
    (∀ a : Fin r, ∀ p ∈ bonds (L := L) a, (onBond (h₂ a) p.1 p.2).PosSemidef) ∧
    groundEnergy (hamiltonian L h₁ h₂) = 0

/-- The matrix of a fixed product basis, obtained from one unitary local basis
at each lattice site. -/
def productBasis {d r : ℕ} (L : ℕ)
    (U : StatMech.Lattice.Site r → Matrix.unitaryGroup (Fin d) ℂ) : SystemMatrix d r L :=
  fun s t => ∏ k : FiniteSite r L, (U (position k)).val (s k) (t k)

/-- Diagonality in the orthonormal basis with change-of-basis matrix `B`. -/
def DiagonalIn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : Prop :=
  ∀ s t, s ≠ t → (B.conjTranspose * A * B) s t = 0

/-- Classical families have all summands diagonal in one fixed product basis, shared by every
system size. The local basis may depend on the lattice site, but not on the term or the size. -/
def IsClassical {d r : ℕ} (minSize : ℕ) (h₁ : OnSiteMatrix d)
    (h₂ : Fin r → TwoSiteMatrix d) : Prop :=
  ∃ U : StatMech.Lattice.Site r → Matrix.unitaryGroup (Fin d) ℂ,
    ∀ L : ℕ, minSize ≤ L →
      (∀ k : FiniteSite r L, DiagonalIn (onSite h₁ k) (productBasis L U)) ∧
        ∀ a : Fin r, ∀ p ∈ bonds (L := L) a,
          DiagonalIn (onBond (h₂ a) p.1 p.2) (productBasis L U)

/-- The finite-dimensional spectral properties, including at least two levels and the exact
multiplicity-preserving list obtained by reversing Mathlib's decreasing eigenvalue list. -/
def SystemProperties {d r : ℕ} (L : ℕ) (h₁ : OnSiteMatrix d)
    (h₂ : Fin r → TwoSiteMatrix d) : Prop :=
  Function.Injective (position (r := r) (L := L)) ∧
    Set.range (position (r := r) (L := L)) =
      {k : StatMech.Lattice.Site r | ∀ a, 1 ≤ k a ∧ k a ≤ (L : ℤ)} ∧
    (∀ k l : FiniteSite r L,
      (StatMech.Lattice.hypercubicLattice r).Adj (position k) (position l) ↔
        ∃ a : Fin r, (k, l) ∈ bonds a ∨ (l, k) ∈ bonds a) ∧
    Fintype.card (FiniteSite r L) = L ^ r ∧
    Module.finrank ℂ (SystemHilbert d r L) = d ^ (L ^ r) ∧
    2 ≤ Module.finrank ℂ (SystemHilbert d r L) ∧
    ∃ hH : (hamiltonian L h₁ h₂).IsHermitian,
      energyLevels (hamiltonian L h₁ h₂) = List.ofFn (fun i => hH.eigenvalues₀ i.rev) ∧
        (energyLevels (hamiltonian L h₁ h₂)).Pairwise (· ≤ ·) ∧
        (energyLevels (hamiltonian L h₁ h₂)).length = d ^ (L ^ r) ∧
        2 ≤ (energyLevels (hamiltonian L h₁ h₂)).length ∧
        0 ≤ spectralGap (hamiltonian L h₁ h₂)

end

end

-- `DiagonalIn` retains the public `[DecidableEq ι]` parameter. Matrix multiplication uses only
-- `Fintype ι`, and its off-diagonal condition is propositional, so the body does not need it.
attribute [nolint unusedArguments] DiagonalIn

open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker

private lemma position_inj {r L : ℕ} : Function.Injective (position (r := r) (L := L)) := by
  intro k l h
  funext a
  have ha := congrFun h a
  apply Fin.ext
  simpa [position] using ha

private lemma range_position (r L : ℕ) : Set.range (position (r := r) (L := L)) =
    {k : StatMech.Lattice.Site r | ∀ a, 1 ≤ k a ∧ k a ≤ (L : ℤ)} := by
  ext k
  constructor
  · rintro ⟨x, rfl⟩ a
    have := (x a).isLt
    dsimp [position]
    omega
  · intro h
    change ∀ a, 1 ≤ k a ∧ k a ≤ (L : ℤ) at h
    refine ⟨fun a => ⟨(k a - 1).toNat, by have := h a; omega⟩, ?_⟩
    funext a
    have := h a
    dsimp [position]
    omega

private lemma mem_bonds_iff {r L : ℕ} (a : Fin r) (k l : FiniteSite r L) :
    (k, l) ∈ bonds a ↔ (k a : ℕ) + 1 = (l a : ℕ) ∧ ∀ b, b ≠ a → k b = l b := by
  classical
  simp only [bonds, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  rintro ⟨ha, h⟩
  rw [StatMech.Lattice.hypercubicLattice_adj, Finset.sum_eq_single a]
  · dsimp [position]
    omega
  · intro b _ hb
    simp [position, h b hb]
  · simp

private lemma adj_iff_bond {r L : ℕ} (k l : FiniteSite r L) :
    (StatMech.Lattice.hypercubicLattice r).Adj (position k) (position l) ↔
      ∃ a : Fin r, (k, l) ∈ bonds a ∨ (l, k) ∈ bonds a := by
  classical
  constructor
  · intro h
    obtain ⟨a, ha⟩ : ∃ a, k a ≠ l a := by
      by_contra! he
      exact h.ne (congrArg position (funext he))
    let f (i : Fin r) := (position k i - position l i).natAbs
    have hs : ∑ i, f i = 1 := h
    have hf := Finset.sum_erase_add Finset.univ f (Finset.mem_univ a)
    have hn : f a ≠ 0 := by
      intro he
      apply ha
      apply Fin.ext
      simpa [f, position, sub_eq_zero] using he
    have hv : f a = 1 := by omega
    have hz : ∑ i ∈ Finset.univ.erase a, f i = 0 := by omega
    have he (b : Fin r) (hb : b ≠ a) : k b = l b := by
      have := Finset.sum_eq_zero_iff.mp hz b (by simp [hb])
      apply Fin.ext
      simpa [f, position, sub_eq_zero] using this
    refine ⟨a, ?_⟩
    simp only [mem_bonds_iff]
    dsimp [f, position] at hv
    rcases le_total (k a : ℕ) (l a : ℕ) with hk | hl
    · exact Or.inl ⟨by omega, he⟩
    · exact Or.inr ⟨by omega, fun b hb => (he b hb).symm⟩
  · rintro ⟨a, h | h⟩
    · exact (Finset.mem_filter.mp h).2.1
    · exact (show (StatMech.Lattice.hypercubicLattice r).Adj _ _ from
        (Finset.mem_filter.mp h).2.1).symm

private lemma onSite_hermitian {d r L : ℕ} {A : OnSiteMatrix d} (h : A.IsHermitian)
    (k : FiniteSite r L) : (onSite A k).IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext
  intro s t
  simp [onSite, star_mul', h.apply, (fun x => eq_comm (a := t x) (b := s x)), apply_ite star]

private lemma onBond_hermitian {d r L : ℕ} {A : TwoSiteMatrix d} (h : A.IsHermitian)
    (k l : FiniteSite r L) : (onBond A k l).IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext
  intro s t
  simp [onBond, star_mul', h.apply, (fun x => eq_comm (a := t x) (b := s x)), apply_ite star]

private lemma hamiltonian_hermitian {d r L : ℕ} {A : OnSiteMatrix d}
    {B : Fin r → TwoSiteMatrix d} (ha : A.IsHermitian) (hb : ∀ a, (B a).IsHermitian) :
    (hamiltonian L A B).IsHermitian := by
  unfold Matrix.IsHermitian hamiltonian
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    (onSite_hermitian ha _).eq, (onBond_hermitian (hb _) _ _).eq]

private lemma levels_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (h : H.IsHermitian) : energyLevels H = List.ofFn (fun i => h.eigenvalues₀ i.rev) := by
  classical
  refine List.Perm.eq_of_sortedLE (Multiset.pairwise_sort _ _).sortedLE ?_ ?_
  · apply Monotone.sortedLE_ofFn
    exact fun _ _ hij => h.eigenvalues₀_antitone (Fin.rev_anti hij)
  · apply List.Perm.trans _ (Fin.revPerm.ofFn_comp_perm h.eigenvalues₀).symm
    rw [← h.sort_roots_charpoly_eq_eigenvalues₀]
    apply Multiset.coe_eq_coe.mp
    simp [energyLevels]

private lemma gap_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hlen : 2 ≤ (energyLevels H).length) : 0 ≤ spectralGap H := by
  have hs := Multiset.pairwise_sort (H.charpoly.roots.map Complex.re) (· ≤ ·)
  change (energyLevels H).Pairwise (· ≤ ·) at hs
  have h := hs.rel_get_of_lt (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (show (0 : ℕ) < 1 by decide)
  unfold spectralGap groundEnergy
  rw [sub_nonneg]
  simpa [List.getD, List.getElem?_eq_getElem, show 0 < (energyLevels H).length by omega,
    show 1 < (energyLevels H).length by omega] using h

private lemma system_properties {d r L : ℕ} (hd : 2 ≤ d) (hL : 0 < L) {A : OnSiteMatrix d}
    {B : Fin r → TwoSiteMatrix d} (ha : A.IsHermitian) (hb : ∀ a, (B a).IsHermitian) :
    SystemProperties L A B := by
  have hdim : Module.finrank ℂ (SystemHilbert d r L) = d ^ (L ^ r) := by
    simp [SystemHilbert, Configuration, FiniteSite]
  have htwo := hd.trans (Nat.le_self_pow (pow_ne_zero r hL.ne') d)
  have hh := hamiltonian_hermitian (L := L) ha hb
  have hlen : (energyLevels (hamiltonian L A B)).length = d ^ (L ^ r) := by
    simp [levels_eq hh, Configuration, FiniteSite]
  exact ⟨position_inj, range_position r L, adj_iff_bond, by simp [FiniteSite], hdim,
    hdim.ge.trans' htwo, hh, levels_eq hh, Multiset.pairwise_sort _ _, hlen, hlen.ge.trans' htwo,
    gap_nonneg (hlen.ge.trans' htwo)⟩

private lemma ground_least {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (h : H.IsHermitian) : IsLeast (spectrum ℝ H) (groundEnergy H) := by
  classical
  let z : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  have hg : groundEnergy H = h.eigenvalues₀ z.rev := by
    simp [groundEnergy, levels_eq h, List.getD, Fintype.card_pos, z]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [hg, h.spectrum_real_eq_range_eigenvalues]
  refine ⟨⟨e z.rev, ?_⟩, ?_⟩
  · simp [Matrix.IsHermitian.eigenvalues, e]
  · rintro _ ⟨i, rfl⟩
    apply h.eigenvalues₀_antitone
    change (e.symm i).val ≤ z.rev.val
    have := (e.symm i).isLt
    simp [z, Fin.rev]
    omega

private lemma scalar_le_energy {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (h : H.IsHermitian) (c : ℝ) :
    algebraMap ℝ _ c ≤ H ↔ c ≤ groundEnergy H := by
  rw [algebraMap_le_iff_le_spectrum h.isSelfAdjoint]
  exact ⟨fun h' => h' _ (ground_least h).1, fun h' x hx => h'.trans ((ground_least h).2 hx)⟩

private lemma energy_add_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (h : H.IsHermitian) (c : ℝ) :
    groundEnergy (H + algebraMap ℝ _ c) = groundEnergy H + c := by
  have hh : (H + algebraMap ℝ _ c).IsHermitian := h.add (IsSelfAdjoint.algebraMap _ (.all _))
  apply le_antisymm
  · apply (sub_le_iff_le_add).mp
    apply (scalar_le_energy h _).mp
    rw [map_sub, sub_le_iff_le_add]
    exact (scalar_le_energy hh _).mpr le_rfl
  · apply (scalar_le_energy hh _).mp
    rw [map_add]
    exact add_le_add ((scalar_le_energy h (groundEnergy H)).2 le_rfl) le_rfl

-- Replicate a local matrix on the diagonal blocks indexed by the complementary coordinates.
private noncomputable def liftMatrix {X I J : Type*} (f : X → I) (g : X → J) :
    Matrix I I ℂ →ₗ[ℝ] Matrix X X ℂ := by
  classical
  exact {
    toFun := fun A s t => if g s = g t then A (f s) (f t) else 0
    map_add' := fun A B => by
      ext s t
      change (if _ then _ else _) = (if g s = g t then A (f s) (f t) else 0) +
        (if g s = g t then B (f s) (f t) else 0)
      by_cases h : g s = g t <;> simp [h]
    map_smul' := fun c A => by
      ext s t
      change (if _ then _ else _) = c • (if g s = g t then A (f s) (f t) else 0)
      by_cases h : g s = g t <;> simp [h] }

open Classical in
private lemma lift_apply {X I J : Type*} (f : X → I) (g : X → J) (A : Matrix I I ℂ) (s t : X) :
    liftMatrix f g A s t = if g s = g t then A (f s) (f t) else 0 := by classical rfl

private lemma liftMatrix_mono {X I J : Type*} (f : X → I) (g : X → J) :
    Monotone (liftMatrix f g) := by
  classical
  intro A B h
  rw [Matrix.le_iff, ← map_sub]
  let q (s : X) := (f s, g s)
  convert ((Matrix.le_iff.mp h).kronecker (Matrix.PosSemidef.one (n := J))).submatrix q using 1
  ext s t
  by_cases e : g s = g t <;> simp [lift_apply, q, Matrix.kroneckerMap, Matrix.one_apply, e]

private lemma liftMatrix_scalar {X I J : Type*} [Fintype I] [Fintype X]
    [DecidableEq I] [DecidableEq X] (f : X → I) (g : X → J)
    (inj : Function.Injective (fun s => (f s, g s))) (c : ℝ) :
    liftMatrix f g (algebraMap ℝ (Matrix I I ℂ) c) = algebraMap ℝ (Matrix X X ℂ) c := by
  classical
  ext s t
  by_cases h : s = t
  · subst t; simp [lift_apply, Matrix.algebraMap_matrix_apply]
  · have ne : ¬(f s = f t ∧ g s = g t) := fun e => h (inj (Prod.ext e.1 e.2))
    by_cases e : g s = g t <;> simp_all [lift_apply, Matrix.algebraMap_matrix_apply]

-- Record the configuration outside a chosen family of sites.
private def outside {S V : Type*} (p : S → Prop) (s : S → V) (k : {i // p i}) := s k

private lemma outside_eq {S V : Type*} (p : S → Prop) (s t : S → V) :
    outside p s = outside p t ↔ ∀ k, p k → s k = t k := by
  exact ⟨fun h k hk => congrFun h ⟨k, hk⟩, fun h => funext fun k => h k k.prop⟩

private noncomputable def siteLift {d r L : ℕ} (k : FiniteSite r L) :
    OnSiteMatrix d →ₗ[ℝ] SystemMatrix d r L :=
  liftMatrix (fun s => s k) (outside (· ≠ k))

private lemma siteLift_eq {d r L : ℕ} (k : FiniteSite r L) (A : OnSiteMatrix d) :
    siteLift k A = onSite A k := by
  classical
  ext s t
  simp only [siteLift, lift_apply, outside_eq, onSite, Finset.prod_boole, Finset.mem_erase,
    Finset.mem_univ, and_true]
  split_ifs <;> simp

private noncomputable def bondLift {d r L : ℕ} (k l : FiniteSite r L) :
    TwoSiteMatrix d →ₗ[ℝ] SystemMatrix d r L :=
  liftMatrix (fun s => (s k, s l)) (outside (fun i => i ≠ l ∧ i ≠ k))

private lemma bondLift_eq {d r L : ℕ} (k l : FiniteSite r L) (A : TwoSiteMatrix d) :
    bondLift k l A = onBond A k l := by
  classical
  ext s t
  simp only [bondLift, lift_apply, outside_eq, onBond, Finset.prod_boole, Finset.mem_erase,
    Finset.mem_univ, and_true]
  split_ifs <;> simp

private noncomputable def boxLift {d m n : ℕ} (e : FiniteSite 2 m ↪ FiniteSite 2 n) :
    SystemMatrix d 2 m →ₗ[ℝ] SystemMatrix d 2 n :=
  liftMatrix (fun s => s ∘ e) (outside (· ∉ Set.range e))

private lemma box_scalar {d m n : ℕ} (e : FiniteSite 2 m ↪ FiniteSite 2 n) (c : ℝ) :
    boxLift (d := d) e (algebraMap ℝ _ c) = algebraMap ℝ _ c := by
  apply liftMatrix_scalar
  intro s t h
  funext k
  by_cases hk : k ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hk
    exact congrFun (Prod.mk.inj h).1 i
  · exact congrFun (Prod.mk.inj h).2 ⟨k, hk⟩

private lemma site_scalar {d r L : ℕ} (k : FiniteSite r L) (c : ℝ) :
    siteLift (d := d) k (algebraMap ℝ _ c) = algebraMap ℝ _ c := by
  apply liftMatrix_scalar
  intro s t h
  funext i
  by_cases hi : i = k
  · exact hi ▸ (Prod.mk.inj h).1
  · exact congrFun (Prod.mk.inj h).2 ⟨i, hi⟩

private lemma bond_scalar {d r L : ℕ} (k l : FiniteSite r L) (c : ℝ) :
    bondLift (d := d) k l (algebraMap ℝ _ c) = algebraMap ℝ _ c := by
  apply liftMatrix_scalar
  intro s t h
  funext i
  by_cases hi : i = k
  · exact hi ▸ (Prod.mk.inj (Prod.mk.inj h).1).1
  by_cases hj : i = l
  · exact hj ▸ (Prod.mk.inj (Prod.mk.inj h).1).2
  · exact congrFun (Prod.mk.inj h).2 ⟨i, hj, hi⟩

-- Agreement off the inner support is the conjunction of agreement outside the box
-- and agreement on its remaining sites.
private lemma agree_off_image {S T V : Type*} (e : S ↪ T) (p : S → Prop) (s t : T → V) :
    ((∀ j, j ∉ Set.range e → s j = t j) ∧ (∀ i, p i → s (e i) = t (e i))) ↔
      ∀ j, (∀ i, e i = j → p i) → s j = t j := by
  constructor
  · rintro ⟨ho, hi⟩ j hj
    by_cases h : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := h
      exact hi i (hj i rfl)
    · exact ho j h
  · intro h
    refine ⟨fun j hj => h j (fun i hi => (hj ⟨i, hi⟩).elim), fun i hi => h _ ?_⟩
    rintro k hk
    exact e.injective hk ▸ hi

private lemma box_site {d m n : ℕ} (e : FiniteSite 2 m ↪ FiniteSite 2 n)
    (k : FiniteSite 2 m) (A : OnSiteMatrix d) :
    boxLift e (onSite A k) = onSite A (e k) := by
  ext s t
  simp only [← siteLift_eq, boxLift, siteLift, lift_apply, outside_eq, Function.comp_apply,
    ← ite_and, agree_off_image]
  congr 1
  apply propext
  grind

private lemma box_bond {d m n : ℕ} (e : FiniteSite 2 m ↪ FiniteSite 2 n)
    (k l : FiniteSite 2 m) (A : TwoSiteMatrix d) :
    boxLift e (onBond A k l) = onBond A (e k) (e l) := by
  ext s t
  simp only [← bondLift_eq, boxLift, bondLift, lift_apply, outside_eq, Function.comp_apply,
    ← ite_and, agree_off_image]
  congr 1
  apply propext
  grind

-- Place the `(n / m)²` full squares of side `m` in the square of side `n`.
private def tile {m n : ℕ} (p : FiniteSite 2 (n / m) × FiniteSite 2 m) : FiniteSite 2 n :=
  fun a => ⟨p.2 a + m * (p.1 a : ℕ), by
    have h₁ := Nat.mul_le_mul_left m (p.1 a).isLt
    have h₂ := Nat.mul_div_le n m
    rw [Nat.mul_succ] at h₁
    have := (p.2 a).isLt
    omega⟩

private lemma tile_inj {m n : ℕ} (hm : 0 < m) : Function.Injective (tile (m := m) (n := n)) := by
  intro p q h
  apply Prod.ext <;> funext a <;> apply Fin.ext
  · have h' := congrArg (fun k : FiniteSite 2 n => (k a : ℕ) / m) h
    simpa [tile, Nat.add_mul_div_left, hm, Nat.div_eq_of_lt (p.2 a).isLt,
      Nat.div_eq_of_lt (q.2 a).isLt] using h'
  · have h' := congrArg (fun k : FiniteSite 2 n => (k a : ℕ) % m) h
    simpa [tile, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (p.2 a).isLt,
      Nat.mod_eq_of_lt (q.2 a).isLt] using h'

private def tileEmb {m n : ℕ} (hm : 0 < m) (b : FiniteSite 2 (n / m)) :
    FiniteSite 2 m ↪ FiniteSite 2 n :=
  ⟨fun k => tile (b, k), fun _ _ h => (Prod.mk.inj (tile_inj hm h)).2⟩

private lemma tile_bond {m n : ℕ} (hm : 0 < m) (b : FiniteSite 2 (n / m)) (a : Fin 2)
    {k l : FiniteSite 2 m} (h : (k, l) ∈ bonds a) : (tileEmb hm b k, tileEmb hm b l) ∈ bonds a := by
  obtain ⟨ha, hrest⟩ := (mem_bonds_iff ..).mp h
  apply (mem_bonds_iff ..).mpr
  constructor
  · change (k a : ℕ) + m * (b a : ℕ) + 1 = (l a : ℕ) + m * (b a : ℕ)
    omega
  · intro j hj
    apply Fin.ext
    change (k j : ℕ) + _ = (l j : ℕ) + _
    rw [hrest j hj]

-- A directed square-lattice bond is specified by its lower endpoint along the
-- chosen axis and its position on the other axis.
private lemma card_bonds (a : Fin 2) (M : ℕ) : (bonds (L := M + 1) a).card = M * (M + 1) := by
  classical
  have hrev : a.rev ≠ a := by fin_cases a <;> decide
  have other : ∀ a b : Fin 2, b ≠ a → b = a.rev := by decide
  let pt (x y : Fin (M+1)) : FiniteSite 2 (M+1) := fun b => if b = a then x else y
  let f (p : Fin M × Fin (M+1)) := (pt p.1.castSucc p.2, pt p.1.succ p.2)
  have e : Fin M × Fin (M+1) ≃ ↥(bonds (L := M+1) a) := Equiv.ofBijective
    (fun p => ⟨f p, (mem_bonds_iff ..).2 ⟨by simp [pt], fun b hb => by simp [pt, hb]⟩⟩) (by
      constructor
      · intro p q h
        have hh := congrArg Subtype.val h
        apply Prod.ext
        · exact Fin.ext (by simpa [f, pt] using congrArg (fun z => ((z.1 a : Fin (M+1)) : ℕ)) hh)
        · simpa [f, pt, hrev] using congrArg (fun z => z.1 a.rev) hh
      · rintro ⟨⟨k,l⟩, h⟩
        obtain ⟨ha, hb⟩ := (mem_bonds_iff ..).1 h
        refine ⟨(⟨k a, by have := (l a).isLt; omega⟩, k a.rev), Subtype.ext ?_⟩
        apply Prod.ext <;> funext b <;> by_cases he : b = a
        · simp [f, pt, he]
        · simp [f, pt, other a b he, hrev]
        · apply Fin.ext; simpa [f, pt, he] using ha
        · simpa [f, pt, he, ← hb b he] using congrArg k (other a b he).symm)
  simpa using (Fintype.card_congr e).symm

private lemma sum_embed_le {X Y M : Type*} [Fintype X] [Fintype Y] [AddCommMonoid M]
    [PartialOrder M] [IsOrderedAddMonoid M] (f : X ↪ Y) (g : Y → M) (hg : ∀ y, 0 ≤ g y) :
    ∑ x, g (f x) ≤ ∑ y, g y := by
  classical
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hg i)

private lemma tiled_terms_le {d m n : ℕ} (hm : 0 < m) {A : OnSiteMatrix d}
    {B : Fin 2 → TwoSiteMatrix d} (ha : 0 ≤ A) (hb : ∀ a, 0 ≤ B a) :
    ∑ b : FiniteSite 2 (n / m), boxLift (tileEmb hm b) (hamiltonian m A B) ≤
      hamiltonian n A B := by
  classical
  have sPos (k : FiniteSite 2 n) : 0 ≤ onSite A k := by
    rw [← siteLift_eq]; exact (map_zero _).ge.trans (liftMatrix_mono _ _ ha)
  have bPos (a) (k l : FiniteSite 2 n) : 0 ≤ onBond (B a) k l := by
    rw [← bondLift_eq]; exact (map_zero _).ge.trans (liftMatrix_mono _ _ (hb a))
  simp only [hamiltonian, map_add, map_sum, box_site, box_bond, Finset.sum_add_distrib]
  apply add_le_add
  · rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro a _
    let e : (FiniteSite 2 (n/m) × ↥(bonds (L := m) a)) ↪ ↥(bonds (L := n) a) := {
      toFun := fun ⟨b, p⟩ => ⟨(tileEmb hm b p.val.1, tileEmb hm b p.val.2), tile_bond hm b a p.prop⟩
      inj' := by
        rintro ⟨b, ⟨⟨k,l⟩,h⟩⟩ ⟨c, ⟨⟨u,v⟩,h'⟩⟩ eq
        have he := Prod.mk.inj (congrArg Subtype.val eq)
        have h₁ := Prod.mk.inj (tile_inj hm he.1)
        have h₂ := Prod.mk.inj (tile_inj hm he.2)
        grind }
    have he := sum_embed_le e (fun p => onBond (B a) p.val.1 p.val.2) (fun _ => bPos ..)
    rw [Fintype.sum_prod_type] at he
    let term (z : FiniteSite 2 n × FiniteSite 2 n) := onBond (B a) z.1 z.2
    change ∑ b, ∑ p : ↥(bonds (L := m) a), term (tileEmb hm b p.val.1, tileEmb hm b p.val.2) ≤
      ∑ p : ↥(bonds (L := n) a), term p.val at he
    rw [Finset.sum_coe_sort _ term] at he
    have inside (b : FiniteSite 2 (n/m)) :
        ∑ p : ↥(bonds (L := m) a), term (tileEmb hm b p.val.1, tileEmb hm b p.val.2) =
          ∑ p ∈ bonds (L := m) a, term (tileEmb hm b p.1, tileEmb hm b p.2) :=
      Finset.sum_coe_sort (bonds (L := m) a) (fun p => term (tileEmb hm b p.1, tileEmb hm b p.2))
    simp_rw [inside] at he
    exact he
  · have he := sum_embed_le ⟨_, tile_inj (n := n) hm⟩ (onSite A) sPos
    rw [Fintype.sum_prod_type] at he
    exact he

private lemma tiled_energy_le {d m n : ℕ} [NeZero d] (hm : 0 < m) {A : OnSiteMatrix d}
    {B : Fin 2 → TwoSiteMatrix d} (ha : 0 ≤ A) (hb : ∀ a, 0 ≤ B a) :
    ((n / m : ℕ) : ℝ) ^ 2 * groundEnergy (hamiltonian m A B) ≤
      groundEnergy (hamiltonian n A B) := by
  classical
  have hh (l : ℕ) := hamiltonian_hermitian (L := l) (Matrix.nonneg_iff_posSemidef.mp ha).1
    (fun a => (Matrix.nonneg_iff_posSemidef.mp (hb a)).1)
  apply (scalar_le_energy (hh n) _).mp
  apply le_trans _ (tiled_terms_le (n := n) hm ha hb)
  have h := (scalar_le_energy (hh m) _).2 le_rfl
  have h' := Finset.sum_le_sum (s := (Finset.univ : Finset (FiniteSite 2 (n / m))))
    (fun b _ => show boxLift (tileEmb hm b) _ ≤ boxLift (tileEmb hm b) _ from liftMatrix_mono _ _ h)
  simpa only [box_scalar, ← map_sum, Finset.sum_const, Finset.card_univ, FiniteSite,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] using h'

private lemma sum_scalar_terms {d n : ℕ} (hn : 0 < n) (c : ℝ) :
    (∑ a : Fin 2, ∑ _p ∈ bonds (L := n) a, algebraMap ℝ (SystemMatrix d 2 n) c) +
      (∑ _k : FiniteSite 2 n, algebraMap ℝ _ c) = algebraMap ℝ _ ((3 * n ^ 2 - 2 * n) * c) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [← map_sum, ← map_add]
  congr 1
  simp [card_bonds, FiniteSite, nsmul_eq_mul]
  ring

private lemma shift_hamiltonian {d n : ℕ} (hn : 0 < n) (A : OnSiteMatrix d)
    (B : Fin 2 → TwoSiteMatrix d) (c : ℝ) :
    hamiltonian n (A + algebraMap ℝ _ c) (fun a => B a + algebraMap ℝ _ c) =
      hamiltonian n A B + algebraMap ℝ _ ((3 * n ^ 2 - 2 * n) * c) := by
  rw [← sum_scalar_terms hn]
  simp only [hamiltonian, ← siteLift_eq, ← bondLift_eq, map_add, bond_scalar, site_scalar,
    Finset.sum_add_distrib]
  abel

private lemma upper_density {d n : ℕ} [NeZero d] (hn : 0 < n) {A : OnSiteMatrix d}
    {B : Fin 2 → TwoSiteMatrix d} (ha : A.IsHermitian) (hb : ∀ a, (B a).IsHermitian)
    (c : ℝ) (hc : 0 ≤ c) (hA : A ≤ algebraMap ℝ _ c) (hB : ∀ a, B a ≤ algebraMap ℝ _ c) :
    groundEnergy (hamiltonian n A B) / n ^ 2 ≤ 3 * c := by
  have h : hamiltonian n A B ≤ algebraMap ℝ _ ((3 * n ^ 2 - 2 * n) * c) := by
    rw [← sum_scalar_terms hn, hamiltonian]
    apply add_le_add
    · apply Finset.sum_le_sum; intro a _
      apply Finset.sum_le_sum; intro p _
      rw [← bondLift_eq, ← bond_scalar p.1 p.2 c]
      exact liftMatrix_mono _ _ (hB a)
    · apply Finset.sum_le_sum; intro k _
      rw [← siteLift_eq, ← site_scalar k c]
      exact liftMatrix_mono _ _ hA
  have hh := hamiltonian_hermitian (L := n) ha hb
  have he := (le_algebraMap_iff_spectrum_le hh.isSelfAdjoint).mp h _ (ground_least hh).1
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hc]

private lemma bounded_local {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (h : A.IsHermitian) {c : ℝ} (hc : ‖A‖ ≤ c) :
    0 ≤ A + algebraMap ℝ _ c ∧ A + algebraMap ℝ _ c ≤ algebraMap ℝ _ (c + c) := by
  have h' := algebraMap_mono (Matrix ι ι ℂ) hc
  constructor
  · apply neg_le_iff_add_nonneg.mp
    exact (neg_le_neg h').trans h.isSelfAdjoint.neg_algebraMap_norm_le_self
  · rw [map_add]
    exact add_le_add (h.isSelfAdjoint.le_algebraMap_norm_self.trans h') le_rfl

-- A fixed tile size occupies an asymptotic fraction one of the larger square.
private lemma tile_ratio {m : ℕ} (hm : 0 < m) :
    Tendsto (fun n : ℕ => ((n / m : ℕ) : ℝ) / n) atTop (𝓝 (1 / (m : ℝ))) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_mod_div_atTop_nhds_zero_nat hm)
  apply Tendsto.congr' _ (by simpa using h.div_const (m : ℝ))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : (↑(n % m) : ℝ) + m * ↑(n / m) = n := by exact_mod_cast Nat.mod_add_div n m
  field_simp
  nlinarith

-- With positive summands, disjoint full tiles give a lower bound; no estimate
-- on a ground-state eigenvector at the boundary is needed.
private lemma density_limit (E : ℕ → ℝ) (C : ℝ) (hb : ∀ n, 0 < n → E n / n ^ 2 ≤ C)
    (ht : ∀ m n : ℕ, 0 < m → ((n / m : ℕ) : ℝ) ^ 2 * E m ≤ E n) :
    ∃ e : ℝ, Tendsto (fun n : ℕ => E n / n ^ 2) atTop (𝓝 e) := by
  let S := (fun n : ℕ => E n / n ^ 2) '' Set.Ioi 0
  have hS : S.Nonempty := ⟨_, ⟨1, by decide, rfl⟩⟩
  have hB : BddAbove S := ⟨C, by rintro _ ⟨n, hn, rfl⟩; exact hb n hn⟩
  refine ⟨sSup S, tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
  · obtain ⟨_, ⟨m, hm, rfl⟩, ham⟩ := exists_lt_of_lt_csSup hS ha
    have hv := ((tile_ratio hm).pow 2).mul_const (E m)
    have eqv : (1 / (m : ℝ)) ^ 2 * E m = E m / m ^ 2 := by ring
    rw [eqv] at hv
    filter_upwards [hv.eventually (lt_mem_nhds ham)] with n hn
    apply lt_of_lt_of_le hn
    rw [div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (ht m n hm) (sq_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (le_csSup hB ⟨n, hn, rfl⟩).trans_lt ha

private lemma square_limit {d : ℕ} [NeZero d] (A : OnSiteMatrix d) (B : Fin 2 → TwoSiteMatrix d)
    (ha : A.IsHermitian) (hb : ∀ a, (B a).IsHermitian) :
    ∃ e : ℝ, Tendsto (fun n : ℕ => groundEnergy (hamiltonian n A B) / n ^ 2) atTop (𝓝 e) := by
  let c := ‖A‖ + ∑ a, ‖B a‖
  have hca : ‖A‖ ≤ c := le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hcb (a) : ‖B a‖ ≤ c := (Finset.single_le_sum (fun i _ => norm_nonneg (B i))
    (Finset.mem_univ a)).trans (le_add_of_nonneg_left (norm_nonneg A))
  let A' := A + algebraMap ℝ _ c
  let B' := fun a => B a + algebraMap ℝ _ c
  have hA := bounded_local ha hca
  have hB := fun a => bounded_local (hb a) (hcb a)
  let E n := groundEnergy (hamiltonian n A' B')
  obtain ⟨e, he⟩ := density_limit E (3 * (c + c)) (fun n hn =>
    upper_density hn (Matrix.nonneg_iff_posSemidef.mp hA.1).1
      (fun a => (Matrix.nonneg_iff_posSemidef.mp (hB a).1).1) (c+c)
      (add_nonneg ((norm_nonneg A).trans hca) ((norm_nonneg A).trans hca)) hA.2 (fun a => (hB a).2))
    (fun _ _ hm => tiled_energy_le hm hA.1 (fun a => (hB a).1))
  have hlim := (tendsto_const_nhds (x := (3 : ℝ))).sub
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  refine ⟨e - 3 * c, (he.sub (by simpa using hlim.mul_const c)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  change E n / n ^ 2 - (3 - 2 / n) * c = _
  rw [show E n = _ from congrArg groundEnergy (shift_hamiltonian hn A B c),
    energy_add_scalar (hamiltonian_hermitian ha hb)]
  field_simp
  ring

end LatticeHamiltonian

open LatticeHamiltonian

/-- Translation-invariant nearest-neighbour Hamiltonians are specified by a fixed Hermitian
on-site `d × d` matrix and one fixed Hermitian `d² × d²` matrix per lattice direction, with `d ≥ 2`.
For square side lengths `L ≥ 2`, `squareHamiltonian L h₁ hRow hCol` is the sum of `hRow` over
consecutive columns in every row, `hCol` over consecutive rows in every column, and `h₁` over all
sites. For chain lengths `N ≥ 1`, `chainHamiltonian N h₁ h₂` is the consecutive-bond sum plus
the on-site sum. Both have open boundaries, using the existing hypercubic lattice; each local
matrix acts as the identity off its support. The same matrices are used at every size.

`TensorHilbert` is the tensor product of copies of `ℂ^d`; `tensorCoordinates` identifies it with
`SystemHilbert` in the product basis. `localInteractionStrength` is the maximum of the three
square-lattice Euclidean operator norms. `energyLevels` lists the eigenvalues increasingly with
multiplicity, `groundEnergy` is its first entry, and `spectralGap` is its second minus its first;
a degenerate ground state consequently has gap zero. The size bounds and `d ≥ 2` guarantee that
both entries exist. The square ground energy divided by `L²` has a finite real limit.

`IsFrustrationFree L` means that every summand is positive semidefinite and the ground energy is
zero. `IsClassical 2` for the square family and `IsClassical 1` for the chain family mean that all
summands are diagonal in a common fixed product basis. These are special-case predicates, not
hypotheses on arbitrary interactions.

Sources: T. Cubitt, D. Perez-Garcia and M. M. Wolf, "Undecidability of the spectral gap",
Forum of Mathematics, Pi 10, e14 (2022), doi:10.1017/fmp.2021.15;
arXiv:1502.04573v5, Section 1.1, "Definitions and notation".
J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, "Undecidability of the spectral gap in one
dimension", Physical Review X 10(3), 031038 (2020), doi:10.1103/PhysRevX.10.031038;
arXiv:1810.01858v2, introduction, equation (1). -/
public theorem translationInvariantNearestNeighbourHamiltonians
    (d : ℕ) (hd : 2 ≤ d) (h₁ : OnSiteMatrix d) (hRow hCol h₂ : TwoSiteMatrix d)
    (hh₁ : h₁.IsHermitian) (hhRow : hRow.IsHermitian) (hhCol : hCol.IsHermitian)
    (hh₂ : h₂.IsHermitian) :
    (∀ L : ℕ, 2 ≤ L → SystemProperties L h₁ ![hRow, hCol]) ∧
    (∀ N : ℕ, 1 ≤ N → SystemProperties N h₁ (fun _ : Fin 1 => h₂)) ∧
    ∃ Eρ : ℝ, Tendsto (fun L : ℕ =>
      groundEnergy (squareHamiltonian L h₁ hRow hCol) / (L : ℝ) ^ 2) atTop (𝓝 Eρ) := by
  have : NeZero d := ⟨by omega⟩
  have hdir (a : Fin 2) : (![hRow, hCol] a).IsHermitian := by
    fin_cases a <;> assumption
  exact ⟨fun _ hL => system_properties hd (by omega) hh₁ hdir,
    fun _ hN => system_properties hd hN hh₁ (fun _ => hh₂),
    square_limit h₁ ![hRow, hCol] hh₁ hdir⟩

end WantedExt.Physics
