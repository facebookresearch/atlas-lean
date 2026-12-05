/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.Barcodes.Basic
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Vietoris–Rips filtrations, persistent homology over `ℤ₂` and barcodes

The constructions of Z. Cang, L. Mu and G.-W. Wei, *Representability of algebraic topology for
biomolecules in machine learning based scoring and virtual screening*, PLoS Comput. Biol. 14
(2018) e1005929, Methods, sections "Persistent homology" and "Simplicial complexes and
filtration", with the barcode multiplicities of H. Edelsbrunner and J. Harer, *Computational
Topology: An Introduction*, AMS 2010, Chapter VII, p. 152, to which that source refers.

* `dissimilarityRips d r`: the Vietoris–Rips complex at scale `r ≥ 0` of a function
  `d : X → X → ℝ≥0∞`; no symmetry, zero diagonal or triangle inequality is assumed. The metric
  version `ripsComplex` of `MathlibExt.Topology.TDA.RipsCech` needs a pseudometric.
* `ripsFiltration d r`: the filtration `K₀ = ∅`, `Kᵢ = Rips(d, rᵢ)` for `i ≥ 1`.
* `chains K k`, `boundary`, `cycles K k`, `boundaries K k`: chains with coefficients in
  `ℤ₂ = ZMod 2`, the boundary map, the cycles `Zₖ = ker ∂` and the boundaries `Bₖ = im ∂`.
  Chains are subspaces of the functions on the finite sets of vertices, so the chains of a
  subcomplex lie in the same space as those of a larger complex.
* `betti K k = dim Zₖ(K) - dim Bₖ(K)` and
  `persistentHomology K k i p = Zₖ(Kᵢ) / (Bₖ(K_{i+p}) ∩ Zₖ(Kᵢ))`.
* `barMultiplicity` and `barcode`: the number of bars `[xₐ, x_b)` in dimension `k` of a
  filtration with filtration values `x`, from the persistent Betti numbers by the
  inclusion–exclusion formula of Edelsbrunner and Harer, and the barcode as a multiset of
  `MetaMathlibExt.PersistenceBar`s.

Main results, for a monotone family `K` with `K 0 = ⊥` on a finite vertex type:

* `boundary_boundary`: `∂ ∘ ∂ = 0`; `boundaries_le_cycles`: `Bₖ(K) ⊆ Zₖ(K)`.
* `barcodeRank_barcode`: for strictly increasing filtration values `x` and `i ≤ j ≤ m`, the
  number of bars of the `k`-th barcode born at or before `xᵢ` and still alive after `xⱼ` is
  `dim Hₖ^{j-i}(Kᵢ)` (the Fundamental Lemma of Persistent Homology).
* `betti_eq_barcodeRank`: for strictly increasing `x` and `i ≤ m`, `βₖ(Kᵢ)` is the number of
  bars of the `k`-th barcode containing `xᵢ`.
-/

@[expose] public section

open scoped ENNReal NNReal
open MetaMathlibExt

namespace MathlibExt.Topology.TDA

section Rips

variable {X : Type*}

/-- **Vietoris–Rips complex of a dissimilarity.** For a function `d : X → X → [0, ∞]` and a
scale `r ≥ 0`, the simplicial complex `Rips(X, r)` whose faces are the nonempty finite sets
`s ⊆ X` with `d x y ≤ r` for all `x, y ∈ s`. No symmetry, zero diagonal or triangle inequality
of `d` enters the definition.

Source: Z. Cang, L. Mu, G.-W. Wei, *Representability of algebraic topology for biomolecules in
machine learning based scoring and virtual screening*, PLoS Comput. Biol. 14 (2018) e1005929,
Methods, "Simplicial complexes and filtration". -/
def dissimilarityRips (d : X → X → ℝ≥0∞) (r : ℝ≥0) : PreAbstractSimplicialComplex X where
  faces := {s | s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, d x y ≤ r}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts htne => ⟨htne, fun x hx y hy => hs.2 x (hts hx) y (hts hy)⟩⟩

/-- **Vietoris–Rips complexes of a dissimilarity are nested.** For any `d : X → X → [0, ∞]`
and scales `r ≤ r'`, `Rips(X, r) ⊆ Rips(X, r')`.

Source: Z. Cang, L. Mu, G.-W. Wei, PLoS Comput. Biol. 14 (2018) e1005929, Methods,
"Simplicial complexes and filtration" ("Rips(X, r) ⊆ Rips(X, r′) for r ≤ r′"). -/
theorem dissimilarityRips_mono (d : X → X → ℝ≥0∞) {r r' : ℝ≥0} (h : r ≤ r') :
    dissimilarityRips d r ≤ dissimilarityRips d r' :=
  fun _ hs => ⟨hs.1, fun x hx y hy => (hs.2 x hx y hy).trans (ENNReal.coe_le_coe.2 h)⟩

/-- **Vietoris–Rips filtration.** For `d : X → X → [0, ∞]` and scales `r : ℕ → ℝ≥0`, the
family of complexes `K₀ = ∅` (the complex `⊥` with no faces) and `Kᵢ = Rips(X, rᵢ)` for
`i ≥ 1`; the scale `r₀` is not used.

Source: Z. Cang, L. Mu, G.-W. Wei, PLoS Comput. Biol. 14 (2018) e1005929, Methods,
"Persistent homology" (filtrations `∅ = K₀ ⊂ K₁ ⊂ ⋯ ⊂ Kₘ`) and "Simplicial complexes and
filtration". -/
def ripsFiltration (d : X → X → ℝ≥0∞) (r : ℕ → ℝ≥0) (i : ℕ) : PreAbstractSimplicialComplex X :=
  if i = 0 then ⊥ else dissimilarityRips d (r i)

end Rips

section Chains

variable {V : Type*}

/-- **Chains with coefficients in `ℤ₂`.** For a simplicial complex `K` with vertices in `V`
and `k ∈ ℕ`, the subspace of functions `c : Finset V → ZMod 2` with `c s = 0` unless `s` is a
face of `K` with `k + 1` vertices; `c` stands for the formal sum `∑ c(σ) σ` of the
`k`-simplices `σ` of `K`.

Source: Z. Cang, L. Mu, G.-W. Wei, PLoS Comput. Biol. 14 (2018) e1005929, Methods,
"Homology" (the chain group `C_k(K)` over `ℤ₂`). -/
def chains (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    Submodule (ZMod 2) (Finset V → ZMod 2) where
  carrier := {c | ∀ s, c s ≠ 0 → s ∈ K ∧ s.card = k + 1}
  zero_mem' := fun _ h => (h rfl).elim
  add_mem' := by
    intro c c' hc hc' s h
    by_cases hs : c s = 0
    · exact hc' s (by simpa [hs] using h)
    · exact hc s hs
  smul_mem' := by
    intro a c hc s h
    exact hc s fun h0 => h (by simp [h0])

variable [Fintype V] [DecidableEq V]

/-- **Boundary map over `ℤ₂`.** For a finite vertex type `V`, the linear map on functions
`c : Finset V → ZMod 2` with `(∂ c)(τ) = ∑_{v ∉ τ} c(τ ∪ {v})` for a nonempty `τ`, a sum over
the sets `τ ∪ {v}` having `τ` as a face with one vertex less, and with the convention
`(∂ c)(∅) = 0`, the empty set not being a simplex.

Source: Z. Cang, L. Mu, G.-W. Wei, PLoS Comput. Biol. 14 (2018) e1005929, Methods,
"Homology" (`∂_k σ^k = ∑_{i=0}^{k} σ_i^{k-1}` with `ℤ₂` coefficients). -/
def boundary : (Finset V → ZMod 2) →ₗ[ZMod 2] (Finset V → ZMod 2) where
  toFun c τ := if τ = ∅ then 0 else ∑ v ∈ τᶜ, c (insert v τ)
  map_add' c c' := by
    funext τ
    by_cases h : τ = ∅ <;> simp [h, Finset.sum_add_distrib]
  map_smul' a c := by
    funext τ
    by_cases h : τ = ∅ <;> simp [h, Finset.mul_sum]

private theorem boundary_apply (c : Finset V → ZMod 2) (τ : Finset V) :
    boundary c τ = if τ = ∅ then 0 else ∑ v ∈ τᶜ, c (insert v τ) :=
  rfl

/-- **The boundary of a boundary vanishes.** For a finite vertex type `V` and every
`c : Finset V → ZMod 2`, `∂ (∂ c) = 0`.

Source: Z. Cang, L. Mu, G.-W. Wei, PLoS Comput. Biol. 14 (2018) e1005929, Methods,
"Homology" (`∂_k ∘ ∂_{k+1} = 0`). -/
theorem boundary_boundary (c : Finset V → ZMod 2) : boundary (boundary c) = 0 := by
  funext τ
  rw [boundary_apply, Pi.zero_apply]
  split_ifs with hτ
  · rfl
  · simp only [boundary_apply, Finset.insert_ne_empty, ↓reduceIte]
    rw [Finset.sum_sigma']
    refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨v, w⟩ _
      simp only
      rw [Finset.insert_comm]
      exact CharTwo.add_self_eq_zero _
    · rintro ⟨v, w⟩ h _ heq
      simp only [Finset.mem_sigma, Finset.mem_compl, Finset.mem_insert, not_or] at h
      exact h.2.1 (congrArg Sigma.fst heq)
    · rintro ⟨v, w⟩ h
      simp only [Finset.mem_sigma, Finset.mem_compl, Finset.mem_insert, not_or] at h ⊢
      exact ⟨h.2.2, fun e => h.2.1 e.symm, h.1⟩
    · rintro ⟨v, w⟩ _
      rfl

private theorem boundary_mem_chains {K : PreAbstractSimplicialComplex V} {k : ℕ}
    {c : Finset V → ZMod 2} (hc : c ∈ chains K (k + 1)) : boundary c ∈ chains K k := by
  intro τ hτ
  rw [boundary_apply] at hτ
  split_ifs at hτ with h0
  · exact (hτ rfl).elim
  · obtain ⟨v, hv, hcv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hτ
    obtain ⟨hmem, hcard⟩ := hc _ hcv
    have hvτ : v ∉ τ := Finset.mem_compl.1 hv
    refine ⟨(K.isRelLowerSet_faces hmem).2 (Finset.subset_insert v τ)
      (Finset.nonempty_iff_ne_empty.2 h0), ?_⟩
    rw [Finset.card_insert_of_notMem hvτ] at hcard
    omega

/-- **Cycles.** For a simplicial complex `K` and `k ∈ ℕ`, the subspace
`Zₖ(K) = Cₖ(K) ∩ ker ∂` of `k`-chains of `K` with zero boundary.

Source: Z. Cang, L. Mu, G.-W. Wei, PLoS Comput. Biol. 14 (2018) e1005929, Methods,
"Homology" (`Z_k(K)`, the kernel of `∂_k`). -/
def cycles (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    Submodule (ZMod 2) (Finset V → ZMod 2) :=
  chains K k ⊓ LinearMap.ker boundary

/-- **Boundaries.** For a simplicial complex `K` and `k ∈ ℕ`, the subspace
`Bₖ(K) = ∂(C_{k+1}(K))`, the image of the `(k + 1)`-chains of `K` under the boundary map.

Source: Z. Cang, L. Mu, G.-W. Wei, PLoS Comput. Biol. 14 (2018) e1005929, Methods,
"Homology" (`B_k(K)`, the image of `∂_{k+1}`). -/
def boundaries (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    Submodule (ZMod 2) (Finset V → ZMod 2) :=
  (chains K (k + 1)).map boundary

/-- **Boundaries are cycles.** For every simplicial complex `K` on a finite vertex type and
`k ∈ ℕ`, `Bₖ(K) ⊆ Zₖ(K)`.

Source: Z. Cang, L. Mu, G.-W. Wei, PLoS Comput. Biol. 14 (2018) e1005929, Methods,
"Homology" (`B_k(K)` is a subgroup of `Z_k(K)` because `∂_k ∘ ∂_{k+1} = 0`). -/
theorem boundaries_le_cycles (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    boundaries K k ≤ cycles K k := by
  rintro _ ⟨c, hc, rfl⟩
  exact Submodule.mem_inf.2 ⟨boundary_mem_chains hc, LinearMap.mem_ker.2 (boundary_boundary c)⟩

/-- **Betti number over `ℤ₂`.** For a simplicial complex `K` on a finite vertex type and
`k ∈ ℕ`, `βₖ(K) = dim Zₖ(K) - dim Bₖ(K)`, dimensions over `ZMod 2`, with natural-number
subtraction.

Source: Z. Cang, L. Mu, G.-W. Wei, PLoS Comput. Biol. 14 (2018) e1005929, Methods,
"Homology" (`β_k = rank Z_k(K) − rank B_k(K)`). -/
noncomputable def betti (K : PreAbstractSimplicialComplex V) (k : ℕ) : ℕ :=
  Module.finrank (ZMod 2) (cycles K k) - Module.finrank (ZMod 2) (boundaries K k)

/-- **Persistent homology group over `ℤ₂`.** For a family `K : ℕ → PreAbstractSimplicialComplex V`
and `k, i, p ∈ ℕ`, the `p`-persistent `k`-th homology group of `Kᵢ`,
`Hₖ^p(Kᵢ) = Zₖ(Kᵢ) / (Bₖ(K_{i+p}) ∩ Zₖ(Kᵢ))`, as the quotient of `Zₖ(Kᵢ)` by the preimage of
`Bₖ(K_{i+p}) ∩ Zₖ(Kᵢ)` under the inclusion.

Source: Z. Cang, L. Mu, G.-W. Wei, PLoS Comput. Biol. 14 (2018) e1005929, Methods,
"Persistent homology". -/
abbrev persistentHomology (K : ℕ → PreAbstractSimplicialComplex V) (k i p : ℕ) : Type _ :=
  ↥(cycles (K i) k) ⧸ (boundaries (K (i + p)) k ⊓ cycles (K i) k).comap (cycles (K i) k).subtype

/-- **Number of bars of a barcode.** For a family `K : ℕ → PreAbstractSimplicialComplex V`, a
last index `m` and `k, a, b ∈ ℕ`, let `β(i, j) = dim Hₖ^{j-i}(Kᵢ)` for `j ≤ m` and
`β(i, m + 1) = 0`. The number of bars `[xₐ, x_b)` in dimension `k` is
`μ(a, b) = β(a, b - 1) - β(a, b) - β(a - 1, b - 1) + β(a - 1, b)`, computed in `ℤ` and
truncated at `0` (`Int.toNat`). The index `b = m + 1` encodes the death value `∞`.

Source: H. Edelsbrunner, J. Harer, *Computational Topology: An Introduction*, AMS 2010,
Chapter VII, p. 152 (the multiplicities `μ_p^{i,j}`), the reference given for persistent
homology by Z. Cang, L. Mu, G.-W. Wei, PLoS Comput. Biol. 14 (2018) e1005929, Methods,
"Persistent homology". -/
noncomputable def barMultiplicity (K : ℕ → PreAbstractSimplicialComplex V) (m k a b : ℕ) : ℕ :=
  let β : ℕ → ℕ → ℤ := fun i j =>
    if j ≤ m then (Module.finrank (ZMod 2) (persistentHomology K k i (j - i)) : ℤ) else 0
  (β a (b - 1) - β a b - β (a - 1) (b - 1) + β (a - 1) b).toNat

/-- **Barcode of a filtration.** For a family `K : ℕ → PreAbstractSimplicialComplex V`,
filtration values `x : ℕ → ℝ`, a last index `m` and a dimension `k`, the multiset of bars of
degree `k` with `barMultiplicity K m k a b` copies of the bar with birth `xₐ` and death `x_b`
(death `∞` when `b = m + 1`), for `1 ≤ a ≤ m` and `a < b ≤ m + 1`. A pair whose birth is not
less than its death contributes no bar.

Source: Z. Cang, L. Mu, G.-W. Wei, PLoS Comput. Biol. 14 (2018) e1005929, Methods,
"Persistent homology" (a class born at `xᵢ` and dying at `xⱼ` gives the interval `[xᵢ, xⱼ)`;
the intervals in dimension `k` form the `k`-th barcode). -/
noncomputable def barcode (K : ℕ → PreAbstractSimplicialComplex V) (x : ℕ → ℝ) (m k : ℕ) :
    Barcode :=
  ∑ a ∈ Finset.Ioc 0 m, ∑ b ∈ Finset.Ioc a (m + 1),
    barMultiplicity K m k a b •
      if h : (x a : WithTop ℝ) < (if b ≤ m then (x b : WithTop ℝ) else ⊤) then
        ({⟨k, x a, if b ≤ m then (x b : WithTop ℝ) else ⊤, h⟩} : Barcode)
      else 0

/-! ### Proofs -/

omit [Fintype V] [DecidableEq V] in
private theorem chains_mono {K L : PreAbstractSimplicialComplex V} (h : K ≤ L) (k : ℕ) :
    chains K k ≤ chains L k :=
  fun _ hc s hs => ⟨h (hc s hs).1, (hc s hs).2⟩

private theorem cycles_mono {K L : PreAbstractSimplicialComplex V} (h : K ≤ L) (k : ℕ) :
    cycles K k ≤ cycles L k :=
  inf_le_inf_right _ (chains_mono h k)

private theorem boundaries_mono {K L : PreAbstractSimplicialComplex V} (h : K ≤ L) (k : ℕ) :
    boundaries K k ≤ boundaries L k :=
  Submodule.map_mono (chains_mono h (k + 1))

private theorem cycles_bot (k : ℕ) : cycles (⊥ : PreAbstractSimplicialComplex V) k = ⊥ := by
  refine eq_bot_iff.2 fun c hc => ?_
  have hc' := (Submodule.mem_inf.1 hc).1
  ext s
  by_contra hs
  exact (hc' s hs).1

/-- The subspace that kills classes at index `j`: the boundaries of `Kⱼ` for `j ≤ m`, and
everything after `m`. -/
private noncomputable def deathSpace (K : ℕ → PreAbstractSimplicialComplex V) (m k j : ℕ) :
    Submodule (ZMod 2) (Finset V → ZMod 2) :=
  if j ≤ m then boundaries (K j) k else ⊤

private theorem deathSpace_mono {K : ℕ → PreAbstractSimplicialComplex V} (hK : Monotone K)
    (m k : ℕ) {j j' : ℕ} (h : j ≤ j') : deathSpace K m k j ≤ deathSpace K m k j' := by
  unfold deathSpace
  split_ifs with h1 h2 h2
  · exact boundaries_mono (hK h) k
  · exact le_top
  · omega
  · exact le_rfl

private theorem deathSpace_of_le {K : ℕ → PreAbstractSimplicialComplex V} {m k j : ℕ}
    (h : j ≤ m) : deathSpace K m k j = boundaries (K j) k := by
  simp [deathSpace, h]

private theorem deathSpace_of_lt {K : ℕ → PreAbstractSimplicialComplex V} {m k j : ℕ}
    (h : m < j) : deathSpace K m k j = ⊤ := by
  simp [deathSpace, not_le.2 h]

/-- The persistent Betti numbers with the convention `β(i, j) = 0` for `j > m`. -/
private noncomputable def pb (K : ℕ → PreAbstractSimplicialComplex V) (m k i j : ℕ) : ℤ :=
  if j ≤ m then (Module.finrank (ZMod 2) (persistentHomology K k i (j - i)) : ℤ) else 0

private theorem barMultiplicity_eq (K : ℕ → PreAbstractSimplicialComplex V) (m k a b : ℕ) :
    barMultiplicity K m k a b =
      (pb K m k a (b - 1) - pb K m k a b - pb K m k (a - 1) (b - 1) + pb K m k (a - 1) b).toNat :=
  rfl

private theorem finrank_persistentHomology (K : ℕ → PreAbstractSimplicialComplex V) (k i p : ℕ) :
    (Module.finrank (ZMod 2) (persistentHomology K k i p) : ℤ) =
      Module.finrank (ZMod 2) (cycles (K i) k) -
        Module.finrank (ZMod 2) ↥(boundaries (K (i + p)) k ⊓ cycles (K i) k) := by
  have h1 : Module.finrank (ZMod 2) (persistentHomology K k i p) +
      Module.finrank (ZMod 2)
        ↥((boundaries (K (i + p)) k ⊓ cycles (K i) k).comap (cycles (K i) k).subtype) =
      Module.finrank (ZMod 2) ↥(cycles (K i) k) :=
    Submodule.finrank_quotient_add_finrank _
  have h2 := (Submodule.comapSubtypeEquivOfLe
    (inf_le_right : boundaries (K (i + p)) k ⊓ cycles (K i) k ≤ cycles (K i) k)).finrank_eq
  omega

private theorem pb_eq (K : ℕ → PreAbstractSimplicialComplex V) (m k : ℕ) {i j : ℕ}
    (hij : i ≤ j) :
    pb K m k i j = Module.finrank (ZMod 2) (cycles (K i) k) -
      Module.finrank (ZMod 2) ↥(deathSpace K m k j ⊓ cycles (K i) k) := by
  by_cases hj : j ≤ m
  · rw [deathSpace_of_le hj]
    simp only [pb, hj, ↓reduceIte]
    rw [finrank_persistentHomology, Nat.add_sub_cancel' hij]
  · rw [deathSpace_of_lt (not_le.1 hj), top_inf_eq]
    simp [pb, hj]

omit [Fintype V] [DecidableEq V] in
private theorem finrank_inf_add_le {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [FiniteDimensional (ZMod 2) M] {B₁ B₂ Z₁ Z₂ : Submodule (ZMod 2) M}
    (hB : B₁ ≤ B₂) (hZ : Z₁ ≤ Z₂) :
    (Module.finrank (ZMod 2) ↥(B₁ ⊓ Z₂) : ℤ) + Module.finrank (ZMod 2) ↥(B₂ ⊓ Z₁) ≤
      Module.finrank (ZMod 2) ↥(B₂ ⊓ Z₂) + Module.finrank (ZMod 2) ↥(B₁ ⊓ Z₁) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (B₁ ⊓ Z₂) (B₂ ⊓ Z₁)
  have hinf : (B₁ ⊓ Z₂) ⊓ (B₂ ⊓ Z₁) = B₁ ⊓ Z₁ :=
    le_antisymm (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
      (le_inf (inf_le_inf_left _ hZ) (inf_le_inf_right _ hB))
  have hsup : (B₁ ⊓ Z₂) ⊔ (B₂ ⊓ Z₁) ≤ B₂ ⊓ Z₂ :=
    sup_le (inf_le_inf_right _ hB) (inf_le_inf_left _ hZ)
  have hmono := Submodule.finrank_mono hsup
  rw [hinf] at h
  omega

private theorem mu_nonneg {K : ℕ → PreAbstractSimplicialComplex V} (hK : Monotone K)
    (m k : ℕ) {a b : ℕ} (hab : a < b) :
    0 ≤ pb K m k a (b - 1) - pb K m k a b - pb K m k (a - 1) (b - 1) + pb K m k (a - 1) b := by
  rw [pb_eq K m k (by omega : a ≤ b - 1), pb_eq K m k hab.le,
    pb_eq K m k (by omega : a - 1 ≤ b - 1), pb_eq K m k (by omega : a - 1 ≤ b)]
  have := finrank_inf_add_le (deathSpace_mono hK m k (Nat.sub_le b 1))
    (cycles_mono (hK (Nat.sub_le a 1)) k)
  linarith

private theorem sum_Ioc_telescope (F : ℕ → ℤ) {j n : ℕ} (h : j ≤ n) :
    ∑ b ∈ Finset.Ioc j n, (F (b - 1) - F b) = F j - F n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hjn ih =>
    rw [Finset.sum_Ioc_succ_top hjn, ih, Nat.add_sub_cancel]
    ring

private theorem countP_sum {ι : Type*} (P : PersistenceBar → Prop) [DecidablePred P]
    (s : Finset ι) (f : ι → Barcode) :
    Multiset.countP P (∑ i ∈ s, f i) = ∑ i ∈ s, Multiset.countP P (f i) :=
  map_sum (Multiset.countPAddMonoidHom P) f s

/-- **Persistent Betti numbers are read off the barcode.** Let `K` be a monotone family of
simplicial complexes on a finite vertex type with `K 0 = ⊥`, let `x : ℕ → ℝ` be strictly
increasing, and let `i ≤ j ≤ m`. Then the number of bars of degree `k` of `barcode K x m k`
with birth at most `xᵢ` and death after `xⱼ` equals `dim Hₖ^{j-i}(Kᵢ)`.

Source: H. Edelsbrunner, J. Harer, *Computational Topology: An Introduction*, AMS 2010,
Chapter VII, p. 152 (Fundamental Lemma of Persistent Homology), the reference given for
persistent homology by Z. Cang, L. Mu, G.-W. Wei, PLoS Comput. Biol. 14 (2018) e1005929,
Methods, "Persistent homology". -/
theorem barcodeRank_barcode {K : ℕ → PreAbstractSimplicialComplex V} (hK : Monotone K)
    (h0 : K 0 = ⊥) {x : ℕ → ℝ} (hx : StrictMono x) {m i j : ℕ} (hij : i ≤ j) (hjm : j ≤ m)
    (k : ℕ) :
    barcodeRank (barcode K x m k) k (x i) (x j) =
      Module.finrank (ZMod 2) (persistentHomology K k i (j - i)) := by
  classical
  set P : PersistenceBar → Prop :=
    fun b => b.degree = k ∧ b.birth ≤ x i ∧ (x j : WithTop ℝ) < b.death with hP
  have hcount : ∀ a ∈ Finset.Ioc 0 m, ∀ b ∈ Finset.Ioc a (m + 1),
      Multiset.countP P (barMultiplicity K m k a b •
        if h : (x a : WithTop ℝ) < (if b ≤ m then (x b : WithTop ℝ) else ⊤) then
          ({⟨k, x a, if b ≤ m then (x b : WithTop ℝ) else ⊤, h⟩} : Barcode)
        else 0) = if a ≤ i ∧ j < b then barMultiplicity K m k a b else 0 := by
    intro a ha b hb
    rw [Finset.mem_Ioc] at ha hb
    have hlt : (x a : WithTop ℝ) < (if b ≤ m then (x b : WithTop ℝ) else ⊤) := by
      split_ifs
      · exact WithTop.coe_lt_coe.2 (hx hb.1)
      · exact WithTop.coe_lt_top _
    simp only [hlt, ↓reduceDIte]
    rw [Multiset.countP_nsmul, Multiset.countP_eq_card_filter,
      Multiset.filter_singleton]
    have hiff : P ⟨k, x a, if b ≤ m then (x b : WithTop ℝ) else ⊤, hlt⟩ ↔ a ≤ i ∧ j < b := by
      simp only [hP, true_and, hx.le_iff_le]
      refine and_congr_right fun _ => ?_
      split_ifs with hbm
      · rw [WithTop.coe_lt_coe, hx.lt_iff_lt]
      · exact iff_of_true (WithTop.coe_lt_top _) (by omega)
    by_cases hc : a ≤ i ∧ j < b
    · have hp := hiff.2 hc
      simp only [hp, hc, and_self, ↓reduceIte, Multiset.card_singleton, mul_one]
    · have hp : ¬P ⟨k, x a, if b ≤ m then (x b : WithTop ℝ) else ⊤, hlt⟩ :=
        fun h => hc (hiff.1 h)
      simp only [hp, hc, ↓reduceIte, Multiset.empty_eq_zero, Multiset.card_zero, mul_zero]
  have hsum : barcodeRank (barcode K x m k) k (x i) (x j) =
      ∑ a ∈ Finset.Ioc 0 m, ∑ b ∈ Finset.Ioc a (m + 1),
        if a ≤ i ∧ j < b then barMultiplicity K m k a b else 0 := by
    unfold barcodeRank barcode
    rw [← Multiset.countP_eq_card_filter, countP_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [countP_sum]
    exact Finset.sum_congr rfl fun b hb => hcount a ha b hb
  have hinner : ∀ a ∈ Finset.Ioc 0 m,
      (∑ b ∈ Finset.Ioc a (m + 1), if a ≤ i ∧ j < b then barMultiplicity K m k a b else 0) =
        if a ≤ i then ∑ b ∈ Finset.Ioc j (m + 1), barMultiplicity K m k a b else 0 := by
    intro a _
    split_ifs with hai
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext b
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      omega
    · exact Finset.sum_eq_zero fun b _ => by simp [hai]
  rw [hsum, Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfilt : (Finset.Ioc 0 m).filter (· ≤ i) = Finset.Ioc 0 i := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    omega
  rw [hfilt]
  have hz : ∀ a ∈ Finset.Ioc 0 i, ∀ b ∈ Finset.Ioc j (m + 1),
      (barMultiplicity K m k a b : ℤ) =
        pb K m k a (b - 1) - pb K m k a b - pb K m k (a - 1) (b - 1) + pb K m k (a - 1) b := by
    intro a ha b hb
    rw [Finset.mem_Ioc] at ha hb
    rw [barMultiplicity_eq, Int.toNat_of_nonneg (mu_nonneg hK m k (by omega))]
  have htop : ∀ a, pb K m k a (m + 1) = 0 := fun a => by simp [pb]
  have hbot : pb K m k 0 j = 0 := by
    rw [pb_eq K m k (Nat.zero_le j), h0, cycles_bot]
    simp
  have hmain : ((∑ a ∈ Finset.Ioc 0 i, ∑ b ∈ Finset.Ioc j (m + 1),
      barMultiplicity K m k a b : ℕ) : ℤ) = pb K m k i j := by
    push_cast
    rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hz a ha b hb]
    have hin : ∀ a ∈ Finset.Ioc 0 i,
        ∑ b ∈ Finset.Ioc j (m + 1),
          (pb K m k a (b - 1) - pb K m k a b - pb K m k (a - 1) (b - 1) + pb K m k (a - 1) b) =
        pb K m k a j - pb K m k (a - 1) j := by
      intro a _
      have := sum_Ioc_telescope (fun b => pb K m k a b - pb K m k (a - 1) b) (by omega : j ≤ m + 1)
      simp only [htop, sub_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.sum_congr rfl hin]
    have := sum_Ioc_telescope (fun a => pb K m k a j) (Nat.zero_le i)
    have hneg : ∑ a ∈ Finset.Ioc 0 i, (pb K m k a j - pb K m k (a - 1) j) =
        -∑ a ∈ Finset.Ioc 0 i, (pb K m k (a - 1) j - pb K m k a j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hneg, this, hbot]
    ring
  have hpb : pb K m k i j = Module.finrank (ZMod 2) (persistentHomology K k i (j - i)) := by
    simp [pb, hjm]
  exact_mod_cast hmain.trans hpb

/-- **Betti numbers count the bars containing a filtration value.** Let `K` be a monotone
family of simplicial complexes on a finite vertex type with `K 0 = ⊥`, let `x : ℕ → ℝ` be
strictly increasing, and let `i ≤ m`. Then `βₖ(Kᵢ)` equals the number of bars `[b, d)` of
degree `k` of `barcode K x m k` with `b ≤ xᵢ < d`.

Source: Z. Cang, L. Mu, G.-W. Wei, PLoS Comput. Biol. 14 (2018) e1005929, Methods,
"Homology" and "Persistent homology", with the Fundamental Lemma of Persistent Homology of
H. Edelsbrunner, J. Harer, *Computational Topology: An Introduction*, AMS 2010, Chapter VII,
p. 152. -/
theorem betti_eq_barcodeRank {K : ℕ → PreAbstractSimplicialComplex V} (hK : Monotone K)
    (h0 : K 0 = ⊥) {x : ℕ → ℝ} (hx : StrictMono x) {m i : ℕ} (him : i ≤ m) (k : ℕ) :
    betti (K i) k = barcodeRank (barcode K x m k) k (x i) (x i) := by
  rw [barcodeRank_barcode hK h0 hx le_rfl him k]
  have h := pb_eq K m k (le_refl i)
  rw [deathSpace_of_le him, inf_eq_left.2 (boundaries_le_cycles (K i) k)] at h
  simp only [pb, him, ↓reduceIte] at h
  have hle := Submodule.finrank_mono (boundaries_le_cycles (K i) k)
  unfold betti
  omega

end Chains

end MathlibExt.Topology.TDA
