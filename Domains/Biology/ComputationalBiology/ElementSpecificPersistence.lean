/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TDA.SimplicialPersistence

/-!
# Element-specific persistent homology of biomolecules

Element-specific (multi-component) persistent homology of Z. Cang, L. Mu and G.-W. Wei,
*Representability of algebraic topology for biomolecules in machine learning based scoring and
virtual screening*, PLoS Comput. Biol. 14 (2018) e1005929, Methods, "Element specific persistent
homology": the barcodes of a molecule are computed separately on the atoms whose element types
lie in a chosen set, for instance all carbon atoms (hydrophobic network) or all nitrogen and
oxygen atoms (hydrophilic and hydrogen-bond network).

* `elementBarcode d element S r m k`: the `k`-th barcode of the Vietoris–Rips filtration of the
  atoms with element type in `S`, for a dissimilarity `d : X → X → [0, ∞]` between atoms; the
  dissimilarity may be any of the distance matrices of the source, including kernel-transformed
  distances or entries set to a large constant, since `dissimilarityRips` uses only the pairwise
  values of `d`.
* `betti_eq_barcodeRank_elementBarcode`: for strictly increasing scales `rᵢ` and `1 ≤ i ≤ m`,
  the `k`-th Betti number of the Vietoris–Rips complex at scale `rᵢ` of the selected atoms is
  the number of bars of `elementBarcode d element S r m k` containing `rᵢ`.

The generic constructions (Vietoris–Rips complexes of a dissimilarity, chains, cycles and
boundaries over `ℤ₂`, persistent homology groups and barcodes) are in
`MathlibExt.Topology.TDA.SimplicialPersistence`.
-/

@[expose] public section

open scoped ENNReal NNReal
open MetaMathlibExt MathlibExt.Topology.TDA

namespace Domains.Biology.ComputationalBiology.ElementSpecificPersistence

variable {X E : Type*} [Fintype X] [DecidableEq X] [DecidableEq E]

/-- **Element-specific Vietoris–Rips barcode.** For a finite set of atoms `X` with element types
`element : X → E`, a dissimilarity `d : X → X → [0, ∞]`, a finite set `S` of element types,
scales `r : ℕ → ℝ≥0`, a last index `m` and a dimension `k`, the barcode
`barcode (ripsFiltration d_S r) (fun i => rᵢ) m k` of the Vietoris–Rips filtration of the atoms
`x` with `element x ∈ S`, where `d_S` is `d` restricted to those atoms.

Source: Z. Cang, L. Mu, G.-W. Wei, *Representability of algebraic topology for biomolecules in
machine learning based scoring and virtual screening*, PLoS Comput. Biol. 14 (2018) e1005929,
Methods, "Element specific persistent homology" and "Simplicial complexes and filtration". -/
noncomputable def elementBarcode (d : X → X → ℝ≥0∞) (element : X → E) (S : Finset E)
    (r : ℕ → ℝ≥0) (m k : ℕ) : Barcode :=
  barcode (ripsFiltration (fun a b : {x // element x ∈ S} => d a b) r) (fun i => (r i : ℝ)) m k

/-- **Element-specific Betti numbers are read off the element-specific barcode.** Let `X` be a
finite set of atoms with element types `element : X → E`, let `d : X → X → [0, ∞]`, let `S` be a
finite set of element types, let `r : ℕ → ℝ≥0` be strictly increasing, and let `1 ≤ i ≤ m`.
Then the `k`-th Betti number over `ℤ₂` of the Vietoris–Rips complex at scale `rᵢ` of the atoms
with element type in `S` equals the number of bars `[b, d')` of degree `k` of
`elementBarcode d element S r m k` with `b ≤ rᵢ < d'`.

Source: Z. Cang, L. Mu, G.-W. Wei, PLoS Comput. Biol. 14 (2018) e1005929, Methods,
"Persistent homology" and "Element specific persistent homology", with the Fundamental Lemma
of Persistent Homology of H. Edelsbrunner, J. Harer, *Computational Topology: An
Introduction*, AMS 2010, Chapter VII, p. 152. -/
theorem betti_eq_barcodeRank_elementBarcode (d : X → X → ℝ≥0∞) (element : X → E)
    (S : Finset E) {r : ℕ → ℝ≥0} (hr : StrictMono r) {m i : ℕ} (hi : 1 ≤ i) (him : i ≤ m)
    (k : ℕ) :
    betti (dissimilarityRips (fun a b : {x // element x ∈ S} => d a b) (r i)) k =
      barcodeRank (elementBarcode d element S r m k) k (r i) (r i) := by
  have hK : Monotone (ripsFiltration (fun a b : {x // element x ∈ S} => d a b) r) := by
    intro p q hpq
    by_cases hp : p = 0
    · simp only [ripsFiltration, hp, ↓reduceIte]
      exact bot_le
    · have hq : q ≠ 0 := by omega
      simp only [ripsFiltration, hp, hq, ↓reduceIte]
      exact dissimilarityRips_mono _ (hr.monotone hpq)
  have h0 : ripsFiltration (fun a b : {x // element x ∈ S} => d a b) r 0 = ⊥ := by
    simp [ripsFiltration]
  have hx : StrictMono fun i => (r i : ℝ) := fun _ _ h => NNReal.coe_lt_coe.2 (hr h)
  have hKi : ripsFiltration (fun a b : {x // element x ∈ S} => d a b) r i =
      dissimilarityRips (fun a b : {x // element x ∈ S} => d a b) (r i) := by
    simp [ripsFiltration, Nat.one_le_iff_ne_zero.1 hi]
  rw [← hKi]
  exact betti_eq_barcodeRank hK h0 hx him k

end Domains.Biology.ComputationalBiology.ElementSpecificPersistence
