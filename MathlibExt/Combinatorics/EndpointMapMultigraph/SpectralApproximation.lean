/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.WeightedLaplacian
import MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian

/-!
# Spectral approximation and cut approximation

A spectral approximation controls the Laplacian energy of every real vertex potential.
Restricting to indicator potentials controls the weight of every cut. Both comparisons use
relative error with respect to the original graph, not the approximating graph.

See D. A. Spielman and N. Srivastava, *Graph Sparsification by Effective Resistances*,
[arXiv:0803.0929v4](https://arxiv.org/abs/0803.0929), equation (1) and §1, pp. 1–2.
We use only the approximation criterion, not the construction of a sparse subgraph. The
indicator argument itself needs no sign conditions on weights or error; the definitions
below restrict to nonnegative weights and `0 < ε < 1` for the relative-error interpretation.
-/

@[expose] public section

namespace EndpointMapMultigraph

/-- Two endpoint maps and a nonnegative weight for each edge. Bundling just this data lets
comparisons share a vertex type while each graph retains its own edge type. -/
structure WeightedPresentation (V E : Type*) where
  /-- First endpoint. -/
  end₁ : E → V
  /-- Second endpoint. The ordering of the two endpoints does not orient the graph. -/
  end₂ : E → V
  /-- Real edge weights, counted separately on parallel edges. -/
  weight : E → ℝ
  /-- Each edge has nonnegative weight. -/
  weight_nonneg : 0 ≤ weight

namespace WeightedPresentation

open Matrix

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (H : WeightedPresentation V F) (G : WeightedPresentation V E) (ε : Set.Ioo (0 : ℝ) 1)

/-- `H` is a cut approximation of `G` with tolerance `ε` if for every finite vertex set `S`,
the total weight of the edges of `H` crossing `S` lies between `1 - ε` and `1 + ε` times
the corresponding total for `G`. On finite vertex types `Finset V` ranges over all subsets. -/
def IsCutApproximation : Prop :=
  ∀ S : Finset V,
    let g := ∑ e ∈ cut G.end₁ G.end₂ S, G.weight e
    let h := ∑ e ∈ cut H.end₁ H.end₂ S, H.weight e
    (1 - (ε : ℝ)) * g ≤ h ∧ h ≤ (1 + (ε : ℝ)) * g

/-- `H` is a spectral approximation of `G` with tolerance `ε` if for every real vertex
potential `x`, its energy in `H` lies between `1 - ε` and `1 + ε` times its energy in `G`. -/
def IsSpectralApproximation : Prop :=
  ∀ x : V → ℝ,
    let g := x ⬝ᵥ (laplacian G.end₁ G.end₂ G.weight *ᵥ x)
    let h := x ⬝ᵥ (laplacian H.end₁ H.end₂ H.weight *ᵥ x)
    (1 - (ε : ℝ)) * g ≤ h ∧ h ≤ (1 + (ε : ℝ)) * g

/-- Spectral approximation implies cut approximation: test the energy bounds on `indicator S`
for each cut. No relation between the two edge types or their endpoint maps is needed. -/
theorem IsSpectralApproximation.isCutApproximation {H : WeightedPresentation V F}
    {G : WeightedPresentation V E} {ε : Set.Ioo (0 : ℝ) 1} (h : H.IsSpectralApproximation G ε) :
    H.IsCutApproximation G ε := by
  intro S
  simpa only [indicator_dotProduct_mulVec_laplacian] using h (indicator S)

/-- Equivalently, the two differences in the Loewner bounds `(1 - ε)L_G ≼ L_H ≼ (1 + ε)L_G`
are positive semidefinite. The matrices are compared on vertices, not on edges. -/
theorem isSpectralApproximation_iff_posSemidef :
    let LG := laplacian G.end₁ G.end₂ G.weight
    let LH := laplacian H.end₁ H.end₂ H.weight
    H.IsSpectralApproximation G ε ↔
      (LH - (1 - (ε : ℝ)) • LG).PosSemidef ∧ ((1 + (ε : ℝ)) • LG - LH).PosSemidef := by
  have hG := (posSemidef_laplacian G.end₁ G.end₂ G.weight_nonneg).isHermitian
  have hH := (posSemidef_laplacian H.end₁ H.end₂ H.weight_nonneg).isHermitian
  simp only [IsSpectralApproximation, posSemidef_iff_dotProduct_mulVec,
    hH.sub (hG.smul (IsSelfAdjoint.all (1 - (ε : ℝ)))),
    (hG.smul (IsSelfAdjoint.all (1 + (ε : ℝ)))).sub hH, true_and, star_trivial,
    sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg, forall_and]

end WeightedPresentation

/-! ### Eliminating nonterminals -/

open Matrix

/-- The Schur complement of a real matrix onto the terminal set `T`, with the complement
`N = V ∖ T` eliminated. Its inverse has the usual meaning when the principal block on `N`
is invertible. -/
noncomputable def schurComplementOnto {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V ℝ) (T : Finset V) : Matrix T T ℝ :=
  let N := Finset.univ \ T
  let LTT : Matrix T T ℝ := L.submatrix Subtype.val Subtype.val
  let LTN : Matrix T N ℝ := L.submatrix Subtype.val Subtype.val
  let LNN : Matrix N N ℝ := L.submatrix Subtype.val Subtype.val
  let LNT : Matrix N T ℝ := L.submatrix Subtype.val Subtype.val
  LTT - LTN * LNN⁻¹ * LNT

/-- Writing `S` for the Schur complement of the input Laplacian onto `T` and `L_H` for the
Laplacian of the candidate graph, the candidate graph on `T` is a `(1 ± ε)` spectral vertex
sparsifier when `(1 − ε) S ≼ L_H ≼ (1 + ε) S`. The endpoint maps of the candidate graph take
values in the terminal subtype, so its vertex set is `T`. Loewner inequalities are expressed by
positive semidefinite matrix differences. -/
noncomputable def IsSpectralVertexSparsifier {V E F : Type*}
    [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (end₁ end₂ : E → V) (w : E → ℝ) (T : Finset V)
    (endH₁ endH₂ : F → T) (wH : F → ℝ) (ε : ℝ) : Prop :=
  let SC := schurComplementOnto (laplacian end₁ end₂ w) T
  let LH := laplacian endH₁ endH₂ wH
  (LH - (1 - ε) • SC).PosSemidef ∧ ((1 + ε) • SC - LH).PosSemidef

open MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian in
/-- **Positive definiteness of the grounded block outside a terminal set.**
In a finite connected network with strictly positive edge weights, deleting the rows and
columns of any nonempty terminal set leaves a positive definite principal Laplacian block.
The statement includes the empty matrix when every vertex is a terminal.

Source: Durfee, Gao, Goranci and Peng, [arXiv:1906.10530v1, §2, Eq. (1) and the Schur-complement formula, pp. 5–6](https://arxiv.org/pdf/1906.10530v1#page=6),
for elimination of the nonterminals. Positive definiteness in this endpoint-map formulation,
including the all-terminal case, is proved here. -/
theorem nonterminal_laplacian_posDef {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (end₁ end₂ : E → V) (w : E → ℝ)
    (connected : (underlyingGraph end₁ end₂).Connected) (positive : ∀ e, 0 < w e)
    (T : Finset V) (hT : T.Nonempty) :
    ((laplacian end₁ end₂ w).submatrix (Subtype.val : ↥(Finset.univ \ T) → V)
      Subtype.val).PosDef := by
  obtain ⟨r, hr⟩ := hT
  -- The endpoint-map convention is positive at end₁, the head in the arc convention.
  have adj : positiveArcGraph end₂ end₁ w = underlyingGraph end₁ end₂ := by
    ext u v
    simp only [positiveArcGraph, underlyingGraph, SimpleGraph.fromRel_adj, positive, true_and]
    apply and_congr_right; intro _
    rw [or_comm]; exact or_congr (exists_congr fun _ ↦ and_comm) (exists_congr fun _ ↦ and_comm)
  have ground := grounded_weightedLaplacian_posDef end₂ end₁ w (fun e ↦ (positive e).le) r
    (by rw [adj]; exact connected.preconnected r)
  let embed (v : ↥(Finset.univ \ T)) : {x : V // x ≠ r} :=
    ⟨v.val, fun eq ↦ (Finset.mem_sdiff.mp v.property).2 (eq ▸ hr)⟩
  have mat : MathlibExt.Combinatorics.Graph.ArcNetwork.incidenceMatrix end₂ end₁ =
      orientedIncidence end₁ end₂ := by ext; rfl
  rw [mat] at ground
  change ((laplacian end₁ end₂ w).submatrix (Subtype.val : {v : V // v ≠ r} → V)
    Subtype.val).PosDef at ground
  have h := ground.submatrix (show Function.Injective embed from
    fun _ _ eq ↦ Subtype.ext (congrArg (fun x : {v : V // v ≠ r} ↦ x.val) eq))
  rw [Matrix.submatrix_submatrix] at h; exact h

/-- **Terminal Schur energy is the least energy of an extension.**
In a finite connected network with strictly positive edge weights and nonempty terminal set
$T$, fix any real potential on $T$. Its quadratic form under the terminal Schur complement
is attained as the minimum of the full Laplacian energy over all extensions to the vertices.

Source: G. L. Miller and R. Peng, [*Approximate Maximum Flow on Separable Undirected Graphs*, Lemma B.2, p. 23 and proof p. 30](https://arxiv.org/pdf/1210.5227v1#page=23),
for the minimum over interior potentials at fixed boundary values. -/
theorem schurComplementOnto_energy_isLeast {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (end₁ end₂ : E → V) (w : E → ℝ)
    (connected : (underlyingGraph end₁ end₂).Connected) (positive : ∀ e, 0 < w e)
    (T : Finset V) (hT : T.Nonempty) (x : T → ℝ) :
    let L := laplacian end₁ end₂ w
    IsLeast {s : ℝ | ∃ z : V → ℝ, (∀ i : T, z i.val = x i) ∧ z ⬝ᵥ (L *ᵥ z) = s}
      (x ⬝ᵥ (schurComplementOnto L T *ᵥ x)) := by
  classical
  let L := laplacian end₁ end₂ w
  let N := Finset.univ \ T
  let A : Matrix T T ℝ := L.submatrix Subtype.val Subtype.val
  let B : Matrix T N ℝ := L.submatrix Subtype.val Subtype.val
  let D : Matrix N N ℝ := L.submatrix Subtype.val Subtype.val
  have pd : D.PosDef := nonterminal_laplacian_posDef end₁ end₂ w connected positive T hT
  let _ : Invertible D := pd.isUnit.invertible
  let e : T ⊕ N ≃ V := (Equiv.sumCongr (Equiv.refl T) (Equiv.subtypeEquivRight
    (show ∀ v : V, v ∈ N ↔ v ∉ T by simp [N]))).trans (Equiv.sumCompl (· ∈ T))
  have l (i : T) : e (.inl i) = i.val := rfl
  have r (j : N) : e (.inr j) = j.val := rfl
  have flip : Bᴴ = L.submatrix (Subtype.val : N → V) (Subtype.val : T → V) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_submatrix,
      laplacian_transpose]
  have blocks : fromBlocks A B Bᴴ D = L.submatrix e e := by
    rw [flip]; ext (i | i) (j | j) <;> rfl
  have sc : A - B * D⁻¹ * Bᴴ = schurComplementOnto L T := by rw [flip]; rfl
  let offset := (D⁻¹ * Bᴴ) *ᵥ x
  have energy (z : V → ℝ) (hz : ∀ i : T, z i.val = x i) :
      z ⬝ᵥ (L *ᵥ z) = (offset + fun j : N ↦ z j.val) ⬝ᵥ (D *ᵥ (offset + fun j : N ↦ z j.val)) +
        x ⬝ᵥ (schurComplementOnto L T *ᵥ x) := by
    let y := fun j : N ↦ z j.val
    have coords : (x ⊕ᵥ y) = z ∘ e := by funext i; cases i with
      | inl i => exact (hz i).symm
      | inr j => rfl
    have hs := schur_complement_eq₂₂ A B x y pd.isHermitian
    simp only [star_trivial, ← dotProduct_mulVec, blocks, sc, coords, submatrix_mulVec_equiv,
      Function.comp_assoc, e.self_comp_symm, Function.comp_id,
      comp_equiv_dotProduct_comp_equiv] at hs
    exact hs
  refine ⟨?_, ?_⟩
  · let z := (x ⊕ᵥ (-offset)) ∘ e.symm
    have zx (i : T) : z i.val = x i := by rw [← l]; simp [z]
    have zy : (fun j : N ↦ z j.val) = -offset := by funext j; rw [← r]; simp [z]
    refine ⟨z, zx, ?_⟩
    rw [energy z zx, zy, add_neg_cancel, zero_dotProduct, zero_add]
  · rintro _ ⟨z, hz, rfl⟩; rw [energy z hz]
    exact le_add_of_nonneg_left (by simpa only [star_trivial] using
      pd.posSemidef.dotProduct_mulVec_nonneg (offset + fun j : N ↦ z j.val))

-- Use the same nonnegative weighted presentations and open tolerance interval as the
-- same-vertex API above. A proper terminal set has an actual interior vertex; the
-- definiteness lemma itself also works when that set of vertices is empty.
private theorem proper_terminal_blocks {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq F] (end₁ end₂ : E → V) (w : E → ℝ)
    (connected : (underlyingGraph end₁ end₂).Connected) (positive : ∀ e, 0 < w e)
    (T : Finset V) (hT : T.Nonempty) (proper : T ≠ Finset.univ)
    (H : WeightedPresentation T F) (ε : Set.Ioo (0 : ℝ) 1) :
    let N := Finset.univ \ T
    let L := laplacian end₁ end₂ w
    let D := L.submatrix (Subtype.val : N → V) Subtype.val
    let SC := schurComplementOnto L T
    let LH := laplacian H.end₁ H.end₂ H.weight
    N.Nonempty ∧ D.PosDef ∧ IsUnit D ∧
      (IsSpectralVertexSparsifier end₁ end₂ w T H.end₁ H.end₂ H.weight ε.val ↔
        (LH - (1 - ε.val) • SC).PosSemidef ∧ ((1 + ε.val) • SC - LH).PosSemidef) := by
  have h := nonterminal_laplacian_posDef end₁ end₂ w connected positive T hT
  exact ⟨Finset.sdiff_nonempty.mpr (fun sub ↦ proper (Finset.univ_subset_iff.mp sub)),
    h, h.isUnit, Iff.rfl⟩

/-- **Terminal Schur complements and spectral vertex sparsifiers.** For a finite connected
undirected multigraph with positive real edge weights and a nonempty proper terminal set `T`,
the principal Laplacian block on `N = V ∖ T` is positive definite and invertible. Thus
`schurComplementOnto L T = LTT - LTN * LNN⁻¹ * LNT` is well defined. For `0 < ε < 1`, a
finite weighted graph on exactly `T` is a `(1 ± ε)` spectral vertex sparsifier precisely when
`(1 - ε) SC ≼ LH ≼ (1 + ε) SC`.

Finiteness makes the block matrices finite dimensional. Candidate edge weights are nonnegative;
zero weights may represent absent edges. Parallel edges and loops are allowed by the endpoint-map
representation, with loops contributing zero to the Laplacian.

Sources: Durfee, Gao, Goranci and Peng, *Fully Dynamic Spectral Vertex Sparsifiers and
Applications*, STOC 2019, arXiv:1906.10530; Kyng and Sachdeva, *Approximate Gaussian Elimination
for Laplacians: Fast, Sparse, and Simple*, FOCS 2016, arXiv:1605.02353. -/
theorem schurComplement_spectralVertexSparsifier {V E F : Type*}
    [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (end₁ end₂ : E → V) (w : E → ℝ)
    (hconnected : (underlyingGraph end₁ end₂).Connected) (hw : ∀ e, 0 < w e)
    (T : Finset V) (hT : T.Nonempty) (hTproper : T ≠ Finset.univ)
    (endH₁ endH₂ : F → T) (wH : F → ℝ) (hwH : ∀ f, 0 ≤ wH f)
    (ε : ℝ) (hεpos : 0 < ε) (hεlt : ε < 1) :
    let L := laplacian end₁ end₂ w
    let N := Finset.univ \ T
    let LNN : Matrix N N ℝ := L.submatrix Subtype.val Subtype.val
    let SC := schurComplementOnto L T
    let LH := laplacian endH₁ endH₂ wH
    LNN.PosDef ∧ IsUnit LNN ∧
      (IsSpectralVertexSparsifier end₁ end₂ w T endH₁ endH₂ wH ε ↔
        (LH - (1 - ε) • SC).PosSemidef ∧ ((1 + ε) • SC - LH).PosSemidef) := by
  exact (proper_terminal_blocks end₁ end₂ w hconnected hw T hT hTproper
    ⟨endH₁, endH₂, wH, hwH⟩ ⟨ε, hεpos, hεlt⟩).2

end EndpointMapMultigraph
