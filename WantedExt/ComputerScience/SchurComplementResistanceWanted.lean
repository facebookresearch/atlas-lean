/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.EndpointMapMultigraph.EffectiveResistance
public import WantedExt.ComputerScience.SpectralVertexSparsifierWanted

/-! # Schur complements of Laplacians preserve terminal effective resistances -/

@[expose] public section

universe u

namespace EndpointMapMultigraph

open Matrix

/-- The vector on `V` that is `x` on the terminal set `T` and `y` on its complement
`N = V ∖ T`, the block vector `(x, y)`.

Source: introduced here, to write the block vectors of Durfee, Gao, Goranci and Peng, *Fully
Dynamic Spectral Vertex Sparsifiers and Applications*, STOC 2019, arXiv:1906.10530v1, §2 (the
partition of the Laplacian into terminal and non-terminal blocks). -/
def glueTerminal {V : Type*} [DecidableEq V] [Fintype V] (T : Finset V) (x : T → ℝ)
    (y : (Finset.univ \ T : Finset V) → ℝ) : V → ℝ :=
  fun v =>
    if h : v ∈ T then x ⟨v, h⟩ else y ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_univ v, h⟩⟩

/-- The electrical energy of the demand `b` for the matrix `L`, in potential form: the supremum
of `2 bᵀ x - xᵀ L x` over all potentials `x`. The sources write the energy of a demand as
`bᵀ L⁺ b` with the pseudo-inverse `L⁺`; for a positive semidefinite `L` and a demand `b` in its
range the two agree.

Source: introduced here, as a pseudo-inverse-free form of the energy `bᵀ L⁺ b` of Durfee, Gao,
Goranci and Peng, *Fully Dynamic Spectral Vertex Sparsifiers and Applications*, STOC 2019,
arXiv:1906.10530v1, §2.1, Lemma 2.8. -/
noncomputable def demandEnergy {V : Type*} [Fintype V] (L : Matrix V V ℝ) (b : V → ℝ) : ℝ :=
  sSup {q | ∃ x : V → ℝ, q = 2 * (b ⬝ᵥ x) - x ⬝ᵥ (L *ᵥ x)}

/-- **Laplacian Schur complements are Laplacians and preserve terminal effective resistances.**
Let `G` be a finite connected multigraph with positive edge weights `w` and Laplacian `L`, let
`T` be a nonempty proper set of terminals, and let `SC = schurComplementOnto L T`. Then:

1. `SC` is the Laplacian of a connected multigraph on `T` with positive edge weights, and for all
   terminals `s, t` the effective resistance between them in that multigraph equals the effective
   resistance between them in `G`;
2. for every `x : T → ℝ`, `xᵀ SC x` is the minimum of `zᵀ L z` over the vectors `z` on `V` that
   agree with `x` on `T`, `z = glueTerminal T x y`;
3. for `0 < ε < 1`, every `(1 ± ε)` spectral vertex sparsifier `H` of `G` with respect to `T`, with
   nonnegative edge weights, satisfies `(1 + ε)⁻¹ R_G(s, t) ≤ R_H(s, t) ≤ (1 - ε)⁻¹ R_G(s, t)`
   for all terminals `s, t`, and for every demand `b` on `T` with total zero, the energy of `b`
   in `H` lies between `(1 + ε)⁻¹` and `(1 - ε)⁻¹` times the energy in `G` of `b` extended by
   zero to `V`.

The factors in 3 correct Durfee, Gao, Goranci and Peng's Lemma 2.5, which prints
`(1 - ε) R_G ≤ R_H ≤ (1 + ε) R_G`; its upper factor fails for `L_H = (1 - ε) SC`, where
`R_H = R_G / (1 - ε)`. The sources do not prove the connectivity in 1, the variational identity
in 2 or the bounds in 3. The setting's assumption `T ≠ V` is kept as `_hTproper`; the statement
also holds without it.

Sources: R. Kyng and S. Sachdeva, *Approximate Gaussian Elimination for Laplacians: Fast,
Sparse, and Simple*, FOCS 2016, arXiv:1605.02353, §2 (clique structure of the Schur complement);
D. Durfee, Y. Gao, G. Goranci and R. Peng, *Fully Dynamic Spectral Vertex Sparsifiers and
Applications*, STOC 2019, arXiv:1906.10530v1, §2, Fact 2.2 and Lemma 2.5. -/
public theorem_wanted schurComplementOnto_preserves_effectiveResistance {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (end₁ end₂ : E → V) (w : E → ℝ)
    (hconnected : (underlyingGraph end₁ end₂).Connected) (hw : ∀ e, 0 < w e)
    (T : Finset V) (hT : T.Nonempty) (_hTproper : T ≠ Finset.univ) :
    let L := laplacian end₁ end₂ w
    let SC := schurComplementOnto L T
    (∃ (F : Type) (_ : Fintype F) (_ : DecidableEq F) (endS₁ endS₂ : F → T) (wS : F → ℝ),
      (∀ f, 0 < wS f) ∧ (underlyingGraph endS₁ endS₂).Connected ∧
        laplacian endS₁ endS₂ wS = SC ∧
        ∀ s t : T,
          effectiveResistance endS₁ endS₂ wS s t = effectiveResistance end₁ end₂ w s t) ∧
    (∀ x : T → ℝ, IsLeast
      {q | ∃ y : (Finset.univ \ T : Finset V) → ℝ,
        q = glueTerminal T x y ⬝ᵥ (L *ᵥ glueTerminal T x y)}
      (x ⬝ᵥ (SC *ᵥ x))) ∧
    ∀ (F : Type u) [Fintype F] [DecidableEq F] (endH₁ endH₂ : F → T) (wH : F → ℝ),
      (∀ f, 0 ≤ wH f) → ∀ ε : ℝ, 0 < ε → ε < 1 →
      IsSpectralVertexSparsifier end₁ end₂ w T endH₁ endH₂ wH ε →
      (∀ s t : T,
        (1 + ε)⁻¹ * effectiveResistance end₁ end₂ w s t ≤
            effectiveResistance endH₁ endH₂ wH s t ∧
          effectiveResistance endH₁ endH₂ wH s t ≤
            (1 - ε)⁻¹ * effectiveResistance end₁ end₂ w s t) ∧
      ∀ b : T → ℝ, ∑ t, b t = 0 →
        (1 + ε)⁻¹ * demandEnergy L (glueTerminal T b 0) ≤
            demandEnergy (laplacian endH₁ endH₂ wH) b ∧
          demandEnergy (laplacian endH₁ endH₂ wH) b ≤
            (1 - ε)⁻¹ * demandEnergy L (glueTerminal T b 0)

end EndpointMapMultigraph
