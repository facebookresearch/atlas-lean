/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

@[expose] public section

namespace MathlibExt.GraphTheory.PaletteBlockCertificateWanted

/-- **Palette block certificate.** For an edge labeling `C` of the complete graph on `I × V`,
a certificate consists of finite excluded-color palettes `P i` and maps
`ℓ i c : V → Fin j` for `c ∉ P i`, subject to five defining conditions:
each block has no monochromatic triangle; colors in `P i` occur on no internal edge of block `i`;
internal edges of color `c ∉ P i` have differently labeled endpoints; an edge between distinct
blocks has its color in exactly one of their palettes; and two edges of color `c ∉ P i` from
block `i` to the same vertex of a distinct block have equally labeled source endpoints.
The types `I`, `V`, and `K` are arbitrary, `j` is a natural number, and edges are unordered pairs
of distinct vertices. `PaletteBlockCertificate C j` specifies the type of these certificates, fixed
by equality to the subtype of palettes, label maps and all five conditions; no certificate is
required to exist.

Source: OpenAI's unrefereed `ten-proofs` formal development, revision `94bc0feb`,
[`PaletteBlockCertificate`, lines 1058–1084](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L1058-L1084).
-/
public def_wanted PaletteBlockCertificate {I V K : Type*}
    (C : SimpleGraph.TopEdgeLabeling (I × V) K) (j : ℕ) :
    {T : Type _ // T =
      {data : (Σ P : I → Finset K, ∀ (i : I) (c : K), c ∉ P i → V → Fin j) //
        (∀ (i : I) (c : K) (u v w : V),
          ¬ ((C.labelGraph c).Adj (i, u) (i, v) ∧
            (C.labelGraph c).Adj (i, v) (i, w) ∧
            (C.labelGraph c).Adj (i, u) (i, w))) ∧
        (∀ (i : I) (c : K), c ∈ data.1 i → ∀ (u v : V),
          ¬ (C.labelGraph c).Adj (i, u) (i, v)) ∧
        (∀ (i : I) (c : K) (hc : c ∉ data.1 i) (u v : V),
          (C.labelGraph c).Adj (i, u) (i, v) →
            data.2 i c hc u ≠ data.2 i c hc v) ∧
        (∀ (i k : I), i ≠ k → ∀ (c : K) (u v : V),
          (C.labelGraph c).Adj (i, u) (k, v) →
            ((c ∈ data.1 i ∧ c ∉ data.1 k) ∨ (c ∉ data.1 i ∧ c ∈ data.1 k))) ∧
        (∀ (i k : I), i ≠ k → ∀ (c : K) (hc : c ∉ data.1 i) (u u' v : V),
          (C.labelGraph c).Adj (i, u) (k, v) →
          (C.labelGraph c).Adj (i, u') (k, v) →
            data.2 i c hc u = data.2 i c hc u')}}

end MathlibExt.GraphTheory.PaletteBlockCertificateWanted
