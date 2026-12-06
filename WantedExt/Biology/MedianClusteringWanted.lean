/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.MedianClusteringEMD

/-! # Median clustering minimizes total earth mover's distance -/

namespace WantedExt.Biology.MedianClusteringWanted

open MathlibExt.Probability.MedianClusteringEMD

/-- For a nonempty finite family of clusterings on the real line, the pointwise lower-median
CDF is the CDF of a clustering supported on the union of the input supports, and this clustering
minimizes total earth mover's distance to the inputs among all finite clusterings.

`Clustering` bundles finitely supported real weights, nonnegativity, and total mass one.
Its CDF includes the mass at the evaluation point, and `emd` is the Lebesgue integral over
the entire real line of the absolute CDF difference. With `H = n + 1`, `medianCDF` selects
the one-based rank `⌈H/2⌉`, including the lower of the two central values for even `H`.
The comparison clustering has no restriction on its number or locations of atoms.

Source: S. C. Dentro, I. Leshchiner, K. Haase et al., "Characterizing genetic intra-tumor
heterogeneity across 2,658 human cancer genomes", Cell 184 (2021), STAR Methods,
"Weme (WM – Weighted Median)", https://doi.org/10.1016/j.cell.2021.03.009. -/
public theorem_wanted exists_medianClustering_minimizing_total_emd
    (n : ℕ) (C : Fin (n + 1) → Clustering) :
    ∃ M : Clustering,
      (∀ x : ℝ, M.cdf x = medianCDF C x) ∧
      M.weights.support ⊆ pooledLocations C ∧
      ∀ G : Clustering, (∑ i, emd (C i) M) ≤ ∑ i, emd (C i) G

end WantedExt.Biology.MedianClusteringWanted
