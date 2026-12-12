/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.QuasimorphismDefect

namespace WantedExt.GroupTheory.HomogeneousQuasimorphismWanted

open MathlibExt.GroupTheory.QuasimorphismDefectWanted

/-- **Homogeneous quasimorphisms.** A quasimorphism `φ ∈ Q(G)` is homogeneous if
`φ (g ^ n) = (n : ℝ) * φ g` for every `g : G` and `n : ℤ`, equivalently if it restricts to
a group homomorphism on every cyclic subgroup. The real linear subspace `Q^h(G) ⊆ Q(G)`
consists exactly of these homogeneous quasimorphisms; here `Q(G)` is
`(quasimorphismSpace G).1`.

Sources: D. Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009),
https://math.uchicago.edu/~dannyc/books/scl/scl.pdf, Chapter 2, Definition 2.20;
R. Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs,
vol. 227, American Mathematical Society (2017), https://doi.org/10.1090/surv/227,
Chapter 2, Definition 2.9 (see also https://arxiv.org/abs/1610.08339v2). -/
def_wanted homogeneousQuasimorphismSpace (G : Type*) [Group G] :
    { Qh : Submodule ℝ ((quasimorphismSpace G).1) //
      ∀ φ : (quasimorphismSpace G).1,
        φ ∈ Qh ↔ ∀ (g : G) (n : ℤ), φ.1 (g ^ n) = (n : ℝ) * φ.1 g }

end WantedExt.GroupTheory.HomogeneousQuasimorphismWanted
