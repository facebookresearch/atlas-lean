/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.CompleteLattice.Basic

@[expose] public section

namespace MathlibExt.GroupTheory.QuasimorphismDefectWanted

open scoped ENNReal

/-- **Defect of a real-valued function on a group.** For a group `G` and a function
`φ : G → ℝ`, the defect is `D(φ) = sup_{g, h ∈ G} |φ(g * h) - φ g - φ h|`, taken in `ℝ≥0∞`
so the supremum always exists (it is `∞` exactly when the failure of `φ` to be a homomorphism
is unbounded).

Sources: D. Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009),
https://math.uchicago.edu/~dannyc/books/scl/scl.pdf, Chapter 2, Definition 2.15 (the least uniform
bound for a quasimorphism; here the extended supremum is defined for every real-valued function on
the group); R. Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and
Monographs, vol. 227, American Mathematical Society (2017), https://doi.org/10.1090/surv/227,
Chapter 2, Definition 2.7 (see also https://arxiv.org/abs/1610.08339v2). -/
noncomputable def quasimorphismDefect {G : Type*} [Group G] (φ : G → ℝ) : ℝ≥0∞ :=
  ⨆ (g : G) (h : G), ENNReal.ofReal |φ (g * h) - φ g - φ h|

/-- **(Real) quasimorphism on a group.** A function `φ : G → ℝ` is a quasimorphism when its
defect is finite, `D(φ) < ∞`, that is, when its failure to be a homomorphism is uniformly
bounded.

Sources: D. Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009),
https://math.uchicago.edu/~dannyc/books/scl/scl.pdf, Chapter 2, Definition 2.15;
R. Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs,
vol. 227, American Mathematical Society (2017), https://doi.org/10.1090/surv/227, Chapter 2,
Definition 2.7 (see also https://arxiv.org/abs/1610.08339v2). -/
def IsQuasimorphism {G : Type*} [Group G] (φ : G → ℝ) : Prop :=
  quasimorphismDefect φ < ∞

/-- **`Q(G)`, the real vector space of quasimorphisms.** For a group `G`, `Q(G)` is the real
vector space (submodule of `G → ℝ`) consisting of all quasimorphisms on `G`.

Sources: D. Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009),
https://math.uchicago.edu/~dannyc/books/scl/scl.pdf, Chapter 2, Definition 2.15;
R. Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs,
vol. 227, American Mathematical Society (2017), https://doi.org/10.1090/surv/227, Chapter 2,
Definition 2.7 (see also https://arxiv.org/abs/1610.08339v2). -/
public def_wanted quasimorphismSpace (G : Type*) [Group G] :
    { Q : Submodule ℝ (G → ℝ) // ∀ φ, φ ∈ Q ↔ IsQuasimorphism φ }

end MathlibExt.GroupTheory.QuasimorphismDefectWanted
