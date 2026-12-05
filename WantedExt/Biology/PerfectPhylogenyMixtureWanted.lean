/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Perfect phylogeny mixture and the sum condition

Let `F = (f_{i,j})` in `[0,1]^{n x m}` record, for each of `n` samples, the
fraction of genomes carrying each of `m` mutations. Under the infinite-sites
assumption a clone matrix `B` in `{0,1}^{(m+1) x m}` comes from a rooted clone
tree `S` on vertices `{0, …, m}`, and a mixture matrix `U` in `[0,1]^{n x (m+1)}`
has rows summing to `1`. The PPM problem asks for a factorization `F = UB`. The
ancestry graph `G` of `F` has an edge `(j, j')` iff `j = 0` or every row satisfies
`f_{i,j} >= f_{i,j'}`. `F` admits a solution iff `G` has a spanning arborescence
`H` rooted at `0` satisfying the sum condition
`f_{i,j} >= ∑_{j' in δ⁺_H(j)} f_{i,j'}` (with `f_{i,0} := 1`); `H` is then the
clone tree determining `B`.

## References

* P. Sashittal, V. Chen, A. Pasarkar, B. J. Raphael, "Joint inference of cell
  lineage and mitochondrial evolution from single-cell sequencing data",
  Bioinformatics (2024), Sections 2-3,
  <https://doi.org/10.1093/bioinformatics/btae231>.
-/

@[expose] public section

namespace WantedExt.Biology.PerfectPhylogenyMixtureWanted

open scoped BigOperators

/-- The frequency matrix `F` extended by `f_{i,0} := 1`: `extFreq F i 0 = 1` and
`extFreq F i j.succ = F i j`. -/
def extFreq {n m : ℕ} (F : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) :
    Fin (m + 1) → ℝ :=
  Fin.cases 1 (fun j => F i j)

/-- The **ancestry graph** `G` of `F`: vertices `{0, …, m}`, with an edge `(j, j')`
iff `j = 0` or `f_{i,j} ≥ f_{i,j'}` for every row `i` (with `f_{i,0} := 1`). -/
def AncestryGraph {n m : ℕ} (F : Matrix (Fin n) (Fin m) ℝ) :
    Fin (m + 1) → Fin (m + 1) → Prop :=
  fun j j' => j = 0 ∨ ∀ i, extFreq F i j' ≤ extFreq F i j

/-- A **spanning arborescence** rooted at `0`: the root has no parent, every other
vertex has exactly one parent, and every vertex is reachable from the root. -/
def IsArborescence {m : ℕ} (H : Fin (m + 1) → Fin (m + 1) → Prop) : Prop :=
  (∀ p, ¬ H p 0) ∧
    (∀ v, v ≠ 0 → ∃! p, H p v) ∧
    ∀ v, Relation.ReflTransGen H 0 v

/-- The children `δ⁺_H(j)` of `j` in `H`. -/
noncomputable def children {m : ℕ} (H : Fin (m + 1) → Fin (m + 1) → Prop)
    (j : Fin (m + 1)) : Finset (Fin (m + 1)) :=
  letI := Classical.propDecidable
  Finset.univ.filter (fun j' => H j j')

/-- The **sum condition**: `f_{i,j} ≥ ∑_{j' ∈ δ⁺_H(j)} f_{i,j'}` for all rows `i`
and vertices `j` (with `f_{i,0} := 1`). -/
def SumCondition {n m : ℕ} (F : Matrix (Fin n) (Fin m) ℝ)
    (H : Fin (m + 1) → Fin (m + 1) → Prop) : Prop :=
  ∀ i j, ∑ j' ∈ children H j, extFreq F i j' ≤ extFreq F i j

/-- A **mixture matrix** `U`: entries in `[0,1]` with rows summing to `1`. -/
def IsMixtureMatrix {n m : ℕ} (U : Matrix (Fin n) (Fin (m + 1)) ℝ) : Prop :=
  (∀ i j, 0 ≤ U i j ∧ U i j ≤ 1) ∧ ∀ i, ∑ j, U i j = 1

/-- The **clone matrix** `B` determined by `H`: clone `ℓ` carries mutation `j` iff
the vertex of `j` lies on the root-to-`ℓ` path, i.e. reaches `ℓ` in `H`. The edge
into vertex `j` is labelled by mutation `j`; the wild-type row `ℓ = 0` is all
zeros when `H` is an arborescence. -/
noncomputable def cloneMatrix {m : ℕ} (H : Fin (m + 1) → Fin (m + 1) → Prop) :
    Matrix (Fin (m + 1)) (Fin m) ℝ :=
  fun ℓ j =>
    letI := Classical.propDecidable
    if Relation.ReflTransGen H j.succ ℓ then 1 else 0

/-- `F` **admits a solution to the PPM problem**: a factorization `F = UB` with a
mixture matrix `U` and the clone matrix `B` of a clone tree `S` (an arborescence
rooted at `0`). -/
def AdmitsPPMSolution {n m : ℕ} (F : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∃ (U : Matrix (Fin n) (Fin (m + 1)) ℝ)
    (S : Fin (m + 1) → Fin (m + 1) → Prop),
    IsMixtureMatrix U ∧ IsArborescence S ∧ F = U * cloneMatrix S

/-- **Perfect phylogeny mixture and the sum condition**: `F` admits a solution to
the PPM problem iff its ancestry graph `G` has a spanning arborescence `H` rooted
at `0` satisfying the sum condition. Moreover, such an `H`, with the edge into
vertex `j` labelled by mutation `j`, is the clone tree `S` determining `B`: there
is a mixture matrix `U` with `F = U * cloneMatrix H`.

Source: P. Sashittal, V. Chen, A. Pasarkar, B. J. Raphael, "Joint inference of
cell lineage and mitochondrial evolution from single-cell sequencing data",
Bioinformatics (2024), Sections 2-3 (Problem 0.1, ancestry graph, Theorem 1,
restating the characterization of El-Kebir et al. 2015),
https://doi.org/10.1093/bioinformatics/btae231. -/
public theorem_wanted perfectPhylogenyMixture_iff_sumCondition {n m : ℕ}
    (F : Matrix (Fin n) (Fin m) ℝ)
    (hF : ∀ i j, 0 ≤ F i j ∧ F i j ≤ 1) :
    (AdmitsPPMSolution F ↔
      ∃ H, IsArborescence H ∧
        (∀ j j', H j j' → AncestryGraph F j j') ∧ SumCondition F H) ∧
    ∀ H, IsArborescence H →
      (∀ j j', H j j' → AncestryGraph F j j') → SumCondition F H →
      ∃ U, IsMixtureMatrix U ∧ F = U * cloneMatrix H

end WantedExt.Biology.PerfectPhylogenyMixtureWanted
