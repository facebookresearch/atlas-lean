/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Alignment.Supergenome

/-! # Supergenome alignments and their assembly-coloured graph -/

@[expose] public section

namespace WantedExt.Biology.SupergenomeWanted

open Cslib.Bioinformatics.Alignment.Supergenome

/-- A finite multiple alignment is a supergenome precisely when every assembly is complete,
positionally irredundant, and has at most one interval in each block. In a supergenome, distinct
intervals have disjoint physical supports, their natural strict order is total on each contig,
and each interval has at most one immediate predecessor and successor. An interval adjacent
to two distinct intervals lies between them.

The supergenome graph has blocks as vertices and assembly-coloured arrows exactly for immediate
physical succession. Each colour, restricted to its visited blocks, is a disjoint union of
contig paths: contig-rank pairs bijectively enumerate the vertices, and arrows join exactly
consecutive ranks on the same contig. A one-interval contig gives a singleton path; an empty
contig gives no vertices. Intervals are nonempty and bounded, represented as zero-based half-open
physical intervals with the alignment model's shared block columns, gaps and strand information.
No agreement between different assemblies' contig orders is assumed.

Source: F. Gärtner, C. Höner zu Siederdissen, L. Müller and P. F. Stadler,
"Coordinate systems for supergenomes", Algorithms for Molecular Biology 13 (2018), 15,
Definitions 1–5 and Lemma 1, https://doi.org/10.1186/s13015-018-0133-4. -/
public theorem_wanted supergenome_alignment_and_graph (colors blocks : ℕ)
    (M : MultipleAlignment colors blocks) :
    (M.IsSupergenome ↔ ∀ g : Fin colors,
      (M.assembly g).Complete ∧ (M.assembly g).Irredundant ∧
        Function.Injective (M.assembly g).block) ∧
    (∀ (hM : M.IsSupergenome) (g : Fin colors),
      let A := M.assembly g
      (∀ (r s : Fin A.rows), r ≠ s →
        ∀ (c : Fin A.contigs) (p : ℕ), ¬ (A.Covers r c p ∧ A.Covers s c p)) ∧
      (∀ c : Fin A.contigs,
        IsStrictTotalOrder {r : Fin A.rows // A.contig r = c}
          (fun r s ↦ A.Before r.val s.val)) ∧
      (∀ r s t : Fin A.rows, A.Precedes r t → A.Precedes s t → r = s) ∧
      (∀ r s t : Fin A.rows, A.Precedes t r → A.Precedes t s → r = s) ∧
      (∀ r s t : Fin A.rows, r ≠ s →
        (A.Precedes r t ∨ A.Precedes t r) →
        (A.Precedes s t ∨ A.Precedes t s) →
        (A.Before r t ∧ A.Before t s) ∨ (A.Before s t ∧ A.Before t r)) ∧
      (∀ b d : Fin blocks,
        (∃ e : (M.quiver).Hom b d, e.val = g) ↔
          ∃ r s : Fin A.rows, A.block r = b ∧ A.block s = d ∧ A.Precedes r s) ∧
      (∀ r : Fin A.rows, (A.pathVertices (hM g) (A.rank r)).val = A.block r) ∧
      (∀ x y : A.Rank,
        (∃ e : (M.quiver).Hom (A.pathVertices (hM g) x).val
          (A.pathVertices (hM g) y).val, e.val = g) ↔
            x.1 = y.1 ∧ x.2.val + 1 = y.2.val) ∧
      (∀ c : Fin A.contigs, 0 < (A.starts c).card ↔ 0 < A.length c))

end WantedExt.Biology.SupergenomeWanted
