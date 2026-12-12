/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Lattice.Nat

/-!
# Coverage-parameterized minimum error correction: the model

Fragment matrices with gaps, the rows covering a site, the minimum error correction cost of a
grouping with two haplotypes, its per-column and prefix forms, and the prefix and marginal tables
of the coverage-parameterized dynamic program.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.CoverageMEC

/-- **Fragment matrix.** A fragment matrix with `m` rows (fragments) and `n` sites: the entry of row
`r` at site `j` is `some b` for an observed allele `b` and `none` for a gap. -/
abbrev FragmentMatrix (m n : ℕ) := Fin m → Fin n → Option Bool

/-- **Rows covering a site.** The rows covering site `j`: the rows `r` with observed entries at some
sites `a ≤ j ≤ b`. A row thus covers every site from its first to its last observed site, internal
gaps included. -/
def coveringRows {m n : ℕ} (M : FragmentMatrix m n) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun r => ∃ a b : Fin n,
    a ≤ j ∧ j ≤ b ∧ (M r a).isSome ∧ (M r b).isSome

def coverage {m n : ℕ} (M : FragmentMatrix m n) : ℕ :=
  Finset.univ.sup fun j => (coveringRows M j).card

def entryError (x : Option Bool) (h : Bool) : ℕ :=
  match x with
  | none => 0
  | some b => if b = h then 0 else 1

def assemblyCost {m n : ℕ} (M : FragmentMatrix m n) (g : Fin m → Bool)
    (h₀ h₁ : Fin n → Bool) : ℕ :=
  ∑ j, ∑ r, entryError (M r j) (if g r then h₁ j else h₀ j)

def prefixCost {m n : ℕ} (M : FragmentMatrix m n) (i : Fin n) (g : Fin m → Bool)
    (h₀ h₁ : Fin n → Bool) : ℕ :=
  ∑ j with j ≤ i, ∑ r, entryError (M r j) (if g r then h₁ j else h₀ j)

def restriction {m : ℕ} (g : Fin m → Bool) (R : Finset (Fin m)) : Finset (Fin m) :=
  R.filter fun r => g r

def minority {m n : ℕ} (M : FragmentMatrix m n) (i : Fin n) (G : Finset (Fin m)) : ℕ :=
  min (G.filter fun r => M r i = some false).card
    (G.filter fun r => M r i = some true).card

def columnCost {m n : ℕ} (M : FragmentMatrix m n) (i : Fin n)
    (P : Finset (Fin m)) : ℕ :=
  minority M i P + minority M i (coveringRows M i \ P)

/-- **Least prefix MEC cost for a fixed grouping of the rows covering a site.** For a site `i` and a
set `P` of rows, the least cost on the sites `j ≤ i` over all row groupings `g` and haplotypes `h₀,
h₁` such that the rows covering `i` with `g r = true` are exactly `P`; the cost counts the observed
entries that differ from the haplotype of their row's group (`h₁` for `g r = true`, `h₀` otherwise).
It is `0` when no grouping qualifies. -/
noncomputable def mecPrefix {m n : ℕ} (M : FragmentMatrix m n) (i : Fin n)
    (P : Finset (Fin m)) : ℕ :=
  sInf {c | ∃ g h₀ h₁, restriction g (coveringRows M i) = P ∧
    prefixCost M i g h₀ h₁ = c}

/-- **Least prefix MEC cost over the groupings that agree on the rows two sites share.** For sites
`i, j` and a set `Q` of rows, the least `mecPrefix M i P` over the sets `P` of rows covering `i`
whose intersection with the rows covering `j` is `Q`; it is `0` when there is no such `P`. -/
noncomputable def marginal {m n : ℕ} (M : FragmentMatrix m n) (i j : Fin n)
    (Q : Finset (Fin m)) : ℕ :=
  sInf {c | ∃ P : Finset (Fin m), P ⊆ coveringRows M i ∧
    P ∩ coveringRows M j = Q ∧ mecPrefix M i P = c}

/-- **Sorted coverage lists of a fragment matrix.** The lists `rows j` index the coverage of `M`:
for every site `j`, `rows j` is strictly increasing in row order and contains exactly the rows
covering `j`. -/
def IndexedCoverage {m n : ℕ} (M : FragmentMatrix m n)
    (rows : Fin n → List (Fin m)) : Prop :=
  ∀ j, (rows j).Pairwise (· < ·) ∧
    ∀ r, r ∈ rows j ↔ r ∈ coveringRows M j

end Cslib.Bioinformatics.Haplotyping.CoverageMEC
