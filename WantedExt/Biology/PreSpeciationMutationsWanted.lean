/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Parsimony
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Defs

/-! # Expected pre-speciation mutations on a duplication–speciation tree -/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.PreSpeciationMutationsWanted

open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning
open Cslib.Bioinformatics.Phylogenetics.Parsimony
open Tree

/-- The four DNA nucleotides, encoded as `0 = a`, `1 = c`, `2 = g`, `3 = t`. -/
abbrev Nucleotide := Fin 4

/-- The F-tree: motif positions are `A, B, C, D`, and sister leaves are `A, C` and `B, D`.
The root is duplication, and its two children are the speciation vertices. -/
def fTree : Tree (Fin 4) Nucleotide Cost :=
  node unitCost (node unitCost (leaf 0) unitCost (leaf 2))
    unitCost (node unitCost (leaf 1) unitCost (leaf 3))

/-- The fixed-leaf Fitch count is the minimum Sankoff cost over root states on the F-tree. -/
theorem fTree_fitch_score_eq (σ : Fin 4 → Nucleotide) :
    ((fitch σ fTree).2 : WithTop ℕ) = Finset.univ.inf (sankoff σ fTree) :=
  fitch_score_eq σ fTree (by simp [fTree, IsUnitCost])

/-- Allowed leaf states in motif order `x₁, y₁, x₂, y₂`. -/
def leafSets (A B C D : Finset Nucleotide) : Fin 4 → Finset Nucleotide := ![A, B, C, D]

/-- The set-valued Fitch merge, together with the accumulated number of unions. -/
def merge (p q : Finset Nucleotide × ℕ) : Finset Nucleotide × ℕ :=
  if (p.1 ∩ q.1).Nonempty then (p.1 ∩ q.1, p.2 + q.2)
  else (p.1 ∪ q.1, p.2 + q.2 + 1)

/-- Fitch's set-valued calculation on the F-tree; the intermediate sets are `L` and `R`,
and the resulting set is `X`. Singleton leaves are compared with the existing `fitch`. -/
def fitchData (A B C D : Finset Nucleotide) : Finset Nucleotide × ℕ :=
  merge (merge (A, 0) (C, 0)) (merge (B, 0) (D, 0))

/-- The number of union operations in the ambiguous-leaf Fitch calculation. -/
def mutationScore (A B C D : Finset Nucleotide) : ℕ := (fitchData A B C D).2

/-- A complete labeling includes the root, which is absent from `Labeling fTree`. -/
abbrev CompleteLabeling := Nucleotide × Labeling fTree

/-- The four leaf states extracted in motif order from a complete tree labeling. -/
def leafStates (z : CompleteLabeling) : Fin 4 → Nucleotide :=
  ![z.2.1.2.1.1, z.2.2.2.1.1, z.2.1.2.2.1, z.2.2.2.2.1]

/-- Every leaf receives a state from its allowed set; internal states are unrestricted. -/
def Allowed (A B C D : Finset Nucleotide) (z : CompleteLabeling) : Prop :=
  ∀ i, leafStates z i ∈ leafSets A B C D i

/-- Agreement with the finite allowed leaf sets is decidable. -/
instance (A B C D : Finset Nucleotide) (z : CompleteLabeling) :
    Decidable (Allowed A B C D z) :=
  inferInstanceAs (Decidable (∀ i, leafStates z i ∈ leafSets A B C D i))

/-- The number of changes on the two edges from duplication to speciation. -/
def beforeMutations (z : CompleteLabeling) : ℕ :=
  (if z.1 = z.2.1.1 then 0 else 1) + (if z.1 = z.2.2.1 then 0 else 1)

/-- The number of changes on the four edges from speciation to the leaves. -/
def afterMutations (z : CompleteLabeling) : ℕ :=
  (if z.2.1.1 = leafStates z 0 then 0 else 1) +
    (if z.2.2.1 = leafStates z 1 then 0 else 1) +
    (if z.2.1.1 = leafStates z 2 then 0 else 1) +
    (if z.2.2.1 = leafStates z 3 then 0 else 1)

/-- All allowed complete labelings with exactly the Fitch union count in edge changes. -/
def optimalLabelings (A B C D : Finset Nucleotide) : Finset CompleteLabeling :=
  Finset.univ.filter fun z => Allowed A B C D z ∧
    edgeCost fTree z.1 z.2 = (mutationScore A B C D : WithTop ℕ)

/-- `N_b`: the uniform average of pre-speciation changes over complete optimal labelings. -/
def expectedBefore (A B C D : Finset Nucleotide) : ℚ :=
  (∑ z ∈ optimalLabelings A B C D, (beforeMutations z : ℚ)) /
    (optimalLabelings A B C D).card

/-- `N_a = N - N_b`, the expected number of post-speciation changes. -/
def expectedAfter (A B C D : Finset Nucleotide) : ℚ :=
  (mutationScore A B C D : ℚ) - expectedBefore A B C D

/-- The seven equality-pattern classes, named by their representative motifs. -/
inductive MotifClass where
  | aaaa | aaat | atta | caat | tata | acat | actg
  deriving DecidableEq, Repr

/-- The class of a motif `(x₁, y₁, x₂, y₂)` (leaf positions `0, 1, 2, 3`; sister pairs `(0, 2)` and
`(1, 3)`): `aaaa` if all four states are equal; with two distinct states, `tata` if `x₁ = x₂` and
`y₁ = y₂`, `atta` if `x₁ = y₁` and `x₂ = y₂` or `x₁ = y₂` and `y₁ = x₂`, and `aaat` otherwise; with
three distinct states, `acat` if `x₁ = x₂` or `y₁ = y₂`, and `caat` otherwise; `actg` if all four
states differ. -/
def motifClass (σ : Fin 4 → Nucleotide) : MotifClass :=
  let a := σ 0
  let b := σ 1
  let c := σ 2
  let d := σ 3
  match ({a, b, c, d} : Finset Nucleotide).card with
  | 1 => .aaaa
  | 2 => if a = c ∧ b = d then .tata
    else if (a = b ∧ c = d) ∨ (a = d ∧ b = c) then .atta else .aaat
  | 3 => if a = c ∨ b = d then .acat else .caat
  | _ => .actg

/-- Minimum mutation counts for the seven singleton motif classes. -/
def classScore : MotifClass → ℕ
  | .aaaa => 0
  | .aaat | .tata => 1
  | .atta | .caat | .acat => 2
  | .actg => 3

/-- Numbers of complete optimal labelings for singleton motifs. -/
def classLabelingCount : MotifClass → ℕ
  | .aaaa | .aaat | .caat => 1
  | .atta | .tata => 2
  | .acat => 5
  | .actg => 12

/-- The singleton-class expectations on the two pre-speciation edges. -/
def classExpectedBefore : MotifClass → ℚ
  | .aaaa | .aaat | .atta | .caat => 0
  | .tata => 1
  | .acat => 4 / 5
  | .actg => 2 / 3

/-- The number of allowed leaf assignments in a motif class whose fixed-leaf minimum
mutation count, computed by the existing `fitch`, equals the global ambiguous-leaf minimum. -/
def motifCount (A B C D : Finset Nucleotide) (k : MotifClass) : ℕ :=
  (Finset.univ.filter fun σ : Fin 4 → Nucleotide =>
    (∀ i, σ i ∈ leafSets A B C D i) ∧ motifClass σ = k ∧
      (fitch σ fTree).2 = mutationScore A B C D).card

/-- **Expected pre-speciation mutations on a four-leaf duplication–speciation tree.** **F-tree.** A
duplication creates paralogous sites $x, y$; a later speciation yields orthologs $x_1, x_2$ and
$y_1, y_2$. The *F-tree* has a root (the duplication), a left child with leaves $A, C$ and a right
child with leaves $B, D$, where $A, B, C, D$ are nonempty subsets of $\{a,c,g,t\}$, the leaf label
sets of $x_1, y_1, x_2, y_2$; the two internal edges below the root precede speciation. Fitch sets
are $L = A\cap C$ if nonempty, else $A \cup C$; $R = B \cap D$ if nonempty, else $B\cup D$;
$X = L\cap R$ if nonempty, else $L\cup R$. The number $N$ of unions used is the minimum number of
mutations ([Fitch's rule](../../../likelihood-and-parsimony/small-parsimony-problem/fitch.md) in its
set-valued form for ambiguous leaves, Fitch 1971 and Hartigan 1973). A *labeling* assigns one
nucleotide from its set to each leaf and any nucleotides to the internal nodes so that exactly $N$
edges change label. Let $N_b$ be the average, over all labelings, of the number of mutations on the
two edges below the root, and $N_a = N - N_b$, which equals the average number of mutations on the
four leaf edges.

**Singleton leaves.** When $A, B, C, D$ are singletons, every motif $x_1 y_1 x_2 y_2$ falls into one
of seven classes, represented by $aaaa$, $aaat$, $atta$, $caat$, $tata$, $acat$, $actg$:

| motif | $N$ | labelings | $N_b$ |
|---|---|---|---|
| $aaaa$, $aaat$, $atta$, $caat$ | $0,1,2,2$ | $1,1,2,1$, all after speciation | $0$ |
| $tata$ (orthologs equal in pairs) | $1$ | $2$ | $1$ |
| $acat$ | $2$ | $5$ | $4/5$ |
| $actg$ | $3$ | $12$ | $2/3$ |

**General sets.** Let $n_{\mathrm{motif}}$ count the leaf assignments
$(x_1,y_1,x_2,y_2) \in A\times B\times C\times D$ of each motif class that achieve $N$ mutations.
Then

-  if $N = 1$: $\ N_b = \dfrac{2n_{tata}}{2n_{tata} + n_{aaat}}$;
-  if $N = 2$: $\ N_b = \dfrac{4n_{acat}}{5n_{acat} + 2n_{atta} + n_{caat}}$;
-  if $N = 3$: $\ N_b = 2/3$ (this forces all four sets to be singletons).

Source: Belcaid M, Bergeron A, Poisson G, "The evolution of the tape measure protein: units,
duplications and losses", BMC Bioinformatics (2011), Definition 1, Problem 1 and Lemmas 1–3,
<https://doi.org/10.1186/1471-2105-12-s9-s10>, PMCID PMC3271669. -/
public theorem_wanted expectedPreSpeciationMutations
    (A B C D : Finset Nucleotide)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hD : D.Nonempty) :
    (optimalLabelings A B C D).Nonempty ∧
    (∀ z : CompleteLabeling, Allowed A B C D z →
      (mutationScore A B C D : WithTop ℕ) ≤ edgeCost fTree z.1 z.2) ∧
    (expectedAfter A B C D =
      (∑ z ∈ optimalLabelings A B C D, (afterMutations z : ℚ)) /
        (optimalLabelings A B C D).card) ∧
    (∀ σ : Fin 4 → Nucleotide,
      fitchData {σ 0} {σ 1} {σ 2} {σ 3} = fitch σ fTree ∧
      (fitch σ fTree).2 = classScore (motifClass σ) ∧
      (optimalLabelings {σ 0} {σ 1} {σ 2} {σ 3}).card =
        classLabelingCount (motifClass σ) ∧
      expectedBefore {σ 0} {σ 1} {σ 2} {σ 3} = classExpectedBefore (motifClass σ) ∧
      (classExpectedBefore (motifClass σ) = 0 →
        ∀ z ∈ optimalLabelings {σ 0} {σ 1} {σ 2} {σ 3}, beforeMutations z = 0)) ∧
    (mutationScore A B C D = 1 →
      expectedBefore A B C D =
        (2 * (motifCount A B C D .tata : ℚ)) /
          (2 * (motifCount A B C D .tata : ℚ) + (motifCount A B C D .aaat : ℚ))) ∧
    (mutationScore A B C D = 2 →
      expectedBefore A B C D =
        (4 * (motifCount A B C D .acat : ℚ)) /
          (5 * (motifCount A B C D .acat : ℚ) +
            2 * (motifCount A B C D .atta : ℚ) + (motifCount A B C D .caat : ℚ))) ∧
    (mutationScore A B C D = 3 →
      expectedBefore A B C D = 2 / 3 ∧ A.card = 1 ∧ B.card = 1 ∧ C.card = 1 ∧ D.card = 1)

end WantedExt.Biology.PreSpeciationMutationsWanted
