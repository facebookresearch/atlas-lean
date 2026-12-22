/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbRooted
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Markov models on trees and the identifiability of their mixtures

The definitions behind the generic identifiability of large phylogenetic mixtures: a Markov model
`μ` on `κ` states (the transition matrices allowed on an edge and the root distributions allowed),
its parametrization `ψ^μ_T` of the leaf-pattern distribution of a rooted phylogenetic tree `T`, the
`r`-tree mixture models and their generic identifiability, the class `𝒯(r, n, k)` of tuples of
trees with a common tripartition, and the model properties `RP(r, n)`, `ERP(r, n)`, *standard* and
the *No Shuffling Property*. The five nucleotide models (`κ = 4`) are the Jukes–Cantor,
Kimura two- and three-parameter, strand symmetric and general Markov models.

## Main definitions

* `MarkovModel κ`, `psi`: a model on `κ` states and the leaf-pattern distribution `ψ^μ_T(s)` of a
  tree `T` and a parameter `s ∈ S^μ_T` (`treeParams`).
* `mixPsi`, `mixParams`: the mixture parametrization `ψ^μ_𝐓` and its parameter space
  `S^μ_𝐓 = S^μ_{T₁} × ⋯ × S^μ_{T_r} × Δ^{r-1}`.
* `GenericIn`: genericity of a property on a set of parameters.
* `TreeParamsIdentifiable`, `ContinuousParamsIdentifiable`: Definitions 2.2 and 2.3.
* `TripartitionClass`: the class `𝒯(r, n, k)` of Definition 2.4.
* `RankProperty`, `ExtendedRankProperty`, `IsStandard`, `NoShuffling`: Definitions 6.1, 6.2, 6.5 and
  6.7.
* `GenericallyInvertible`: the transition matrices of a model are generically invertible (a
  hypothesis of the identifiability theorem).
* `jcModel`, `k2pModel`, `k3pModel`, `ssmModel`, `gmmModel`: the five nucleotide models.

## Modelling choices

* A *tree* is a `RootedPhyloTree (Fin n)` of the library: a finite tree with a root vertex whose
  leaves are exactly the `n` labelled vertices (Definition 3.1; the root may be a leaf, and the
  unlabelled vertices other than the root have degree at least three, as in a phylogenetic tree).
  The source's "tree" is not necessarily binary (`IsBinary` asks that every unlabelled vertex has
  degree three): only the class `TripartitionClass` is restricted to binary trees, and the
  quantifiers "for any tree" of the rank properties and of identifiability run over all trees.
  The root only fixes the orientation of the edges (away from the root) in `psi`. The topology of
  a tree is its set of splits (`splits`), and `SameTree` is equality of split sets, which for
  binary trees is the equality of the leaf-labelled trees. The source's `σ · 𝐓 = 𝐓'` is
  `∃ σ, ∀ i, SameTree (T (σ i)) (T' i)`.
* The transition matrices of an edge `i → j` are indexed as in the source, `M^{ij}(x_i, x_j) =
  P(X_j = x_j | X_i = x_i)`, and the leaf-pattern distribution is
  `p(x) = ∑_y π(y_ρ) ∏_{i → j} M^{ij}(x_i, x_j)` (the `psi` below).
* The source calls a property of a parameter *generic* without a definition. `GenericIn S P` says
  that `P` holds on `S` outside a Zariski-closed set of real coordinates that contains no
  relatively open nonempty subset of `S`. For the parameter spaces of the five nucleotide models,
  which are full-dimensional convex subsets of affine subspaces, this is the usual notion (outside
  a proper algebraic subvariety). Generic *distributions* `P_i ∈ M^μ_{T_i}` are taken to be
  `P_i = ψ_{T_i}(s_i)` for generic parameters `s_i`.
* The rank of a matrix is its rank over `ℝ`.
* The extended rank property and the rank property read the flattenings of the source with the
  leaves indexed `0, …, n - 1`: `Flat_{[n-1]|n}` has the states of the first `n - 1` leaves as rows
  and the state of the last leaf as columns, and `Flat_{[n-1]|{n,n+1}}` the states of the last two
  leaves of an `(n+1)`-leaf tree as columns.
* The No Shuffling Property asks that the tensor `P` of the `κ` chosen columns of `Q` is not, up to
  a positive factor for each column (a positive multiple of each slice of the last leaf), a
  distribution of `M^μ_T`. The source writes `P ∈ M^μ_T`; the tensor is not normalized (its entries
  are weighted by the mixing weights `π_i`), so membership in the model itself is a non-generic
  coincidence, and the factors are what the proof of Lemma 6.11 (which recovers the columns only up
  to separate scalars) and the invariants of Lemma 8.2 (homogeneous in each slice) use.
* In `IsStandard` the identity matrix is required to be a transition matrix of the model, and the
  linear independence of columns is required of generic pairs `(M₁, M₂)` of transition matrices, as
  in the source. The identifiability on trees is required of the binary trees `T` (the source uses
  it for the binary components of `𝒯(r, n, k)`; `T'` is any tree), since a binary tree and a
  resolution of a non-binary tree with the identity matrix on the new edge have the same
  distribution.
* The five nucleotide models use the states `A, C, G, T = 0, 1, 2, 3`; the Jukes–Cantor, Kimura and
  strand symmetric transition matrices are the ones displayed in Section 3 of the source, with the
  uniform root distribution for the group-based models and a root distribution fixed by the
  complementation `x ↦ 3 - x` for the strand symmetric model, as for equivariant models; the
  general Markov model has no constraint.

## References

* B. Kagy and S. Sullivant, "Identifiability of Large Phylogenetic Mixtures for Many Phylogenetic
  Model Structures", Bulletin of Mathematical Biology 88 (2026), 211,
  <https://doi.org/10.1007/s11538-026-01782-5>: Definitions 2.1–2.4 (Section 2), Definitions 3.1,
  3.2 and the Markov models of Section 3, Definition 5.1, Definitions 6.1, 6.2, 6.5 and 6.7, the
  numbering of the published text (the arXiv version 1, arXiv:2508.05832v1, numbers Theorem 2.5 and
  Corollary 2.6 where the published text has Theorem 2.6 and Corollary 2.7).
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.TreeMixtureIdentifiability

open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted (RootedPhyloTree)

/-! ### Markov models -/

/-- A **Markov model** `μ` on `κ` states: the set of transition matrices allowed on an edge (rows
are probability vectors) and the set of root distributions allowed (Section 3: a restriction on the
structure of the transition matrices). -/
structure MarkovModel (κ : ℕ) where
  /-- The transition matrices allowed on an edge. -/
  transition : Set (Matrix (Fin κ) (Fin κ) ℝ)
  /-- The root distributions allowed. -/
  root : Set (Fin κ → ℝ)
  nonneg_transition : ∀ M ∈ transition, ∀ i j, 0 ≤ M i j
  sum_transition : ∀ M ∈ transition, ∀ i, ∑ j, M i j = 1
  nonneg_root : ∀ π ∈ root, ∀ i, 0 ≤ π i
  sum_root : ∀ π ∈ root, ∑ i, π i = 1

/-! ### Trees -/

section Trees

variable {n : ℕ}

/-- A tree is **binary** if all its unlabelled vertices have degree three
(Definition 3.1). -/
def IsBinary (T : RootedPhyloTree (Fin n)) : Prop :=
  ∀ v, v ∉ Set.range T.label → T.G.degree v = 3

/-- The edges of `T` oriented away from the root: `i → j` with `j` farther from the root. -/
abbrev DirEdge (T : RootedPhyloTree (Fin n)) : Type :=
  {p : T.V × T.V // T.G.Adj p.1 p.2 ∧ T.G.dist T.root p.1 < T.G.dist T.root p.2}

noncomputable instance (T : RootedPhyloTree (Fin n)) : Fintype (DirEdge T) :=
  Fintype.ofFinite _

/-- The set of leaf labels on the side of `u` when the edge `{u, v}` is removed. -/
def leafSide (T : RootedPhyloTree (Fin n)) (u v : T.V) : Set (Fin n) :=
  {a | (T.G.deleteEdges {s(u, v)}).Reachable u (T.label a)}

/-- The **splits** `A | B` of `T` (Definition 3.2), by their two sides `A` and `B`: the leaf
labels on a side of an edge. -/
def splits (T : RootedPhyloTree (Fin n)) : Set (Set (Fin n)) :=
  {A | ∃ u v, T.G.Adj u v ∧ A = leafSide T u v}

/-- Two trees on the same labelled leaves are the same tree: they have the same splits. -/
def SameTree (T T' : RootedPhyloTree (Fin n)) : Prop :=
  splits T = splits T'

/-- The internal vertex `v` induces the tripartition `A | B | C` of the leaf labels: the leaf
labels of the three components of `T` minus `v` (Definition 3.2). -/
def InducesTripartition (T : RootedPhyloTree (Fin n)) (v : T.V) (A B C : Set (Fin n)) : Prop :=
  v ∉ Set.range T.label ∧ {S | ∃ w, T.G.Adj v w ∧ S = leafSide T w v} = {A, B, C}

/-- **The class `𝒯(r, n, k)`** (Definition 2.4): the `r`-tuples of `n`-leaf binary trees with a
tripartition `A | B | C` of the leaves, `#A ≥ #B ≥ #C` and `#B ≥ k`, induced by a vertex of every
tree. -/
def TripartitionClass (r n k : ℕ) (T : Fin r → RootedPhyloTree (Fin n)) : Prop :=
  (∀ i, IsBinary (T i)) ∧ ∃ A B C : Finset (Fin n), C.card ≤ B.card ∧ B.card ≤ A.card ∧
    k ≤ B.card ∧ ∀ i, ∃ v, InducesTripartition (T i) v (A : Set (Fin n)) B C

end Trees

/-! ### Parameters and the parametrization -/

section Parametrization

variable {κ n r : ℕ}

/-- The coordinates of a parameter of the tree `T`: the entries `M^{ij}(x, y)` of the transition
matrix of every oriented edge, then the root distribution. -/
abbrev TreeCoord (κ : ℕ) (T : RootedPhyloTree (Fin n)) : Type :=
  (DirEdge T × Fin κ × Fin κ) ⊕ Fin κ

/-- A parameter vector of the tree `T`. -/
abbrev TreeParam (κ : ℕ) (T : RootedPhyloTree (Fin n)) : Type :=
  TreeCoord κ T → ℝ

/-- The transition matrix of the oriented edge `d` of a parameter. -/
def transitionOf {T : RootedPhyloTree (Fin n)} (s : TreeParam κ T) (d : DirEdge T) :
    Matrix (Fin κ) (Fin κ) ℝ :=
  fun x y => s (Sum.inl (d, x, y))

/-- The root distribution of a parameter. -/
def rootOf {T : RootedPhyloTree (Fin n)} (s : TreeParam κ T) : Fin κ → ℝ :=
  fun x => s (Sum.inr x)

/-- The **parameter space** `S^μ_T`: a transition matrix of the model on every edge and a root
distribution of the model. -/
def treeParams (μ : MarkovModel κ) (T : RootedPhyloTree (Fin n)) : Set (TreeParam κ T) :=
  {s | (∀ d, transitionOf s d ∈ μ.transition) ∧ rootOf s ∈ μ.root}

open Classical in
/-- **The parametrization `ψ^μ_T`** (Section 2 and 3): the probability of the leaf pattern `x`
is the sum over all states `y` of the interior vertices of `π(y_ρ) ∏_{i → j} M^{ij}(x_i, x_j)`,
where `ρ` is the root. -/
noncomputable def psi {T : RootedPhyloTree (Fin n)} (s : TreeParam κ T) (x : Fin n → Fin κ) : ℝ :=
  ∑ z : T.V → Fin κ, if ∀ a, z (T.label a) = x a then
    rootOf s (z T.root) * ∏ d : DirEdge T, transitionOf s d (z d.1.1) (z d.1.2) else 0

/-- The coordinates of an `r`-tuple of parameters, one for each tree. -/
abbrev TupleCoord (κ : ℕ) (T : Fin r → RootedPhyloTree (Fin n)) : Type :=
  Σ i, TreeCoord κ (T i)

/-- The component `i` of a parameter vector of an `r`-tuple of trees. -/
def tupleComp {T : Fin r → RootedPhyloTree (Fin n)} (v : TupleCoord κ T → ℝ) (i : Fin r) :
    TreeParam κ (T i) :=
  fun c => v ⟨i, c⟩

/-- The parameter space `S^μ_{T₁} × ⋯ × S^μ_{T_r}`. -/
def tupleParams (μ : MarkovModel κ) (T : Fin r → RootedPhyloTree (Fin n)) :
    Set (TupleCoord κ T → ℝ) :=
  {v | ∀ i, tupleComp v i ∈ treeParams μ (T i)}

/-- The coordinates of a mixture: the parameters of the `r` trees and the mixing weights. -/
abbrev MixCoord (κ : ℕ) (T : Fin r → RootedPhyloTree (Fin n)) : Type :=
  TupleCoord κ T ⊕ Fin r

/-- The tree parameters of a mixture parameter. -/
def mixTuple {T : Fin r → RootedPhyloTree (Fin n)} (w : MixCoord κ T → ℝ) :
    TupleCoord κ T → ℝ :=
  fun c => w (Sum.inl c)

/-- The mixing weights `π` of a mixture parameter. -/
def mixWeights {T : Fin r → RootedPhyloTree (Fin n)} (w : MixCoord κ T → ℝ) : Fin r → ℝ :=
  fun i => w (Sum.inr i)

/-- The **parameter space** `S^μ_𝐓 = S^μ_{T₁} × ⋯ × S^μ_{T_r} × Δ^{r-1}` of the mixture model
(Definition 2.1). -/
def mixParams (μ : MarkovModel κ) (T : Fin r → RootedPhyloTree (Fin n)) :
    Set (MixCoord κ T → ℝ) :=
  {w | mixTuple w ∈ tupleParams μ T ∧ (∀ i, 0 ≤ mixWeights w i) ∧ ∑ i, mixWeights w i = 1}

/-- **The parametrization `ψ^μ_𝐓` of the mixture model** (Definition 2.1):
`π₁ ψ_{T₁}(s₁) + ⋯ + π_r ψ_{T_r}(s_r)`. -/
noncomputable def mixPsi {T : Fin r → RootedPhyloTree (Fin n)} (w : MixCoord κ T → ℝ)
    (x : Fin n → Fin κ) : ℝ :=
  ∑ i, mixWeights w i * psi (tupleComp (mixTuple w) i) x

end Parametrization

/-! ### Genericity and identifiability -/

section Identifiability

variable {κ n r : ℕ}

/-- A set of real coordinate vectors is **algebraic** (Zariski closed): the common zero set of
polynomials. -/
def IsAlgebraic {ι : Type*} (Z : Set (ι → ℝ)) : Prop :=
  ∃ I : Set (MvPolynomial ι ℝ), Z = {x | ∀ f ∈ I, MvPolynomial.eval x f = 0}

/-- The property `P` holds **generically** on the set `S` of parameters: it holds outside a
Zariski-closed set that contains no nonempty relatively open subset
of `S`. -/
def GenericIn {ι : Type*} (S : Set (ι → ℝ)) (P : (ι → ℝ) → Prop) : Prop :=
  ∃ Z : Set (ι → ℝ), IsAlgebraic Z ∧
    (∀ U : Set (ι → ℝ), IsOpen U → (U ∩ S).Nonempty → ¬ (U ∩ S ⊆ Z)) ∧ ∀ x ∈ S, x ∉ Z → P x

/-- **The tree parameters of the mixture on `𝐓` are generically identifiable**
(Definition 2.2): for generic parameters, equal mixture distributions force the tuple of trees to
be a permutation of `𝐓`. -/
def TreeParamsIdentifiable (μ : MarkovModel κ) (T : Fin r → RootedPhyloTree (Fin n)) : Prop :=
  GenericIn (mixParams μ T) fun w =>
    ∀ T' : Fin r → RootedPhyloTree (Fin n), ∀ w' ∈ mixParams μ T',
      mixPsi w' = mixPsi w → ∃ σ : Equiv.Perm (Fin r), ∀ i, SameTree (T (σ i)) (T' i)

/-- **The continuous parameters of the mixture on `𝐓` are generically identifiable**
(Definition 2.3): for generic parameters, equal mixture distributions force a permutation `σ`
with `σ · 𝐓 = 𝐓`, the same distributions of the components, `ψ_{T_i}(s'_i) = ψ_{T_i}(s_{σ(i)})`,
and the same weights, `π'_i = π_{σ(i)}`. -/
def ContinuousParamsIdentifiable (μ : MarkovModel κ) (T : Fin r → RootedPhyloTree (Fin n)) :
    Prop :=
  GenericIn (mixParams μ T) fun w =>
    ∀ w' ∈ mixParams μ T, mixPsi w' = mixPsi w → ∃ σ : Equiv.Perm (Fin r),
      (∀ i, SameTree (T (σ i)) (T i)) ∧ ∀ i,
        psi (tupleComp (mixTuple w') i) = psi (tupleComp (mixTuple w) (σ i)) ∧
          mixWeights w' i = mixWeights w (σ i)

end Identifiability

/-! ### The properties of a model -/

section Properties

variable {κ : ℕ}

/-- The flattening `Flat_{[m]|{m+1}}` of a distribution `P` on `m + 1` leaves (Definition 5.1): the
rows are the states of the first `m` leaves and the columns the states of the last leaf. -/
def flatLast {m : ℕ} (P : (Fin (m + 1) → Fin κ) → ℝ) : Matrix (Fin m → Fin κ) (Fin κ) ℝ :=
  fun a b => P (Fin.snoc (α := fun _ => Fin κ) a b)

/-- The flattening `Flat_{[m]|{m+1,m+2}}` of a distribution `P` on `m + 2` leaves: the rows are the
states of the first `m` leaves and the columns the states of the last two leaves. -/
def flatLastTwo {m : ℕ} (P : (Fin (m + 2) → Fin κ) → ℝ) :
    Matrix (Fin m → Fin κ) (Fin 2 → Fin κ) ℝ :=
  fun a b => P (Fin.append a b)

/-- **The rank property `RP(r, n)`** (Definition 6.1): for `r` trees `T_i` on `n` leaves and generic
distributions `P_i ∈ M^μ_{T_i}`, the matrix `(Flat_{[n-1]|n}(P_1) ⋯ Flat_{[n-1]|n}(P_r))` has rank
`r κ`. -/
def RankProperty (μ : MarkovModel κ) (r : ℕ) : ℕ → Prop
  | 0 => True
  | m + 1 => ∀ T : Fin r → RootedPhyloTree (Fin (m + 1)),
      GenericIn (tupleParams μ T) fun v =>
        (Matrix.of fun (a : Fin m → Fin κ) (c : Fin r × Fin κ) =>
          flatLast (psi (tupleComp v c.1)) a c.2).rank = r * κ

/-- **The extended rank property `ERP(r, n)`** (Definition 6.2): for a tree `T₁` on `n + 1` leaves
that does not contain the split `[n-1] | {n, n+1}`, `r - 1` trees `T_i` on `n` leaves and generic
distributions, the matrix `(Flat_{[n-1]|{n,n+1}}(P_1) Flat_{[n-1]|n}(P_2) ⋯ Flat_{[n-1]|n}(P_r))`
has rank `(r - 1) κ + κ²`. -/
def ExtendedRankProperty (μ : MarkovModel κ) (r : ℕ) : ℕ → Prop
  | 0 => True
  | m + 1 => ∀ T₁ : RootedPhyloTree (Fin (m + 2)), {i : Fin (m + 2) | i.val < m} ∉ splits T₁ →
      ∀ T : Fin (r - 1) → RootedPhyloTree (Fin (m + 1)),
        GenericIn {v : TreeCoord κ T₁ ⊕ TupleCoord κ T → ℝ |
            (fun c => v (Sum.inl c)) ∈ treeParams μ T₁ ∧
              (fun c => v (Sum.inr c)) ∈ tupleParams μ T} fun v =>
          (Matrix.of fun (a : Fin m → Fin κ)
              (c : (Fin 2 → Fin κ) ⊕ (Fin (r - 1) × Fin κ)) =>
            Sum.elim (fun b => flatLastTwo (psi (fun c => v (Sum.inl c))) a b)
              (fun p => flatLast (psi (tupleComp (fun c => v (Sum.inr c)) p.1)) a p.2) c).rank =
            (r - 1) * κ + κ ^ 2

/-- **A standard model** (Definition 6.5): the model is generically identifiable on binary trees
(for generic parameters of a binary tree `T`, equal distributions force the same splits), contains
the identity matrix, and for generic transition matrices `M₁`, `M₂` of the model any two columns of
`M₁`, or a column of `M₁` and a column of `M₂`, are linearly independent. -/
def IsStandard (μ : MarkovModel κ) : Prop :=
  (∀ (n : ℕ) (T : RootedPhyloTree (Fin n)), IsBinary T →
    GenericIn (treeParams μ T) fun s =>
      ∀ (T' : RootedPhyloTree (Fin n)) (s' : TreeParam κ T'), s' ∈ treeParams μ T' →
        (∀ x, psi s' x = psi s x) → SameTree T T') ∧
    (1 : Matrix (Fin κ) (Fin κ) ℝ) ∈ μ.transition ∧
    GenericIn {v : Fin 2 × Fin κ × Fin κ → ℝ |
        (fun x y => v (0, x, y)) ∈ μ.transition ∧ (fun x y => v (1, x, y)) ∈ μ.transition}
      fun v =>
        (∀ c c', c ≠ c' → LinearIndependent ℝ ![fun x => v (0, x, c), fun x => v (0, x, c')]) ∧
          ∀ c c', LinearIndependent ℝ ![fun x => v (0, x, c), fun x => v (1, x, c')]

/-- The transition matrices of the model are **generically invertible**: the determinant of a
transition matrix of the model is nonzero outside a Zariski-closed set that contains no nonempty
relatively open subset of the set of transition matrices of the model. -/
def GenericallyInvertible (μ : MarkovModel κ) : Prop :=
  GenericIn {v : Fin κ × Fin κ → ℝ | (fun x y => v (x, y)) ∈ μ.transition}
    fun v => (Matrix.of fun x y => v (x, y)).det ≠ 0

/-- **The No Shuffling Property** (Definition 6.7): for `r` trees on `n ≥ 3` leaves, generic
distributions `P_i` and generic weights `π`, if `κ` (not necessarily distinct) columns of
`(π₁ Flat_{[n-1]|n}(P_1) ⋯ π_r Flat_{[n-1]|n}(P_r))` form, as a tensor, a distribution of the model
`M^μ_{T'}` for some tree `T'` (up to a positive factor for each column, as the proof of Lemma 6.11
and the invariants of Lemma 8.2 require: see the module documentation), then all of them come from
the same `P_i`. A choice of columns is a map `c` from the `κ` states of the last leaf to the pairs
(distribution, state of the last leaf). -/
def NoShuffling (μ : MarkovModel κ) : Prop :=
  ∀ (r m : ℕ), 2 ≤ m → ∀ T : Fin r → RootedPhyloTree (Fin (m + 1)),
    GenericIn (mixParams μ T) fun w =>
      ∀ c : Fin κ → Fin r × Fin κ,
        (∃ (T' : RootedPhyloTree (Fin (m + 1))) (s' : TreeParam κ T') (ℓ : Fin κ → ℝ),
          s' ∈ treeParams μ T' ∧ (∀ b, 0 < ℓ b) ∧
            (fun x : Fin (m + 1) → Fin κ =>
                ℓ (x (Fin.last m)) * (mixWeights w (c (x (Fin.last m))).1 *
                  flatLast (psi (tupleComp (mixTuple w) (c (x (Fin.last m))).1)) (Fin.init x)
                    (c (x (Fin.last m))).2)) = psi s') →
        ∀ b b', (c b).1 = (c b').1

end Properties

/-! ### The nucleotide models -/

section NucleotideModels

/-- The **Jukes–Cantor model**: transition matrices with one probability `a` on the diagonal and
one probability `b` off the diagonal, and the uniform root distribution. -/
noncomputable def jcModel : MarkovModel 4 where
  transition := {M | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + 3 * b = 1 ∧
    M = Matrix.of fun i j => if i = j then a else b}
  root := {fun _ => 1 / 4}
  nonneg_transition := by
    rintro M ⟨a, b, ha, hb, -, rfl⟩ i j
    by_cases h : i = j <;> simp [h, ha, hb]
  sum_transition := by
    rintro M ⟨a, b, ha, hb, hab, rfl⟩ i
    fin_cases i <;> simp [Fin.sum_univ_four] <;> linarith
  nonneg_root := by
    rintro π rfl i
    norm_num
  sum_root := by
    rintro π rfl
    simp

/-- The **Kimura 3-parameter model**: the matrices `[[α, β, γ, δ], [β, α, δ, γ], [γ, δ, α, β],
[δ, γ, β, α]]` with `α + β + γ + δ = 1`, and the uniform root distribution. -/
noncomputable def k3pModel : MarkovModel 4 where
  transition := {M | ∃ α β γ δ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ 0 ≤ δ ∧ α + β + γ + δ = 1 ∧
    M = !![α, β, γ, δ; β, α, δ, γ; γ, δ, α, β; δ, γ, β, α]}
  root := {fun _ => 1 / 4}
  nonneg_transition := by
    rintro M ⟨α, β, γ, δ, hα, hβ, hγ, hδ, -, rfl⟩ i j
    fin_cases i <;> fin_cases j <;> simp [hα, hβ, hγ, hδ]
  sum_transition := by
    rintro M ⟨α, β, γ, δ, hα, hβ, hγ, hδ, h, rfl⟩ i
    fin_cases i <;> simp [Fin.sum_univ_four] <;> linarith
  nonneg_root := by
    rintro π rfl i
    norm_num
  sum_root := by
    rintro π rfl
    simp

/-- The **Kimura 2-parameter model**: the Kimura 3-parameter matrices with `β = δ`, and the uniform
root distribution. -/
noncomputable def k2pModel : MarkovModel 4 where
  transition := {M | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + 2 * β + γ = 1 ∧
    M = !![α, β, γ, β; β, α, β, γ; γ, β, α, β; β, γ, β, α]}
  root := {fun _ => 1 / 4}
  nonneg_transition := by
    rintro M ⟨α, β, γ, hα, hβ, hγ, -, rfl⟩ i j
    fin_cases i <;> fin_cases j <;> simp [hα, hβ, hγ]
  sum_transition := by
    rintro M ⟨α, β, γ, hα, hβ, hγ, h, rfl⟩ i
    fin_cases i <;> simp [Fin.sum_univ_four] <;> linarith
  nonneg_root := by
    rintro π rfl i
    norm_num
  sum_root := by
    rintro π rfl
    simp

/-- The **strand symmetric model**: the matrices `[[α, β, γ, δ], [ε, ζ, η, θ], [θ, η, ζ, ε],
[δ, γ, β, α]]` with the first two rows of sum one, and the root distributions fixed by
complementation, `π_A = π_T` and `π_C = π_G`. -/
def ssmModel : MarkovModel 4 where
  transition := {M | ∃ α β γ δ ε ζ η θ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ 0 ≤ δ ∧ 0 ≤ ε ∧ 0 ≤ ζ ∧
    0 ≤ η ∧ 0 ≤ θ ∧ α + β + γ + δ = 1 ∧ ε + ζ + η + θ = 1 ∧
    M = !![α, β, γ, δ; ε, ζ, η, θ; θ, η, ζ, ε; δ, γ, β, α]}
  root := {π | (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧ π 0 = π 3 ∧ π 1 = π 2}
  nonneg_transition := by
    rintro M ⟨α, β, γ, δ, ε, ζ, η, θ, hα, hβ, hγ, hδ, hε, hζ, hη, hθ, -, -, rfl⟩ i j
    fin_cases i <;> fin_cases j <;> simp [hα, hβ, hγ, hδ, hε, hζ, hη, hθ]
  sum_transition := by
    rintro M ⟨α, β, γ, δ, ε, ζ, η, θ, hα, hβ, hγ, hδ, hε, hζ, hη, hθ, h1, h2, rfl⟩ i
    fin_cases i <;> simp [Fin.sum_univ_four] <;> linarith
  nonneg_root := fun _ hπ => hπ.1
  sum_root := fun _ hπ => hπ.2.1

/-- The **general Markov model**: all transition matrices and all root distributions. -/
def gmmModel (κ : ℕ) : MarkovModel κ where
  transition := {M | (∀ i j, 0 ≤ M i j) ∧ ∀ i, ∑ j, M i j = 1}
  root := {π | (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1}
  nonneg_transition := fun _ hM => hM.1
  sum_transition := fun _ hM => hM.2
  nonneg_root := fun _ hπ => hπ.1
  sum_root := fun _ hπ => hπ.2

end NucleotideModels

end Domains.Biology.Phylogenetics.TreeMixtureIdentifiability
