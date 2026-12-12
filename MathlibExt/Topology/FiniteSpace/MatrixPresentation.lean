/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.FiniteSpace.SignedCovers
public import Mathlib.Topology.Bases
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Order.UpperLowerSetTopology
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.BigOperators

/-!
# Presenting a finite space by a signed matrix

## References

* J. P. May,
  [*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
  §1, Lemma 1.13, p. 3; §2, Definition 2.11 and Theorem 2.12, pp. 4–5.
-/

public noncomputable section

open Set Function Relation TopologicalSpace

namespace Topology.FiniteIncidence

variable {ι κ X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {M : Matrix ι ι ℤ} {N : Matrix κ κ ℤ}

/-- **A presentation of a finite space by a signed matrix.**
A label is assigned to each point, all labels occur, and each diagonal entry counts the
points with that label. One point lies in every neighborhood of another exactly when
the second label can be reached from the first by positive off-diagonal arrows, allowing
an empty chain. The signed matrix must satisfy the diagonal, sign, and chain conditions.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§2, Theorem 2.12 and proof, p. 5. The labels here need not be consecutive integers. -/
structure Presentation (X : Type*) [TopologicalSpace X] (M : Matrix ι ι ℤ) where
  valid : Admissible M
  label : X → ι
  onto : Surjective label
  weight : ∀ i, M i i = Nat.card {x // label x = i}
  compares : ∀ x y, x ⤳ y ↔ ReflTransGen (Edge M) (label x) (label y)

/-- **The canonical incidence matrix indexed by distinct minimal neighborhoods.**
For a finite space, order the distinct minimal open neighborhoods by inclusion. Give each
the weight equal to the number of points having it as their minimal neighborhood. Its
signed cover matrix is the incidence matrix of the space.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§1, Lemma 1.13, p. 3, and §2, Theorem 2.12, p. 5. -/
def incidence (X : Type*) [TopologicalSpace X] :
    Matrix (range (fun x : X => nhdsKer {x})) (range (fun x : X => nhdsKer {x})) ℤ :=
  coverMatrix (fun i => Nat.card {x : X // rangeFactorization (fun z : X => nhdsKer {z}) x = i})

/-- **Every finite space has its canonical matrix presentation.**
Assigning to each point its minimal open neighborhood presents the original topology by
its incidence matrix, with one index for each member of the minimal basis.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§1, Lemma 1.13, p. 3, and §2, Theorem 2.12, p. 5. -/
def canonical (X : Type*) [TopologicalSpace X] [Finite X] : Presentation X (incidence X) where
  valid := admissible_coverMatrix _ fun i => by
    obtain ⟨a, ha⟩ := i.property
    have : Nonempty {x : X // rangeFactorization (fun z : X => nhdsKer {z}) x = i} :=
      ⟨⟨a, Subtype.ext ha⟩⟩
    exact Nat.card_pos
  label := rangeFactorization (fun x => nhdsKer {x})
  onto := rangeFactorization_surjective
  weight i := coverMatrix_diag _ i
  compares x y := by
    unfold incidence; rw [← le_iff_reach]; change x ⤳ y ↔ nhdsKer {x} ⊆ nhdsKer {y}
    constructor
    · intro h z hz; exact mem_nhdsKer_singleton.mpr ((mem_nhdsKer_singleton.mp hz).trans h)
    · intro h; exact mem_nhdsKer_singleton.mp (h (mem_nhdsKer_singleton.mpr specializes_rfl))

@[simp] lemma canonical_label (x : X) [Finite X] : ((canonical X).label x).val = nhdsKer {x} := by
  rfl

/-- **The index set of the incidence matrix is the least open basis.**
The distinct minimal neighborhoods form a basis, and every open basis contains every
one of them. Thus the canonical finite matrix has exactly one row for each member of
the least basis.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§1, Lemma 1.13, p. 3, and §2, Theorem 2.12, p. 5, for finite spaces. The least-basis
assertion holds in any Alexandrov space. -/
theorem leastBasis (X : Type*) [TopologicalSpace X] [AlexandrovDiscrete X] :
    IsTopologicalBasis (range (fun x : X => nhdsKer {x})) ∧
      ∀ B : Set (Set X), IsTopologicalBasis B → range (fun x : X => nhdsKer {x}) ⊆ B := by
  constructor
  · refine isTopologicalBasis_of_isOpen_of_nhds (by rintro _ ⟨x, rfl⟩; exact isOpen_nhdsKer) ?_
    intro x U hx hU
    exact ⟨_, ⟨x, rfl⟩, subset_nhdsKer rfl, nhdsKer_minimal (singleton_subset_iff.mpr hx) hU⟩
  · rintro B hB _ ⟨x, rfl⟩
    obtain ⟨U, hu, hx, hsub⟩ := hB.exists_subset_of_mem_open
      (show x ∈ nhdsKer {x} from subset_nhdsKer rfl) isOpen_nhdsKer
    change nhdsKer {x} ∈ B
    rwa [← hsub.antisymm (nhdsKer_minimal (singleton_subset_iff.mpr hx) (hB.isOpen hu))]

/-- **The trace counts points, including indistinguishable copies.**
The trace of a finite-space presentation matrix is the number of points of the original
space. Its size instead counts the labels, one per minimal open neighborhood.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§2, Theorem 2.12, p. 5. -/
theorem Presentation.trace_eq [Finite X] [Fintype ι] (P : Presentation X M) :
    M.trace = (Nat.card X : ℤ) := by
  classical
  let := Fintype.ofFinite X
  simp only [Matrix.trace, Matrix.diag_apply, P.weight, Nat.card_eq_fintype_card, ← Nat.cast_sum]
  exact_mod_cast Fintype.card_sigma.symm.trans (Fintype.card_congr (Equiv.sigmaFiberEquiv P.label))

/-- **Points of the space realizing a signed matrix.**
A point is a pair consisting of a label and a copy number strictly below the diagonal
weight, numbered from zero. This specifies the underlying set, not a disjoint-union topology.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§2, proof of Theorem 2.12, p. 5, with copy numbers shifted to start at zero. -/
structure Realization (M : Matrix ι ι ℤ) where
  index : ι
  copy : Fin (M index index).toNat

/-- **Topology of the weighted matrix realization.**
Open sets are the inverse images of lower sets in the reachability order under the map
forgetting the copy number. In particular no open set separates two copies of one label.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§2, proof of Theorem 2.12, p. 5, for the topology generated by the predecessor sets. -/
@[instance_reducible] def Admissible.topology (h : Admissible M) :
    TopologicalSpace (Realization M) :=
  TopologicalSpace.induced Realization.index (@Topology.lowerSet ι h.order.toPreorder)

instance [Finite ι] : Finite (Realization M) := by
  let := Fintype.ofFinite ι
  exact Finite.of_injective (fun z : Realization M => (⟨z.index, z.copy⟩ : Σ i, Fin (M i i).toNat))
    (by rintro ⟨a, b⟩ ⟨c, d⟩ e; cases e; rfl)

/-- **Every admissible signed matrix is realized by a finite space.**
Replace each label by as many points as its diagonal entry, giving the resulting set the
topology pulled back from the lower sets in the reachability order. Projection to the
labels presents this space by the original matrix. For finite index sets the space is finite.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§2, proof of Theorem 2.12, p. 5. -/
def Admissible.realize (h : Admissible M) : letI := h.topology
    Presentation (Realization M) M := by
  letI := h.order
  letI := Topology.lowerSet ι
  have : Topology.IsLowerSet ι := ⟨rfl⟩
  letI := h.topology
  refine ⟨h, Realization.index, ?_, ?_, ?_⟩
  · intro i; exact ⟨⟨i, ⟨0, by have := h.positive i; omega⟩⟩, rfl⟩
  · intro i
    let E : {x : Realization M // x.index = i} ≃ Fin (M i i).toNat :=
      { toFun := fun x => x.property ▸ x.val.copy
        invFun := fun k => ⟨⟨i, k⟩, rfl⟩
        left_inv := by rintro ⟨⟨j, k⟩, rfl⟩; rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr E, Nat.card_fin, Int.toNat_of_nonneg (h.positive i).le]
  · intro x y
    have hi : IsInducing (Realization.index : Realization M → ι) := ⟨rfl⟩
    exact hi.specializes_iff.symm.trans
      (Topology.IsLowerSet.specializes_iff_le.trans (h.le_iff _ _))

@[simp] lemma Admissible.realize_label (h : Admissible M) (x : Realization M) :
    letI := h.topology; h.realize.label x = x.index := by rfl

end Topology.FiniteIncidence
