/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.AddGroupWithTop
public import Mathlib.LinearAlgebra.Matrix.Defs
public import MathlibExt.Combinatorics.Digraph.LabeledDigraph

/-!
# Difference-bound matrices and signed concretization

A difference-bound matrix (DBM) stores one bound on the target value minus the source value
for each ordered pair of variables. A finite bound labels an edge of the potential graph;
`⊤` stores an absent edge. Concretization gives the assignments satisfying all the bounds.
It is monotone for the pointwise matrix order, but it does not reflect order: different
nonnegative bounds on a single diagonal entry give the same domain.

Over an additive commutative group equipped with a linear order, signed concretization applies
a DBM on `Fin n × Bool` to the valuation whose positive and negative forms are `s i` and `-s i`.
Coherence equates each bound to its counterpart obtained by reversing the two endpoints
and flipping their signs. No matrix closure or fixed-point computation is used.

Background, not stated by the declarations here: the paired entries of a coherent matrix
represent the same inequality, and for an order compatible with addition, such as the usual
orders on `ℤ`, `ℚ`, or `ℝ`, the diagonal pair of opposite forms encodes upper or lower unary
bounds by doubling.

## References

- Antoine Miné, *The Octagon Abstract Domain*, Proceedings of the Eighth Working Conference
  on Reverse Engineering (WCRE 2001), IEEE, 2001, pp. 310–319, doi:10.1109/WCRE.2001.957836,
  Sections III.A–D (including Remark 1) and IV.B–E (including Figure 5 and Theorem 1).
-/

namespace Cslib.StaticAnalysis

/-- **Potential graph of a difference-bound matrix.** For a square matrix `m` over `WithTop R`,
its vertices are the row and column indices. Each entry `m i j = ↑c` gives exactly one edge
from `i` to `j` labelled `c`, including when `i = j`. An entry equal to `⊤` gives no edge.
(Miné, *The Octagon Abstract Domain*, Section III.B.) -/
public def potentialGraph {ι R : Type*} (m : Matrix ι ι (WithTop R)) :
    MetaMathlibExt.LabeledDigraph ι {e : ι × ι × R // m e.1 e.2.1 = ↑e.2.2} R where
  src e := e.val.1
  tgt e := e.val.2.1
  label e := e.val.2.2

/-- **Data of a potential edge.** The source, target and label of an edge in the potential
graph of `m`, in that order, are its underlying triple `(i, j, c)` with `m i j = ↑c`. -/
public theorem potentialGraph_edge_data {ι R : Type*} {m : Matrix ι ι (WithTop R)}
    (e : {e : ι × ι × R // m e.1 e.2.1 = ↑e.2.2}) :
    ((potentialGraph m).src e, (potentialGraph m).tgt e, (potentialGraph m).label e) = e.val := by
  exact Prod.ext rfl (Prod.ext rfl rfl)

/-- **Edges of the potential graph.** There is an edge from `i` to `j` labelled `c` in the
potential graph of `m` exactly when the entry `m i j` is the finite bound `↑c`. -/
public theorem potentialGraph_edge_iff {ι R : Type*} {m : Matrix ι ι (WithTop R)}
    {i j : ι} {c : R} :
    (∃ e, (potentialGraph m).src e = i ∧ (potentialGraph m).tgt e = j ∧
      (potentialGraph m).label e = c) ↔ m i j = ↑c := by
  constructor
  · rintro ⟨⟨⟨a, b, d⟩, hab⟩, rfl, rfl, rfl⟩
    exact hab
  · intro h
    exact ⟨⟨(i, j, c), h⟩, rfl, rfl, rfl⟩

section

variable {ι R : Type*} [AddCommGroup R] [LinearOrder R]

/-- **Domain of a difference-bound matrix.** Given a square matrix `m` of bounds in `WithTop R`,
where `R` is an additive commutative group equipped with a linear order, its domain is the set
of assignments `s` with `↑(s j - s i) ≤ m i j` for every ordered pair of indices `i, j`. This
includes a diagonal constraint for each index, and top entries impose no constraint. The index
type need not be finite; `Fin n` gives the finite-variable case, with no constraints when `n = 0`.
(Miné, *The Octagon Abstract Domain*, Sections III.A and III.D.) -/
public def dbmDomain (m : Matrix ι ι (WithTop R)) : Set (ι → R) :=
  {s | ∀ i j, (↑(s j - s i) : WithTop R) ≤ m i j}

/-- **DBM membership as entrywise bounds.** An assignment `s` belongs to the domain of `m`
exactly when the difference from source to target satisfies the bound at every entry,
including diagonal and top entries. -/
public theorem mem_dbmDomain {m : Matrix ι ι (WithTop R)} {s : ι → R} :
    s ∈ dbmDomain m ↔ ∀ i j, (↑(s j - s i) : WithTop R) ≤ m i j := .rfl

/-- **Finite bounds characterize DBM membership.** An assignment is in the domain of a matrix `m`
exactly when `s j - s i ≤ c` for each entry `m i j` equal to a finite bound `↑c`. -/
public theorem mem_dbmDomain_iff {m : Matrix ι ι (WithTop R)} {s : ι → R} :
    s ∈ dbmDomain m ↔ ∀ i j (c : R), m i j = ↑c → s j - s i ≤ c := by
  constructor
  · intro hs i j c hc
    have h := hs i j
    rw [hc] at h
    exact WithTop.coe_le_coe.mp h
  · intro h i j
    cases hm : m i j using WithTop.recTopCoe with
    | top => exact le_top
    | coe c => exact WithTop.coe_le_coe.mpr (h i j c hm)

/-- **DBM concretization is monotone.** For matrices over an additive commutative group with a
linear order, pointwise comparison of the bounds implies inclusion of their domains. -/
public theorem dbmDomain_mono {m m' : Matrix ι ι (WithTop R)} (h : ∀ i j, m i j ≤ m' i j) :
    dbmDomain m ⊆ dbmDomain m' :=
  fun _ hs i j => (hs i j).trans (h i j)

/-- **A one-variable counterexample to order reflection.** Over an additive commutative group
with a linear order, matrices on `Fin 1` with respective entries `↑a` and `↑b` for `0 ≤ a < b`
have equal domains, but the matrix with entry `↑b` is not pointwise below the one with entry `↑a`.
(Miné, *The Octagon Abstract Domain*, Section III.D, Remark 1.) -/
public theorem dbmDomain_eq_and_not_le_of_nonneg_lt {a b : R} (ha : 0 ≤ a) (hab : a < b) :
    dbmDomain (fun _ _ : Fin 1 => (↑b : WithTop R)) = dbmDomain (fun _ _ => ↑a) ∧
      ¬ (∀ _ _ : Fin 1, (↑b : WithTop R) ≤ ↑a) := by
  constructor
  · refine Set.Subset.antisymm (fun s _ i j => ?_) (dbmDomain_mono fun _ _ =>
      WithTop.coe_le_coe.mpr hab.le)
    have hij : j = i := Subsingleton.elim _ _
    exact WithTop.coe_le_coe.mpr (by simpa only [hij, sub_self] using ha)
  · intro h
    exact hab.not_ge (WithTop.coe_le_coe.mp (h 0 0))

end

variable {n : ℕ} {R : Type*}

/-- **Coherence of a signed difference-bound matrix.** On the two forms `(i, false)` and
`(i, true)` of each variable `i : Fin n`, a bound from `i` to `j` must equal the bound from the
opposite form of `j` to the opposite form of `i`. The opposite form flips the Boolean. This
condition includes both finite and top entries. (Miné, *The Octagon Abstract Domain*,
Sections IV.C–D, Theorem 1.) -/
public def IsCoherent (m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)) : Prop :=
  ∀ i j, m i j = m (j.1, !j.2) (i.1, !i.2)

/-- **Coherence as equality of paired entries.** A signed matrix is coherent exactly when
for every pair of signed indices `(i, j)`, the `(i, j)` entry equals the entry with the
indices reversed and both Booleans flipped. -/
public theorem isCoherent_def {m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)} :
    IsCoherent m ↔ ∀ i j, m i j = m (j.1, !j.2) (i.1, !i.2) := .rfl

/-- **Coherence by signs.** A signed matrix is coherent exactly when its positive-to-positive
block is the transpose of its negative-to-negative block, and each mixed-sign block is
symmetric. In an index `(i, b)`, `b = false` denotes the positive form. -/
public theorem isCoherent_iff {m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)} :
    IsCoherent m ↔
      (∀ i j, m (i, false) (j, false) = m (j, true) (i, true)) ∧
      (∀ i j, m (i, true) (j, false) = m (j, true) (i, false)) ∧
      (∀ i j, m (i, false) (j, true) = m (j, false) (i, true)) := by
  constructor
  · intro h
    exact ⟨fun i j => h (i, false) (j, false), fun i j => h (i, true) (j, false),
      fun i j => h (i, false) (j, true)⟩
  · rintro ⟨hpp, hnp, hpn⟩ ⟨i, si⟩ ⟨j, sj⟩
    cases si <;> cases sj
    · exact hpp i j
    · exact hpn i j
    · exact hnp i j
    · exact (hpp j i).symm

variable [AddCommGroup R] [LinearOrder R]

/-- **Signed concretization of a difference-bound matrix.** Let `R` be an additive commutative
group with a linear order. An assignment `s : Fin n → R` belongs to `octagonDomain m` exactly
when its extension, with `s i` at `(i, false)` and `-s i` at `(i, true)`, lies in `dbmDomain m`.
These two indices correspond to `2i` and `2i + 1`, respectively. This map is defined for every
matrix on these indices; it does not require coherence. If there are no variables, the constraints
are vacuous. (Miné, *The Octagon Abstract Domain*, Sections IV.C and IV.E.) -/
public def octagonDomain (m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)) :
    Set (Fin n → R) :=
  (fun (s : Fin n → R) (i : Fin n × Bool) => if i.2 then -s i.1 else s i.1) ⁻¹' dbmDomain m

/-- **Octagon membership via the DBM domain.** An assignment belongs to the signed concretization
of `m` exactly when its extension by its positive and negative forms lies in the DBM domain of
`m`. The matrix need not be coherent. -/
public theorem mem_octagonDomain {m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)}
    {s : Fin n → R} : s ∈ octagonDomain m ↔
      (fun i : Fin n × Bool => if i.2 then -s i.1 else s i.1) ∈ dbmDomain m := .rfl

/-- **The four sign patterns of an octagonal constraint.** An assignment lies in the signed
concretization of `m` exactly when it satisfies each of the following bounds for every `i, j`:
`s j - s i` from positive to positive, `s i + s j` from negative to positive, `-(s i + s j)`
from positive to negative, and `s i - s j` from negative to negative. No coherence hypothesis
is needed. (Miné, *The Octagon Abstract Domain*, Section IV.B, Figure 5.) -/
public theorem mem_octagonDomain_iff {m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)}
    {s : Fin n → R} : s ∈ octagonDomain m ↔
      (∀ i j, (↑(s j - s i) : WithTop R) ≤ m (i, false) (j, false)) ∧
      (∀ i j, (↑(s i + s j) : WithTop R) ≤ m (i, true) (j, false)) ∧
      (∀ i j, (↑(-(s i + s j)) : WithTop R) ≤ m (i, false) (j, true)) ∧
      (∀ i j, (↑(s i - s j) : WithTop R) ≤ m (i, true) (j, true)) := by
  constructor
  · intro h
    refine ⟨fun i j => h (i, false) (j, false), fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · simpa only [Bool.false_eq_true, ite_false, ite_true, sub_neg_eq_add, add_comm] using
        h (i, true) (j, false)
    · simpa only [Bool.false_eq_true, ite_false, ite_true, neg_add_rev, sub_eq_add_neg] using
        h (i, false) (j, true)
    · simpa only [ite_true, neg_sub_neg] using h (i, true) (j, true)
  · rintro ⟨hpp, hnp, hpn, hnn⟩ ⟨i, si⟩ ⟨j, sj⟩
    cases si <;> cases sj
    · exact hpp i j
    · simpa only [Bool.false_eq_true, ite_false, ite_true, neg_add_rev, sub_eq_add_neg]
        using hpn i j
    · simpa only [Bool.false_eq_true, ite_false, ite_true, sub_neg_eq_add, add_comm] using hnp i j
    · simpa only [ite_true, neg_sub_neg] using hnn i j

end Cslib.StaticAnalysis
