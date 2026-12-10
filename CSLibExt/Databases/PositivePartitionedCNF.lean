/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import MathlibExt.Computability.Complexity

/-!
# Counting assignments to positive partitioned 2-CNF formulas

In a bipartite graph with labeled parts, each edge contributes the positive disjunction of its
endpoints. The true vertices of a satisfying assignment are a vertex cover. All vertices are
counted, including isolated ones. See N. Dalvi and D. Suciu, *The dichotomy of probabilistic
inference for unions of conjunctive queries*, J. ACM 59(6), 2012, Theorem 5.1 (authors' copy,
pp. 33–34), and J. S. Provan and M. O. Ball, SIAM J. Comput. 12(4), 1983, pp. 777–788.
-/

@[expose] public section

namespace Cslib.Databases.PositivePartitionedCNF

open MetaMathlibExt.BitstringEncoding

variable {m n : ℕ}

/-- The undirected graph with parts of sizes `m` and `n` and cross-edges given by `E`. -/
def graph (E : Fin m → Fin n → Bool) : SimpleGraph (Fin m ⊕ Fin n) :=
  SimpleGraph.fromRel fun
    | .inl i, .inr j => E i j = true
    | _, _ => False

/-- The positive partitioned formula asks, for every edge, that at least one endpoint be true.
The disjoint sum gives the two parts distinct variables even when their indices agree. -/
def Satisfies (E : Fin m → Fin n → Bool) (a : Fin m ⊕ Fin n → Bool) : Prop :=
  ∀ i j, E i j = true → a (.inl i) = true ∨ a (.inr j) = true

instance (E : Fin m → Fin n → Bool) (a : Fin m ⊕ Fin n → Bool) : Decidable (Satisfies E a) :=
  inferInstanceAs (Decidable (∀ i j, E i j = true → a (.inl i) = true ∨ a (.inr j) = true))

/-- Satisfying assignments are exactly those whose true vertices cover the bipartite graph. -/
theorem satisfies_iff_isVertexCover (E : Fin m → Fin n → Bool) (a : Fin m ⊕ Fin n → Bool) :
    Satisfies E a ↔ (graph E).IsVertexCover {v | a v = true} := by
  constructor
  · intro h v w hvw
    cases v with
    | inl i => cases w with
      | inl k => simp [graph] at hvw
      | inr j => exact h i j (by simpa [graph] using hvw)
    | inr j => cases w with
      | inl i => exact (h i j (by simpa [graph] using hvw)).symm
      | inr k => simp [graph] at hvw
  · intro h i j hij
    exact h (v := .inl i) (w := .inr j) (by simpa [graph] using hij)

/-- Number of assignments to all variables in both parts satisfying the edge clauses. -/
def count (E : Fin m → Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun a => Satisfies E a).card

/-- The model count equals the number of vertex covers, not just the number of minimum covers. -/
theorem count_eq_card_vertexCovers (E : Fin m → Fin n → Bool) :
    count E = Nat.card {c : Set (Fin m ⊕ Fin n) // (graph E).IsVertexCover c} := by
  classical
  -- The inverse sends a cover to its characteristic function on the whole vertex set.
  let equiv : {a // Satisfies E a} ≃ {c : Set (Fin m ⊕ Fin n) // (graph E).IsVertexCover c} :=
    { toFun := fun a => ⟨{v | a.val v = true}, (satisfies_iff_isVertexCover E _).1 a.property⟩
      invFun := fun c => ⟨fun v => decide (v ∈ c.val), (satisfies_iff_isVertexCover E _).2 (by
        simpa only [decide_eq_true_eq, Set.ofPred_mem_eq] using c.property)⟩
      left_inv := fun a => Subtype.ext (funext fun v => by simp)
      right_inv := fun c => Subtype.ext (by ext v; simp) }
  calc
    count E = Fintype.card {a // Satisfies E a} := (Fintype.card_subtype _).symm
    _ = _ := (Nat.card_eq_fintype_card.symm).trans (Nat.card_congr equiv)

/-- Encode a bipartite graph as a framed pair of a unary right-part header and a list of rows
of its adjacency matrix, using the canonical bitstring encodings. The row count gives `m` and
the header gives `n`, including when the matrix has no rows. -/
def encode (E : Fin m → Fin n → Bool) : List Bool :=
  bitEncode (List.replicate n true, List.ofFn fun i => List.ofFn (E i))

/-- Count satisfying assignments of the encoded graph. Return zero if decoding fails, if the
unary header has a false bit, or if any row width differs from the declared right-part size. -/
def countEncoded (x : List Bool) : ℕ :=
  match bitDecode (α := List Bool × List (List Bool)) x with
  | none => 0
  | some (header, rows) =>
    if header.all id && rows.all (fun row => row.length == header.length) then
      count (m := rows.length) (n := header.length) fun i j => rows[i][j.val]?.getD false
    else 0

private theorem count_congr {m' n' : ℕ} {A : Fin m → Fin n → Bool} {B : Fin m' → Fin n' → Bool}
    (hm : m = m') (hn : n = n') (h : ∀ i j, A i j = B (i.cast hm) (j.cast hn)) :
    count A = count B := by
  subst m'
  subst n'
  exact congrArg count (funext fun i => funext (h i))

/-- Encoding preserves the count on every labeled bipartite graph, with no nonemptiness
hypothesis on either part. -/
@[simp] theorem countEncoded_encode (E : Fin m → Fin n → Bool) :
    countEncoded (encode E) = count E := by
  have valid : ((List.replicate n true).all id &&
      (List.ofFn fun i => List.ofFn (E i)).all
        (fun row => row.length == (List.replicate n true).length)) = true := by simp
  simp only [countEncoded, encode, bitDecode_bitEncode, valid, ↓reduceIte]
  apply count_congr (by simp) (by simp)
  intro i j
  have hj : j.val < n := by simpa using j.isLt
  simp [hj, Fin.cast]

end Cslib.Databases.PositivePartitionedCNF
