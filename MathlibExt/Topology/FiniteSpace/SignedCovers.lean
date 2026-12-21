/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.List.Nodup

/-!
# Integer matrices for positively weighted Hasse diagrams

## References

* J. P. May,
  [*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
  §2, Definition 2.11 and Theorem 2.12, pp. 4–5.
-/

public noncomputable section

open Relation

namespace Topology.FiniteIncidence

variable {ι κ : Type*}

-- Positive diagonal entries are weights, never arrows.
@[expose] def Edge (M : Matrix ι ι ℤ) (i j : ι) : Prop := i ≠ j ∧ M i j = 1

/-- **Admissible signed matrices for finite topological spaces.**
Diagonal entries are positive. Off the diagonal, the entries are $-1,0,1$ and are
skew-symmetric. A chain of positive off-diagonal arrows through at least three distinct
vertices, with no repeated vertex, has zero entry between its first and last vertices.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§2, Definition 2.11, pp. 4–5. The entry conditions also make sense on an infinite index set. -/
structure Admissible (M : Matrix ι ι ℤ) : Prop where
  positive : ∀ i, 0 < M i i
  entries : ∀ i j, i ≠ j → M i j = -1 ∨ M i j = 0 ∨ M i j = 1
  skew : ∀ i j, i ≠ j → M i j = -M j i
  noChord : ∀ a b (m : List ι), m ≠ [] → (a :: (m ++ [b])).Nodup →
    (a :: (m ++ [b])).IsChain (Edge M) → M a b = 0

variable {M : Matrix ι ι ℤ}

private lemma edge_walk {a b : ι} (h : TransGen (Edge M) a b) :
    ∃ m : List ι, (a :: (m ++ [b])).IsChain (Edge M) := by
  induction h with
  | single e => exact ⟨[], .cons_cons e (.singleton _)⟩
  | @tail b c _ e ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m ++ [b], ?_⟩
    simpa only [List.append_assoc, List.singleton_append] using
      (List.isChain_cons_split.mpr ⟨hm, List.IsChain.cons_cons e (.singleton c)⟩)

private lemma chain_nodup (h : Admissible M) (l : List ι) (hc : l.IsChain (Edge M)) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b bs =>
      have ab := (List.isChain_cons_cons.mp hc).1
      have tail := (List.isChain_cons_cons.mp hc).2
      have nd := ih tail
      refine List.nodup_cons.mpr ⟨?_, nd⟩
      intro ha
      obtain ha | ha := List.mem_cons.mp ha
      · exact ab.1 ha
      obtain ⟨m, n, rfl⟩ := List.append_of_mem ha
      have path : (b :: (m ++ [a])).IsChain (Edge M) := by
        apply List.IsChain.left_of_append (l₂ := n); simpa [List.append_assoc] using tail
      have simple : (b :: (m ++ [a])).Nodup := by
        apply List.Nodup.of_append_left (l₂ := n); simpa [List.append_assoc] using nd
      have skew := h.skew a b ab.1
      cases m with
      | nil => have ba := (List.isChain_cons_cons.mp path).1; have := ba.2; have := ab.2; omega
      | cons u us => have := h.noChord b a (u :: us) (by simp) simple path; have := ab.2; omega

private lemma acyclic (h : Admissible M) (a : ι) : ¬ TransGen (Edge M) a a := by
  intro e; obtain ⟨m, he⟩ := edge_walk e
  have := (List.nodup_cons.mp (chain_nodup h _ he)).1; simp at this

/-- **Recovering the partial order from a signed incidence matrix.**
For an admissible matrix, reaching a vertex by a possibly empty chain of positive
off-diagonal arrows defines a partial order on its indices.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§2, proof of Theorem 2.12, p. 5, for finite indices. The reachability order is derived
here without a finiteness assumption. -/
@[instance_reducible] def Admissible.order (h : Admissible M) : PartialOrder ι where
  le := ReflTransGen (Edge M)
  lt := TransGen (Edge M)
  le_refl _ := .refl
  le_trans _ _ _ := ReflTransGen.trans
  le_antisymm a b hab hba := by
    rcases reflTransGen_iff_eq_or_transGen.mp hab with he | ht
    · exact he.symm
    · exact (acyclic h a (ht.trans_left hba)).elim
  lt_iff_le_not_ge a b := by
    refine ⟨fun ht => ⟨ht.to_reflTransGen, fun hba => acyclic h a (ht.trans_left hba)⟩, ?_⟩
    rintro ⟨hab, hba⟩
    exact (reflTransGen_iff_eq_or_transGen.mp hab).resolve_left (fun e => hba (e ▸ .refl))

lemma Admissible.le_iff (h : Admissible M) (a b : ι) : letI := h.order
    a ≤ b ↔ ReflTransGen (Edge M) a b := by rfl

/-- **Positive off-diagonal entries are exactly the covers of the recovered order.**
An admissible matrix has a positive arrow from $i$ to $j$ if and only if $j$ covers $i$
in its reachability order: there is no strictly intermediate vertex.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§2, Definition 2.11 and proof of Theorem 2.12, pp. 4–5. The cover characterization is
used here also for arbitrary index sets. -/
theorem Admissible.covBy_iff (h : Admissible M) (a b : ι) : letI := h.order
    a ⋖ b ↔ Edge M a b := by
  let := h.order
  constructor
  · intro hab
    rcases (show TransGen (Edge M) a b from hab.lt) with e | ⟨e, last⟩
    · exact e
    · exact (hab.2 e (TransGen.single last)).elim
  · intro e; refine ⟨TransGen.single e, ?_⟩; intro c hac hcb
    obtain ⟨l, hl⟩ := edge_walk (show TransGen (Edge M) a c from hac)
    obtain ⟨r, hr⟩ := edge_walk (show TransGen (Edge M) c b from hcb)
    let m := l ++ c :: r
    have hc : (a :: (m ++ [b])).IsChain (Edge M) := by
      simpa only [m, List.append_assoc, List.cons_append] using List.isChain_cons_split.mpr ⟨hl, hr⟩
    have hz := h.noChord a b m (by simp [m]) (chain_nodup h _ hc) hc
    exact (by omega : M a b ≠ 1) e.2

/-- **The signed cover matrix of a weighted partial order.**
The matrix records the weight on the diagonal, $1$ for each upward cover, $-1$ for its
reverse, and $0$ elsewhere. Comparable points separated by intermediate points therefore
have zero entry just as incomparable points do.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§2, Theorem 2.12, p. 5, for weights given by numbers of points with one minimal
neighborhood. The formula here takes the weights as data. -/
@[expose] def coverMatrix [PartialOrder ι] (w : ι → ℕ) : Matrix ι ι ℤ := by
  classical
  exact fun a b => if a = b then w a else if a ⋖ b then 1 else if b ⋖ a then -1 else 0

lemma coverMatrix_diag [PartialOrder ι] (w : ι → ℕ) (a : ι) : coverMatrix w a a = w a := by
  classical simp [coverMatrix]

lemma coverMatrix_edge [PartialOrder ι] (w : ι → ℕ) (a b : ι) :
    Edge (coverMatrix w) a b ↔ a ⋖ b := by
  classical
  by_cases he : a = b
  · subst b; simp [Edge]
  · simp [Edge, coverMatrix, he]; split_ifs <;> simp_all

lemma admissible_coverMatrix [PartialOrder ι] (w : ι → ℕ) (hw : ∀ i, 0 < w i) :
    Admissible (coverMatrix w) := by
  classical
  refine ⟨fun i => by rw [coverMatrix_diag]; exact_mod_cast hw i, ?_, ?_, ?_⟩
  · intro i j h; simp only [coverMatrix, h, ite_false]; split_ifs <;> simp_all
  · intro i j h
    by_cases hij : i ⋖ j
    · have hji : ¬ j ⋖ i := fun c => hij.lt.asymm c.lt
      simp [coverMatrix, h, h.symm, hij, hji]
    · simp [coverMatrix, h, h.symm, hij]; split_ifs <;> simp
  · intro a b m hm _ hc
    cases m with
    | nil => contradiction
    | cons c cs =>
      have ordered := List.isChain_iff_pairwise.mp
        (hc.imp fun _ _ e => ((coverMatrix_edge _ _ _).mp e).lt)
      have ac : a < c := (List.pairwise_cons.mp ordered).1 _ (by simp)
      have cb : c < b := (List.pairwise_cons.mp (List.pairwise_cons.mp ordered).2).1 _ (by simp)
      have ab := ac.trans cb
      have no : ¬ a ⋖ b := fun e => e.2 ac cb
      have rev : ¬ b ⋖ a := fun e => ab.asymm e.lt
      simp [coverMatrix, ab.ne, no, rev]

lemma le_iff_reach [PartialOrder ι] [Finite ι] (w : ι → ℕ) (a b : ι) :
    a ≤ b ↔ ReflTransGen (Edge (coverMatrix w)) a b := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.toLocallyFiniteOrder (α := ι)
  have eq : Edge (coverMatrix w) = (· ⋖ ·) := funext fun i => funext fun j =>
    propext (coverMatrix_edge _ _ _)
  rw [eq, le_iff_reflTransGen_covBy]

-- The diagonal and positive arrows determine every entry, including negative signs.
lemma Admissible.entries_eq {N : Matrix κ κ ℤ} (hM : Admissible M) (hN : Admissible N)
    (e : ι ≃ κ) (hd : ∀ i, M i i = N (e i) (e i))
    (he : ∀ i j, Edge M i j ↔ Edge N (e i) (e j)) : ∀ i j, M i j = N (e i) (e j) := by
  intro i j; by_cases eq : i = j
  · subst j; exact hd i
  have ne := e.injective.ne eq
  have pos : M i j = 1 ↔ N (e i) (e j) = 1 := by simpa [Edge, eq, ne] using he i j
  have neg : M j i = 1 ↔ N (e j) (e i) = 1 := by simpa [Edge, Ne.symm eq, Ne.symm ne] using he j i
  have := hM.skew i j eq; have := hN.skew (e i) (e j) ne
  rcases hM.entries i j eq with _ | _ | _ <;> rcases hN.entries _ _ ne with _ | _ | _ <;> omega

end Topology.FiniteIncidence
