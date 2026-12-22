/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TreeVertexColorSum.Order
public import CSLibExt.Algorithms.Lean.Graph.TreeVertexColorSum.Palette

/-!
# Minimum vertex-color sum on a tree

Choose positive integer labels on the original vertices, distinct at the ends of every
original edge. Minimize the sum of each vertex's label times its nonnegative weight. The
number of labels alone is the wrong objective: a minimum-sum coloring of a tree may use
more than two labels. Unit weights recover the chromatic sum.
-/

public section

namespace Cslib.Algorithms.Lean.TreeVertexColorSum

open Finset SimpleGraph

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private def extra := G.maxDegree - 1
private def label {k} (i : Fin k) : ℕ+ := ⟨i.val + 1,Nat.succ_pos _⟩
private def rows (w : Fin n → ℕ) : Vector (Vector ℕ (extra G + 2)) n :=
  Vector.ofFn fun v => Vector.ofFn fun i => w v * (i.val + 1)
private def evaluate (w : Fin n → ℕ) (r : Fin n) (es : List (Fin n × Fin n)) :
    ℕ × Vector ℕ+ n :=
  let z := eliminate r es (rows G w)
  (z.1,Vector.ofFn fun x => label (z.2 x))

/-- **An optimal weighted vertex coloring of the original tree.** Return the minimum
weighted sum and one positive label for each original vertex. The root orders the
computation, not the objective. Non-trees are rejected; zero weights and a singleton
are allowed.

Source: Ito et al., [§3.3, proof of Theorem 7, pp. 10–11](https://arxiv.org/pdf/2509.15080v1#page=11),
for the singleton-bundle specialization. Finite-table reconstruction is given here. -/
def solve (w : Fin n → ℕ) (r : Fin n) : Option (ℕ × Vector ℕ+ n) :=
  (leafOrder? G r).map (evaluate G w r)

private theorem evaluation {r : Fin n} {es} (ord : LeafOrder r es) (all : support r es = univ)
    (edges : ∀ x y, G.Adj x y ↔ (x, y) ∈ es ∨ (y, x) ∈ es) (w : Fin n → ℕ) :
    let (k,labels) := evaluate G w r es
    (∃ c : G.Coloring ℕ+, (∀ v, c v = labels[v]) ∧ weightedSum G w c = k) ∧
      IsLeast {s | ∃ c : G.Coloring ℕ+, weightedSum G w c = s} k := by
  let a := rows G w; let z := eliminate r es a
  obtain ⟨apart,value,least⟩ := eliminate_spec r es ord a
  have proper {u v} (adj : G.Adj u v) : label (z.2 u) ≠ label (z.2 v) := by
    intro h; have eq : z.2 u = z.2 v := Fin.ext (Nat.succ.inj (congrArg PNat.val h))
    rcases (edges _ _).mp adj with f | b
    · exact apart (u,v) f eq
    · exact apart (v,u) b eq.symm
  let c := Coloring.mk (fun v => label (z.2 v)) proper
  have cost : weightedSum G w c = z.1 := by
    change (∑ v, w v * ((z.2 v).val + 1)) = z.1
    rw [all] at value; simpa [rows,a,z] using value
  have witness (v : Fin n) : c v = (evaluate G w r es).2[v] := by
    change label (z.2 v) = (Vector.ofFn (fun x => label (z.2 x)))[v]; simp
  refine ⟨⟨c,witness,cost⟩,⟨c,cost⟩,?_⟩
  rintro _ ⟨other,rfl⟩
  obtain ⟨d,cheaper,bound⟩ := lower_labels G other
  let idx (v : Fin n) : Fin (extra G + 2) := ⟨(d v : ℕ) - 1,by
    have loc := bound v; have hi := G.degree_le_maxDegree v; unfold extra; omega⟩
  have plus (v) : (idx v).val + 1 = (d v : ℕ) := Nat.sub_add_cancel (d v).property
  have legal (e) (m : e ∈ es) : idx e.1 ≠ idx e.2 := by
    have adj := (edges e.1 e.2).mpr (.inl m); intro eq; apply d.valid adj
    apply Subtype.ext
    exact (plus e.1).symm.trans ((congrArg (fun i : Fin (extra G + 2) => i.val+1) eq).trans
      (plus e.2))
  have low := least idx legal; rw [all] at low
  have l : z.1 ≤ weightedSum G w d := by simpa [weightedSum,z,a,rows,plus] using low
  exact l.trans (sum_le_sum (fun v _ => Nat.mul_le_mul_left _ (cheaper v)))

/-- **An attaining positive labeling and a lower bound for every competitor.** On a
successful answer the returned labels are those of a proper coloring of the input graph;
the reported cost is least among all proper colorings by positive integers, with no
palette bound on competitors. Rejection means the graph is not a tree.

Source: Ito et al., [§2, Observation 1](https://arxiv.org/pdf/2509.15080v1#page=5) and
[§3.3, p. 11](https://arxiv.org/pdf/2509.15080v1#page=11), specialized to singleton bundles.
The zero-weight case and the certificate for the returned vector are proved here. -/
theorem solve_spec (w : Fin n → ℕ) (r : Fin n) : match solve G w r with
    | none => ¬ G.IsTree
    | some (k,labels) => G.IsTree ∧
        (∃ c : G.Coloring ℕ+, (∀ v, c v = labels[v]) ∧ weightedSum G w c = k) ∧
        IsLeast {s | ∃ c : G.Coloring ℕ+, weightedSum G w c = s} k := by
  have cert := leafOrder_spec G r; rw [solve]; cases found : leafOrder? G r with
  | none => rw [found] at cert; exact cert
  | some es =>
    rw [found] at cert; obtain ⟨tree,ord,full,orig⟩ := cert
    exact ⟨tree,(evaluation G ord full orig w).1,(evaluation G ord full orig w).2⟩

/-- **Exact recognition of trees.** No choice of vertex weights can make the solver
accept a cyclic or disconnected graph or reject a tree at its supplied root.

Source: the tree recognition step for the recurrence in Ito et al.,
[§3.3](https://arxiv.org/pdf/2509.15080v1#page=11), is proved here. -/
theorem solve_eq_none_iff (w : Fin n → ℕ) (r : Fin n) : solve G w r = none ↔ ¬ G.IsTree := by
  have h := solve_spec G w r; cases e : solve G w r with
  | none => rw [e] at h; simpa using h
  | some z => obtain ⟨k,l⟩ := z; rw [e] at h; simp [h.1]

/-- **Unit weights decide the ordinary chromatic-sum threshold.** For a tree, a proper
positive coloring of total label sum at most $B$ exists exactly when the solver returns a
unit-weight minimum at most $B$. This is a vertex sum, not a palette-size threshold.

Source: Ito et al., [§1, p. 2](https://arxiv.org/pdf/2509.15080v1#page=2), identify the
ordinary minimum-sum problem as the unit singleton case. -/
theorem chromaticSum_iff (tree : G.IsTree) (r : Fin n) (B : ℕ) :
    (∃ c : G.Coloring ℕ+, ∑ v, (c v : ℕ) ≤ B) ↔
      ∃ k l, solve G (fun _ => 1) r = some (k,l) ∧ k ≤ B := by
  have spec := solve_spec G (fun _ => 1) r
  cases found : solve G (fun _ => 1) r with
  | none => exact ((solve_eq_none_iff G _ r).mp found tree).elim
  | some z =>
    obtain ⟨k,l⟩ := z; rw [found] at spec; obtain ⟨_,⟨c,_,cost⟩,least⟩ := spec
    constructor
    · rintro ⟨d,le⟩; have upper := least.2 ⟨d,rfl⟩
      exact ⟨k,l,rfl,upper.trans (by simpa [weightedSum] using le)⟩
    · rintro ⟨v,_,eq,le⟩; have e := (Prod.mk.inj (Option.some.inj eq)).1
      exact ⟨c,by simpa [weightedSum] using cost.le.trans (e ▸ le)⟩

end Cslib.Algorithms.Lean.TreeVertexColorSum
