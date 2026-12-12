/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Operations
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Logic.Relation

/-!
# Self-avoidance under square-lattice pivot folding

Bahi, Côté, Guyeux and Salomon define a signed pivot on absolute bond directions and a
self-avoidance condition on folding histories. We distinguish the ambient dynamics from its
restriction: admissibility of the current conformation does not make all future pivots legal.
The two-bond counterexample and the forward-safe restriction below are derived here.
-/

@[expose] public section

namespace HPLattice

/-- For `n` bonds, a conformation assigns each bond a direction modulo four, in order from
first to last. The codes `0, 1, 2, 3` mean east, south, west, north, respectively.
Sources: Bahi, Côté, Guyeux and Salomon, arXiv:1608.05855, §§2.1 and 3.2. -/
abbrev Conformation (n : ℕ) := Fin n → Fin 4

/-- For `n` bonds, a fold instruction is a signed integer `k` with `|k| ≤ n`.
Its magnitude is a one-based bond index; zero requests no change.
Sources: Bahi, Côté, Guyeux and Salomon, arXiv:1608.05855, §3.2. -/
abbrev Fold (n : ℕ) := {k : ℤ // k.natAbs ≤ n}

/-- For `n` bonds, an ambient state consists of a conformation and an unrestricted sequence
of future signed fold instructions indexed by the natural numbers starting at zero.
Sources: Bahi, Côté, Guyeux and Salomon, arXiv:1608.05855, §3.2. -/
abbrev State (n : ℕ) := Conformation n × (ℕ → Fold n)

/-- For any conformation `c` of `n` bonds, its walk lists the origin followed by the endpoint
of each successive bond. Directions `0, 1, 2, 3` step east, south, west, north, respectively.
Sources: Bahi, Côté, Guyeux and Salomon, arXiv:1608.05855, §3.3.1. -/
def vertices {n : ℕ} (c : Conformation n) : List (ℤ × ℤ) :=
  (List.ofFn c).scanl (fun (p : ℤ × ℤ) d ↦
    match d.val with
    | 0 => (p.1 + 1, p.2)
    | 1 => (p.1, p.2 - 1)
    | 2 => (p.1 - 1, p.2)
    | _ => (p.1, p.2 + 1)) (0, 0)

/-- For any conformation `c` of `n` bonds, self-avoidance means that its `n + 1` lattice
vertices, including the origin, are pairwise distinct.
Sources: Bahi, Côté, Guyeux and Salomon, arXiv:1608.05855, §3.3.1, Definition 7. -/
def IsSelfAvoiding {n : ℕ} (c : Conformation n) : Prop := (vertices c).Nodup

/-- For a conformation `c` with `n` bonds and an instruction `k` with `|k| ≤ n`, leave all
bonds before `|k|` unchanged. Starting at bond `|k|`, add one modulo four if `k > 0`
and subtract one if `k < 0`. The zero instruction leaves all bonds unchanged.
Sources: Bahi, Côté, Guyeux and Salomon, arXiv:1608.05855, §§3.1–3.2, Definition 6. -/
def pivot {n : ℕ} (c : Conformation n) (k : Fold n) : Conformation n := fun i ↦
  if k.val = 0 ∨ i.val + 1 < k.val.natAbs then c i
  else if 0 < k.val then c i + 1 else c i - 1

/-- For an ambient state `(c, F)` of an `n`-bond chain with arbitrary future instructions,
apply `F 0` to `c` unconditionally and shift the stream to `t ↦ F (t + 1)`.
Sources: Bahi, Côté, Guyeux and Salomon, arXiv:1608.05855, §3.2 (the map `G`). -/
def foldingMap {n : ℕ} (x : State n) : State n :=
  (pivot x.1 (x.2 0), fun t ↦ x.2 (t + 1))

/-- For any `n`, a conformation is admissible if a nonempty sequence of signed pivots takes
the straight eastward chain to it, with a self-avoiding result after every pivot, including
the last. This is the history condition `SAW₃`, not just self-avoidance of the final walk.
Sources: Bahi, Côté, Guyeux and Salomon, arXiv:1608.05855, §3.3.2 (`SAW₃`). -/
def IsAdmissible {n : ℕ} (c : Conformation n) : Prop :=
  Relation.TransGen (fun a b : Conformation n ↦ (∃ k : Fold n, pivot a k = b) ∧ IsSelfAvoiding b)
    (fun _ ↦ 0) c

/-- If an `n`-bond conformation is admissible, its walk is self-avoiding: the last step of
its nonempty admissible history already has that requirement.
Sources: Bahi, Côté, Guyeux and Salomon, arXiv:1608.05855, §3.3.2; derived here. -/
theorem IsAdmissible.isSelfAvoiding {n : ℕ} {c : Conformation n} (hc : IsAdmissible c) :
    IsSelfAvoiding c := by
  cases hc with
  | single h => exact h.2
  | tail _ h => exact h.2

/-- For the straight two-bond chain with the constant instruction `+2`, the initial walk goes
east twice. One pivot gives an admissible east-south walk. A second pivot gives an east-west
walk whose last vertex is the origin, so this walk is not self-avoiding.
Sources: Derived here from Bahi, Côté, Guyeux and Salomon, arXiv:1608.05855, §§3.2–3.3. -/
theorem twoBond_pivot_collision :
    let x : State 2 := (fun _ ↦ 0, fun _ ↦ ⟨2, by decide⟩)
    vertices x.1 = [(0, 0), (1, 0), (2, 0)] ∧
      vertices (foldingMap x).1 = [(0, 0), (1, 0), (1, -1)] ∧
      IsAdmissible (foldingMap x).1 ∧
      vertices (foldingMap (foldingMap x)).1 = [(0, 0), (1, 0), (0, 0)] ∧
      ¬ IsSelfAvoiding (foldingMap (foldingMap x)).1 := by
  let x : State 2 := (fun _ ↦ 0, fun _ ↦ ⟨2, by decide⟩)
  have h₁ : vertices (foldingMap x).1 = [(0, 0), (1, 0), (1, -1)] := by
    simp only [vertices, List.ofFn_succ, List.ofFn_zero, List.scanl_cons, List.scanl_nil]
    rfl
  have h₂ : vertices (foldingMap (foldingMap x)).1 = [(0, 0), (1, 0), (0, 0)] := by
    simp only [vertices, List.ofFn_succ, List.ofFn_zero, List.scanl_cons, List.scanl_nil]
    rfl
  refine ⟨?_, h₁, .single ⟨⟨x.2 0, rfl⟩, ?_⟩, h₂, ?_⟩
  · simp only [vertices, List.ofFn_succ, List.ofFn_zero, List.scanl_cons, List.scanl_nil]
    rfl
  · change (vertices (foldingMap x).1).Nodup
    rw [h₁]
    decide
  · change ¬ (vertices (foldingMap (foldingMap x)).1).Nodup
    rw [h₂]
    decide

/-- For two bonds, `G` does not map the product of admissible conformations with all signed
instruction streams into itself: at the admissible east-south chain the instruction `+2`
returns the last vertex to the origin.
Sources: Derived here from Bahi, Côté, Guyeux and Salomon, arXiv:1608.05855, §§3.2–3.4. -/
theorem not_mapsTo_admissible :
    ¬ Set.MapsTo (foldingMap (n := 2)) {x | IsAdmissible x.1} {x | IsAdmissible x.1} := by
  intro h
  let x : State 2 := (fun _ ↦ 0, fun _ ↦ ⟨2, by decide⟩)
  obtain ⟨_, _, ha, _, hbad⟩ := twoBond_pivot_collision
  exact hbad (IsAdmissible.isSelfAvoiding (@h (foldingMap x) ha))

/-- For `n` bonds, the forward-safe part of the admissible product consists of pairs whose
current conformation has an admissible history and whose walk is self-avoiding after every
number of future steps under the actual instruction stream, including at time zero.
Sources: Derived here from the dynamics and `SAW₃` of Bahi, Côté, Guyeux and Salomon,
arXiv:1608.05855, §§3.2–3.4. -/
def forwardSafe (n : ℕ) : Set (State n) :=
  {x | IsAdmissible x.1 ∧ ∀ t : ℕ, IsSelfAvoiding ((foldingMap^[t] x).1)}

/-- For every `n`, if a state begins with an admissible conformation and every future
iterate is self-avoiding, the state after one fold satisfies the same conditions.
Sources: Derived here from Bahi, Côté, Guyeux and Salomon, arXiv:1608.05855, §§3.2–3.4. -/
theorem mapsTo_forwardSafe (n : ℕ) : Set.MapsTo foldingMap (forwardSafe n) (forwardSafe n) := by
  intro x hx
  exact ⟨Relation.TransGen.tail hx.1 ⟨⟨x.2 0, rfl⟩, hx.2 1⟩, fun t ↦ hx.2 (t + 1)⟩

/-- For any number of bonds `n`, restrict the ambient fold-and-shift map to the subtype of
states with an admissible current conformation and self-avoiding walks at all forward times.
The update is the original raw pivot, not a rule that rejects colliding instructions.
Sources: Derived here from Bahi, Côté, Guyeux and Salomon, arXiv:1608.05855, §§3.2–3.4. -/
def forwardSafeFoldingMap {n : ℕ} : forwardSafe n → forwardSafe n :=
  (mapsTo_forwardSafe n).restrict foldingMap _ _

end HPLattice
