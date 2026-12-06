/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.DiscreteFrechet
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.WithBot

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry.DiscreteFrechetDP

/-- A padded random-access table; indices are prefix lengths, with zero denoting an empty prefix.
Functions model array contents, and updates model constant-time array writes in the work model. -/
abbrev Table (n m : ℕ) := Fin (n + 2) → Fin (m + 2) → WithTop ℝ

/-- Write one interior cell, charging one table-filling operation. -/
noncomputable def fillCell {d n m : ℕ}
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (q : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (s : Table n m × ℕ) (i : Fin (n + 1)) (j : Fin (m + 1)) : Table n m × ℕ :=
  let a : WithTop ℝ := ↑(dist (p i) (q j))
  let v := if i = 0 ∧ j = 0 then a else
    max a (min (s.1 i.castSucc j.succ) (s.1 i.succ j.castSucc))
  (Function.update s.1 i.succ (Function.update (s.1 i.succ) j.succ v), s.2 + 1)

/-- Fill interior cells in increasing row and column order. Initialization charges one operation
per padded cell; each row charges one setup operation, and each interior write is counted. -/
noncomputable def fillTable {d n m : ℕ}
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (q : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : Table n m × ℕ :=
  (List.finRange (n + 1)).foldl (fun s i =>
    (List.finRange (m + 1)).foldl (fun s j => fillCell p q s i j) (s.1, s.2 + 1))
    (fun _ _ => ⊤, (n + 2) * (m + 2))

/-- Recover a walk backwards through minimum-valued predecessors, charging one operation per
visited cell. Fuel bounds recursion; decrementing only a positive coordinate prevents wrapping. -/
noncomputable def backtrack {n m : ℕ} (f : Table n m) :
    ℕ → Fin (n + 1) × Fin (m + 1) → List (Fin (n + 1) × Fin (m + 1)) × ℕ
  | 0, c => ([c], 1)
  | fuel + 1, c =>
    if h : c.1.val = 0 ∧ c.2.val = 0 then ([c], 1) else
      let prev :=
        if hi : c.1.val = 0 then
          (c.1, (⟨c.2.val - 1, by have := c.2.isLt; omega⟩ : Fin (m + 1)))
        else if hj : c.2.val = 0 then
          ((⟨c.1.val - 1, by have := c.1.isLt; omega⟩ : Fin (n + 1)), c.2)
        else if f c.1.castSucc c.2.succ ≤ f c.1.succ c.2.castSucc then
          ((⟨c.1.val - 1, by have := c.1.isLt; omega⟩ : Fin (n + 1)), c.2)
        else
          (c.1, (⟨c.2.val - 1, by have := c.2.isLt; omega⟩ : Fin (m + 1)))
      let r := backtrack f fuel prev
      (c :: r.1, r.2 + 1)

/-- Table filling and walk recovery, including linear work for reversing the recovered list. -/
noncomputable def run {d n m : ℕ}
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (q : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    Table n m × List (Fin (n + 1) × Fin (m + 1)) × ℕ :=
  let s := fillTable p q
  let r := backtrack s.1 (n + m) (Fin.last n, Fin.last m)
  (s.1, r.1.reverse, s.2 + r.2 + r.1.length)

/-- **Discrete Fréchet distance by dynamic programming.** For nonempty sequences of `n + 1`
and `m + 1` points in fixed-dimensional Euclidean space, `run` fills a table of prefix distances
with infinity on empty-prefix boundaries, the singleton base case, and the two-predecessor
max-min recurrence. Its last cell is `discreteFrechet p q`, and its returned walk attains that
value, advancing exactly one coordinate at each step. There is a positive constant, independent
of the sequence lengths and coordinates, bounding the combined work by `C * (n + 1) * (m + 1)`.

Work counts padded-cell initialization, row setup, interior-cell evaluation, traceback cells,
and list reversal cells. Each is a bounded-size operation when indexed input/table access and
writes, index arithmetic, real comparison, and Euclidean distance evaluation cost constant time
at fixed dimension. The functions representing tables specify random-access array semantics;
the bound is in this unit-cost model, with no claim about bit complexity of real coordinates.

Source: Sariel Har-Peled, *Geometric Approximation Algorithms*, revised online Chapter 33,
[Fréchet distance: How to walk your dog](https://sarielhp.org/book/chapters/frechet.pdf),
§33.1.2.1 (recurrence) and Lemma 33.1.3 (quadratic time and a realizing walk). -/
theorem_wanted discreteFrechet_dynamicProgramming (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n m : ℕ)
      (p : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
      (q : Fin (m + 1) → EuclideanSpace ℝ (Fin d)),
      let r := run p q
      let f := r.1
      (∀ (i : Fin (n + 1)) (j : Fin (m + 1)),
        f i.succ j.succ = ↑(discreteFrechet
          (fun t : Fin (i.val + 1) => p (Fin.castLE (by omega) t))
          (fun t : Fin (j.val + 1) => q (Fin.castLE (by omega) t)))) ∧
      f 1 1 = ↑(‖p 0 - q 0‖) ∧
      (∀ y : Fin (m + 2), f 0 y = ⊤) ∧
      (∀ x : Fin (n + 2), f x 0 = ⊤) ∧
      (∀ (i : Fin (n + 1)) (j : Fin (m + 1)), i ≠ 0 ∨ j ≠ 0 →
        f i.succ j.succ = max (↑(‖p i - q j‖) : WithTop ℝ)
          (min (f i.castSucc j.succ) (f i.succ j.castSucc))) ∧
      f (Fin.last (n + 1)) (Fin.last (m + 1)) = ↑(discreteFrechet p q) ∧
      (∃ w : Fin (n + m + 1) → Fin (n + 1) × Fin (m + 1),
        List.ofFn w = r.2.1 ∧
        w 0 = (0, 0) ∧ w (Fin.last (n + m)) = (Fin.last n, Fin.last m) ∧
        (∀ t : Fin (n + m),
          ((w t.succ).1.val = (w t.castSucc).1.val + 1 ∧
            (w t.succ).2 = (w t.castSucc).2) ∨
          ((w t.succ).1 = (w t.castSucc).1 ∧
            (w t.succ).2.val = (w t.castSucc).2.val + 1)) ∧
        Finset.univ.sup' Finset.univ_nonempty
          (fun t => dist (p (w t).1) (q (w t).2)) = discreteFrechet p q) ∧
      r.2.2 ≤ C * (n + 1) * (m + 1)

end Cslib.Algorithms.Lean.Geometry.DiscreteFrechetDP
