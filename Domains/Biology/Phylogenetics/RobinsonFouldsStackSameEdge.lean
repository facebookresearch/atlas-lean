/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrames
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FinCases

/-!
# Compare original undirected edges without consuming their vertices

Two ordered pairs denote the same undirected edge when both original
coordinates agree or both exchanged coordinates agree. The four comparisons
use the canonical binary words of the vertices.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **The vertex inputs occupy the first four stacks.**

Source: derived here. -/
def sameEdgeVertexStack (k : Fin 6 ↪ K) (i : Fin 4) : K := k (Fin.castLE (by decide) i)

/-- **Compare the two stored vertices using the last two stacks as scratch.**

Source: derived here. -/
noncomputable def stackSameVertices (k : Fin 6 ↪ K) (i j : Fin 4) : Program K Bool :=
  equalWord (sameEdgeVertexStack k i) (sameEdgeVertexStack k j) (k 4) (k 5)

/-- **Check equality of the supplied vertex pairs as unordered pairs.**

Source: derived here. -/
noncomputable def stackSameEdge (k : Fin 6 ↪ K) : Program K Bool :=
  bind (stackSameVertices k 0 2) fun ua =>
    bind (stackSameVertices k 1 3) fun vb =>
      bind (stackSameVertices k 0 3) fun ub =>
        bind (stackSameVertices k 1 2) fun va => pure ((ua && vb) || (ub && va))

private theorem stackSameVertices_run (k : Fin 6 ↪ K) (S : Store K) {n : ℕ} (p : Fin 4 → Fin n)
    (h : ∀ i, S (sameEdgeVertexStack k i) = encodeNat (p i).val)
    (h4 : S (k 4) = []) (h5 : S (k 5) = []) (i j : Fin 4) (hij : i ≠ j) :
    Works (stackSameVertices k i j) (3 * (S (sameEdgeVertexStack k i)).length + 3) S
      (some (decide (p i = p j), S)) := by
  let a := sameEdgeVertexStack k i
  let b := sameEdgeVertexStack k j
  have hnot4 (r : Fin 4) : (Fin.castLE (by decide : 4 ≤ 6) r) ≠ 4 := by
    intro H
    have he := congrArg (fun x : Fin 6 => x.val) H
    change r.val = 4 at he
    have := r.isLt
    omega
  have hnot5 (r : Fin 4) : (Fin.castLE (by decide : 4 ≤ 6) r) ≠ 5 := by
    intro H
    have he := congrArg (fun x : Fin 6 => x.val) H
    change r.val = 5 at he
    have := r.isLt
    omega
  have hab : a ≠ b := by
    intro H
    apply hij
    exact Fin.ext (congrArg (fun x : Fin 6 => x.val) (k.injective H))
  have hd : Distinct4 a b (k 4) (k 5) :=
    ⟨hab, k.injective.ne (hnot4 i), k.injective.ne (hnot5 i), k.injective.ne (hnot4 j),
      k.injective.ne (hnot5 j), k.injective.ne (by decide)⟩
  have hEq : S a = S b ↔ p i = p j := by
    rw [show S a = encodeNat (p i).val from h i, show S b = encodeNat (p j).val from h j]
    constructor
    · intro h'
      apply Fin.ext
      simpa only [decode_encodeNat] using congrArg decodeNat h'
    · intro h'
      rw [h']
  change Works (equalWord a b (k 4) (k 5)) (3 * (S a).length + 3) S _
  simpa only [hEq] using equalWord_run a b (k 4) (k 5) hd S h4 h5

/-- **Actual bounded run returns equality of the two undirected edges and preserves the store.**

Source: derived here. -/
theorem stackSameEdge_run (k : Fin 6 ↪ K) (S : Store K) {n : ℕ} (u v a b : Fin n)
    (h0 : S (k 0) = encodeNat u.val) (h1 : S (k 1) = encodeNat v.val)
    (h2 : S (k 2) = encodeNat a.val) (h3 : S (k 3) = encodeNat b.val)
    (h4 : S (k 4) = []) (h5 : S (k 5) = []) :
    let U := 3 * (S (k 0)).length + 3
    let V := 3 * (S (k 1)).length + 3
    Works (stackSameEdge k) (U + (V + (U + (V + 1)))) S (some (decide (s(u, v) = s(a, b)), S)) := by
  let p : Fin 4 → Fin n := ![u, v, a, b]
  have h (i : Fin 4) : S (sameEdgeVertexStack k i) = encodeNat (p i).val := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  let last (ua vb ub va : Bool) : Program K Bool := pure ((ua && vb) || (ub && va))
  let third (ua vb ub : Bool) := bind (stackSameVertices k 1 2) (last ua vb ub)
  let second (ua vb : Bool) := bind (stackSameVertices k 0 3) (third ua vb)
  let first (ua : Bool) := bind (stackSameVertices k 1 3) (second ua)
  let ua := decide (u = a)
  let vb := decide (v = b)
  let ub := decide (u = b)
  let va := decide (v = a)
  have hr := bind_some (q := first) (stackSameVertices_run k S p h h4 h5 0 2 (by decide))
    (bind_some (q := second ua) (stackSameVertices_run k S p h h4 h5 1 3 (by decide))
      (bind_some (q := third ua vb) (stackSameVertices_run k S p h h4 h5 0 3 (by decide))
        (bind_some (q := last ua vb ub) (stackSameVertices_run k S p h h4 h5 1 2 (by decide))
          (pure_run ((ua && vb) || (ub && va)) S))))
  have he : ((ua && vb) || (ub && va)) = decide (s(u, v) = s(a, b)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [ua, vb, ub, va, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Sym2.eq_iff]
  rw [he] at hr
  exact hr

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
