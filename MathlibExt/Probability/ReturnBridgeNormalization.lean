/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Two-step return odds and local normalization

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan analyzes sequences of states in a walk. The test comparing local
and whole-path normalization is local.
-/

@[expose] public section

namespace MathlibExt.Probability.ReturnBridgeNormalization

/-- **Product of transition weights along a reported route.**
Specify a starting state and the list of successively visited states. Multiply the
weights of the corresponding directed steps, using one for the empty list. The weights
need not have row sum one: they may be raw scores before local normalization.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan uses walks as sequences of samples. The comparison between raw
and locally normalized path weights is local. -/
def mass {ι : Type*} (K : ι → ι → ℝ) (i : ι) : List ι → ℝ
  | [] => 1
  | j :: tail => K i j * mass K j tail

/-- **Two-step return odds certify every endpoint-free horizon after local normalization.**
Give a nonnegative directed weight to every allowed transition. Its positive support is
reciprocal, though opposite directions may carry different weights. Divide each outgoing
weight by its state's strictly positive normalizer. Suppose that from any given state the
relative weights of any two positive two-step returns are unchanged. This holds exactly
when the relative weights of all routes of any common length from the same starting state
are unchanged, even for routes ending at different states or having zero mass. No
connectedness or loop assumption is made. In particular the criterion applies when the
normalizers are row sums and when only the conditional two-step return laws are known.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan analyzes repeated graph observations. The return-only
certification of endpoint-free normalization is proved here. -/
theorem certify {ι : Type*} (K : ι → ι → ℝ) (z : ι → ℝ) (nonneg : ∀ i j, 0 ≤ K i j)
    (reverse : ∀ i j, 0 < K i j → 0 < K j i) (pos : ∀ i, 0 < z i) :
    let P := fun i j ↦ K i j / z i
    (∀ i j k, 0 < K i j → 0 < K i k →
      mass P i [j,i] * mass K i [k,i] = mass K i [j,i] * mass P i [k,i]) ↔
      ∀ i (a b : List ι), a.length = b.length →
        mass P i a * mass K i b = mass K i a * mass P i b := by
  dsimp only
  let P := fun i j ↦ K i j / z i
  constructor
  · intro ret
    have sib (i j k) (a : 0 < K i j) (b : 0 < K i k) : z j = z k := by
      have h := ret i j k a b
      simp only [mass,mul_one] at h
      field_simp [fun i ↦ (pos i).ne'] at h
      have ji := reverse i j a; have ki := reverse i k b
      have hprod : (K j i * K k i) * (z k-z j)=0 := by linarith only [h]
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (by positivity))).symm
    let sync := fun i j ↦ z i = z j ∧ ∀ u v, 0 < K i u → 0 < K j v → z u = z v
    have step {i j u v} (t : sync i j) (uok : 0 < K i u) (vok : 0 < K j v) : sync u v := by
      refine ⟨t.2 _ _ uok vok,fun c d cu dv ↦ ?_⟩
      exact (sib u c i cu (reverse _ _ uok)).trans (t.1.trans (sib v j d (reverse _ _ vok) dv))
    have compare (a : List ι) : ∀ (b : List ι) i j, a.length=b.length → sync i j →
        mass P i a * mass K j b = mass K i a * mass P j b := by
      induction a with
      | nil => intro b i j len _; cases b <;> simp_all [mass]
      | cons u a ih =>
        intro b i j len t; cases b with
        | nil => simp at len
        | cons v b =>
          have len' : a.length=b.length := Nat.succ.inj len
          simp only [mass,P]
          by_cases he : K i u=0
          · rw [he]; ring
          by_cases hf : K j v=0
          · rw [hf]; ring
          have nxt := ih b u v len' (step t (lt_of_le_of_ne (nonneg _ _) (Ne.symm he))
            (lt_of_le_of_ne (nonneg _ _) (Ne.symm hf)))
          change (K i u/z i*mass P u a)*(K j v*mass K v b) =
            (K i u*mass K u a)*(K j v/z j*mass P v b)
          rw [t.1]; linear_combination (K i u*K j v/z j)*nxt
    exact fun i a b len ↦ compare a b i i len ⟨rfl,fun j k ↦ sib i j k⟩
  · exact fun all i j k _ _ ↦ all i [j,i] [k,i] rfl

end MathlibExt.Probability.ReturnBridgeNormalization
