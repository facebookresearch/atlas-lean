/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

/-- **Triangle dependence in a symmetric two-community graph.**
Give three vertices independent fair binary labels. Conditional on the labels, draw each
edge independently with probability $p$ within a label and $q$ across labels. All three
pairs of edge indicators have exactly the independent law with mean $(p+q)/2$. Nevertheless
the probability of each entire edge pattern differs from that independent graph by a signed
cubic term: $((p-q)/2)^3$ times the product of its three signs (presence positive). The exact
total variation on the eight patterns is $4|(p-q)/2|^3$. The algebra is valid in particular
for all edge probabilities, including the deterministic endpoints.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.49, pp. 185–186, asks about detecting two equally likely hidden
communities against an independent-edge model in a sparse limit. The finite three-vertex law
and its total variation are computed here; no asymptotic detection threshold is asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem hidden_community_triangle (p q : ℝ) :
    let mass := fun (t : ℝ) (e : Bool) => if e then t else 1-t
    let row := fun (a b : Bool) => mass (if a=b then p else q)
    let P := fun (i j k : Bool) => (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
      row a b i * row b c j * row c a k)/8
    let u := (p+q)/2
    let d := (p-q)/2
    let Q := fun i j k => mass u i * mass u j * mass u k
    let sign := fun b : Bool => if b then (1:ℝ) else -1
    (∀ i j k, P i j k - Q i j k = sign i * sign j * sign k * d^3) ∧
      (∀ i j, (∑ k, P i j k) = mass u i * mass u j ∧
        (∑ k, P i k j) = mass u i * mass u j ∧ (∑ k, P k i j) = mass u i * mass u j) ∧
      (∑ i : Bool, ∑ j : Bool, ∑ k : Bool, |P i j k-Q i j k|)/2 = 4*|d|^3 := by
  intro mass row P u d Q sign
  have atom (i j k : Bool) : P i j k-Q i j k = sign i*sign j*sign k*d^3 := by
    cases i <;> cases j <;> cases k <;> simp [P,Q,u,d,row,mass,sign] <;> ring
  refine ⟨atom,?_,?_⟩
  · intro i j
    have form i j k := eq_add_of_sub_eq (atom i j k)
    refine ⟨?_, ?_, ?_⟩ <;> simp_rw [form] <;> cases i <;> cases j <;> simp [Q,sign,mass] <;> ring
  · simp_rw [atom]; simp [sign,abs_pow]; ring

end InformationTheory
