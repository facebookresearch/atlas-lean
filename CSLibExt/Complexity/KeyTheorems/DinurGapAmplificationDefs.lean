/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Defs

/-!
# Dinur's gap amplification: 2CSP definitions

The definitions of 2CSP instances, their well-formedness and their value under an assignment
that the statements of `WantedExt.Complexity.KeyTheorems.DinurGapAmplificationWanted`, and of the
wanted modules built on it, use, moved here unchanged so that their proofs can import them.

Source: I. Dinur, "The PCP theorem by gap amplification", Journal of the ACM 54 (2007),
12:1-12:44.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification

/-- **2CSP instances.** A 2CSP instance is a triple $(n, \Sigma, C)$ of a natural number $n$ (the
number of variables), a natural number $\Sigma$ (the alphabet size) and a finite list $C$ of
constraints, where each constraint is a triple $(u, v, P)$ of natural numbers $u$ and $v$ (the
variables it mentions) and a finite list $P$ of pairs of natural numbers (the allowed label
pairs). -/
abbrev CSPInstance := ℕ × ℕ × List (ℕ × ℕ × List (ℕ × ℕ))

/-- **Well-formed 2CSP instances.** A 2CSP instance $(n, \Sigma, C)$ is well-formed when every
constraint $(u, v, P)$ in $C$ satisfies $u < n$ and $v < n$, and every allowed pair $(a, b)$ in
$P$ satisfies $a < \Sigma$ and $b < \Sigma$. -/
def CSPWellFormed (I : CSPInstance) : Prop :=
  ∀ c ∈ I.2.2, c.1 < I.1 ∧ c.2.1 < I.1 ∧
    ∀ p ∈ c.2.2, p.1 < I.2.1 ∧ p.2 < I.2.1

/-- **Satisfied constraint of a 2CSP instance.** Let $I = (n, \Sigma, C)$ be a 2CSP instance and
$\sigma$ an assignment of a label less than $\Sigma$ to each variable less than $n$. A constraint
$(u, v, P)$ is satisfied by $\sigma$ when $u < n$, $v < n$ and the pair $(\sigma(u), \sigma(v))$
belongs to $P$. -/
def cspConstraintSat (I : CSPInstance) (assign : Fin I.1 → Fin I.2.1)
    (c : ℕ × ℕ × List (ℕ × ℕ)) : Prop :=
  ∃ hu : c.1 < I.1, ∃ hv : c.2.1 < I.1,
    ((assign ⟨c.1, hu⟩).val, (assign ⟨c.2.1, hv⟩).val) ∈ c.2.2

open Classical in
/-- **Value of a 2CSP instance under an assignment.** Let $I = (n, \Sigma, C)$ be a 2CSP
instance and $\sigma$ an assignment of a label less than $\Sigma$ to each variable less than $n$.
The value of $I$ under $\sigma$ is the rational number $1$ if $C$ is empty, and otherwise the
number of entries of the list $C$ that are constraints satisfied by $\sigma$, divided by the
length of $C$. -/
noncomputable def cspVal (I : CSPInstance) (assign : Fin I.1 → Fin I.2.1) : ℚ :=
  if I.2.2 = [] then 1
  else ((I.2.2.filter (fun c => decide (cspConstraintSat I assign c))).length : ℚ) /
    (I.2.2.length : ℚ)

end MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification
