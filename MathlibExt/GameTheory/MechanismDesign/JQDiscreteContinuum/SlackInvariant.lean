/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.PotentialLaw

/-! # The (C2) slack through one step of SUBROUTINE

Main Lemma 2 of Jin, Lu, Qi, Tang and Xiao (arXiv:1811.00763) carries the slack
`R(γ) + Ψ(p) ≤ R(p) - δ*` for `p ∈ (1, u]` (inequality (33)) through each iteration. In the
`k`-th process the instance is the hybrid `Cont(γ_k) ∪ {F̄_i}_{i<k} ∪ {F_i}_{i≥k}` with
`R(γ_k) = R(γ) + ∑_{i<k} ∆_i`. Here the potentials are numbers at one fixed price `p`.

* `slack_hybrid`: if each processed buyer's potential at `p` dropped by its share
  (`Ψ̄_i(p) = Ψ_i(p) - ∆_i`, true for `p ∈ (0, ū]`), the hybrid has the slack, and so does buyer
  `k` alone: `R(γ_k) + Ψ_k(p) ≤ R(p) - δ*` (the slack used by Lemma 22).
* `slack_next`: after the whole iteration, `R(γ̄) + Ψ̄(p) = R(γ) + Ψ(p)`, so (33) holds on
  `(1, ū]` for the next iteration.

Above `ū` the hypothesis `Ψ̄_i(p) = Ψ_i(p) - ∆_i` fails (there `Ψ̄_i(p) = 0 ≥ Ψ_i(p) - ∆_i`), and so
can the per-buyer slack (test `JQDiscreteContinuumJump`); this is why Lemma 21.2 is applied only at
prices `p ≤ ū` (`JumpBuyer`).
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

variable {ι : Type*}

/-- For disjoint finite sets `A, B`, `k ∈ B`, reals `Ψ i, Ψb i, d i`, and `Rγ, Rγk, Rp, δ`: if
`Ψb i = Ψ i - d i` and `0 ≤ Ψb i` on `A`, `0 ≤ Ψ i` on `B`, `Rγk = Rγ + ∑ i ∈ A, d i`, and `Rγ +
∑ i ∈ A ∪ B, Ψ i ≤ Rp - δ`, then `Rγk + ∑ i ∈ A, Ψb i + ∑ i ∈ B, Ψ i ≤ Rp - δ` and `Rγk + Ψ k ≤
Rp - δ`. -/
theorem slack_hybrid [DecidableEq ι] {A B : Finset ι} {k : ι} (hk : k ∈ B) (hAB : Disjoint A B)
    {Ψ Ψb d : ι → ℝ} {Rγ Rγk Rp δ : ℝ}
    (hdim : ∀ i ∈ A, Ψb i = Ψ i - d i) (hΨb0 : ∀ i ∈ A, 0 ≤ Ψb i)
    (hΨ0 : ∀ i ∈ B, 0 ≤ Ψ i) (hRk : Rγk = Rγ + ∑ i ∈ A, d i)
    (hold : Rγ + ∑ i ∈ A ∪ B, Ψ i ≤ Rp - δ) :
    Rγk + ∑ i ∈ A, Ψb i + ∑ i ∈ B, Ψ i ≤ Rp - δ ∧ Rγk + Ψ k ≤ Rp - δ := by
  have hU : ∑ i ∈ A ∪ B, Ψ i = ∑ i ∈ A, Ψ i + ∑ i ∈ B, Ψ i := Finset.sum_union hAB
  have hAb : ∑ i ∈ A, Ψb i = ∑ i ∈ A, Ψ i - ∑ i ∈ A, d i := by
    rw [Finset.sum_congr rfl hdim, Finset.sum_sub_distrib]
  have h1 : Rγk + ∑ i ∈ A, Ψb i + ∑ i ∈ B, Ψ i ≤ Rp - δ := by
    rw [hAb, hRk]; linarith
  refine ⟨h1, ?_⟩
  have hk' : Ψ k ≤ ∑ i ∈ B, Ψ i := Finset.single_le_sum hΨ0 hk
  have hA0 : 0 ≤ ∑ i ∈ A, Ψb i := Finset.sum_nonneg hΨb0
  linarith

/-- For a finite set `s`, reals `Ψ i`, `Ψb i`, `d i` (`i ∈ s`) and reals `D`, `Rγ`, `Rγ'`, `Rp`,
`δ`: if `Ψb i = Ψ i - d i` for every `i ∈ s`, `∑ i ∈ s, d i = D`, `Rγ' = Rγ + D` and `Rγ + ∑ i ∈
s, Ψ i ≤ Rp - δ`, then `Rγ' + ∑ i ∈ s, Ψb i ≤ Rp - δ`. -/
theorem slack_next {s : Finset ι} {Ψ Ψb d : ι → ℝ} {D Rγ Rγ' Rp δ : ℝ}
    (hdim : ∀ i ∈ s, Ψb i = Ψ i - d i) (hd : ∑ i ∈ s, d i = D) (hR : Rγ' = Rγ + D)
    (hold : Rγ + ∑ i ∈ s, Ψ i ≤ Rp - δ) : Rγ' + ∑ i ∈ s, Ψb i ≤ Rp - δ := by
  rw [Finset.sum_congr rfl hdim, Finset.sum_sub_distrib, hd, hR]
  linarith

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
