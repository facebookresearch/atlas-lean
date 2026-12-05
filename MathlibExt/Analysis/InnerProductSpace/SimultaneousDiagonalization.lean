/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`AxQM/ToMathlib/Analysis/InnerProductSpace/JointEigenspace.lean` (Axiomatic-AI/AxQM, branch
`independent`, commit 2ccf167efca86eb5164f1df8cedb72b84626b479):
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Winston Yin, Frank Koppens

The adapted portion is the statement of `commute_iff_exists_orthonormalBasis_forall_apply_eq_smul`
and its docstring, which AxQM states, without proof, as
`LinearMap.IsSymmetric.commute_iff_exists_orthonormalBasis_forall_apply_eq_smul`. Changes made: the
theorem is renamed into this file's namespace; its docstring now names the scalars, gives the
source's own version of the theorem in place of a remark on the complex case and ends with a
`Source:` paragraph; the proof is new. The attribution notices of AxQM's NOTICE file that pertain to
this statement are reproduced in `WantedExt/Sources/AxQM.md`.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# Simultaneous diagonalization of commuting symmetric operators

Two symmetric operators `A` and `B` on a finite-dimensional inner product space over `𝕜 = ℝ` or
`ℂ` commute if and only if some orthonormal basis consists of common eigenvectors of `A` and `B`,
that is, both are diagonal with respect to it: the **simultaneous diagonalization theorem**
(Nielsen and Chuang, *Quantum Computation and Quantum Information*, Theorem 2.2, which states it
for Hermitian operators).

If symmetric `A` and `B` on a finite-dimensional space commute, the space is the orthogonal
internal direct sum of the joint eigenspaces `eigenspace A μ ⊓ eigenspace B ν`
(`LinearMap.IsSymmetric.directSum_isInternal_of_commute`), of which finitely many are nonzero, and
an orthonormal basis subordinate to the nonzero ones
(`DirectSum.IsInternal.subordinateOrthonormalBasis`) consists of common eigenvectors. Conversely,
two linear operators diagonal with respect to a common basis commute on each of its vectors, as
scalars commute, hence everywhere; this direction needs neither symmetry nor orthonormality.

## Main results

* `commute_iff_exists_orthonormalBasis_forall_apply_eq_smul`: the simultaneous diagonalization
  theorem.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.SimultaneousDiagonalization

open Module.End

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {A B : E →ₗ[𝕜] E}

/-- **Simultaneous diagonalization theorem** (Nielsen & Chuang, *Quantum Computation and Quantum
Information*, Theorem 2.2). Two symmetric operators `A` and `B` on a finite-dimensional inner
product space over `𝕜 = ℝ` or `ℂ` commute if and only if there is an orthonormal basis of common
eigenvectors — an orthonormal basis with respect to which both `A` and `B` are diagonal.

Nielsen and Chuang state the theorem for Hermitian operators `A` and `B` on a finite-dimensional
complex inner product space, which are the symmetric operators for `𝕜 = ℂ`: `[A, B] = 0` if and
only if there is an orthonormal basis with respect to which both `A` and `B` are diagonal.

Source: M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
University Press, 2000, Theorem 2.2; formalized by Axiomatic AI as
`LinearMap.IsSymmetric.commute_iff_exists_orthonormalBasis_forall_apply_eq_smul` in
`AxQM/ToMathlib/Analysis/InnerProductSpace/JointEigenspace.lean` (Axiomatic-AI/AxQM, branch
`independent`, 2ccf167; difficulty band small).
-/
theorem commute_iff_exists_orthonormalBasis_forall_apply_eq_smul
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    Commute A B ↔ ∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E,
      (∀ i, ∃ μ : 𝕜, A (b i) = μ • b i) ∧ ∀ i, ∃ ν : 𝕜, B (b i) = ν • b i := by
  classical
  constructor
  · intro hAB
    -- The joint eigenspaces, indexed as in Mathlib: `p.2` is the eigenvalue of `A`, `p.1` that
    -- of `B`. Only finitely many are nonzero, and those still form an orthogonal internal direct
    -- sum, so an orthonormal basis subordinate to them exists.
    let V : 𝕜 × 𝕜 → Submodule 𝕜 E := fun p => eigenspace A p.2 ⊓ eigenspace B p.1
    have hint : DirectSum.IsInternal V := hA.directSum_isInternal_of_commute hB hAB
    let +nondep : Fintype {p // V p ≠ ⊥} :=
      hint.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
    have hint' := DirectSum.isInternal_ne_bot_iff.mpr hint
    have horth' := (hA.orthogonalFamily_eigenspace_inf_eigenspace hB).comp
      (Subtype.val_injective (p := fun p => V p ≠ ⊥))
    have hmem (i : Fin (Module.finrank 𝕜 E)) :=
      Submodule.mem_inf.mp (hint'.subordinateOrthonormalBasis_subordinate rfl i horth')
    exact ⟨hint'.subordinateOrthonormalBasis rfl horth',
      fun i => ⟨_, mem_eigenspace_iff.mp (hmem i).1⟩,
      fun i => ⟨_, mem_eigenspace_iff.mp (hmem i).2⟩⟩
  · rintro ⟨b, hAb, hBb⟩
    refine b.toBasis.ext fun i => ?_
    obtain ⟨μ, hμ⟩ := hAb i
    obtain ⟨ν, hν⟩ := hBb i
    rw [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, mul_apply_eq_comp, hν, map_smul, hμ,
      map_smul, hν, smul_comm]

end MathlibExt.Analysis.InnerProductSpace.SimultaneousDiagonalization
