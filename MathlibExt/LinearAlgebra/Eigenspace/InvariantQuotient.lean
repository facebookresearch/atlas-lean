/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Diagonalizability descends to invariant quotients

The images of an eigenbasis span the quotient. They may vanish or be dependent, but a basis
selected from the spanning set retains the eigenvector equations.

## Main results

* `Module.End.exists_eigenbasis_mapQ`: the operator induced on an invariant quotient admits an
  eigenbasis whenever the original operator has a finite eigenbasis.
-/

public section

namespace Module.End

/-- **An eigenbasis for an invariant quotient.** Let $T$ be an endomorphism of a vector space
$V$ over a field $K$, with a finite basis consisting of eigenvectors of $T$. If $U$ is a
$T$-invariant subspace, the induced operator on $V/U$ has a basis of eigenvectors.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5D, Exercise 18, p. 173](https://linear.axler.net/LADR4e.pdf#page=187), for real or complex
vector spaces, using the eigenbasis characterization in
[5.55(a)–(b), p. 165](https://linear.axler.net/LADR4e.pdf#page=179). The extension to arbitrary
fields is derived here. -/
theorem exists_eigenbasis_mapQ {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite ι]
    (T : End K V) (U : Submodule K V) (hU : U ≤ U.comap T) (b : Basis ι K V) (μ : ι → K)
    (hb : ∀ i, T.HasEigenvector (μ i) (b i)) :
    ∃ (c : Basis (Fin (finrank K (V ⧸ U))) K (V ⧸ U)) (ν : Fin (finrank K (V ⧸ U)) → K),
      ∀ j, HasEigenvector (U.mapQ U T hU) (ν j) (c j) := by
  classical
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hs : ⊤ ≤ Submodule.span K (U.mkQ '' Set.range b) := by
    rw [← Submodule.map_span, b.span_eq, Submodule.map_top, U.range_mkQ]
  let c := Basis.ofSpan hs
  let e := c.indexEquiv (finBasis K (V ⧸ U))
  let d := c.reindex e
  have hd (j) : ∃ a : K, HasEigenvector (U.mapQ U T hU) a (d j) := by
    have hj : d j ∈ U.mkQ '' Set.range b :=
      Basis.ofSpan_subset hs ⟨e.symm j, (Basis.reindex_apply c e j).symm⟩
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hj
    refine ⟨μ i, mem_eigenspace_iff.mpr ?_, d.ne_zero j⟩
    rw [← hi]
    change U.mkQ (T (b i)) = μ i • U.mkQ (b i)
    rw [(hb i).apply_eq_smul, map_smul]
  choose ν hν using hd
  exact ⟨d, ν, hν⟩

end Module.End
