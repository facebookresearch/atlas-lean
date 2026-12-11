/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import MathlibExt.AlgebraicTopology.SimplicialSet.StdSimplexContraction

/-!
# Simplicial homology of the standard simplex

## References

* Allen Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1,
  Proposition 2.8, p. 110, and Corollary 2.11, p. 111. Page numbers refer to that edition.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicTopology
open scoped Simplicial

namespace SSet.stdSimplex

universe u v w

instance connected (n : ℕ) : (Δ[n] : SSet.{u}).IsConnected := by
  let v : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (Fin.last n)
  have h (x : (Δ[n] : SSet.{u}) _⦋0⦌) : π₀.mk x = π₀.mk v := by
    apply π₀.sound
    refine ⟨stdSimplex.edge n (stdSimplex.obj₀Equiv x) (Fin.last n) (Fin.le_last _), ?_, ?_⟩ <;>
      apply stdSimplex.obj₀Equiv.injective <;> rfl
  refine (isConnected_iff _).2 ⟨⟨fun a b => ?_⟩, ⟨v⟩⟩
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := π₀.mk_surjective b
  exact (h x).trans (h y).symm

/-- **The positive simplicial homology of the standard simplex vanishes.** For every $n$
all positive homology objects of the standard simplicial $n$-simplex vanish, with any
coefficient object in a preadditive category with coproducts and homology.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Proposition 2.8, p. 110, and Corollary 2.11, p. 111, for singular
homology of a point and homotopy invariance. The coefficient-object statement for the
standard simplicial set is derived here. -/
theorem isZero_homology_succ {C : Type w} [Category.{v} C] [Preadditive C] [HasCoproducts.{u} C]
    [CategoryWithHomology C] (R : C) (n k : ℕ) : IsZero ((Δ[n] : SSet.{u}).homology R (k + 1)) := by
  let v : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (Fin.last n)
  let a : (Δ[n] : SSet.{u}) ⟶ Δ[0] := SSet.const (objEquiv.symm (𝟙 ⦋0⦌))
  let b : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const v
  have hz := (Δ[0] : SSet.{u}).isZero_homology_of_hasDimensionLT R (k + 1) 1 (by omega)
  rw [IsZero.iff_id_eq_zero, ← SSet.homologyMap_id]
  rw [(stdSimplex.homotopyIdConstLast n).congr_homologyMap R (k + 1),
    show SSet.const (X := (Δ[n] : SSet.{u})) v = a ≫ b from (SSet.comp_const a v).symm,
    SSet.homologyMap_comp, hz.eq_zero_of_tgt (SSet.homologyMap a R _), zero_comp]

end SSet.stdSimplex
