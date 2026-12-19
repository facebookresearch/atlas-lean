/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialComplex.FixedFaceTrace
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-! # Inversions of an edge and rotation of a filled or hollow triangle -/

noncomputable section
open Finset Equiv Equiv.Perm Function Convexity PreAbstractSimplicialComplex
namespace FixedOrbitTest

private lemma transitive_cycle (n : ℕ) (i j : Fin (n + 2)) : (finRotate (n + 2)).SameCycle i j :=
  isCycle_finRotate.sameCycle (by simp) (by simp)

-- Neither vertex is fixed, but the midpoint is, and there are no other fixed points.
example (w : StdSimplex ℝ (Fin 2)) :
    ((∀ i : Fin 2, finRotate 2 i ≠ i) ∧ (w.map (finRotate 2) = w ↔ w.weights 0 = 1 / 2)) := by
  refine ⟨fun _ => by simp, ?_⟩
  rw [((⊤ : PreAbstractSimplicialComplex (Fin 2)).fixed_of_transitive
    (finRotate 2) (transitive_cycle 0) w).1]
  constructor
  · rintro rfl; norm_num [StdSimplex.weights_barycenter_apply]
  · intro h; ext i; have hsum := w.total_fin_two
    fin_cases i <;> norm_num [StdSimplex.weights_barycenter_apply] <;> linarith

-- The invariant edge contributes -1, not +1, as a diagonal entry on oriented one-chains.
example : let K : PreAbstractSimplicialComplex (Fin 2) := ⊤
    let s : {s : K.faces // s.val.card = 2} :=
      ⟨⟨Finset.univ, Finset.univ_nonempty⟩, by simp⟩
    orientedFaceMatrix K (finRotate 2) 2 s s = -1 := by
  intro K s
  have h : s.val.val.map (finRotate 2).toEmbedding = s.val.val := by
    change Finset.univ.map _ = Finset.univ; simp
  rw [orientedFaceMatrix_self K _ 2 s h]
  have eq := sign_subtypePerm (finRotate 2) (mem_perm_invariantFace _ h)
    (fun (v : Fin 2) _ => (show v ∈ s.val.val from mem_univ _))
  exact (congrArg (fun z : ℤˣ => (z : ℤ)) eq).trans (by norm_num)

private def boundary : PreAbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ s ≠ univ}
  isRelLowerSet_faces := fun _ h => ⟨h.1, fun _ hsub hne => ⟨hne, fun eq =>
    h.2 (Finset.Subset.antisymm (Finset.subset_univ _) (eq ▸ hsub))⟩⟩

-- Removing only the two-dimensional face destroys the barycentric fixed point. This
-- is not a failure of invariance: the same rotation acts on both complexes.
example : let p := finRotate 3
    let w : StdSimplex ℝ (Fin 3) := StdSimplex.barycenter
    w.map p = w ∧ w ∉ boundary.barycentricCarrier ∧
      ∀ z ∈ boundary.barycentricCarrier, z.map p ≠ z := by
  intro p w
  have h := fixed_of_transitive boundary p (transitive_cycle 1)
  have hn : Finset.univ ∉ boundary := fun h => h.2 rfl
  have hb := mt (h w).2.mp hn
  refine ⟨(h w).1.mpr rfl, hb,?_⟩
  intro z hz he; exact hb ((h z).1.mp he ▸ hz)

-- The inverse fixed-locus chart retains the entire mass of a singleton orbit.
example (p : Perm (Fin 3)) (h : ∀ s : Finset (Fin 3),
      s.map p.toEmbedding ∈ (⊤ : PreAbstractSimplicialComplex (Fin 3)) ↔ s ∈ (⊤ :
        PreAbstractSimplicialComplex (Fin 3))) (i : Fin 3) (hi : p i = i)
    (y : ((⊤ : PreAbstractSimplicialComplex (Fin 3)).orbitComplex p).barycentricCarrier) :
    ((((⊤ : PreAbstractSimplicialComplex (Fin 3)).fixedRealization p h).symm y).val.val).weights i =
      y.val.weights (Quotient.mk (SameCycle.setoid p) i) := by
  classical
  rw [fixedRealization_symm_weight]
  have card_one [DecidablePred (p.SameCycle i)] : (univ.filter (p.SameCycle i)).card = 1 := by
    have e : univ.filter (p.SameCycle i) = {i} := by
      ext j; simpa using (show p.SameCycle i j ↔ j = i from
        ⟨fun a => (a.eq_of_left hi).symm, fun a => a.symm.sameCycle p⟩)
    rw [e, card_singleton]
  simp only [card_one, Nat.cast_one, div_one]

-- Use the discrete-fixed-locus corollary on the transposed edge itself.
open Classical in
example : let K : PreAbstractSimplicialComplex (Fin 2) := ⊤
    ∑ k ∈ range 3, (-1 : ℤ) ^ (k - 1) * (orientedFaceMatrix K (finRotate 2) k).trace = 1 := by
  classical
  intro K
  let p := finRotate 2
  have hp (s : Finset (Fin 2)) : s.map p.toEmbedding ∈ K ↔ s ∈ K := Finset.map_nonempty
  let b : StdSimplex ℝ (Fin 2) := StdSimplex.barycenter
  let t : K.barycentricCarrier := ⟨b,(mem_barycentricCarrier ..).mpr b.support_weights_nonempty⟩
  have isb (x : Function.fixedPoints (K.permutePoints p hp)) : x.val.val = b :=
    ((K.fixed_of_transitive p (transitive_cycle 0) x.val.val).1).mp
      ((K.permutePoints_val p hp x.val).symm.trans (congrArg Subtype.val x.2))
  have : Subsingleton (Function.fixedPoints (K.permutePoints p hp)) :=
    ⟨fun x y => Subtype.ext (Subtype.ext ((isb x).trans (isb y).symm))⟩
  have : Nonempty (Function.fixedPoints (K.permutePoints p hp)) := by
    refine ⟨⟨t, Subtype.ext ?_⟩⟩; rw [permutePoints_val]
    exact ((K.fixed_of_transitive p (transitive_cycle 0) b).1).mpr rfl
  simpa [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩] using
    (K.trace_eq_card_of_discrete p hp).2

end FixedOrbitTest
