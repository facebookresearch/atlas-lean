/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.RightSlant.Insertion
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Tactic

/-!
# Slanting cocycle representatives by cycle representatives
-/

@[expose] public noncomputable section
open CategoryTheory HomologicalComplex
open scoped MonoidalCategory TensorProduct
namespace ChainComplex.RightSlant
universe u
variable {R : Type u} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ)

private def sliceMap (i j : ℕ) : (cochains (tensorObj K L)).X (i + j) ⊗ L.X j ⟶ (cochains K).X i :=
  ModuleCat.MonoidalCategory.tensorLift (fun b y => slice K L i j _ rfl b y)
    (by intro f g y; apply ModuleCat.hom_ext; ext x; rfl)
    (by intro r f y; apply ModuleCat.hom_ext; ext x; rfl)
    (by intro b y z; apply ModuleCat.hom_ext; ext x
        change b.hom (cell K L i j _ rfl x (y + z)) = _
        rw [cell, TensorProduct.tmul_add, map_add, map_add]; rfl)
    (by intro r b y; apply ModuleCat.hom_ext; ext x
        change b.hom (cell K L i j _ rfl x (r • y)) = _
        rw [cell, TensorProduct.tmul_smul, map_smul, map_smul]; rfl)

private def cycleInputs (i j : ℕ) : (cochains (tensorObj K L)).cycles (i + j) ⊗ L.cycles j ⟶
    (cochains K).X i :=
  ((cochains _).iCycles (i + j) ⊗ₘ L.iCycles j) ≫ sliceMap K L i j

private lemma closed (i j : ℕ) : cycleInputs K L i j ≫ (cochains K).d i (i + 1) = 0 := by
  apply ModuleCat.MonoidalCategory.tensor_ext; intro b y
  apply ModuleCat.hom_ext; ext x
  let f : (tensorObj K L).X (i + j) ⟶ ModuleCat.of R R := (cochains _).iCycles _ b
  change f (cell K L i j _ rfl (K.d (i + 1) i x) (L.iCycles j y)) = 0
  rw [← cell_d_cycle K L i j _ rfl]; exact cocycle_kills _ b _

/-- **Slanting a product cocycle by a right-factor cycle gives a cocycle.**
If $b$ is closed in degree $i+j$ and $y$ is a cycle in degree $j$, then $x\mapsto b(x\otimes y)$
is closed in degree $i$. This gives a bilinear pairing of cycle modules, including $i=0$ or
$j=0$, without any freeness assumption on the terms.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 5, printed p. 280. This is the cocycle part of the cellular calculation in the
tensor-complex formulation. -/
@[no_expose] def cocycleSlice (i j : ℕ) :
    (cochains (tensorObj K L)).cycles (i + j) ⊗ L.cycles j ⟶ (cochains K).cycles i :=
  (cochains K).liftCycles (cycleInputs K L i j) (i + 1) (by simp) (closed K L i j)

lemma cocycleSlice_read (i j : ℕ) (b : (cochains (tensorObj K L)).cycles (i + j))
    (y : L.cycles j) : (cochains K).iCycles i (cocycleSlice K L i j (b ⊗ₜ[R] y)) =
      slice K L i j _ rfl ((cochains _).iCycles _ b) (L.iCycles j y) :=
  ConcreteCategory.congr_hom ((cochains K).liftCycles_i (cycleInputs K L i j) (i + 1) (by simp)
    (closed K L i j)) (b ⊗ₜ[R] y)

private lemma class_zero {T : CochainComplex (ModuleCat.{u} R) ℕ} {i n : ℕ} (z : T.cycles i)
    (v : T.X n) (h : T.iCycles i z = T.d n i v) : T.homologyπ i z = 0 := by
  have e : z = T.toCycles n i v := (ModuleCat.mono_iff_injective (T.iCycles i)).mp inferInstance <|
    h.trans (ConcreteCategory.congr_hom (T.toCycles_i n i) v).symm
  rw [e]; exact ConcreteCategory.congr_hom (T.toCycles_comp_homologyπ n i) v

private lemma slice_coboundary (i j n : ℕ) (h : i + j = n) (b : (cochains (tensorObj K L)).X n)
    (y : L.cycles j) : slice K L (i + 1) j (n + 1) (by omega)
      ((cochains _).d n (n + 1) b) (L.iCycles j y) =
      K.d (i + 1) i ≫ slice K L i j n h b (L.iCycles j y) := by
  apply ModuleCat.hom_ext; ext x
  let f : (tensorObj K L).X n ⟶ ModuleCat.of R R := b
  exact congrArg f (cell_d_cycle K L i j n h x y)

private lemma left_witness (i j m n : ℕ) (hn : i + j = n) (b : (cochains (tensorObj K L)).X m)
    (y : L.cycles j) : ∃ (r : ℕ) (w : (cochains K).X r),
      slice K L i j n hn ((cochains _).d m n b) (L.iCycles j y) =
        ((cochains K).d r i w : K.X i ⟶ ModuleCat.of R R) := by
  by_cases e : m + 1 = n
  · cases e
    cases i with
    | zero =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      refine ⟨0, 0, ?_⟩; rw [map_zero]; apply ModuleCat.hom_ext; ext x
      let f : (tensorObj K L).X m ⟶ ModuleCat.of R R := b
      change f ((tensorObj K L).d (m + 1) m (cell K L 0 (k + 1) _ hn x _)) = 0
      rw [cell_d_zero_left K L k m (by omega)]
      have hy : L.d (k + 1) k (L.iCycles (k + 1) y) = 0 :=
        ConcreteCategory.congr_hom (L.iCycles_d ..) y
      simp [hy, cell]
    | succ k => exact ⟨k, slice K L k j m (by omega) b (L.iCycles j y),
        slice_coboundary K L k j m (by omega) b y⟩
  · refine ⟨i, 0, ?_⟩; rw [(cochains (tensorObj K L)).shape m n e, map_zero]
    apply ModuleCat.hom_ext; ext; rfl

lemma coboundary_left (i j m : ℕ) (b : (cochains (tensorObj K L)).X m)
    (y : L.cycles j) : (cochains K).homologyπ i (cocycleSlice K L i j
      (((cochains _).toCycles m (i + j) b) ⊗ₜ[R] y)) = 0 := by
  obtain ⟨r, w, hw⟩ := left_witness K L i j m _ rfl b y
  apply class_zero _ w
  exact (cocycleSlice_read K L i j _ y).trans <| (congrArg
    (fun a => slice K L i j _ rfl a (L.iCycles j y))
    (ConcreteCategory.congr_hom ((cochains (tensorObj K L)).toCycles_i m (i + j)) b)).trans hw

private lemma change_sign {A : Type*} [AddCommGroup A] (n : ℕ) {u v : A}
    (h : u + (-1 : ℤ) ^ n • v = 0) : v = -((-1 : ℤ) ^ n) • u := by
  have e : (-1 : ℤ) ^ n • v = -u := eq_neg_of_add_eq_zero_right h
  have hh := congrArg ((-1 : ℤ) ^ n • ·) e
  simpa [smul_smul, ← mul_pow] using hh

private lemma right_witness (i j n : ℕ) (hn : i + j = n) (b : (cochains (tensorObj K L)).cycles n)
    (y : L.X (j + 1)) : ∃ (r : ℕ) (w : (cochains K).X r),
      slice K L i j n hn ((cochains _).iCycles n b) (L.d (j + 1) j y) =
        ((cochains K).d r i w : K.X i ⟶ ModuleCat.of R R) := by
  let f : (tensorObj K L).X n ⟶ ModuleCat.of R R := (cochains _).iCycles n b
  cases i with
  | zero =>
    refine ⟨0, 0, ?_⟩; rw [map_zero]; apply ModuleCat.hom_ext; ext x
    change f (cell K L 0 j n hn x (L.d (j + 1) j y)) = 0
    rw [← cell_d_zero_left]; exact cocycle_kills n b _
  | succ k =>
    refine ⟨k, -((-1 : ℤ) ^ (k + 1)) • slice K L k (j + 1) n (by omega) f y, ?_⟩
    apply ModuleCat.hom_ext; ext x
    change f (cell K L (k + 1) j n _ x (L.d (j + 1) j y)) =
      -((-1 : ℤ) ^ (k + 1)) • f (cell K L k (j + 1) n _ (K.d (k + 1) k x) y)
    apply change_sign
    have h := cocycle_kills n b (cell K L (k + 1) (j + 1) (n + 1) (by omega) x y)
    change f ((tensorObj K L).d (n + 1) n _) = 0 at h
    rwa [cell_d_both K L k j n (by omega), map_add, map_zsmul] at h

lemma boundary_right (i j : ℕ) (b : (cochains (tensorObj K L)).cycles (i + j)) (y : L.X (j + 1)) :
    (cochains K).homologyπ i (cocycleSlice K L i j (b ⊗ₜ[R] L.toCycles (j + 1) j y)) = 0 := by
  obtain ⟨r, w, hw⟩ := right_witness K L i j _ rfl b y
  apply class_zero _ w
  exact (cocycleSlice_read K L i j b _).trans <| (congrArg
    (slice K L i j _ rfl ((cochains _).iCycles _ b))
    (ConcreteCategory.congr_hom (L.toCycles_i (j + 1) j) y)).trans hw

end ChainComplex.RightSlant
