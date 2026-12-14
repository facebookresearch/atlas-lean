/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Preadditive.CountablePrefixQuotient
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# A countable difference isomorphism and its opposite orientation

On the original product of copies of `ZMod 6`, the lower-triangular map has
coordinates `(Tx)₀ = x₀` and `(Tx)ₙ₊₁ = xₙ₊₁ - xₙ`. The existing triangular
product construction supplies its inverse. The original impulse at zero is
carried by that inverse to the constant-one vector, with no finite support.

The same maps commute with every finite-prefix comparison and preserve the
actual kernels of those projections. In contrast, the forward difference
`xₙ - xₙ₊₁` kills the original nonzero constant vector. It is not monic and
cannot be an earlier-coordinate triangular isomorphism.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.CountableBackwardDifferenceZModSix

private abbrev R := ZMod 6
private abbrev C := ModuleCat.{0} R
private abbrev Z : C := ModuleCat.of R R
private abbrev X (_ : ℕ) : C := Z
private abbrev P : C := ∏ᶜ X

private abbrev diagonal (n : ℕ) : X n ≅ X n := Iso.refl _

private def earlierEntry : ∀ n, (k : Fin n) → X k.val ⟶ X n
  | 0, k => Fin.elim0 k
  | n + 1, k => if k.val = n then -(𝟙 Z) else 0

private def differenceIso : P ≅ P :=
  Pi.lowerTriangularIso X X diagonal earlierEntry

private abbrev backward : P ⟶ P := differenceIso.hom
private abbrev inverse : P ⟶ P := differenceIso.inv

private def forwardDifference : P ⟶ P :=
  Pi.lift fun n => Pi.π X n - Pi.π X (n + 1)

private def constant : Z ⟶ P := Pi.lift fun _ => 𝟙 Z

private def impulse (j : ℕ) : Z ⟶ P :=
  Pi.lift fun n => if n = j then 𝟙 Z else 0

private abbrev Prefix (N : ℕ) : C := ∏ᶜ (fun k : Fin N => X k.val)
private abbrev prefix (N : ℕ) : P ⟶ Prefix N := Pi.finitePrefixProjection N X

private def finiteIso (N : ℕ) : Prefix N ≅ Prefix N :=
  Pi.lowerTriangularFinitePrefixIso X X diagonal earlierEntry N

private lemma earlierEntry_sum (n : ℕ) :
    (∑ k : Fin (n + 1), Pi.π X k.val ≫ earlierEntry (n + 1) k) = -(Pi.π X n) := by
  classical
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp [earlierEntry]
  · intro k _hk hne
    have hv : k.val ≠ n := by
      intro h
      apply hne
      exact Fin.ext h
    simp [earlierEntry, hv]
  · simp

private lemma backward_zero : backward ≫ Pi.π X 0 = Pi.π X 0 := by
  change Pi.lowerTriangularMap X X diagonal earlierEntry ≫ Pi.π X 0 = Pi.π X 0
  simpa only [diagonal, Iso.refl_hom, Category.comp_id] using
    Pi.lowerTriangularMap_π_zero X X diagonal earlierEntry

private lemma backward_succ (n : ℕ) :
    backward ≫ Pi.π X (n + 1) = Pi.π X (n + 1) - Pi.π X n := by
  simpa only [backward, differenceIso, diagonal, Iso.refl_hom, Category.comp_id,
    earlierEntry_sum, sub_eq_add_neg] using
    Pi.lowerTriangularIso_hom_π X X diagonal earlierEntry (n + 1)

private lemma forwardDifference_π (n : ℕ) :
    forwardDifference ≫ Pi.π X n = Pi.π X n - Pi.π X (n + 1) :=
  Pi.lift_comp_π _ _

private lemma constant_π (n : ℕ) : constant ≫ Pi.π X n = 𝟙 Z :=
  Pi.lift_comp_π _ _

private lemma impulse_π (j n : ℕ) :
    impulse j ≫ Pi.π X n = if n = j then 𝟙 Z else 0 :=
  Pi.lift_comp_π _ _

private lemma constant_backward : constant ≫ backward = impulse 0 := by
  apply Pi.hom_ext
  intro n
  cases n with
  | zero =>
      simp only [Category.assoc, backward_zero, constant_π, impulse_π, ite_true]
  | succ n =>
      simp only [Category.assoc, backward_succ, Preadditive.comp_sub, constant_π,
        impulse_π, Nat.succ_ne_zero, ite_false, sub_self]

private lemma inverse_impulse : impulse 0 ≫ inverse = constant := by
  have h := congrArg (fun f : Z ⟶ P => f ≫ inverse) constant_backward
  simpa only [Category.assoc, backward, inverse, Iso.hom_inv_id, Category.comp_id] using h.symm

private lemma prefix_forward (N : ℕ) :
    prefix N ≫ (finiteIso N).hom = backward ≫ prefix N := by
  simpa only [prefix, Pi.finitePrefixProjection, finiteIso, backward, differenceIso] using
    Pi.lowerTriangularFinitePrefixIso_hom_comm X X diagonal earlierEntry N

private lemma prefix_inverse (N : ℕ) :
    prefix N ≫ (finiteIso N).inv = inverse ≫ prefix N := by
  simpa only [prefix, Pi.finitePrefixProjection, finiteIso, inverse, differenceIso] using
    Pi.lowerTriangularFinitePrefixIso_inv_comm X X diagonal earlierEntry N

private lemma finite_inverse_impulse (N : ℕ) :
    impulse 0 ≫ prefix N ≫ (finiteIso N).inv = constant ≫ prefix N := by
  calc
    _ = (impulse 0 ≫ inverse) ≫ prefix N := by
      rw [prefix_inverse, ← Category.assoc]
    _ = _ := congrArg (fun f : Z ⟶ P => f ≫ prefix N) inverse_impulse

private def tailIso (N : ℕ) : kernel (prefix N) ≅ kernel (prefix N) :=
  kernel.mapIso (prefix N) (prefix N) differenceIso (finiteIso N) (prefix_forward N)

private lemma tail_forward_inclusion (N : ℕ) :
    (tailIso N).hom ≫ kernel.ι (prefix N) = kernel.ι (prefix N) ≫ backward := by
  change kernel.map (prefix N) (prefix N) backward (finiteIso N).hom
    (prefix_forward N) ≫ kernel.ι (prefix N) = _
  exact kernel.lift_ι _ _ _

private lemma tail_inverse_inclusion (N : ℕ) :
    (tailIso N).inv ≫ kernel.ι (prefix N) = kernel.ι (prefix N) ≫ inverse := by
  dsimp only [tailIso, kernel.mapIso]
  exact kernel.lift_ι _ _ _

private lemma impulse_prefix (N : ℕ) : impulse N ≫ prefix N = 0 := by
  apply Pi.hom_ext
  intro k
  simp [Category.assoc, prefix, Pi.finitePrefixProjection, Pi.map'_comp_π,
    impulse_π, Nat.ne_of_lt k.isLt]

private def tailImpulse (N : ℕ) : Z ⟶ kernel (prefix N) :=
  kernel.lift (prefix N) (impulse N) (impulse_prefix N)

private lemma tailImpulse_inclusion (N : ℕ) :
    tailImpulse N ≫ kernel.ι (prefix N) = impulse N :=
  kernel.lift_ι _ _ _

private lemma constant_read (n : ℕ) :
    (Pi.π X n).hom (constant.hom (1 : R)) = 1 := by
  have h := congrArg (fun f : Z ⟶ Z => f.hom (1 : R)) (constant_π n)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] using h

private lemma constant_point_ne_zero : constant.hom (1 : R) ≠ 0 := by
  intro h
  have hc := congrArg (fun x : P => (Pi.π X 0).hom x) h
  have hz : (1 : R) = 0 := by simpa only [constant_read, map_zero] using hc
  exact (by decide : (1 : R) ≠ 0) hz

private lemma impulse_ne_zero (j : ℕ) : impulse j ≠ 0 := by
  intro h
  have hc := congrArg (fun f : Z ⟶ P => (f ≫ Pi.π X j).hom (1 : R)) h
  have hz : (1 : R) = 0 := by
    simpa only [impulse_π, if_pos rfl, zero_comp, ModuleCat.hom_id, LinearMap.id_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] using hc
  exact (by decide : (1 : R) ≠ 0) hz

private lemma constant_ne_zero : constant ≠ 0 := by
  intro h
  have hc := congrArg (fun f : Z ⟶ P => f.hom (1 : R)) h
  have hz : constant.hom (1 : R) = 0 := by
    simpa only [ModuleCat.hom_zero, LinearMap.zero_apply] using hc
  exact constant_point_ne_zero hz

private lemma inverse_impulse_point :
    inverse.hom ((impulse 0).hom (1 : R)) = constant.hom (1 : R) := by
  have h := congrArg (fun f : Z ⟶ P => f.hom (1 : R)) inverse_impulse
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h

private lemma inverse_impulse_read (n : ℕ) :
    ((impulse 0 ≫ inverse) ≫ Pi.π X n).hom (1 : R) = 1 := by
  simp only [inverse_impulse, constant_π, ModuleCat.hom_id, LinearMap.id_apply]

private lemma inverse_impulse_unbounded (N : ℕ) :
    ∃ n, N ≤ n ∧ ((impulse 0 ≫ inverse) ≫ Pi.π X n).hom (1 : R) ≠ 0 :=
  ⟨N, le_rfl, by simpa only [inverse_impulse_read] using (by decide : (1 : R) ≠ 0)⟩

private lemma finite_inverse_impulse_read (N : ℕ) (k : Fin N) :
    ((impulse 0 ≫ prefix N ≫ (finiteIso N).inv) ≫
      Pi.π (fun j : Fin N => X j.val) k).hom (1 : R) = 1 := by
  have h := congrArg
    (fun f : Z ⟶ Prefix N => (f ≫ Pi.π (fun j : Fin N => X j.val) k).hom (1 : R))
    (finite_inverse_impulse N)
  simpa only [Category.assoc, prefix, Pi.finitePrefixProjection, Pi.map'_comp_π,
    Category.comp_id, constant_π, ModuleCat.hom_id, LinearMap.id_apply] using h

private lemma tailImpulse_ne_zero (N : ℕ) : tailImpulse N ≠ 0 := by
  intro h
  have hz : impulse N = 0 := by
    calc
      _ = tailImpulse N ≫ kernel.ι (prefix N) := (tailImpulse_inclusion N).symm
      _ = 0 := by rw [h, zero_comp]
  exact impulse_ne_zero N hz

private lemma inverse_tailImpulse_ne_zero (N : ℕ) : tailImpulse N ≫ (tailIso N).inv ≠ 0 := by
  intro h
  have hc := congrArg (fun f : Z ⟶ kernel (prefix N) => f ≫ (tailIso N).hom) h
  have hz : tailImpulse N = 0 := by
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, zero_comp] using hc
  exact tailImpulse_ne_zero N hz

private lemma constant_forwardDifference : constant ≫ forwardDifference = 0 := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, forwardDifference_π, Preadditive.comp_sub, constant_π,
    sub_self, zero_comp]

private lemma forwardDifference_constant_point :
    forwardDifference.hom (constant.hom (1 : R)) = 0 := by
  have h := congrArg (fun f : Z ⟶ P => f.hom (1 : R)) constant_forwardDifference
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] using h

private lemma forwardDifference_not_mono : ¬ Mono forwardDifference := by
  intro h
  letI : Mono forwardDifference := h
  have hz : constant = 0 :=
    (cancel_mono forwardDifference).1 (by
      simp only [constant_forwardDifference, zero_comp])
  exact constant_ne_zero hz

private lemma forwardDifference_ne_lowerTriangularMap
    (d : ∀ n, X n ≅ X n) (a : ∀ n, (k : Fin n) → X k.val ⟶ X n) :
    forwardDifference ≠ Pi.lowerTriangularMap X X d a := by
  intro h
  haveI : IsIso forwardDifference := by
    rw [h]
    change IsIso (Pi.lowerTriangularIso X X d a).hom
    infer_instance
  exact forwardDifference_not_mono (by infer_instance)

example : backward ≫ Pi.π X 0 = Pi.π X 0 := backward_zero
example (n : ℕ) : backward ≫ Pi.π X (n + 1) = Pi.π X (n + 1) - Pi.π X n :=
  backward_succ n
example : impulse 0 ≫ inverse = constant := inverse_impulse
example : inverse.hom ((impulse 0).hom (1 : R)) = constant.hom (1 : R) :=
  inverse_impulse_point
example (n : ℕ) : ((impulse 0 ≫ inverse) ≫ Pi.π X n).hom (1 : R) = 1 :=
  inverse_impulse_read n
example (N : ℕ) : ∃ n, N ≤ n ∧ ((impulse 0 ≫ inverse) ≫ Pi.π X n).hom (1 : R) ≠ 0 :=
  inverse_impulse_unbounded N
example (N : ℕ) : prefix N ≫ (finiteIso N).hom = backward ≫ prefix N := prefix_forward N
example (N : ℕ) : prefix N ≫ (finiteIso N).inv = inverse ≫ prefix N := prefix_inverse N
example : ((impulse 0 ≫ prefix 3 ≫ (finiteIso 3).inv) ≫
    Pi.π (fun j : Fin 3 => X j.val) ⟨2, by decide⟩).hom (1 : R) = 1 :=
  finite_inverse_impulse_read 3 ⟨2, by decide⟩
example (N : ℕ) : (tailIso N).hom ≫ kernel.ι (prefix N) =
    kernel.ι (prefix N) ≫ backward := tail_forward_inclusion N
example (N : ℕ) : (tailIso N).inv ≫ kernel.ι (prefix N) =
    kernel.ι (prefix N) ≫ inverse := tail_inverse_inclusion N
example (N : ℕ) : tailImpulse N ≠ 0 := tailImpulse_ne_zero N
example (N : ℕ) : tailImpulse N ≫ (tailIso N).inv ≠ 0 := inverse_tailImpulse_ne_zero N
example : constant.hom (1 : R) ≠ 0 := constant_point_ne_zero
example : forwardDifference.hom (constant.hom (1 : R)) = 0 :=
  forwardDifference_constant_point
example : ¬ Mono forwardDifference := forwardDifference_not_mono
example (d : ∀ n, X n ≅ X n) (a : ∀ n, (k : Fin n) → X k.val ⟶ X n) :
    forwardDifference ≠ Pi.lowerTriangularMap X X d a :=
  forwardDifference_ne_lowerTriangularMap d a

end MathlibExtTest.CountableBackwardDifferenceZModSix
