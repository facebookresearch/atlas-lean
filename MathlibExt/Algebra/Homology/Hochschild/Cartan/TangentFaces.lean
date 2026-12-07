/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.HigherHomotopy
public import MathlibExt.LinearAlgebra.SignedFaceNorm

/-!
# The first-order signed faces of a derivation

The ordinary faces and rotations are the existing regular Hochschild
operators. Their first-order extension differentiates only the last
face and differentiates the coefficient after rotation. The interior
face equations preserve the coefficient head. The last equation is the
actual first-face Leibniz law.

The generic finite signed-face norm theorem then applies to these actual
linear maps. No Cartan or norm-transfer identity is inserted as input.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open MathlibExt.LinearAlgebra

universe u v

namespace ModuleCat.Algebra.Hochschild.Cartan.TangentFaces

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]

local notation "W" => NonUnital.chainLevel k A A

/-- The native signed cyclic rotation as a linear endomorphism. -/
abbrev cycle (n : ℕ) : Module.End k (W n) := (NonUnital.cyclicMap k A n).hom

/-- The actual coefficient derivative as a linear endomorphism. -/
abbrev head (D : Derivation k A A) (n : ℕ) : Module.End k (W n) :=
  (headDerivative k A D n).hom

/-- The actual ordinary Hochschild face. -/
abbrev face (n : ℕ) (i : Fin (n + 2)) : W (n + 1) →ₗ[k] W n :=
  (NonUnital.regularFace k A n i).hom

/-- The first-order rotation differentiates the new coefficient head. -/
def cycleDot (D : Derivation k A A) (n : ℕ) : Module.End k (W n) :=
  (head k A D n).comp (cycle k A n)

/-- The first-order last face is the actual last-factor derivative. -/
def lastDot (D : Derivation k A A) (n : ℕ) : W (n + 1) →ₗ[k] W n :=
  (-1 : k) ^ (n + 1) • ((face k A n 0).comp (cycleDot k A D (n + 1)))

/-- Every other native face has zero first-order component. -/
def faceDot (D : Derivation k A A) (n : ℕ) (i : Fin (n + 2)) :
    W (n + 1) →ₗ[k] W n :=
  if i = Fin.last (n + 1) then lastDot k A D n else 0

private theorem sign_square (n : ℕ) : (-1 : k) ^ n * (-1 : k) ^ n = 1 := by
  rw [← pow_add, show n + n = 2 * n by omega, pow_mul]
  simp

/-- The canonical first cyclic face equation uses the same ground-ring sign. -/
theorem first_cycle (n : ℕ) :
    (face k A n 0).comp (cycle k A (n + 1)) =
      (-1 : k) ^ (n + 1) • face k A n (Fin.last (n + 1)) := by
  have h := congrArg ModuleCat.Hom.hom (NonUnital.regularFace_zero_cyclicMap k A n)
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_smul,
    ← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one] using h

/-- The canonical successor cyclic face equation is retained as a linear-map identity. -/
theorem successor_cycle (n : ℕ) (i : Fin (n + 1)) :
    (face k A n i.succ).comp (cycle k A (n + 1)) =
      -((cycle k A n).comp (face k A n i.castSucc)) := by
  exact congrArg ModuleCat.Hom.hom (NonUnital.regularFace_succ_cyclicMap k A n i)

/-- The last ordinary face is the first face following the actual signed rotation. -/
theorem last_cycle (n : ℕ) :
    face k A n (Fin.last (n + 1)) =
      (-1 : k) ^ (n + 1) • ((face k A n 0).comp (cycle k A (n + 1))) := by
  have h := congrArg (fun f => (-1 : k) ^ (n + 1) • f) (first_cycle k A n)
  simpa only [smul_smul, sign_square, one_smul] using h.symm

/-- The coefficient derivative commutes with every interior face. -/
theorem head_inner (D : Derivation k A A) (n : ℕ) (i : Fin n) :
    (face k A n i.castSucc.succ).comp (head k A D (n + 1)) =
      (head k A D n).comp (face k A n i.castSucc.succ) := by
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [LinearMap.comp_apply, headDerivative_tprod, NonUnital.regularFace_inner_tprod]

/-- The actual first-tail derivative of a regular word. -/
def firstTail (D : Derivation k A A) (n : ℕ) : Module.End k (W (n + 1)) :=
  TensorProduct.map LinearMap.id (TensorDerivation.partial D.toLinearMap (n + 1) 0)

theorem firstTail_word (D : Derivation k A A) (n : ℕ) (m : A) (a : Fin (n + 1) → A) :
    firstTail k A D n (word k A (n + 1) m a) =
      word k A (n + 1) m (Function.update a 0 (D (a 0))) := by
  simp only [firstTail, TensorProduct.map_tmul, LinearMap.id_apply, TensorDerivation.partial_tprod]

/-- The existing rotation moves a successor word's last coefficient to the head. -/
theorem cycle_word (n : ℕ) (m : A) (a : Fin (n + 1) → A) :
    cycle k A (n + 1) (word k A (n + 1) m a) =
      (-1 : k) ^ (n + 1) •
        word k A (n + 1) (a (Fin.last n)) (Fin.cons m (hochschildDropLast a)) := by
  have htail : (fun i : Fin (n + 1) => Fin.cons m a i.castSucc) =
      Fin.cons m (hochschildDropLast a) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  simpa only [cycle, NonUnital.cyclicMap, word, Fin.cons_zero, Fin.tail_cons,
    Fin.cons_succ, htail] using TensorPower.consCyclicOperator_tmul k A (n + 1) (Fin.cons m a)

/-- Differentiating the old head and then rotating equals rotating and differentiating the first tail. -/
theorem head_cycle (D : Derivation k A A) (n : ℕ) :
    (cycle k A (n + 1)).comp (head k A D (n + 1)) =
      (firstTail k A D n).comp (cycle k A (n + 1)) := by
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [LinearMap.comp_apply, headDerivative_tprod, cycle_word, map_smul, firstTail_word]
  congr 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- The actual head and first-tail contributions are the first-face Leibniz rule. -/
theorem head_firstTail_firstFace (D : Derivation k A A) (n : ℕ) :
    (face k A n 0).comp (head k A D (n + 1) + firstTail k A D n) =
      (head k A D n).comp (face k A n 0) := by
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, headDerivative_tprod,
    firstTail_word, NonUnital.regularFace_first_tprod, Function.update_same]
  have hdrop : hochschildDropFirst (Function.update a 0 (D (a 0))) = hochschildDropFirst a := by
    funext i
    simp [hochschildDropFirst]
  rw [hdrop, D.leibniz]
  simp only [smul_eq_mul, mul_comm (a 0) (D m), TensorProduct.add_tmul]
  abel

/-- The last first-order cyclic face equation is derived from that genuine Leibniz law. -/
theorem last_tangent_cycle (D : Derivation k A A) (n : ℕ) :
    (face k A n (Fin.last (n + 1))).comp (cycleDot k A D (n + 1)) +
      (lastDot k A D n).comp (cycle k A (n + 1)) =
        -((cycleDot k A D n).comp (face k A n (Fin.last n).castSucc)) := by
  rw [last_cycle, cycleDot, lastDot]
  simp only [LinearMap.smul_comp, LinearMap.comp_assoc]
  rw [head_cycle, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
    ← LinearMap.add_comp, ← LinearMap.comp_add]
  rw [add_comm (firstTail k A D n), head_firstTail_firstFace]
  have h := congrArg (fun f => (head k A D n).comp f)
    (successor_cycle k A n (Fin.last n))
  rw [last_cycle] at h
  simpa only [LinearMap.comp_smul, LinearMap.comp_neg, LinearMap.comp_assoc] using h

/-- A non-last successor's first-order equation preserves the head and uses the native cyclic face law. -/
theorem inner_tangent_cycle (D : Derivation k A A) (n : ℕ) (i : Fin n) :
    (face k A n i.castSucc.succ).comp (cycleDot k A D (n + 1)) =
      -((cycleDot k A D n).comp (face k A n i.castSucc.castSucc)) := by
  rw [cycleDot, ← LinearMap.comp_assoc, head_inner, LinearMap.comp_assoc,
    successor_cycle, LinearMap.comp_neg]
  rfl

@[simp]
theorem faceDot_castSucc (D : Derivation k A A) (n : ℕ) (i : Fin (n + 1)) :
    faceDot k A D n i.castSucc = 0 := by
  simp only [faceDot, dif_neg (show i.castSucc ≠ Fin.last (n + 1) by
    intro h; have := congrArg Fin.val h; have := i.isLt; omega)]

/-- The actual doubled-module cycle. -/
def liftedCycle (D : Derivation k A A) (n : ℕ) :
    Module.End k (W n × W n) := FirstOrder.lift (cycle k A n) (cycleDot k A D n)

/-- The actual doubled-module faces. -/
def liftedFace (D : Derivation k A A) (n : ℕ) (i : Fin (n + 2)) :
    W (n + 1) × W (n + 1) →ₗ[k] W n × W n :=
  FirstOrder.lift (face k A n i) (faceDot k A D n i)

/-- The first actual doubled face wraps to the last with the canonical sign. -/
theorem lifted_first_cycle (D : Derivation k A A) (n : ℕ) :
    (liftedFace k A D n 0).comp (liftedCycle k A D (n + 1)) =
      (-1 : k) ^ (n + 1) • liftedFace k A D n (Fin.last (n + 1)) := by
  rw [liftedFace, liftedCycle, FirstOrder.lift_comp, ← FirstOrder.lift_smul]
  congr 1
  · exact first_cycle k A n
  · have hz : faceDot k A D n 0 = 0 := by
      simp [faceDot, show (0 : Fin (n + 2)) ≠ Fin.last (n + 1) by
        intro h; have := congrArg Fin.val h; omega]
    simp only [hz, LinearMap.zero_comp, zero_add, faceDot, dif_pos rfl, lastDot, smul_smul,
      sign_square, one_smul]
    rfl

/-- Every actual doubled successor face satisfies the signed cyclic equation.
The last case uses the derived Leibniz equation, not a Cartan input. -/
theorem lifted_successor_cycle (D : Derivation k A A) (n : ℕ) (i : Fin (n + 1)) :
    (liftedFace k A D n i.succ).comp (liftedCycle k A D (n + 1)) =
      -((liftedCycle k A D n).comp (liftedFace k A D n i.castSucc)) := by
  rw [liftedFace, liftedCycle, liftedFace, FirstOrder.lift_comp, FirstOrder.lift_comp,
    ← FirstOrder.lift_neg]
  congr 1
  · exact successor_cycle k A n i
  · rw [faceDot_castSucc, LinearMap.comp_zero, add_zero]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [faceDot, Fin.succ_last, dif_pos rfl]
      rw [add_comm]
      exact last_tangent_cycle k A D n
    · have hdot : faceDot k A D n j.castSucc.succ = 0 := by
        simp [faceDot, show j.castSucc.succ ≠ Fin.last (n + 1) by
          intro h; have := congrArg Fin.val h; have := j.isLt; omega]
      rw [hdot, LinearMap.zero_comp, zero_add]
      exact inner_tangent_cycle k A D n j

/-- The all-degree finite norm-transfer identity is earned by the actual first-order faces. -/
theorem lifted_norm_transfer (D : Derivation k A A) (n : ℕ) :
    (∑ i : Fin (n + 1), (-1 : k) ^ i.val • liftedFace k A D n i.castSucc).comp
      (∑ j : Fin (n + 2), liftedCycle k A D (n + 1) ^ j.val) =
    (∑ r : Fin (n + 1), liftedCycle k A D n ^ r.val).comp
      (∑ i : Fin (n + 2), (-1 : k) ^ i.val • liftedFace k A D n i) :=
  SignedFaceNorm.transfer (n + 1) (liftedCycle k A D (n + 1)) (liftedCycle k A D n)
    (liftedFace k A D n) (lifted_first_cycle k A D n) (lifted_successor_cycle k A D n)

end ModuleCat.Algebra.Hochschild.Cartan.TangentFaces
