/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodTwoKernelModel
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPolynomialLeftLimitZero
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitPolynomialExtension
public meta import Mathlib.Tactic

/-!
# Actual polynomial period-two middle-limit models

For \(t=X\), \(w_0=1\), and \(w_1=0\), the finite relation is
\((1-X^2)m-c=0\). Its actual kernel is the regular polynomial module, with
pair \((q,(1-X^2)q)\). The proven zero polynomial left limit therefore gives
an actual model of the positive triangular middle limit.

Negating the first middle coordinate gives an actual tower isomorphism to
the original negative off-diagonal polynomial extension. Transport through
its chosen limit yields the original signed component model over every
commutative coefficient ring, including rings with zero divisors.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR

namespace CategoryTheory.Limits.PeriodTwo.PolynomialModel

variable (R : Type uR) [CommRing R]

/-- **The actual positive standard word tower.** Use the regular
\(R[X]\)-modules, \(t=X\), \(w_0=1\), and \(w_1=0\) in the original
period-two triangular construction. The bonding sign is positive.

Source: derived here. -/
def positiveTower : ℕᵒᵖ ⥤ SequentialPolynomial.Modules R :=
  PeriodTwo.tower (SequentialPolynomial.regular R) (SequentialPolynomial.regular R)
    (SequentialPolynomial.scalar R Polynomial.X) (𝟙 _) 0

/-- **The polynomial hypothesis is earned.** The actual homogeneous
left tower of this standard word has zero chosen limit, by the proved
coefficient-shift vanishing over arbitrary commutative \(R\).

Source: derived here. -/
theorem positiveLeft_isZero :
    IsZero (limit (leftTower (SequentialPolynomial.regular R)
      (SequentialPolynomial.scalar R Polynomial.X))) := by
  simpa only [leftTower, SequentialPolynomial.tower, SequentialPolynomial.symbol] using
    SequentialPolynomial.polynomialTowerLimit_isZero R

/-- **Actual regular-module model of the finite-relation kernel.** For
\((1-X^2)m-c=0\), first projection is inverse to
\(q\mapsto(q,(1-X^2)q)\). Both maps are \(R[X]\)-linear over arbitrary \(R\).

Source: derived here. -/
def kernelRegularIso :
    kernelModule (SequentialPolynomial.regular R) (SequentialPolynomial.regular R)
      (SequentialPolynomial.scalar R Polynomial.X) (𝟙 _) 0 ≅
        SequentialPolynomial.regular R where
  hom := ModuleCat.ofHom
    { toFun := fun z => z.val.1
      map_add' := by intro a b; rfl
      map_smul' := by intro r a; rfl }
  inv := ModuleCat.ofHom
    { toFun := fun q => ⟨(q, SequentialPolynomial.annihilatorPolynomial R * q), by
        change q - Polynomial.X * (Polynomial.X * q) -
          (SequentialPolynomial.annihilatorPolynomial R * q) - Polynomial.X * 0 = 0
        dsimp [SequentialPolynomial.annihilatorPolynomial, SequentialPolynomial.symbol]
        ring⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change SequentialPolynomial.annihilatorPolynomial R * (a + b) = _
          exact mul_add _ _ _
      map_smul' := by
        intro r a
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change SequentialPolynomial.annihilatorPolynomial R * (r * a) = _
          ring }
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have hz := z.property
      change z.val.1 - Polynomial.X * (Polynomial.X * z.val.1) - z.val.2 -
        Polynomial.X * 0 = 0 at hz
      have he : SequentialPolynomial.annihilatorPolynomial R * z.val.1 - z.val.2 = 0 := by
        convert hz using 1 <;>
          dsimp [SequentialPolynomial.annihilatorPolynomial, SequentialPolynomial.symbol] <;> ring
      exact sub_eq_zero.mp he
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    rfl

/-- **Actual regular model of the positive middle limit.** Compose the
finite-kernel model with the regular-kernel equivalence. The zero-left-limit
hypothesis has been proved, so this is an actual chosen-limit isomorphism.

Source: derived here. -/
def positiveRegularLimitIso : SequentialPolynomial.regular R ≅ limit (positiveTower R) :=
  (kernelRegularIso R).symm ≪≫
    (limitKernelModuleIso (SequentialPolynomial.regular R) (SequentialPolynomial.regular R)
      (SequentialPolynomial.scalar R Polynomial.X) (𝟙 _) 0 (positiveLeft_isZero R)).symm

/-- **Every positive standard-word limit component.** For \(q\in R[X]\),
the actual \(n\)-th component of the regular limit model is
\((q,(1-X^2)q)\) at even indices and \((Xq,(1-X^2)q)\) at odd indices.

Source: derived here. -/
theorem positiveRegularLimitIso_apply (n : ℕ) (q : Polynomial R) :
    ((positiveRegularLimitIso R).hom ≫ limit.π (positiveTower R) (op n)).hom q =
      (if n % 2 = 0 then q else Polynomial.X * q,
        SequentialPolynomial.annihilatorPolynomial R * q) := by
  change (((kernelRegularIso R).inv ≫
    kernelToLimit (SequentialPolynomial.regular R) (SequentialPolynomial.regular R)
      (SequentialPolynomial.scalar R Polynomial.X) (𝟙 _) 0) ≫ _).hom q = _
  rw [Category.assoc, kernelToLimit_π]
  by_cases hn : n % 2 = 0
  · simp only [component, if_pos hn]
    rfl
  · simp only [component, if_neg hn]
    change (Polynomial.X * q + 0, SequentialPolynomial.annihilatorPolynomial R * q) = _
    simp

/-- **The actual middle-coordinate sign change.** Negate the first
coordinate and retain the second, between the standard positive middle module
and the original negative off-diagonal middle module.

Source: derived here. -/
def signChangeMap :
    middle (SequentialPolynomial.regular R) (SequentialPolynomial.regular R) ⟶
      SequentialSplitPolynomial.middle R :=
  ModuleCat.ofHom
    { toFun := fun z => (-z.1, z.2)
      map_add' := by intro a b; apply Prod.ext <;> simp
      map_smul' := by intro r a; apply Prod.ext <;> simp }

/-- **The sign change is an actual module isomorphism.** The same map
is its inverse; negation of the first coordinate is involutive over arbitrary
commutative \(R\), with the original module carriers retained.

Source: derived here. -/
def signChangeIso :
    middle (SequentialPolynomial.regular R) (SequentialPolynomial.regular R) ≅
      SequentialSplitPolynomial.middle R where
  hom := signChangeMap R
  inv := signChangeMap R
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Prod.ext <;> simp [signChangeMap]
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Prod.ext <;> simp [signChangeMap]

/-- **Actual positive-to-original tower isomorphism.** The constant
sign-change components intertwine every original successor map. This compares
actual towers, including the negative off-diagonal sign in the published model.

Source: derived here. -/
def positiveOriginalTowerIso : positiveTower R ≅ SequentialSplitPolynomial.middleTower R where
  hom := NatTrans.ofOpSequence (fun _ => (signChangeIso R).hom) (fun n => by
    change (PeriodTwo.tower _ _ _ _ _).map (homOfLE (Nat.le_succ n)).op ≫ _ = _
    rw [tower_step, SequentialSplitPolynomial.middleTower_transition]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · change -(Polynomial.X * z.1 + (word (𝟙 _) 0 n).hom z.2) =
        Polynomial.X * (-z.1) - SequentialPolynomial.alternating R n * z.2
      by_cases hn : n % 2 = 0 <;>
        simp [word, SequentialPolynomial.alternating, hn] <;> ring
    · rfl)
  inv := NatTrans.ofOpSequence (fun _ => (signChangeIso R).inv) (fun n => by
    rw [SequentialSplitPolynomial.middleTower_transition]
    change _ = _ ≫ (PeriodTwo.tower _ _ _ _ _).map (homOfLE (Nat.le_succ n)).op
    rw [tower_step]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · change -(Polynomial.X * z.1 - SequentialPolynomial.alternating R n * z.2) =
        Polynomial.X * (-z.1) + (word (𝟙 _) 0 n).hom z.2
      by_cases hn : n % 2 = 0 <;>
        simp [word, SequentialPolynomial.alternating, hn] <;> ring
    · rfl)
  hom_inv_id := by
    apply NatTrans.ext
    intro j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Prod.ext <;> simp [signChangeIso, signChangeMap]
  inv_hom_id := by
    apply NatTrans.ext
    intro j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Prod.ext <;> simp [signChangeIso, signChangeMap]

/-- **Actual regular model of the original negative middle limit.** Map
through the earned positive standard-word model and the actual tower sign
isomorphism. Its target is the original chosen polynomial middle limit.

Source: derived here. -/
def regularOriginalLimitIso :
    SequentialPolynomial.regular R ≅ limit (SequentialSplitPolynomial.middleTower R) :=
  positiveRegularLimitIso R ≪≫
    (lim (J := ℕᵒᵖ) (C := SequentialPolynomial.Modules R)).mapIso (positiveOriginalTowerIso R)

/-- **Every original signed limit component.** For arbitrary \(q\),
the original middle-limit model has components
\((-q,(1-X^2)q)\) and \((-Xq,(1-X^2)q)\), alternating by parity of \(n\).

Source: derived here. -/
theorem regularOriginalLimitIso_apply (n : ℕ) (q : Polynomial R) :
    ((regularOriginalLimitIso R).hom ≫
      limit.π (SequentialSplitPolynomial.middleTower R) (op n)).hom q =
      (-(if n % 2 = 0 then q else Polynomial.X * q),
        SequentialPolynomial.annihilatorPolynomial R * q) := by
  change (((positiveRegularLimitIso R).hom ≫ limMap (positiveOriginalTowerIso R).hom) ≫
    limit.π (SequentialSplitPolynomial.middleTower R) (op n)).hom q = _
  rw [Category.assoc, limit.map_π, ← Category.assoc]
  change (signChangeMap R).hom
    (((positiveRegularLimitIso R).hom ≫ limit.π (positiveTower R) (op n)).hom q) = _
  rw [positiveRegularLimitIso_apply]
  rfl

end CategoryTheory.Limits.PeriodTwo.PolynomialModel
