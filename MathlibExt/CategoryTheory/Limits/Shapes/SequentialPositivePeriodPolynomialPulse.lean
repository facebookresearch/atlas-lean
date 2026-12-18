/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordPeriodModel
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPolynomialLeftLimitZero
public meta import Mathlib.Tactic

/-!
# Actual polynomial middle-limit models for every positive period

For any \(d>0\), use \(t=X\), \(w_0=1\), and all other word maps zero.
The actual finite relation is \((1-X^d)m-c\), whose chosen kernel is the
regular polynomial module. The proven zero multiplication-by-X left limit
therefore gives an actual chosen-middle-limit regular model for every \(d\).

The original initial component is \((q,(1-X^d)q)\). All commutative coefficient
rings are allowed, including zero-divisor rings; no output isomorphism or
flatness hypothesis is supplied.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators

universe uR

namespace CategoryTheory.Limits.PeriodicGeneral.PolynomialPulse

variable (R : Type uR) [CommRing R]

/-- **The actual one-pulse finite word.** In a positive period, the
index-zero original map is the identity of the regular \(R[X]\)-module,
and every other original finite word map is zero.

Source: derived here. -/
def pulse {d : ℕ} (hd : 0 < d) (i : Fin d) :
    SequentialPolynomial.regular R ⟶ SequentialPolynomial.regular R :=
  if i.val = 0 then 𝟙 _ else 0

/-- **The original polynomial positive-period tower.** Use the actual
finite pulse word and multiplication by \(X\) in the native triangular tower.

Source: derived here. -/
def pulseTower (d : ℕ) (hd : 0 < d) : ℕᵒᵖ ⥤ SequentialPolynomial.Modules R :=
  finiteTower (SequentialPolynomial.regular R) (SequentialPolynomial.regular R)
    (SequentialPolynomial.scalar R Polynomial.X) d hd (pulse R hd)

/-- **Actual polynomial endomorphism powers.** The original forward
native endomorphism power of multiplication by \(X\) is multiplication by
\(X^k\), as equality of actual module morphisms.

Source: derived here. -/
theorem power_scalar_X (k : ℕ) :
    power (SequentialPolynomial.scalar R Polynomial.X) k =
      SequentialPolynomial.scalar R (Polynomial.X ^ k) := by
  induction k with
  | zero =>
    rw [power_zero, pow_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    change q = 1 * q
    exact (one_mul q).symm
  | succ k ih =>
    rw [power_succ, ih]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    change Polynomial.X * (Polynomial.X ^ k * q) = Polynomial.X ^ (k + 1) * q
    rw [pow_succ', mul_assoc]

/-- **Actual weighted pulse sum.** For every \(d>0\), the original
weighted finite sum has only its index-zero identity term, and equals identity.

Source: derived here. -/
theorem pulse_sum (d : ℕ) (hd : 0 < d) :
    (∑ i : Fin d, pulse R hd i ≫ power (SequentialPolynomial.scalar R Polynomial.X) i.val) =
      𝟙 (SequentialPolynomial.regular R) := by
  classical
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have he : (∑ i : Fin d,
      pulse R hd i ≫ power (SequentialPolynomial.scalar R Polynomial.X) i.val) =
      pulse R hd (0 : Fin d) ≫ power (SequentialPolynomial.scalar R Polynomial.X) 0 := by
    apply Finset.sum_eq_single (0 : Fin d)
    · intro i hi hne
      have hiv : i.val ≠ 0 := by
        intro h
        apply hne
        apply Fin.ext
        exact h
      simp [pulse, hiv]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  simpa [pulse] using he

/-- **The actual polynomial pulse relation value.** Its original
finite-relation map is \((m,c)\mapsto m-X^d m-c\), without a domain hypothesis.

Source: derived here. -/
theorem pulse_relation_apply (d : ℕ) (hd : 0 < d) (z : Polynomial R × Polynomial R) :
    (finiteRelation (SequentialPolynomial.regular R) (SequentialPolynomial.regular R)
      (SequentialPolynomial.scalar R Polynomial.X) d (pulse R hd)).hom z =
      z.1 - Polynomial.X ^ d * z.1 - z.2 := by
  change ((PeriodTwo.first _ _ ≫
    (𝟙 _ - power (SequentialPolynomial.scalar R Polynomial.X) d) -
    PeriodTwo.second _ _ ≫ ∑ i : Fin d,
      pulse R hd i ≫ power (SequentialPolynomial.scalar R Polynomial.X) i.val).hom z) = _
  rw [pulse_sum, power_scalar_X]
  rfl

/-- **Actual pulse-kernel regular model.** First coordinate is inverse
to \(q\mapsto(q,(1-X^d)q)\) in the concrete kernel of the original relation,
for arbitrary commutative \(R\) and every \(d>0\).

Source: derived here. -/
def pulseConcreteKernelIso (d : ℕ) (hd : 0 < d) :
    ModuleCat.of (Polynomial R)
      (finiteRelation (SequentialPolynomial.regular R) (SequentialPolynomial.regular R)
        (SequentialPolynomial.scalar R Polynomial.X) d (pulse R hd)).hom.ker ≅
      SequentialPolynomial.regular R where
  hom := ModuleCat.ofHom
    { toFun := fun z => z.val.1
      map_add' := by intro a b; rfl
      map_smul' := by intro r a; rfl }
  inv := ModuleCat.ofHom
    { toFun := fun q => ⟨(q, (1 - Polynomial.X ^ d) * q), by
        change (finiteRelation _ _ _ d (pulse R hd)).hom _ = 0
        rw [pulse_relation_apply]
        ring⟩
      map_add' := by intro a b; apply Subtype.ext; apply Prod.ext
                    · rfl
                    · exact mul_add _ _ _
      map_smul' := by intro r a; apply Subtype.ext; apply Prod.ext
                     · rfl
                     · change (1 - Polynomial.X ^ d) * (r * a) = _
                       ring }
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have hz := z.property
      rw [pulse_relation_apply] at hz
      have he : (1 - Polynomial.X ^ d) * z.val.1 - z.val.2 = 0 := by
        convert hz using 1 <;> ring
      exact sub_eq_zero.mp he
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    rfl

/-- **The native actual pulse-kernel regular model.** Use the existing
ModuleCat native kernel comparison, with both actual module maps retained.

Source: derived here. -/
def pulseKernelRegularIso (d : ℕ) (hd : 0 < d) :
    kernel (finiteRelation (SequentialPolynomial.regular R) (SequentialPolynomial.regular R)
      (SequentialPolynomial.scalar R Polynomial.X) d (pulse R hd)) ≅
        SequentialPolynomial.regular R :=
  ModuleCat.kernelIsoKer _ ≪≫ pulseConcreteKernelIso R d hd

/-- **Actual regular middle-limit model for every positive period.**
The original pulse tower over arbitrary commutative \(R\) has its actual
chosen limit isomorphic to the regular module. Polynomial left-limit zero is
proved coefficientwise and supplies the kernel model's structural hypothesis.

Source: derived here. -/
def pulseRegularLimitIso (d : ℕ) (hd : 0 < d) :
    SequentialPolynomial.regular R ≅ limit (pulseTower R d hd) := by
  have hleft : IsZero (limit (PeriodTwo.leftTower (SequentialPolynomial.regular R)
      (SequentialPolynomial.scalar R Polynomial.X))) := by
    simpa only [PeriodTwo.leftTower, SequentialPolynomial.tower,
      SequentialPolynomial.symbol] using SequentialPolynomial.polynomialTowerLimit_isZero R
  exact (pulseKernelRegularIso R d hd).symm ≪≫
    (finiteLimitNativeKernelIso (SequentialPolynomial.regular R) (SequentialPolynomial.regular R)
      (SequentialPolynomial.scalar R Polynomial.X) d hd (pulse R hd) hleft).symm

/-- **The actual regular model is nonzero over a nontrivial coefficient ring.**
For every positive period, its forward map is an actual isomorphism from the
nonzero regular polynomial module, and cannot vanish.

Source: derived here. -/
theorem pulseRegularLimitIso_hom_ne_zero [Nontrivial R] (d : ℕ) (hd : 0 < d) :
    (pulseRegularLimitIso R d hd).hom ≠ 0 := by
  intro h
  have he : 𝟙 (SequentialPolynomial.regular R) = 0 := by
    rw [← (pulseRegularLimitIso R d hd).hom_inv_id, h, zero_comp]
  have hv := congrArg
    (fun f : SequentialPolynomial.regular R ⟶ SequentialPolynomial.regular R =>
      f.hom (1 : Polynomial R)) he
  change (1 : Polynomial R) = 0 at hv
  exact one_ne_zero hv

end CategoryTheory.Limits.PeriodicGeneral.PolynomialPulse
