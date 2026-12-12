/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import MathlibExt.AlgebraicGeometry.EllipticCurve.TorsionReduction
public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.NumberTheory.Padics.WithVal
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Reduction of rational torsion on an integral Weierstrass equation

We apply reduction over the valuation ring of $\mathbb Q$ at $p$. Its map to $\mathbb F_p$
is obtained by embedding the ring in $\mathbb Z_p$ and then taking the residue.

## References

* J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/ectext6.pdf),
  BookSurge, 2006, Ch. II, Theorem 4.1(b) and Corollary 4.2, pp. 62–63 (kernel of reduction
  and multiplication prime to $p$); Corollary 5.7, p. 66 (rational torsion, short equation).
-/

namespace WeierstrassCurve

open Affine

variable (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]

private noncomputable abbrev localRing := (Rat.padicValuation p).valuationSubring

private noncomputable def residue : localRing p →+* ZMod p :=
  PadicInt.toZMod.comp <| ((Rat.castHom ℚ_[p]).comp (localRing p).subtype).codRestrict
    (PadicInt.subring p) fun x ↦ (Padic.norm_rat_le_one_iff_padicValuation_le_one p).mpr x.2

private lemma local_val_one {z : ℤ} (h : ¬ (p : ℤ) ∣ z) : (localRing p).valuation (z : ℚ) = 1 :=
  (Rat.padicValuation p).isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.mp
    (Int.padicValuation_eq_one_iff.mpr h)

private lemma goodModel (h : ¬ (p : ℤ) ∣ W.Δ) : (W⁄ℚ).IsGoodModel (localRing p) where
  a₁_mem := Int.padicValuation_le_one p W.a₁
  a₂_mem := Int.padicValuation_le_one p W.a₂
  a₃_mem := Int.padicValuation_le_one p W.a₃
  a₄_mem := Int.padicValuation_le_one p W.a₄
  a₆_mem := Int.padicValuation_le_one p W.a₆
  valuation_Δ := by
    change (localRing p).valuation (W.map _).Δ = 1
    rw [map_Δ]; exact local_val_one p h

private lemma model_reduces (h : ¬ (p : ℤ) ∣ W.Δ) :
    (goodModel W p h).model.toAffine.map (residue p) = (W⁄(ZMod p))⁄(ZMod p) := by
  change (W.map (Int.castRingHom (localRing p))).map (residue p) = W.map (Int.castRingHom _)
  rw [map_map, Subsingleton.elim ((residue p).comp (Int.castRingHom (localRing p)))
    (Int.castRingHom (ZMod p))]

private lemma order_unit {m : ℕ} (hm : p.Coprime m) : (m : ℚ) ∉ (localRing p).nonunits := by
  have hm' : ¬ (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast (Nat.Prime.coprime_iff_not_dvd Fact.out).mp hm
  exact fun h ↦ ((localRing p).mem_nonunits_iff.mp h).ne (local_val_one p hm')

/-- **Reduction of rational torsion at a good prime.** For an integral Weierstrass equation $W$
whose discriminant $\Delta(W)$ is not divisible by the prime $p$, and $m$ coprime to $p$, reduction
modulo $p$ gives a homomorphism from the rational points killed by $m$ to the points of the reduced
equation over $\mathbb F_p$ killed by $m$.

Source: J. S. Milne, *Elliptic Curves* (2006), Ch. II, Theorem 4.1(b) and Corollary 4.2; the
integral Weierstrass form is derived here. -/
public noncomputable def reduceRationalTorsion (h : ¬ (p : ℤ) ∣ W.Δ) {m : ℕ} (hm : p.Coprime m) :
    Submodule.torsionBy ℤ (W⁄ℚ).Point m →+ Submodule.torsionBy ℤ (W⁄(ZMod p)).Point m :=
  IsGoodModel.reduceTorsion (model_reduces W p h) (order_unit p hm)

/-- **Injectivity on rational torsion prime to the residue characteristic.** If $p$ is prime, $W$ is
an integral Weierstrass equation whose discriminant $\Delta(W)$ is not divisible by $p$, and $m$ is
coprime to $p$, reduction modulo $p$ is injective on the rational points killed by $m$.

Source: J. S. Milne, *Elliptic Curves* (2006), Ch. II, Corollary 4.2 and Corollary 5.7; the
integral Weierstrass form is derived here. -/
public theorem reduceRationalTorsion_injective (h : ¬ (p : ℤ) ∣ W.Δ) {m : ℕ} (hm : p.Coprime m) :
    Function.Injective (reduceRationalTorsion W p h hm) :=
  IsGoodModel.reduceTorsion_injective (model_reduces W p h) (order_unit p hm)

/-- **Bounding rational torsion by a point count.** If $p$ is prime, $W$ is an integral Weierstrass
equation whose discriminant $\Delta(W)$ is not divisible by $p$, and $m$ is coprime to $p$, the
number of rational points killed by $m$ is at most the number of points killed by $m$ on the reduced
curve over $\mathbb F_p$.

Source: J. S. Milne, *Elliptic Curves* (2006), Ch. II, Corollary 5.7 and Remark 5.8, p. 66; the
bound for $m$-torsion of an integral Weierstrass equation is derived here from that reduction
argument. -/
public theorem natCard_rationalTorsion_le_reducedTorsion (h : ¬ (p : ℤ) ∣ W.Δ) {m : ℕ}
    (hm : p.Coprime m) : Nat.card (Submodule.torsionBy ℤ (W⁄ℚ).Point m) ≤
      Nat.card (Submodule.torsionBy ℤ (W⁄(ZMod p)).Point m) :=
  Nat.card_le_card_of_injective _ (reduceRationalTorsion_injective W p h hm)

end WeierstrassCurve
