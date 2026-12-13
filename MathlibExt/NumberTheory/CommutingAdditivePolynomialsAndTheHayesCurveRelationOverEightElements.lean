/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Commuting additive polynomials and the Hayes curve relation over 𝔽₈ -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private noncomputable def up {K : Type} [_i : Field K] (x a : K) : Polynomial K :=
  Polynomial.C (x) * Polynomial.X ^ 1 + Polynomial.C (a) * Polynomial.X ^ 2 +
    Polynomial.C (1) * Polynomial.X ^ 4

private noncomputable def vp {K : Type} [_i : Field K] (y c d : K) : Polynomial K :=
  Polynomial.C (y) * Polynomial.X ^ 1 + Polynomial.C (c) * Polynomial.X ^ 2 +
      Polynomial.C (d) * Polynomial.X ^ 4 +
    Polynomial.C (1) * Polynomial.X ^ 8

private def cub {K : Type} [_i : Field K] (x a : K) : K :=
  a ^ 3 + (x ^ 2 + x) * a ^ 2 + (x + 1) ^ 2 * a + (x + 1) ^ 4

section
variable {K : Type} [Field K] [CharP K 2]
private theorem add4 (p q : Polynomial K) : (p + q) ^ 4 = p ^ 4 + q ^ 4 :=
  add_pow_char_pow p q 2 2

private theorem add8 (p q : Polynomial K) : (p + q) ^ 8 = p ^ 8 + q ^ 8 :=
  add_pow_char_pow p q 2 3

private theorem add16 (p q : Polynomial K) : (p + q) ^ 16 = p ^ 16 + q ^ 16 :=
  add_pow_char_pow p q 2 4

private noncomputable def sparse (u : Fin 7 → K) :=
  ∑ i : Fin 7, Polynomial.C (u i) * Polynomial.X ^ (2 ^ i.val)

omit [CharP K 2] in
private theorem sparse_inj : Function.Injective (sparse (K := K)) := by
  intro u v h; funext j; have e := congrArg (fun p : Polynomial K ↦ p.coeff (2 ^ j.val)) h
  have eq (a b : Fin 7) : (2 : ℕ) ^ a.val = 2 ^ b.val ↔ a = b := by revert a b; decide +kernel
  simpa [sparse, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, eq] using e

private def uv {K : Type} [Field K] (x y a c d : K) : Fin 7 → K :=
  ![x * y, a * y ^ 2 + c * x, a * c ^ 2 + d * x + y ^ 4, a * d ^ 2 + c ^ 4 + x, a + d ^ 4, 1,
    0]

private theorem uvEq (x y a c d : K) : (up x a).comp (vp y c d) = sparse (uv x y a c d) := by
  simp only [up, vp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.C_comp, Polynomial.X_comp, add_pow_char _ _ 2, add4, mul_pow,
    ← Polynomial.C_pow];
  unfold sparse; norm_num [uv, Fin.sum_univ_succ, map_add, map_mul, map_pow]; ring

private def vu {K : Type} [Field K] (x y a c d : K) : Fin 7 → K :=
  ![x * y, a * y + c * x ^ 2, a ^ 2 * c + d * x ^ 4 + y, a ^ 4 * d + c + x ^ 8, a ^ 8 + d, 1,
    0]

private theorem vuEq (x y a c d : K) : (vp y c d).comp (up x a) = sparse (vu x y a c d) := by
  simp only [up, vp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.C_comp, Polynomial.X_comp, add_pow_char _ _ 2, add4, add8, mul_pow,
    ← Polynomial.C_pow];
  unfold sparse; norm_num [vu, Fin.sum_univ_succ, map_add, map_mul, map_pow]; ring

private def relL {K : Type} [Field K] (_x y _a c d : K) : Fin 7 → K :=
  ![y ^ 2 + y, c * y ^ 2 + c * y + c, c ^ 3 + d * y ^ 4 + d * y + d,
    c ^ 4 * d + c * d ^ 2 + y ^ 8 + y + 1, c ^ 8 + c + d ^ 5, d ^ 8 + d, 1]

private theorem relLEq (x y a c d : K) :
    (vp y c d).comp (vp y c d) + vp y c d = sparse (relL x y a c d) := by
  simp only [vp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.C_comp, Polynomial.X_comp, add_pow_char _ _ 2, add4, add8, mul_pow,
    ← Polynomial.C_pow];
  unfold sparse; norm_num [relL, Fin.sum_univ_succ, map_add, map_mul, map_pow]; ring

private noncomputable def uu (x a : K) :=
  Polynomial.C (x ^ 2) * Polynomial.X + Polynomial.C (a * x ^ 2 + a * x) * Polynomial.X ^ 2 +
        Polynomial.C (a ^ 3 + x ^ 4 + x) * Polynomial.X ^ 4 +
      Polynomial.C (a ^ 4 + a) * Polynomial.X ^ 8 +
    Polynomial.X ^ 16

private theorem uuEq (x a : K) : (up x a).comp (up x a) = uu x a := by
  simp only [up, uu, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.C_comp, Polynomial.X_comp, add_pow_char _ _ 2, add4, mul_pow, map_add, map_mul,
    map_pow, map_one, Polynomial.one_comp];
  ring

private def relR {K : Type} [Field K] (x _y a _c _d : K) : Fin 7 → K :=
  ![x ^ 3, a * x ^ 2 + x ^ 2 * (a * x ^ 2 + a * x),
    a ^ 2 * (a * x ^ 2 + a * x) + x ^ 4 * (a ^ 3 + x ^ 4 + x) + x ^ 2,
    a ^ 4 * (a ^ 3 + x ^ 4 + x) + a * x ^ 2 + a * x + x ^ 8 * (a ^ 4 + a),
    a ^ 8 * (a ^ 4 + a) + a ^ 3 + x ^ 16 + x ^ 4 + x, a ^ 16 + a ^ 4 + a, 1]

private theorem relREq (x y a c d : K) :
    ((up x a).comp (up x a)).comp (up x a) = sparse (relR x y a c d) := by
  rw [uuEq]
  simp only [up, uu, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.C_comp, Polynomial.X_comp, add_pow_char _ _ 2, add4, add8, add16, mul_pow,
    ← Polynomial.C_pow];
  unfold sparse; norm_num [relR, Fin.sum_univ_succ, map_add, map_mul, map_pow]; ring

private def commC {K : Type} [Field K] (x y a c d : K) : Prop :=
  (a * y ^ 2 + c * x = a * y + c * x ^ 2) ∧
    (a * c ^ 2 + d * x + y ^ 4 = a ^ 2 * c + d * x ^ 4 + y) ∧
      (a * d ^ 2 + c ^ 4 + x = a ^ 4 * d + c + x ^ 8) ∧ (a + d ^ 4 = a ^ 8 + d)

private def curveC {K : Type} [Field K] (x y a c d : K) : Prop :=
  (y ^ 2 + y = x ^ 3) ∧
    (c * y ^ 2 + c * y + c = a * x ^ 2 + x ^ 2 * (a * x ^ 2 + a * x)) ∧
      (c ^ 3 + d * y ^ 4 + d * y + d =
          a ^ 2 * (a * x ^ 2 + a * x) + x ^ 4 * (a ^ 3 + x ^ 4 + x) + x ^ 2) ∧
        (c ^ 4 * d + c * d ^ 2 + y ^ 8 + y + 1 =
            a ^ 4 * (a ^ 3 + x ^ 4 + x) + a * x ^ 2 + a * x + x ^ 8 * (a ^ 4 + a)) ∧
          (c ^ 8 + c + d ^ 5 = a ^ 8 * (a ^ 4 + a) + a ^ 3 + x ^ 16 + x ^ 4 + x) ∧
            (d ^ 8 + d = a ^ 16 + a ^ 4 + a)

private theorem commOK (x y a c d : K) :
    ((up x a).comp (vp y c d) = (vp y c d).comp (up x a)) ↔ commC x y a c d := by
  rw [uvEq, vuEq, sparse_inj.eq_iff, funext_iff]; simp [uv, vu, commC, Fin.forall_fin_succ]

private theorem curveOK (x y a c d : K) :
    ((vp y c d).comp (vp y c d) + vp y c d = ((up x a).comp (up x a)).comp (up x a)) ↔
      curveC x y a c d := by
  rw [relLEq x y a c d, relREq x y a c d, sparse_inj.eq_iff, funext_iff]
  simp [relL, relR, curveC, Fin.forall_fin_succ]

end
private structure E where
  v : Fin 8
  deriving DecidableEq, Fintype

private def en : Fin 8 ≃ E :=
  ⟨E.mk, E.v, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance zE : Zero E :=
  ⟨⟨0⟩⟩

private instance oE : One E :=
  ⟨⟨1⟩⟩

private def sums : Fin 8 → Fin 8 → Fin 8 := fun i j ↦
  Fin.ofNat 8
    ((((![16434824, 14570689, 11788826, 9924691, 6852524, 4988389, 2206526, 342391] :
            Fin 8 → ℕ)
          i) >>>
        (3 * j.val)) %
      8)

private def prods : Fin 8 → Fin 8 → Fin 8 := fun i j ↦
  Fin.ofNat 8
    ((((![0, 16434824, 12369168, 4619160, 3501792, 13609064, 9032688, 7542136] : Fin 8 → ℕ)
          i) >>>
        (3 * j.val)) %
      8)

private def negs : Fin 8 → Fin 8 :=
  ![0, 1, 2, 3, 4, 5, 6, 7]

private def invs : Fin 8 → Fin 8 :=
  ![0, 1, 5, 6, 7, 2, 3, 4]

private instance aE : Add E :=
  ⟨fun a b ↦ ⟨sums a.v b.v⟩⟩

private instance mE : Mul E :=
  ⟨fun a b ↦ ⟨prods a.v b.v⟩⟩

private instance nE : Neg E :=
  ⟨fun a ↦ ⟨negs a.v⟩⟩

private instance iE : Inv E :=
  ⟨fun a ↦ ⟨invs a.v⟩⟩

private instance fieldE : Field E := by
  apply Field.ofMinimalAxioms
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide +kernel
  · rintro ⟨a⟩; revert a; decide +kernel
  · rintro ⟨a⟩; revert a; decide +kernel
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide +kernel
  · rintro ⟨a⟩ ⟨b⟩; revert a b; decide +kernel
  · rintro ⟨a⟩; revert a; decide +kernel
  · rintro ⟨a⟩; revert a; decide +kernel
  · decide +kernel
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide +kernel
  · exact ⟨0, 1, by decide⟩

private theorem realize (K : Type) [Field K] [Fintype K] (h : Fintype.card K = 8) :
    Nonempty (E ≃+* K) :=
  ⟨FiniteField.ringEquivOfCardEq (K := E) (K' := K) (by rw [h]; decide)⟩

private theorem statsE :
    en 0 = 0 ∧
      en 1 = 1 ∧
        en 2 ^ 3 = en 2 + 1 ∧
          en 4 = en 2 ^ 2 ∧
            en 6 = en 2 + en 4 ∧
              Nat.card { p : Fin 8 × Fin 8 // en p.2 ^ 2 + en p.2 = en p.1 ^ 3 } = 8 ∧
                ∀ x y : Fin 8,
                  en y ^ 2 + en y = en x ^ 3 →
                    Nat.card
                          { h : Fin 8 × Fin 8 × Fin 8 //
                            commC (en x) (en y) (en h.1) (en h.2.1) (en h.2.2) } =
                        (if x = 0 then 20 else 2) ∧
                      (∀ h : Fin 8 × Fin 8 × Fin 8,
                          (commC (en x) (en y) (en h.1) (en h.2.1) (en h.2.2) ∧
                              curveC (en x) (en y) (en h.1) (en h.2.1) (en h.2.2)) ↔
                            x = 0 ∧ (h.1 = 2 ∨ h.1 = 4 ∨ h.1 = 6) ∧ h.2.1 = 0 ∧ h.2.2 = 0) ∧
                        (∀ a : Fin 8,
                          cub (en x) (en a) = 0 ↔ x = 0 ∧ (a = 2 ∨ a = 4 ∨ a = 6)) := by
  refine
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by
      decide +kernel, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
  · unfold commC curveC; intro x y h; rw [Nat.card_eq_fintype_card, Fintype.card_subtype];
    revert x y; decide +kernel

/-- **Commuting additive polynomials and the Hayes curve relation over 𝔽₈**

Over 𝔽₈, write $t^3+t+1=0$ and take the eight affine points of $y^2+y=x^3$.
Put $U=xX+aX^2+X^4$ and $V=yX+cX^2+dX^4+X^8$. At each of the two points with $x=0$,
twenty choices of $(a,c,d)$ give $U\circ V=V\circ U$. At each other point there are
two such choices, giving $52$ in total. Exactly six also satisfy
$V\circ V+V=U\circ U\circ U$: they have $x=c=d=0$, $y=0$ or $1$, and
$a\in\{t,t^2,t+t^2\}$. Over each base point the surviving values of $a$ are exactly
the roots of $A^3+(x^2+x)A^2+(x+1)^2A+(x+1)^4$. The composition identities are
polynomial identities, not merely equalities of functions on eight elements.

Source: Bjorn Poonen, [Introduction to Drinfeld modules](https://math.mit.edu/~poonen/papers/drinfeld.pdf#page=16),
§6.9, p. 16, the Hayes example. The source computes over a function field; the
specializations over 𝔽₈ are derived here. -/
public theorem
  commuting_additive_polynomials_and_the_hayes_curve_relation_over_eight_elements :
    let up {K : Type} [_i : Field K] (x a : K) : Polynomial K :=
      Polynomial.C (x) * Polynomial.X ^ 1 + Polynomial.C (a) * Polynomial.X ^ 2 +
        Polynomial.C (1) * Polynomial.X ^ 4
    let vp {K : Type} [_i : Field K] (y c d : K) : Polynomial K :=
      Polynomial.C (y) * Polynomial.X ^ 1 + Polynomial.C (c) * Polynomial.X ^ 2 +
          Polynomial.C (d) * Polynomial.X ^ 4 +
        Polynomial.C (1) * Polynomial.X ^ 8
    let cub {K : Type} [_i : Field K] (x a : K) : K :=
      a ^ 3 + (x ^ 2 + x) * a ^ 2 + (x + 1) ^ 2 * a + (x + 1) ^ 4
    ∀ (K : Type) [_i : Field K] [_j : Fintype K] [_h : CharP K 2],
      Fintype.card K = 8 →
        ∃ e : Fin 8 ≃ K,
          e 0 = 0 ∧
            e 1 = 1 ∧
              e 2 ^ 3 = e 2 + 1 ∧
                e 4 = e 2 ^ 2 ∧
                  e 6 = e 2 + e 4 ∧
                    Nat.card { p : Fin 8 × Fin 8 // e p.2 ^ 2 + e p.2 = e p.1 ^ 3 } = 8 ∧
                      ∀ x y : Fin 8,
                        e y ^ 2 + e y = e x ^ 3 →
                          Nat.card
                                { h : Fin 8 × Fin 8 × Fin 8 //
                                  (up (e x) (e h.1)).comp (vp (e y) (e h.2.1) (e h.2.2)) =
                                    (vp (e y) (e h.2.1) (e h.2.2)).comp (up (e x) (e h.1)) } =
                              (if x = 0 then 20 else 2) ∧
                            (∀ h : Fin 8 × Fin 8 × Fin 8,
                                ((up (e x) (e h.1)).comp (vp (e y) (e h.2.1) (e h.2.2)) =
                                      (vp (e y) (e h.2.1) (e h.2.2)).comp (up (e x) (e h.1)) ∧
                                    (vp (e y) (e h.2.1) (e h.2.2)).comp
                                          (vp (e y) (e h.2.1) (e h.2.2)) +
                                        (vp (e y) (e h.2.1) (e h.2.2)) =
                                      ((up (e x) (e h.1)).comp (up (e x) (e h.1))).comp
                                        (up (e x) (e h.1))) ↔
                                  x = 0 ∧
                                    (h.1 = 2 ∨ h.1 = 4 ∨ h.1 = 6) ∧ h.2.1 = 0 ∧ h.2.2 = 0) ∧
                              (∀ a : Fin 8,
                                cub (e x) (e a) = 0 ↔ x = 0 ∧ (a = 2 ∨ a = 4 ∨ a = 6)) := by
  intro up vp cub K _ _ _ hK; obtain ⟨f⟩ := realize K hK; refine ⟨en.trans f.toEquiv, ?_⟩
  change
    (en.trans f.toEquiv) 0 = 0 ∧
      (en.trans f.toEquiv) 1 = 1 ∧
        (en.trans f.toEquiv) 2 ^ 3 = (en.trans f.toEquiv) 2 + 1 ∧
          (en.trans f.toEquiv) 4 = (en.trans f.toEquiv) 2 ^ 2 ∧
            (en.trans f.toEquiv) 6 = (en.trans f.toEquiv) 2 + (en.trans f.toEquiv) 4 ∧
              Nat.card
                    { p : Fin 8 × Fin 8 //
                      (en.trans f.toEquiv) p.2 ^ 2 + (en.trans f.toEquiv) p.2 =
                        (en.trans f.toEquiv) p.1 ^ 3 } =
                  8 ∧
                ∀ x y : Fin 8,
                  (en.trans f.toEquiv) y ^ 2 + (en.trans f.toEquiv) y =
                      (en.trans f.toEquiv) x ^ 3 →
                    Nat.card
                          { h : Fin 8 × Fin 8 × Fin 8 //
                            (MetaMathlibExt.up ((en.trans f.toEquiv) x)
                                    ((en.trans f.toEquiv) h.1)).comp
                                (MetaMathlibExt.vp ((en.trans f.toEquiv) y)
                                  ((en.trans f.toEquiv) h.2.1) ((en.trans f.toEquiv) h.2.2)) =
                              (MetaMathlibExt.vp ((en.trans f.toEquiv) y)
                                    ((en.trans f.toEquiv) h.2.1)
                                    ((en.trans f.toEquiv) h.2.2)).comp
                                (MetaMathlibExt.up ((en.trans f.toEquiv) x)
                                  ((en.trans f.toEquiv) h.1)) } =
                        (if x = 0 then 20 else 2) ∧
                      (∀ h : Fin 8 × Fin 8 × Fin 8,
                          ((MetaMathlibExt.up ((en.trans f.toEquiv) x)
                                      ((en.trans f.toEquiv) h.1)).comp
                                  (MetaMathlibExt.vp ((en.trans f.toEquiv) y)
                                    ((en.trans f.toEquiv) h.2.1)
                                    ((en.trans f.toEquiv) h.2.2)) =
                                (MetaMathlibExt.vp ((en.trans f.toEquiv) y)
                                      ((en.trans f.toEquiv) h.2.1)
                                      ((en.trans f.toEquiv) h.2.2)).comp
                                  (MetaMathlibExt.up ((en.trans f.toEquiv) x)
                                    ((en.trans f.toEquiv) h.1)) ∧
                              (MetaMathlibExt.vp ((en.trans f.toEquiv) y)
                                        ((en.trans f.toEquiv) h.2.1)
                                        ((en.trans f.toEquiv) h.2.2)).comp
                                    (MetaMathlibExt.vp ((en.trans f.toEquiv) y)
                                      ((en.trans f.toEquiv) h.2.1)
                                      ((en.trans f.toEquiv) h.2.2)) +
                                  (MetaMathlibExt.vp ((en.trans f.toEquiv) y)
                                    ((en.trans f.toEquiv) h.2.1)
                                    ((en.trans f.toEquiv) h.2.2)) =
                                ((MetaMathlibExt.up ((en.trans f.toEquiv) x)
                                          ((en.trans f.toEquiv) h.1)).comp
                                      (MetaMathlibExt.up ((en.trans f.toEquiv) x)
                                        ((en.trans f.toEquiv) h.1))).comp
                                  (MetaMathlibExt.up ((en.trans f.toEquiv) x)
                                    ((en.trans f.toEquiv) h.1))) ↔
                            x = 0 ∧ (h.1 = 2 ∨ h.1 = 4 ∨ h.1 = 6) ∧ h.2.1 = 0 ∧ h.2.2 = 0) ∧
                        (∀ a : Fin 8,
                          MetaMathlibExt.cub ((en.trans f.toEquiv) x)
                                ((en.trans f.toEquiv) a) =
                              0 ↔
                            x = 0 ∧ (a = 2 ∨ a = 4 ∨ a = 6))
  have add1 (x : E) : f x + 1 = f (x + 1) := by rw [map_add, map_one]
  simp_rw [commOK, curveOK];
  simp only [Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, commC,
    curveC, MetaMathlibExt.cub, add1, ← map_pow, ← map_mul, ← map_add, map_eq_zero,
    f.map_eq_one_iff, EmbeddingLike.apply_eq_iff_eq]
  have h := statsE; simp only [commC, curveC, MetaMathlibExt.cub] at h; convert! h using 35

end MetaMathlibExt
