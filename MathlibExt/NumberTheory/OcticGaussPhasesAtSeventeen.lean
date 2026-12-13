/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # The octic Gauss phases at seventeen -/

namespace MetaMathlibExt
open Finset
private instance primeSeventeenOctic : Fact (Nat.Prime 17) :=
  ⟨by decide⟩

private abbrev F :=
  ZMod 17

private def log8 (x : F) : ZMod 8 :=
  ![0, 0, 6, 1, 4, 5, 7, 3, 2, 2, 3, 7, 5, 4, 1, 6, 0] ⟨x.val, x.val_lt⟩

private noncomputable def η (x : F) : ℂ :=
  if x = 0 then 0 else ZMod.stdAddChar (log8 x)

private noncomputable def χ : MulChar F ℂ
    where
  toFun := η
  map_one' := by change ZMod.stdAddChar (0 : ZMod 8) = 1; exact AddChar.map_zero_eq_one _
  map_mul' x
    y := by
    by_cases hx : x = 0; · subst x; simp [η]
    by_cases hy : y = 0; · subst y; simp [η]
    have table : ∀ x y : F, x ≠ 0 → y ≠ 0 → log8 (x * y) = log8 x + log8 y := by
      decide +kernel
    simp [η, hx, hy, mul_ne_zero hx hy, table x y hx hy, AddChar.map_add_eq_mul]
  map_nonunit' a h := by rw [isUnit_iff_ne_zero, not_not] at h; subst a; simp [η]

private noncomputable abbrev w : ℂ :=
  ZMod.stdAddChar (1 : ZMod 8)

private theorem prim : IsPrimitiveRoot w 8 := by
  have e : w = Complex.exp (2 * Real.pi * Complex.I / 8) := by
    simpa [w] using ZMod.stdAddChar_coe (N := 8) (1 : ℤ)
  rw [e]; exact Complex.isPrimitiveRoot_exp 8 (by decide)

private theorem cp (t : ZMod 8) : ZMod.stdAddChar t = w ^ t.val := by
  have h : t.val • (1 : ZMod 8) = t := by simp
  exact
    (congrArg ZMod.stdAddChar h.symm).trans
      ((ZMod.stdAddChar : AddChar (ZMod 8) ℂ).map_nsmul_eq_pow t.val 1)

private theorem chiVal (x : F) : χ x = if x = 0 then 0 else w ^ (log8 x).val := by
  change η x = _; unfold η; split_ifs; · rfl
  exact cp _

private theorem at3 : χ (3 : F) = w := by rw [chiVal]; change w ^ 1 = w; apply pow_one

private theorem fourth : w ^ 4 = -1 :=
  (prim.pow_of_dvd (p := 4) (by decide) (by decide) :
      IsPrimitiveRoot (w ^ 4) 2).eq_neg_one_of_two_right

private theorem jcal (n : ℕ) (hn : n ≠ 0) :
    jacobiSum (χ ^ n) (χ ^ n) =
      ∑ j : Fin 17,
        let i := ((ZMod.finEquiv 17) j)
        let e (x : F) := if x = 0 then (0 : ℂ) else w ^ (log8 x).val
        (e i) ^ n * (e (1 - i)) ^ n := by
  unfold jacobiSum; rw [← (ZMod.finEquiv 17).toEquiv.sum_comp];
  simp_rw [MulChar.pow_apply' _ hn, chiVal]; rfl

private theorem jacobies :
    jacobiSum χ χ = -3 - 2 * w - 2 * w ^ 3 ∧ jacobiSum (χ ^ 2) (χ ^ 2) = -1 + 4 * w ^ 2 := by
  have rule : w ^ 4 + 1 = 0 := by rw [fourth]; ring
  constructor
  · have h := jcal 1 (by decide); rw [pow_one] at h; rw [h]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change
      0 ^ 1 * (w ^ 0) ^ 1 +
          ((w ^ 0) ^ 1 * 0 ^ 1 +
            ((w ^ 6) ^ 1 * (w ^ 0) ^ 1 +
              ((w ^ 1) ^ 1 * (w ^ 6) ^ 1 +
                ((w ^ 4) ^ 1 * (w ^ 1) ^ 1 +
                  ((w ^ 5) ^ 1 * (w ^ 4) ^ 1 +
                    ((w ^ 7) ^ 1 * (w ^ 5) ^ 1 +
                      ((w ^ 3) ^ 1 * (w ^ 7) ^ 1 +
                        ((w ^ 2) ^ 1 * (w ^ 3) ^ 1 +
                          ((w ^ 2) ^ 1 * (w ^ 2) ^ 1 +
                            ((w ^ 3) ^ 1 * (w ^ 2) ^ 1 +
                              ((w ^ 7) ^ 1 * (w ^ 3) ^ 1 +
                                ((w ^ 5) ^ 1 * (w ^ 7) ^ 1 +
                                  ((w ^ 4) ^ 1 * (w ^ 5) ^ 1 +
                                    ((w ^ 1) ^ 1 * (w ^ 4) ^ 1 +
                                      ((w ^ 6) ^ 1 * (w ^ 1) ^ 1 +
                                        ((w ^ 0) ^ 1 * (w ^ 6) ^ 1 + 0)))))))))))))))) =
        _
    linear_combination
      (2 * w ^ 8 + 2 * w ^ 6 + 2 * w ^ 5 - 2 * w ^ 4 + 2 * w ^ 3 + 2 * w ^ 1 + 3 * w ^ 0) *
        rule
  · rw [jcal 2 (by decide)]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change
      0 ^ 2 * (w ^ 0) ^ 2 +
          ((w ^ 0) ^ 2 * 0 ^ 2 +
            ((w ^ 6) ^ 2 * (w ^ 0) ^ 2 +
              ((w ^ 1) ^ 2 * (w ^ 6) ^ 2 +
                ((w ^ 4) ^ 2 * (w ^ 1) ^ 2 +
                  ((w ^ 5) ^ 2 * (w ^ 4) ^ 2 +
                    ((w ^ 7) ^ 2 * (w ^ 5) ^ 2 +
                      ((w ^ 3) ^ 2 * (w ^ 7) ^ 2 +
                        ((w ^ 2) ^ 2 * (w ^ 3) ^ 2 +
                          ((w ^ 2) ^ 2 * (w ^ 2) ^ 2 +
                            ((w ^ 3) ^ 2 * (w ^ 2) ^ 2 +
                              ((w ^ 7) ^ 2 * (w ^ 3) ^ 2 +
                                ((w ^ 5) ^ 2 * (w ^ 7) ^ 2 +
                                  ((w ^ 4) ^ 2 * (w ^ 5) ^ 2 +
                                    ((w ^ 1) ^ 2 * (w ^ 4) ^ 2 +
                                      ((w ^ 6) ^ 2 * (w ^ 1) ^ 2 +
                                        ((w ^ 0) ^ 2 * (w ^ 6) ^ 2 + 0)))))))))))))))) =
        _
    linear_combination
      (2 * w ^ 20 + 2 * w ^ 14 + 2 * w ^ 8 + 4 * w ^ 6 - 1 * w ^ 4 - 4 * w ^ 2 + 1 * w ^ 0) *
        rule

private noncomputable abbrev G (a : F) :=
  gaussSum χ (ZMod.stdAddChar.mulShift a)

private theorem neχ (n : ℕ) (hp : n ≠ 0) (hl : n < 8) : χ ^ n ≠ 1 := by
  intro e; have h := congrArg (fun γ : MulChar F ℂ ↦ γ 3) e
  rw [MulChar.pow_apply' _ hp, at3,
    MulChar.one_apply (isUnit_iff_ne_zero.mpr (by decide : (3 : F) ≠ 0))] at h
  exact prim.pow_ne_one_of_pos_of_lt hp hl h

private theorem order8 : χ ^ 8 = 1 := by
  ext x
  rw [MulChar.pow_apply' _ (by decide), MulChar.one_apply x.isUnit, chiVal,
    ite_eq_right x.ne_zero, ← pow_mul, mul_comm, pow_mul, prim.pow_eq_one, one_pow]

private theorem power8 :
    (G 1) ^ 8 = 17 * (jacobiSum χ χ) ^ 4 * (jacobiSum (χ ^ 2) (χ ^ 2)) ^ 2 := by
  let ψ := (ZMod.stdAddChar : AddChar F ℂ)
  have ga (γ : MulChar F ℂ) (h : γ ^ 2 ≠ 1) :
    gaussSum γ ψ ^ 2 = gaussSum (γ ^ 2) ψ * jacobiSum γ γ := by
    simpa only [pow_two] using
      (jacobiSum_mul_nontrivial (by simpa only [← pow_two] using h) ψ).symm
  have e0 := ga χ (neχ 2 (by decide) (by decide));
  have e1 := ga (χ ^ 2) (by rw [← pow_mul]; exact neχ 4 (by decide) (by decide))
  have q : (χ ^ 4).IsQuadratic :=
    MulChar.isQuadratic_iff_sq_eq_one.mpr (by rw [← pow_mul]; exact order8)
  have sign : (χ ^ 4) (-1) = 1 := by
    rw [MulChar.pow_apply' _ (by decide), chiVal]
    change (w ^ 0) ^ 4 = 1; simp
  have e2 := gaussSum_sq (neχ 4 (by decide) (by decide)) q (ZMod.isPrimitive_stdAddChar 17)
  rw [sign, ZMod.card] at e2
  have std : G 1 = gaussSum χ ψ := by simp [G, ψ, AddChar.mulShift_one]
  rw [std];
  rw [show 8 = 2 * 2 * 2 by decide, pow_mul, pow_mul, e0, mul_pow, e1, ← pow_mul χ 2 2,
    mul_pow, mul_pow, e2];
  ring

private theorem nontrivial : χ ≠ 1 := by
  simpa only [pow_one] using neχ 1 (by decide) (by decide)

private theorem size1 : ‖G 1‖ = Real.sqrt 17 := by
  let ψ := (ZMod.stdAddChar : AddChar F ℂ)
  have h := gaussSum_mul_gaussSum_eq_card nontrivial (ZMod.isPrimitive_stdAddChar 17)
  rw [← star_gaussSum_eq, Complex.star_def, Complex.mul_conj', ZMod.card] at h
  have sq : ‖gaussSum χ ψ‖ ^ 2 = 17 := by exact_mod_cast h
  simp only [G, AddChar.mulShift_one]; apply Eq.symm;
  apply (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (norm_nonneg _)).mpr
  simpa [pow_two, ψ] using sq.symm

private theorem scale (a : F) (h : a ≠ 0) : G a = (χ a)⁻¹ * G 1 := by
  let u := Units.mk0 a h
  simpa only [G, AddChar.mulShift_one, MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv,
    Units.val_mk0, u] using gaussSum_mulShift_eq χ ZMod.stdAddChar u

private theorem phased (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) : G a = G b ↔ a = b ∨ a = -b := by
  have nz : G 1 ≠ 0 := by
    intro z; have h := size1; rw [z, norm_zero] at h
    exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 17)).ne h
  rw [scale a ha, scale b hb, mul_left_inj' nz, inv_inj, chiVal, chiVal, ite_eq_right ha,
    ite_eq_right hb]
  have logeq : w ^ (log8 a).val = w ^ (log8 b).val ↔ log8 a = log8 b := by
    constructor
    · intro h; apply ZMod.val_injective; exact prim.pow_inj (log8 a).val_lt (log8 b).val_lt h
    · intro h; rw [h]
  rw [logeq];
  exact
    (by decide +kernel : ∀ a b : F, a ≠ 0 → b ≠ 0 → (log8 a = log8 b ↔ a = b ∨ a = -b)) a b ha
      hb

private theorem size (a : F) (ha : a ≠ 0) : ‖G a‖ = Real.sqrt 17 := by
  have h : ‖χ a‖ = 1 := by change ‖η a‖ = 1; rw [η, ite_eq_right ha]; exact Circle.norm_coe _
  rw [scale a ha, norm_mul, norm_inv, h, inv_one, one_mul, size1]

private theorem eight : ((univ.erase (0 : F)).image G).card = 8 := by
  classical
  let f (j : Fin 8) : F := 3 ^ j.val
  have nz (j : Fin 8) : f j ≠ 0 := pow_ne_zero _ (by decide)
  have inj : Function.Injective (G ∘ f) := by
    intro i j h
    exact
      (by decide +kernel : ∀ i j : Fin 8, f i = f j ∨ f i = -f j → i = j) i j
        ((phased _ _ (nz i) (nz j)).mp h)
  have eq : (univ.erase (0 : F)).image G = univ.image (G ∘ f) := by
    ext x; constructor
    · intro h; obtain ⟨a, ha, rfl⟩ := mem_image.mp h; have na : a ≠ 0 := (mem_erase.mp ha).1
      obtain ⟨j, hj⟩ : ∃ j : Fin 8, f j = a ∨ f j = -a :=
        (by decide +kernel : ∀ a : F, a ≠ 0 → ∃ j : Fin 8, f j = a ∨ f j = -a) a na
      exact mem_image.mpr ⟨j, mem_univ _, (phased _ _ (nz j) na).mpr hj⟩
    · intro h; obtain ⟨j, _, rfl⟩ := mem_image.mp h;
      exact mem_image.mpr ⟨f j, mem_erase.mpr ⟨nz j, mem_univ _⟩, rfl⟩
  rw [eq, Finset.card_image_of_injective _ inj, card_univ, Fintype.card_fin]

/-- **The eight Gauss phases of the octic character modulo seventeen**

Let $w=e^{2\pi i/8}$, $\chi(0)=0$ and $\chi(3)=w$. Write
$G(a)=\sum_{x\in\mathbb F_{17}}\chi(x)e^{2\pi iax/17}$ and
$J(\theta)=\sum_x\theta(x)\theta(1-x)$. Then $J(\chi)=-3-2w-2w^3$ and
$J(\chi^2)=-1+4w^2$. In particular
$G(1)^8=17J(\chi)^4J(\chi^2)^2=73185-2856w+39032w^2-9384w^3$.
For $a\ne0$ we have $G(a)=\chi(a)^{-1}G(1)$ and $|G(a)|=\sqrt{17}$, whereas $G(0)=0$.
The sixteen nonzero frequencies give eight values: two agree exactly at $a=\pm b$.

Source: Emmanuel Kowalski, [Exponential sums over finite fields: elementary methods](https://people.math.ethz.ch/~kowalski/exponential-sums-elementary.pdf#page=25),
§§2.1, 2.3, pp. 17–18, 23–25, especially (2.11). The octic evaluations specialize the Gauss–Jacobi
identity.

Source: posed as an exercise in Emmanuel Kowalski, [Arithmetic Randonnée](https://people.math.ethz.ch/~kowalski/probabilistic-number-theory.pdf#page=188),
Exercise C.6.5, pp. 184–185. -/
public theorem octic_gauss_phases_at_seventeen :
    let w := ZMod.stdAddChar (1 : ZMod 8)
    ∃ γ : MulChar (ZMod 17) ℂ,
      γ 3 = w ∧
        (∀ δ : MulChar (ZMod 17) ℂ, δ 3 = w → δ = γ) ∧
          let G (a : ZMod 17) := ∑ x : ZMod 17, γ x * ZMod.stdAddChar (a * x)
          let J (θ : MulChar (ZMod 17) ℂ) := ∑ x : ZMod 17, θ x * θ (1 - x)
          J γ = -3 - 2 * w - 2 * w ^ 3 ∧
            J (γ ^ 2) = -1 + 4 * w ^ 2 ∧
              G 1 ^ 8 = 17 * (J γ) ^ 4 * (J (γ ^ 2)) ^ 2 ∧
                G 1 ^ 8 = 73185 - 2856 * w + 39032 * w ^ 2 - 9384 * w ^ 3 ∧
                  G 0 = 0 ∧
                    (∀ a : ZMod 17, a ≠ 0 → G a = (γ a)⁻¹ * G 1 ∧ ‖G a‖ = Real.sqrt 17) ∧
                      (∀ a b : ZMod 17, a ≠ 0 → b ≠ 0 → (G a = G b ↔ a = b ∨ a = -b)) ∧
                        ((univ.erase (0 : ZMod 17)).image G).card = 8 := by
  intro u;
  refine
    ⟨χ, at3, ?_, jacobies.1, jacobies.2, power8, ?_, ?_, fun a h ↦ ⟨scale a h, size a h⟩,
      phased, eight⟩
  · intro δ e; ext a;
    obtain ⟨j, h⟩ : ∃ j : Fin 16, (3 : F) ^ j.val = a :=
      (by decide +kernel : ∀ a : F, a ≠ 0 → ∃ j : Fin 16, (3 : F) ^ j.val = a) a a.ne_zero
    rw [← h, map_pow, map_pow, e, at3]
  · change G 1 ^ 8 = _; rw [power8, jacobies.1, jacobies.2];
    change _ = 73185 - 2856 * w + 39032 * w ^ 2 - 9384 * w ^ 3
    have rule : w ^ 4 + 1 = 0 := by rw [fourth]; ring
    linear_combination
      ((-71808 + 6528 * w - 46376 * w ^ 2 - 14688 * w ^ 3 + 72080 * w ^ 4 + 14688 * w ^ 5 +
                    48960 * w ^ 6 +
                  65280 * w ^ 7 +
                13328 * w ^ 8 +
              26112 * w ^ 9 +
            15232 * w ^ 10 +
          4352 * w ^ 12)) *
        rule
  · exact (show G 0 = 0 by rw [G, AddChar.mulShift_zero, gaussSum_one_right nontrivial])

end MetaMathlibExt
