/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Five isotropic pencils on the logarithmic polylogarithm locus
-/
namespace LogarithmicResonancePencils
open Polynomial Finset
private abbrev V (K : Type*) :=
  Fin 5 → K

private def minor {K : Type*} [CommRing K] (u v : V K) (i j : Fin 5) : K :=
  u i * v j - u j * v i

private def A {K : Type*} [CommRing K] (j : Fin 5) : V K :=
  ![![0, 0, -1, 0, 0], ![0, 0, -1, 0, 1], ![0, 0, 0, -1, 0], ![0, 0, 0, -1, 1],
      ![0, 0, 0, 0, -1]]
    j

private def B {K : Type*} [CommRing K] (j : Fin 5) : V K :=
  ![![1, 0, 0, 0, 0], ![1, 0, 0, 1, -1], ![0, 1, 0, 0, 0], ![0, 1, 1, 0, -1],
      ![1, 1, 0, 0, 0]]
    j

private def plane {K : Type*} [Field K] (j : Fin 5) (u : V K) : Prop :=
  ∃ a b : K, ∀ k, u k = a * A j k + b * B j k

private def line {K : Type*} [Field K] (u v : V K) : Prop :=
  ∃ a : K, ∀ k, v k = a * u k

private def eqs {K : Type*} [CommRing K] (u v : V K) : Fin 7 → K :=
  let m := minor u v
  ![(m 0 1), (-(m 0 1) + -(m 0 3)), (-(m 0 1) + m 1 2),
    (m 0 3 + -(m 0 4) + -(m 1 2) + m 1 4 + m 2 3),
    (m 0 1 + m 0 3 + m 0 4 + -(m 1 4) + -(m 3 4)),
    (m 0 1 + m 0 4 + -(m 1 2) + -(m 1 4) + m 2 4),
    (-(m 0 1) + -(m 0 3) + -(m 0 4) + m 1 2 + m 1 4 + -(m 2 3) + -(m 2 4) + m 3 4)]

private abbrev Poly (K : Type*) [Field K] :=
  (K[X])[X]

private abbrev Fr (K : Type*) [Field K] :=
  FractionRing (Poly K)

private noncomputable def X₀ {K : Type*} [Field K] : Fr K :=
  algebraMap (Poly K) _ (C (X : K[X]))

private noncomputable def Y₀ {K : Type*} [Field K] : Fr K :=
  algebraMap (Poly K) _ X

private noncomputable def emb {K : Type*} [Field K] (a : K) : Fr K :=
  algebraMap (Poly K) _ (C (C a))

private def rx {K : Type*} [Field K] (u : V K) (x y : K) : K :=
  u 0 / x - u 2 / (1 - x) - u 4 * y / (1 - x * y)

private def ry {K : Type*} [Field K] (u : V K) (x y : K) : K :=
  u 1 / y - u 3 / (1 - y) - u 4 * x / (1 - x * y)

private noncomputable def wedge {K : Type*} [Field K] (u v : V K) : Fr K :=
  let x := X₀
  let y := Y₀
  let f := emb ∘ u
  let g := emb ∘ v
  rx f x y * ry g x y - rx g x y * ry f x y

private noncomputable def num {K : Type*} [Field K] (h : Fin 7 → K) : Poly K :=
  C ((monomial 0) (h 0)) * X ^ 0 + C ((monomial 0) (h 1)) * X ^ 1 +
            C ((monomial 1) (h 2)) * X ^ 0 +
          C ((monomial 1) (h 3)) * X ^ 1 +
        C ((monomial 1) (h 4)) * X ^ 2 +
      C ((monomial 2) (h 5)) * X ^ 1 +
    C ((monomial 2) (h 6)) * X ^ 2

private lemma coefficients {K : Type*} [Field K] (h : Fin 7 → K) :
    num h = 0 ↔ ∀ j, h j = 0 := by
  constructor
  · intro e j; fin_cases j
    · have eq := congrArg (fun z : Poly K => (z.coeff 0).coeff 0) e
      simp only [num, coeff_add, coeff_C_mul, coeff_X_pow, coeff_zero] at eq
      norm_num at eq; exact eq
    · have eq := congrArg (fun z : Poly K => (z.coeff 1).coeff 0) e
      simp only [num, coeff_add, coeff_C_mul, coeff_X_pow, coeff_zero] at eq
      norm_num at eq; exact eq
    · have eq := congrArg (fun z : Poly K => (z.coeff 0).coeff 1) e
      simp only [num, coeff_add, coeff_C_mul, coeff_X_pow, coeff_zero] at eq
      norm_num at eq; exact eq
    · have eq := congrArg (fun z : Poly K => (z.coeff 1).coeff 1) e
      simp only [num, coeff_add, coeff_C_mul, coeff_X_pow, coeff_zero] at eq
      norm_num at eq; exact eq
    · have eq := congrArg (fun z : Poly K => (z.coeff 2).coeff 1) e
      simp only [num, coeff_add, coeff_C_mul, coeff_X_pow, coeff_zero] at eq
      norm_num at eq; exact eq
    · have eq := congrArg (fun z : Poly K => (z.coeff 1).coeff 2) e
      simp only [num, coeff_add, coeff_C_mul, coeff_X_pow, coeff_zero] at eq
      norm_num at eq; exact eq
    · have eq := congrArg (fun z : Poly K => (z.coeff 2).coeff 2) e
      simp only [num, coeff_add, coeff_C_mul, coeff_X_pow, coeff_zero] at eq
      norm_num at eq; exact eq
  · intro e; simp [num, e]

private lemma denominator {K : Type*} [Field K] :
    let x : Fr K := X₀
    let y : Fr K := Y₀
    x ≠ 0 ∧ y ≠ 0 ∧ 1 - x ≠ 0 ∧ 1 - y ≠ 0 ∧ 1 - x * y ≠ 0 := by
  let F := algebraMap (Poly K) (Fr K)
  have inj : Function.Injective F := IsFractionRing.injective (Poly K) (Fr K)
  have eq : ∀ a : Poly K, F a ≠ 0 ↔ a ≠ 0 := fun a => inj.ne_iff' (map_zero F)
  change F (C X) ≠ 0 ∧ F X ≠ 0 ∧ 1 - F (C X) ≠ 0 ∧ 1 - F X ≠ 0 ∧ 1 - F (C X) * F X ≠ 0
  rw [← map_mul, ← map_one F, ← map_sub, ← map_sub, ← map_sub]; simp only [eq]
  refine ⟨Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero, Polynomial.X_ne_zero, ?_, ?_, ?_⟩
  · intro h; have e := congrArg (fun f : Poly K => (f.coeff 0).coeff 0) h; simp at e
  · intro h; have e := congrArg (fun f : Poly K => f.coeff 0) h; simp at e
  · intro h; have e := congrArg (fun f : Poly K => f.coeff 0) h; simp at e

private def evalN {K : Type*} [CommRing K] (h : Fin 7 → K) (x y : K) : K :=
  h 0 * x ^ 0 * y ^ 0 + h 1 * x ^ 0 * y ^ 1 + h 2 * x ^ 1 * y ^ 0 + h 3 * x ^ 1 * y ^ 1 +
        h 4 * x ^ 1 * y ^ 2 +
      h 5 * x ^ 2 * y ^ 1 +
    h 6 * x ^ 2 * y ^ 2

private lemma coordinateEval {K : Type*} [Field K] (h : Fin 7 → K) :
    algebraMap (Poly K) (Fr K) (num h) = evalN (emb ∘ h) X₀ Y₀ := by
  simp only [num, evalN, ← C_mul_X_pow_eq_monomial, map_add, map_mul, map_pow,
    Function.comp_apply, X₀, Y₀, emb]

private lemma transport {K : Type*} [Field K] (u v : V K) :
    (emb ∘ eqs u v) = eqs (emb ∘ u) (emb ∘ v) := by
  funext j
  fin_cases j <;> dsimp [eqs, Function.comp_apply, emb, minor] <;> simp

private lemma identity {K : Type*} [Field K] (u v : V K) (x y : K) (nx : x ≠ 0)
    (ny : y ≠ 0) (na : 1 - x ≠ 0) (nb : 1 - y ≠ 0) (nc : 1 - x * y ≠ 0) :
    (rx u x y * ry v x y - rx v x y * ry u x y) *
        (x * y * (1 - x) * (1 - y) * (1 - x * y)) =
      evalN (eqs u v) x y :=
  by dsimp [rx, ry, evalN, eqs, minor]; field_simp [nx, ny, na, nb, nc]; ring

private lemma rational {K : Type*} [Field K] (u v : V K) :
    wedge u v = 0 ↔ ∀ j, eqs u v j = 0 := by
  let x : Fr K := X₀; let y : Fr K := Y₀; let F := algebraMap (Poly K) (Fr K)
  have inj : Function.Injective F := IsFractionRing.injective (Poly K) (Fr K)
  obtain ⟨nx, ny, na, nb, nc⟩ := denominator (K := K)
  let d := x * y * (1 - x) * (1 - y) * (1 - x * y)
  have nd : d ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero nx ny) na) nb) nc
  have e : wedge u v * d = F (num (eqs u v)) := by
    rw [show F (num (eqs u v)) = _ from coordinateEval (eqs u v), transport]
    exact identity _ _ x y nx ny na nb nc
  rw [← coefficients, ← inj.eq_iff, map_zero, ← e, mul_eq_zero, or_iff_left nd]

private lemma pl {K : Type*} [CommRing K] (u v : V K) (i j k l : Fin 5) :
    let m := minor u v
    m i j * m k l - m i k * m j l + m i l * m j k = 0 :=
  by unfold minor; ring

private def mineq {K : Type*} [CommRing K] (u v a b : V K) (c : K) : Prop :=
  ∀ i j, minor u v i j = c * minor a b i j

private lemma zeroLine {K : Type*} [Field K] (u v : V K) (hu : ∃ j, u j ≠ 0)
    (hz : ∀ i j, minor u v i j = 0) : line u v := by
  obtain ⟨j, h⟩ := hu
  refine ⟨v j / u j, ?_⟩; intro k; have z := hz j k; unfold minor at z; field_simp
  linear_combination z

private lemma inSpan {K : Type*} [Field K] (u v a b : V K) (c : K) (hc : c ≠ 0)
    (e : mineq u v a b c) (r t : Fin 5) (h : minor a b r t ≠ 0) :
    (∃ s w : K, ∀ k, u k = s * a k + w * b k) ∧
      (∃ s w : K, ∀ k, v k = s * a k + w * b k) := by
  have one (z : V K)
    (rel : ∀ k, z k * minor u v r t = z r * minor u v k t + z t * minor u v r k) :
    ∃ s w : K, ∀ k, z k = s * a k + w * b k := by
    refine
      ⟨(z r * b t - z t * b r) / minor a b r t, (a r * z t - a t * z r) / minor a b r t,
        ?_⟩
    intro k; have q := rel k; rw [e r t, e k t, e r k] at q
    field_simp [h]; apply (mul_left_cancel₀ hc); unfold minor at *; linear_combination q
  constructor <;> apply one <;> intro k <;> unfold minor <;> ring

private def mat {K : Type*} [CommRing K] (a b c d : K) : Fin 5 → Fin 5 → K :=
  ![![0, 0, a, 0, c + d], ![0, 0, 0, b, c], ![-a, 0, 0, d, -d], ![0, -b, -d, 0, d],
    ![-c - d, -c, d, -d, 0]]

private lemma chart {K : Type*} [Field K] (u v : V K) (h : ∀ j, eqs u v j = 0) :
    let m := minor u v
    ∀ i j, m i j = mat (m 0 2) (m 1 3) (m 1 4) (m 2 3) i j := by
  dsimp only
  let m := minor u v
  have h0 : (m 0 1) = 0 := h 0
  have h1 : -(m 0 1) + -(m 0 3) = 0 := h 1
  have h2 : -(m 0 1) + (m 1 2) = 0 := h 2
  have h3 : (m 0 3) + -(m 0 4) + -(m 1 2) + (m 1 4) + (m 2 3) = 0 := h 3
  have h4 : (m 0 1) + (m 0 3) + (m 0 4) + -(m 1 4) + -(m 3 4) = 0 := h 4
  have h5 : (m 0 1) + (m 0 4) + -(m 1 2) + -(m 1 4) + (m 2 4) = 0 := h 5
  have h6 :
    -(m 0 1) + -(m 0 3) + -(m 0 4) + (m 1 2) + (m 1 4) + -(m 2 3) + -(m 2 4) + (m 3 4) =
      0 :=
    h 6
  intro i j; fin_cases i <;> fin_cases j
  · change minor u v _ _ = 0; unfold minor; ring
  · change m 0 1 = 0; linear_combination (1) * h0
  · change m 0 2 = (m 0 2); ring
  · change m 0 3 = 0; linear_combination (-1) * h0 + (-1) * h1
  · change m 0 4 = (m 1 4) + (m 2 3)
    linear_combination (-2) * h0 + (-1) * h1 + (-1) * h2 + (-1) * h3
  · change m 1 0 = 0; unfold m minor at *; linear_combination (-1) * h0
  · change minor u v _ _ = 0; unfold minor; ring
  · change m 1 2 = 0; linear_combination (1) * h0 + (1) * h2
  · change m 1 3 = (m 1 3); ring
  · change m 1 4 = (m 1 4); ring
  · change m 2 0 = -(m 0 2); unfold m minor at *; ring
  · change m 2 1 = 0; unfold m minor at *; linear_combination (-1) * h0 + (-1) * h2
  · change minor u v _ _ = 0; unfold minor; ring
  · change m 2 3 = (m 2 3); ring
  · change m 2 4 = -(m 2 3)
    linear_combination (2) * h0 + (1) * h1 + (2) * h2 + (1) * h3 + (1) * h5
  · change m 3 0 = 0; unfold m minor at *; linear_combination (1) * h0 + (1) * h1
  · change m 3 1 = -(m 1 3); unfold m minor at *; ring
  · change m 3 2 = -(m 2 3); unfold m minor at *; ring
  · change minor u v _ _ = 0; unfold minor; ring
  · change m 3 4 = (m 2 3)
    linear_combination (-2) * h0 + (-2) * h1 + (-1) * h2 + (-1) * h3 + (-1) * h4
  · change m 4 0 = -(m 1 4) - (m 2 3); unfold m minor at *
    linear_combination (2) * h0 + (1) * h1 + (1) * h2 + (1) * h3
  · change m 4 1 = -(m 1 4); unfold m minor at *; ring
  · change m 4 2 = (m 2 3); unfold m minor at *
    linear_combination (-2) * h0 + (-1) * h1 + (-2) * h2 + (-1) * h3 + (-1) * h5
  · change m 4 3 = -(m 2 3); unfold m minor at *
    linear_combination (2) * h0 + (2) * h1 + (1) * h2 + (1) * h3 + (1) * h4
  · change minor u v _ _ = 0; unfold minor; ring

private lemma classify {K : Type*} [Field K] (a b c d : K) (h1 : a * b = 0)
    (h2 : a * c = 0) (h3 : b * (c + d) = 0) (h4 : d * (a + c + d) = 0)
    (h5 : d * (b + c) = 0) :
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
      (a ≠ 0 ∧ b = 0 ∧ c = 0 ∧ (d = 0 ∨ d = -a)) ∨
        (b ≠ 0 ∧ a = 0 ∧ ((c = 0 ∧ d = 0) ∨ (c = -b ∧ d = b))) ∨
          (c ≠ 0 ∧ a = 0 ∧ b = 0 ∧ d = 0) := by
  by_cases ha : a = 0
  · subst a; by_cases hb : b = 0
    · subst b
      have hd : d = 0 := by
        by_contra ne; have ec := (mul_eq_zero.mp h5).resolve_left ne
        have e := (mul_eq_zero.mp h4).resolve_left ne; apply ne; linear_combination e - ec
      by_cases hc : c = 0
      · exact Or.inl ⟨rfl, rfl, hc, hd⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hc, rfl, rfl, hd⟩))
    · have z := (mul_eq_zero.mp h3).resolve_left hb
      refine Or.inr (Or.inr (Or.inl ⟨hb, rfl, ?_⟩)); by_cases hd : d = 0
      · exact Or.inl ⟨by linear_combination z - hd, hd⟩
      · have t := (mul_eq_zero.mp h5).resolve_left hd
        exact Or.inr ⟨by linear_combination t, by linear_combination z - t⟩
  · have hb := (mul_eq_zero.mp h1).resolve_left ha
    have hc := (mul_eq_zero.mp h2).resolve_left ha; subst b; subst c
    refine Or.inr (Or.inl ⟨ha, rfl, rfl, ?_⟩); rcases mul_eq_zero.mp h4 with hd | hs
    · exact Or.inl hd
    · exact Or.inr (by linear_combination hs)

private lemma split {K : Type*} [Field K] (u v : V K) (hu : ∃ j, u j ≠ 0) :
    wedge u v = 0 → line u v ∨ ∃ j : Fin 5, plane j u ∧ plane j v := by
  intro e; have h := chart u v ((rational u v).mp e); let m := minor u v; let a := m 0 2
  let b := m 1 3; let c := m 1 4; let d := m 2 3
  change ∀ i j, m i j = mat a b c d i j at h
  have p0 := pl u v 0 1 2 3
  change m 0 1 * m 2 3 - m 0 2 * m 1 3 + m 0 3 * m 1 2 = 0 at p0; simp only [h] at p0
  have p1 := pl u v 0 1 2 4
  change m 0 1 * m 2 4 - m 0 2 * m 1 4 + m 0 4 * m 1 2 = 0 at p1; simp only [h] at p1
  have p2 := pl u v 0 1 3 4
  change m 0 1 * m 3 4 - m 0 3 * m 1 4 + m 0 4 * m 1 3 = 0 at p2; simp only [h] at p2
  have p3 := pl u v 0 2 3 4
  change m 0 2 * m 3 4 - m 0 3 * m 2 4 + m 0 4 * m 2 3 = 0 at p3; simp only [h] at p3
  have p4 := pl u v 1 2 3 4
  change m 1 2 * m 3 4 - m 1 3 * m 2 4 + m 1 4 * m 2 3 = 0 at p4; simp only [h] at p4
  change (0) * (d) - (a) * (b) + (0) * (0) = 0 at p0
  have f0 : a * b = 0 := by linear_combination -p0
  change (0) * (-d) - (a) * (c) + (c + d) * (0) = 0 at p1
  have f1 : a * c = 0 := by linear_combination -p1
  change (0) * (d) - (0) * (c) + (c + d) * (b) = 0 at p2
  have f2 : b * (c + d) = 0 := by linear_combination p2
  change (a) * (d) - (0) * (-d) + (c + d) * (d) = 0 at p3
  have f3 : d * (a + c + d) = 0 := by linear_combination p3
  change (0) * (d) - (b) * (-d) + (c) * (d) = 0 at p4
  have f4 : d * (b + c) = 0 := by linear_combination p4
  rcases classify a b c d f0 f1 f2 f3 f4 with ⟨ha, hb, hc, hd⟩ | ⟨ne, hb, hc, hd | hd⟩ |
    ⟨ne, ha, ⟨hc, hd⟩ | ⟨hc, hd⟩⟩ | ⟨ne, ha, hb, hd⟩
  · apply Or.inl; apply zeroLine u v hu; intro i j
    rw [show minor u v i j = mat a b c d i j from h i j, ha, hb, hc, hd]
    fin_cases i <;> fin_cases j <;> simp [mat]
  · refine Or.inr ⟨0, inSpan u v (A 0) (B 0) (a) (ne) ?_ 0 2 ?_⟩
    · intro i j; rw [show minor u v i j = mat a b c d i j from h i j, hb, hc, hd]
      fin_cases i <;> fin_cases j <;> simp [mat, A, B, minor]
    · norm_num [minor, A, B]
  · refine Or.inr ⟨1, inSpan u v (A 1) (B 1) (a) (ne) ?_ 0 2 ?_⟩
    · intro i j; rw [show minor u v i j = mat a b c d i j from h i j, hb, hc, hd]
      fin_cases i <;> fin_cases j <;> simp [mat, A, B, minor]
    · norm_num [minor, A, B]
  · refine Or.inr ⟨2, inSpan u v (A 2) (B 2) (b) (ne) ?_ 1 3 ?_⟩
    · intro i j; rw [show minor u v i j = mat a b c d i j from h i j, ha, hc, hd]
      fin_cases i <;> fin_cases j <;> simp [mat, A, B, minor]
    · norm_num [minor, A, B]
  · refine Or.inr ⟨3, inSpan u v (A 3) (B 3) (b) (ne) ?_ 1 3 ?_⟩
    · intro i j; rw [show minor u v i j = mat a b c d i j from h i j, ha, hc, hd]
      fin_cases i <;> fin_cases j <;> simp [mat, A, B, minor]
    · norm_num [minor, A, B]
  · refine Or.inr ⟨4, inSpan u v (A 4) (B 4) (c) (ne) ?_ 0 4 ?_⟩
    · intro i j; rw [show minor u v i j = mat a b c d i j from h i j, ha, hb, hd]
      fin_cases i <;> fin_cases j <;> simp [mat, A, B, minor]
    · norm_num [minor, A, B]

private lemma wedgeLine {K : Type*} [Field K] (u v : V K) (h : line u v) :
    wedge u v = 0 := by
  obtain ⟨a, ha⟩ := h; apply (rational u v).mpr; intro j
  have z (i k : Fin 5) : minor u v i k = 0 := by rw [minor, ha k, ha i]; ring
  fin_cases j <;> simp [eqs, z]

private lemma wedgePlane {K : Type*} [Field K] (j : Fin 5) (u v : V K) (h : plane j u)
    (g : plane j v) : wedge u v = 0 := by
  obtain ⟨a, b, h⟩ := h; obtain ⟨c, d, g⟩ := g
  apply (rational u v).mpr; intro k
  fin_cases j <;> fin_cases k <;> simp [eqs, minor, h, g, A, B] <;> ring

private def lin {K : Type*} [Field K] (j : Fin 5) (a b : K) : V K := fun k =>
  a * A j k + b * B j k

private lemma independent {K : Type*} [Field K] (i j : Fin 5) (a b c d : K)
    (e : lin i a b = lin j c d) :
    (i = j ∧ a = c ∧ b = d) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by
  have e0 := congrFun e (0 : Fin 5)
  have e1 := congrFun e (1 : Fin 5)
  have e2 := congrFun e (2 : Fin 5)
  have e3 := congrFun e (3 : Fin 5)
  have e4 := congrFun e (4 : Fin 5)
  fin_cases i <;> fin_cases j
  · change a * (0) + b * (1) = c * (0) + d * (1) at e0
    change a * (0) + b * (0) = c * (0) + d * (0) at e1
    change a * (-1) + b * (0) = c * (-1) + d * (0) at e2
    change a * (0) + b * (0) = c * (0) + d * (0) at e3
    change a * (0) + b * (0) = c * (0) + d * (0) at e4
    left; refine ⟨rfl, ?_, ?_⟩
    · linear_combination (-1) * e2
    · linear_combination (1) * e0
  · change a * (0) + b * (1) = c * (0) + d * (1) at e0
    change a * (0) + b * (0) = c * (0) + d * (0) at e1
    change a * (-1) + b * (0) = c * (-1) + d * (0) at e2
    change a * (0) + b * (0) = c * (0) + d * (1) at e3
    change a * (0) + b * (0) = c * (1) + d * (-1) at e4
    right; refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (-1) * e2 + (-1) * e3 + (-1) * e4
    · linear_combination (1) * e0 + (-1) * e3
    · linear_combination (-1) * e3 + (-1) * e4
    · linear_combination (-1) * e3
  · change a * (0) + b * (1) = c * (0) + d * (0) at e0
    change a * (0) + b * (0) = c * (0) + d * (1) at e1
    change a * (-1) + b * (0) = c * (0) + d * (0) at e2
    change a * (0) + b * (0) = c * (-1) + d * (0) at e3
    change a * (0) + b * (0) = c * (0) + d * (0) at e4
    right; refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (-1) * e2
    · linear_combination (1) * e0
    · linear_combination (1) * e3
    · linear_combination (-1) * e1
  · change a * (0) + b * (1) = c * (0) + d * (0) at e0
    change a * (0) + b * (0) = c * (0) + d * (1) at e1
    change a * (-1) + b * (0) = c * (0) + d * (1) at e2
    change a * (0) + b * (0) = c * (-1) + d * (0) at e3
    change a * (0) + b * (0) = c * (1) + d * (-1) at e4
    right; refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (1) * e1 + (-1) * e2
    · linear_combination (1) * e0
    · linear_combination (1) * e3
    · linear_combination (-1) * e1
  · change a * (0) + b * (1) = c * (0) + d * (1) at e0
    change a * (0) + b * (0) = c * (0) + d * (1) at e1
    change a * (-1) + b * (0) = c * (0) + d * (0) at e2
    change a * (0) + b * (0) = c * (0) + d * (0) at e3
    change a * (0) + b * (0) = c * (-1) + d * (0) at e4
    right; refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (-1) * e2
    · linear_combination (1) * e0 + (-1) * e1
    · linear_combination (1) * e4
    · linear_combination (-1) * e1
  · change a * (0) + b * (1) = c * (0) + d * (1) at e0
    change a * (0) + b * (0) = c * (0) + d * (0) at e1
    change a * (-1) + b * (0) = c * (-1) + d * (0) at e2
    change a * (0) + b * (1) = c * (0) + d * (0) at e3
    change a * (1) + b * (-1) = c * (0) + d * (0) at e4
    right; refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (1) * e3 + (1) * e4
    · linear_combination (1) * e3
    · linear_combination (1) * e2 + (1) * e3 + (1) * e4
    · linear_combination (-1) * e0 + (1) * e3
  · change a * (0) + b * (1) = c * (0) + d * (1) at e0
    change a * (0) + b * (0) = c * (0) + d * (0) at e1
    change a * (-1) + b * (0) = c * (-1) + d * (0) at e2
    change a * (0) + b * (1) = c * (0) + d * (1) at e3
    change a * (1) + b * (-1) = c * (1) + d * (-1) at e4
    left; refine ⟨rfl, ?_, ?_⟩
    · linear_combination (-1) * e2
    · linear_combination (1) * e0
  · change a * (0) + b * (1) = c * (0) + d * (0) at e0
    change a * (0) + b * (0) = c * (0) + d * (1) at e1
    change a * (-1) + b * (0) = c * (0) + d * (0) at e2
    change a * (0) + b * (1) = c * (-1) + d * (0) at e3
    change a * (1) + b * (-1) = c * (0) + d * (0) at e4
    right; refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (-1) * e2
    · linear_combination (1) * e0
    · linear_combination (-1) * e0 + (1) * e3
    · linear_combination (-1) * e1
  · change a * (0) + b * (1) = c * (0) + d * (0) at e0
    change a * (0) + b * (0) = c * (0) + d * (1) at e1
    change a * (-1) + b * (0) = c * (0) + d * (1) at e2
    change a * (0) + b * (1) = c * (-1) + d * (0) at e3
    change a * (1) + b * (-1) = c * (1) + d * (-1) at e4
    right; refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (1) * e1 + (-1) * e2
    · linear_combination (1) * e0
    · linear_combination (-1) * e0 + (1) * e3
    · linear_combination (-1) * e1
  · change a * (0) + b * (1) = c * (0) + d * (1) at e0
    change a * (0) + b * (0) = c * (0) + d * (1) at e1
    change a * (-1) + b * (0) = c * (0) + d * (0) at e2
    change a * (0) + b * (1) = c * (0) + d * (0) at e3
    change a * (1) + b * (-1) = c * (-1) + d * (0) at e4
    right; refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (-1) * e2
    · linear_combination (1) * e0 + (-1) * e1
    · linear_combination (1) * e0 + (-1) * e1 + (1) * e2 + (1) * e4
    · linear_combination (-1) * e1
  · change a * (0) + b * (0) = c * (0) + d * (1) at e0
    change a * (0) + b * (1) = c * (0) + d * (0) at e1
    change a * (0) + b * (0) = c * (-1) + d * (0) at e2
    change a * (-1) + b * (0) = c * (0) + d * (0) at e3
    change a * (0) + b * (0) = c * (0) + d * (0) at e4
    right; refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (-1) * e3
    · linear_combination (1) * e1
    · linear_combination (1) * e2
    · linear_combination (-1) * e0
  · change a * (0) + b * (0) = c * (0) + d * (1) at e0
    change a * (0) + b * (1) = c * (0) + d * (0) at e1
    change a * (0) + b * (0) = c * (-1) + d * (0) at e2
    change a * (-1) + b * (0) = c * (0) + d * (1) at e3
    change a * (0) + b * (0) = c * (1) + d * (-1) at e4
    right; refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (1) * e0 + (-1) * e3
    · linear_combination (1) * e1
    · linear_combination (1) * e2
    · linear_combination (-1) * e0
  · change a * (0) + b * (0) = c * (0) + d * (0) at e0
    change a * (0) + b * (1) = c * (0) + d * (1) at e1
    change a * (0) + b * (0) = c * (0) + d * (0) at e2
    change a * (-1) + b * (0) = c * (-1) + d * (0) at e3
    change a * (0) + b * (0) = c * (0) + d * (0) at e4
    left; refine ⟨rfl, ?_, ?_⟩
    · linear_combination (-1) * e3
    · linear_combination (1) * e1
  · change a * (0) + b * (0) = c * (0) + d * (0) at e0
    change a * (0) + b * (1) = c * (0) + d * (1) at e1
    change a * (0) + b * (0) = c * (0) + d * (1) at e2
    change a * (-1) + b * (0) = c * (-1) + d * (0) at e3
    change a * (0) + b * (0) = c * (1) + d * (-1) at e4
    right; refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (-1) * e2 + (-1) * e3 + (-1) * e4
    · linear_combination (1) * e1 + (-1) * e2
    · linear_combination (-1) * e2 + (-1) * e4
    · linear_combination (-1) * e2
  · change a * (0) + b * (0) = c * (0) + d * (1) at e0
    change a * (0) + b * (1) = c * (0) + d * (1) at e1
    change a * (0) + b * (0) = c * (0) + d * (0) at e2
    change a * (-1) + b * (0) = c * (0) + d * (0) at e3
    change a * (0) + b * (0) = c * (-1) + d * (0) at e4
    right; refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (-1) * e3
    · linear_combination (-1) * e0 + (1) * e1
    · linear_combination (1) * e4
    · linear_combination (-1) * e0
  · change a * (0) + b * (0) = c * (0) + d * (1) at e0
    change a * (0) + b * (1) = c * (0) + d * (0) at e1
    change a * (0) + b * (1) = c * (-1) + d * (0) at e2
    change a * (-1) + b * (0) = c * (0) + d * (0) at e3
    change a * (1) + b * (-1) = c * (0) + d * (0) at e4
    right; refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (-1) * e3
    · linear_combination (1) * e1
    · linear_combination (-1) * e1 + (1) * e2
    · linear_combination (-1) * e0
  · change a * (0) + b * (0) = c * (0) + d * (1) at e0
    change a * (0) + b * (1) = c * (0) + d * (0) at e1
    change a * (0) + b * (1) = c * (-1) + d * (0) at e2
    change a * (-1) + b * (0) = c * (0) + d * (1) at e3
    change a * (1) + b * (-1) = c * (1) + d * (-1) at e4
    right; refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (1) * e0 + (-1) * e3
    · linear_combination (1) * e1
    · linear_combination (-1) * e1 + (1) * e2
    · linear_combination (-1) * e0
  · change a * (0) + b * (0) = c * (0) + d * (0) at e0
    change a * (0) + b * (1) = c * (0) + d * (1) at e1
    change a * (0) + b * (1) = c * (0) + d * (0) at e2
    change a * (-1) + b * (0) = c * (-1) + d * (0) at e3
    change a * (1) + b * (-1) = c * (0) + d * (0) at e4
    right; refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (1) * e2 + (1) * e4
    · linear_combination (1) * e2
    · linear_combination (1) * e2 + (1) * e3 + (1) * e4
    · linear_combination (-1) * e1 + (1) * e2
  · change a * (0) + b * (0) = c * (0) + d * (0) at e0
    change a * (0) + b * (1) = c * (0) + d * (1) at e1
    change a * (0) + b * (1) = c * (0) + d * (1) at e2
    change a * (-1) + b * (0) = c * (-1) + d * (0) at e3
    change a * (1) + b * (-1) = c * (1) + d * (-1) at e4
    left; refine ⟨rfl, ?_, ?_⟩
    · linear_combination (-1) * e3
    · linear_combination (1) * e1
  · change a * (0) + b * (0) = c * (0) + d * (1) at e0
    change a * (0) + b * (1) = c * (0) + d * (1) at e1
    change a * (0) + b * (1) = c * (0) + d * (0) at e2
    change a * (-1) + b * (0) = c * (0) + d * (0) at e3
    change a * (1) + b * (-1) = c * (-1) + d * (0) at e4
    right; refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (-1) * e3
    · linear_combination (-1) * e0 + (1) * e1
    · linear_combination (-1) * e0 + (1) * e1 + (1) * e3 + (1) * e4
    · linear_combination (-1) * e0
  · change a * (0) + b * (1) = c * (0) + d * (1) at e0
    change a * (0) + b * (1) = c * (0) + d * (0) at e1
    change a * (0) + b * (0) = c * (-1) + d * (0) at e2
    change a * (0) + b * (0) = c * (0) + d * (0) at e3
    change a * (-1) + b * (0) = c * (0) + d * (0) at e4
    right; refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (-1) * e4
    · linear_combination (1) * e1
    · linear_combination (1) * e2
    · linear_combination (-1) * e0 + (1) * e1
  · change a * (0) + b * (1) = c * (0) + d * (1) at e0
    change a * (0) + b * (1) = c * (0) + d * (0) at e1
    change a * (0) + b * (0) = c * (-1) + d * (0) at e2
    change a * (0) + b * (0) = c * (0) + d * (1) at e3
    change a * (-1) + b * (0) = c * (1) + d * (-1) at e4
    right; refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (-1) * e0 + (1) * e1 + (-1) * e2 + (-1) * e4
    · linear_combination (1) * e1
    · linear_combination (1) * e2
    · linear_combination (-1) * e0 + (1) * e1
  · change a * (0) + b * (1) = c * (0) + d * (0) at e0
    change a * (0) + b * (1) = c * (0) + d * (1) at e1
    change a * (0) + b * (0) = c * (0) + d * (0) at e2
    change a * (0) + b * (0) = c * (-1) + d * (0) at e3
    change a * (-1) + b * (0) = c * (0) + d * (0) at e4
    right; refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (-1) * e4
    · linear_combination (1) * e0
    · linear_combination (1) * e3
    · linear_combination (1) * e0 + (-1) * e1
  · change a * (0) + b * (1) = c * (0) + d * (0) at e0
    change a * (0) + b * (1) = c * (0) + d * (1) at e1
    change a * (0) + b * (0) = c * (0) + d * (1) at e2
    change a * (0) + b * (0) = c * (-1) + d * (0) at e3
    change a * (-1) + b * (0) = c * (1) + d * (-1) at e4
    right; refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (1) * e0 + (-1) * e1 + (-1) * e3 + (-1) * e4
    · linear_combination (1) * e0
    · linear_combination (1) * e3
    · linear_combination (1) * e0 + (-1) * e1
  · change a * (0) + b * (1) = c * (0) + d * (1) at e0
    change a * (0) + b * (1) = c * (0) + d * (1) at e1
    change a * (0) + b * (0) = c * (0) + d * (0) at e2
    change a * (0) + b * (0) = c * (0) + d * (0) at e3
    change a * (-1) + b * (0) = c * (-1) + d * (0) at e4
    left; refine ⟨rfl, ?_, ?_⟩
    · linear_combination (-1) * e4
    · linear_combination (1) * e0

private lemma inOne {K : Type*} [Field K] {i j : Fin 5} {u : V K} (nz : u ≠ 0)
    (h : plane i u) (k : plane j u) : i = j := by
  obtain ⟨a, b, ha⟩ := h; obtain ⟨c, d, hc⟩ := k
  have e : lin i a b = lin j c d := by funext v; exact (ha v).symm.trans (hc v)
  rcases independent i j a b c d e with ⟨v, _⟩ | ⟨rfl, rfl, _, _⟩
  · exact v
  · exact
      False.elim
        (nz (by funext v; simpa only [zero_mul, add_zero, Pi.zero_apply] using ha v))

private lemma lineIn {K : Type*} [Field K] {j : Fin 5} {u v : V K} (h : plane j u)
    (e : line u v) : plane j v := by
  obtain ⟨a, b, h⟩ := h; obtain ⟨s, e⟩ := e
  refine ⟨s * a, s * b, ?_⟩; intro l; rw [e, h]; ring

private lemma casesOf {K : Type*} [Field K] (u : V K) (hu : u ≠ 0) :
    ((¬∃ j, plane j u) → ∀ v, wedge u v = 0 ↔ line u v) ∧
      (∀ j, plane j u → ∀ v, wedge u v = 0 ↔ plane j v) := by
  have nz : ∃ k, u k ≠ 0 := by by_contra! h; exact hu (funext h)
  constructor
  · intro h v; constructor
    · intro e; rcases split u v nz e with l | ⟨j, t, _⟩
      · exact l
      · exact False.elim (h ⟨j, t⟩)
    · exact wedgeLine u v
  · intro j hj v; constructor
    · intro e; rcases split u v nz e with l | ⟨k, hk, hv⟩
      · exact lineIn hj l
      · exact inOne hu hk hj ▸ hv
    · exact wedgePlane j u v hj

private def point {K : Type*} [Field K] (t : Option K) : K × K :=
  match t with
  | none => (0, 1)
  | some x => (1, x)

private def linPt {K : Type*} [Field K] (q : Fin 5 × Option K) : V K :=
  lin q.1 (point q.2).1 (point q.2).2

private def ray {K : Type*} [Field K] (u : V K) : Set (V K) :=
  {v | line u v}

private lemma projEq {K : Type*} [Field K] {u v : V K} (s : K) (nz : s ≠ 0)
    (eq : ∀ j, v j = s * u j) : ray u = ray v := by
  ext w; change (∃ a : K, ∀ j, w j = a * u j) ↔ ∃ a : K, ∀ j, w j = a * v j; constructor
  · rintro ⟨a, h⟩; refine ⟨a / s, ?_⟩; intro j
    rw [h, eq, ← mul_assoc, div_mul_cancel₀ a nz]
  · rintro ⟨a, h⟩; refine ⟨a * s, ?_⟩; intro j; rw [h, eq, mul_assoc]

private lemma rayInj {K : Type*} [Field K] :
    Function.Injective (fun q : Fin 5 × Option K => ray (linPt q)) := by
  intro ⟨i, t⟩ ⟨j, w⟩ e; change ray (linPt (i, t)) = ray (linPt (j, w)) at e
  have v : linPt (j, w) ∈ ray (linPt (j, w)) := ⟨1, by simp⟩; rw [← e] at v
  obtain ⟨s, h⟩ := v
  have eq : lin j (point w).1 (point w).2 = lin i (s * (point t).1) (s * (point t).2) := by
    funext l; change linPt (j, w) l = lin i (s * (point t).1) (s * (point t).2) l
    rw [h l]; unfold linPt lin; ring
  have ne : ¬((point w).1 = 0 ∧ (point w).2 = 0) := by cases w <;> simp [point]
  obtain ⟨rfl, ha, hb⟩ :=
    (independent _ _ _ _ _ _ eq).resolve_right (fun z => ne ⟨z.1, z.2.1⟩)
  congr 1; cases t <;> cases w
  · rfl
  · simp [point] at ha
  · simp only [point, mul_one] at ha hb; rw [← ha, zero_mul] at hb
    exact False.elim (one_ne_zero hb)
  · simp only [point, mul_one] at ha hb; rw [← ha, one_mul] at hb
    exact congrArg some hb.symm

private noncomputable def lines {K : Type*} [Field K] [Fintype K] : Finset (Set (V K)) :=
  by classical exact univ.image fun q : Fin 5 × Option K => ray (linPt q)

private lemma linesC (K : Type*) [Field K] [Fintype K] :
    (lines (K := K)).card = 5 * (Fintype.card K + 1) := by
  classical simp [lines, card_image_of_injective _ rayInj]

private lemma linesI {K : Type*} [Field K] [Fintype K] (u : V K) (nz : u ≠ 0) :
    ray u ∈ lines ↔ ∃ j, plane j u := by
  classical constructor
  · intro h; obtain ⟨⟨j, t⟩, _, e⟩ := mem_image.mp h; have v : u ∈ ray u := ⟨1, by simp⟩
    rw [← e] at v
    refine ⟨j, lineIn (u := linPt (j, t)) ⟨(point t).1, (point t).2, fun _ => rfl⟩ v⟩
  · rintro ⟨j, a, b, h⟩; by_cases z : a = 0
    · subst a
      have nb : b ≠ 0 := by
        intro z; apply nz; funext k
        simpa only [z, zero_mul, add_zero, Pi.zero_apply] using h k
      refine mem_image.mpr ⟨(j, none), mem_univ _, projEq b nb ?_⟩; intro k
      change u k = b * (0 * A j k + 1 * B j k); rw [h]; ring
    · refine mem_image.mpr ⟨(j, some (b / a)), mem_univ _, projEq a z ?_⟩; intro k
      change u k = a * (1 * A j k + (b / a) * B j k); rw [h]; field_simp

private lemma nontrivial {K : Type*} [Field K] (i : Fin 5) (a b : K) (e : lin i a b = 0) :
    a = 0 ∧ b = 0 := by
  have h : lin i a b = lin i 0 0 := by rw [e]; funext k; simp [lin]
  rcases independent i i a b 0 0 h with ⟨_, ha, hb⟩ | ⟨ha, hb, _⟩ <;> exact ⟨ha, hb⟩

/-- **Five resonant pencils for logarithmic forms.**
Let $K=\mathbf F_p$ for $p=2,3,5,7,11,13$. In $K(x,y)$ take the logarithmic
differentials of $x,y,1-x,1-y,1-xy$, respectively called $A,B,C,D,E$.
Take only constant linear combinations. The annihilator of a nonzero form $u$
under exterior multiplication has dimension one except on five planes:
$\langle A,C\rangle$, $\langle B,D\rangle$, $\langle A+B,E\rangle$,
$\langle E-C,A+D-E\rangle$ and $\langle E-D,B+C-E\rangle$.
On each plane the annihilator of every nonzero form is that whole plane.
The planes intersect only at zero, giving exactly $5(p+1)$ exceptional projective
directions. Vanishing means equality of rational two-forms, not vanishing after
evaluation at the finitely many points of the complement.

Source: Richard Hain,
[Lectures on the Hodge-de Rham Theory of the Fundamental Group of the Thrice-Punctured Projective Line](https://swc-math.github.io/aws/2005/05HainNotes.pdf#page=23),
§2.5, p. 23. The five logarithmic forms and a wedge cancellation occur in the
polylogarithm example. The full finite-field classification is derived here. -/
public theorem
  five_resonant_pencils_of_logarithmic_forms_on_the_two_variable_polylogarithm_locus
    (p : ℕ) [Fact p.Prime] (_hp : p ∈ ({ 2, 3, 5, 7, 11, 13 } : Finset ℕ)) :
    let K := ZMod p
    let V := Fin 5 → K
    let T := (K[X])[X]
    let F := FractionRing T
    let x : F := algebraMap T F (C (X : K[X]))
    let y : F := algebraMap T F X
    let f (a : K) : F := algebraMap T F (C (C a))
    let xPart (u : V) := f (u 0) / x - f (u 2) / (1 - x) - f (u 4) * y / (1 - x * y)
    let yPart (u : V) := f (u 1) / y - f (u 3) / (1 - y) - f (u 4) * x / (1 - x * y)
    let Z (u : V) := {v : V | xPart u * yPart v - xPart v * yPart u = 0}
    let line (u : V) := {v : V | ∃ a : K, ∀ j, v j = a * u j}
    let A : Fin 5 → V :=
      ![![0, 0, -1, 0, 0], ![0, 0, -1, 0, 1], ![0, 0, 0, -1, 0], ![0, 0, 0, -1, 1],
        ![0, 0, 0, 0, -1]]
    let B : Fin 5 → V :=
      ![![1, 0, 0, 0, 0], ![1, 0, 0, 1, -1], ![0, 1, 0, 0, 0], ![0, 1, 1, 0, -1],
        ![1, 1, 0, 0, 0]]
    let P (j : Fin 5) := {u : V | ∃ a b : K, ∀ k, u k = a * A j k + b * B j k}
    (∀ j : Fin 5, ∀ a b : K, (∀ k, a * A j k + b * B j k = 0) → a = 0 ∧ b = 0) ∧
      ∃ S : Finset (Set V),
        S.card = 5 * (p + 1) ∧
          ∀ u : V,
            u ≠ 0 →
              (line u ∈ S ↔ ∃ j, u ∈ P j) ∧
                (line u ∉ S → Z u = line u) ∧
                  (∀ j, u ∈ P j → Z u = P j) ∧ ∀ i j, u ∈ P i → u ∈ P j → i = j := by
  intro K V T F x y f xPart yPart Z line A B P
  refine ⟨fun j a b h => nontrivial j a b (funext h), lines (K := ZMod p), ?_, ?_⟩
  · rw [linesC, ZMod.card]
  · intro u h; have hu : (u : Fin 5 → ZMod p) ≠ 0 := h
    refine ⟨linesI u hu, ?_, ?_, fun i j hi hj => inOne hu hi hj⟩
    · intro ns; apply Set.ext; intro v
      exact (casesOf u hu).1 (fun e => ns ((linesI u hu).mpr e)) v
    · intro j hj; apply Set.ext; intro v; exact (casesOf u hu).2 j hj v


end LogarithmicResonancePencils
