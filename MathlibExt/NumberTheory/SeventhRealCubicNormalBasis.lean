/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# The real cubic of conductor seven

## References

* J. S. Milne, *Fields and Galois Theory*, Example 3.22.
-/
namespace IntermediateField
open Complex Polynomial Module
open scoped IntermediateField ComplexConjugate
noncomputable section
private abbrev f (R : Type*) [CommRing R] : R[X] :=
  X ^ 3 + X ^ 2 - 2 * X - 1

private lemma irr : Irreducible (f ℚ) := by
  have mon : (f ℤ).Monic := by dsimp [f]; monicity!
  have ir : Irreducible (f (ZMod 2)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show (f (ZMod 2)).natDegree = 3 by dsimp [f]; compute_degree!]; decide
    · intro y h
      exact
        (by decide +kernel : ∀ y : ZMod 2, y ^ 3 + y ^ 2 - 2 * y - 1 ≠ 0) y
          (by simpa [f, IsRoot.def] using h)
  have hi :=
    Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ mon
      (by simpa [f, map_ofNat] using ir)
  simpa [f, map_ofNat] using
    (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hi

private abbrev z :=
  exp (2 * Real.pi * I / 7)

private abbrev t :=
  z + z ^ 6

private abbrev K :=
  ℚ⟮t⟯

private abbrev x : K :=
  AdjoinSimple.gen ℚ t

private abbrev y : K :=
  x ^ 2 - 2

private abbrev u : K :=
  -1 - x - y

private lemma rels :
    t ^ 3 + t ^ 2 - 2 * t - 1 = 0 ∧
      ((y : K) : ℂ) = z ^ 2 + z ^ 5 ∧ ((u : K) : ℂ) = z ^ 3 + z ^ 4 := by
  have hz := Complex.isPrimitiveRoot_exp 7 (by decide)
  let sevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
  have E := hz.isRoot_cyclotomic (by decide : 0 < 7)
  have h : z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 := by
    simpa [cyclotomic_prime, IsRoot.def, Finset.sum_range_succ, z, add_comm, add_assoc,
      add_left_comm] using E
  change _ ∧ (t ^ 2 - 2 = _) ∧ -1 - t - (t ^ 2 - 2) = _
  dsimp only [t]; refine ⟨?_, ?_, ?_⟩
  · linear_combination
      ((-1) * z ^ 0 + (-1) * z ^ 1 + (3) * z ^ 2 + (-1) * z ^ 4 + (-2) * z ^ 6 +
              (3) * z ^ 7 +
            (-1) * z ^ 11 +
          (1) * z ^ 12) *
        h
  · linear_combination ((-2) * z ^ 0 + (2) * z ^ 1 + (-1) * z ^ 5 + (1) * z ^ 6) * h
  · linear_combination ((1) * z ^ 0 + (-2) * z ^ 1 + (1) * z ^ 5 + (-1) * z ^ 6) * h

private lemma xmin : minpoly ℚ t = f ℚ := by
  symm
  apply minpoly.eq_of_irreducible_of_monic irr (by simpa [f, map_ofNat] using rels.1)
  dsimp [f]; monicity!

private lemma genrel : x ^ 3 + x ^ 2 - 2 * x - 1 = 0 :=
  Subtype.ext rels.1

private lemma xyz :
    x ^ 2 = y + 2 ∧
      y ^ 2 = u + 2 ∧ u ^ 2 = x + 2 ∧ x * y = x + u ∧ x * u = y + u ∧ y * u = x + y := by
  dsimp only [y, u]; refine ⟨by ring, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination ((-1) * x ^ 0 + (1) * x ^ 1) * genrel
  · linear_combination ((1) * x ^ 0 + (1) * x ^ 1) * genrel
  · linear_combination ((1) * x ^ 0) * genrel
  · linear_combination ((-1) * x ^ 0) * genrel
  · linear_combination ((-1) * x ^ 1) * genrel

private lemma degK : finrank ℚ K = 3 := by
  rw [adjoin.finrank (by rw [← minpoly.ne_zero_iff, xmin]; exact irr.ne_zero), xmin]
  dsimp [f]; compute_degree!

private lemma cycle : ∃ σ : K ≃ₐ[ℚ] K, σ x = y ∧ σ y = u ∧ σ u = x := by
  have int : IsIntegral ℚ t :=
    ⟨f ℚ, by dsimp [f]; monicity!, by simpa [f, map_ofNat] using rels.1⟩
  let B := adjoin.powerBasis int; let := B.finite
  have rm : minpoly ℚ B.gen = f ℚ :=
    (minpoly.algHom_eq K.val K.val.injective B.gen).symm.trans xmin
  have yr : y ^ 3 + y ^ 2 - 2 * y - 1 = 0 := by
    dsimp only [y]
    linear_combination ((1) * x ^ 0 + (-2) * x ^ 1 + (-1) * x ^ 2 + (1) * x ^ 3) * genrel
  have root : aeval y (minpoly ℚ B.gen) = 0 := by rw [rm]; simpa [f, map_ofNat] using yr
  let g := B.lift y root
  let e :=
    AlgEquiv.ofBijective g
      ⟨g.injective,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := g.toLinearMap)
              rfl).mp
          g.injective⟩
  have hx : e x = y := B.lift_gen y root
  have hy : e y = u := by
    change e (x ^ 2 - 2) = u
    rw [map_sub, map_pow, map_ofNat, hx, xyz.2.1]; ring
  exact
    ⟨e, hx, hy, by
      change e (-1 - x - y) = x
      rw [map_sub, map_sub, map_neg, map_one, hx, hy]; dsimp only [u]; ring⟩

private lemma realCos : t = 2 * (Real.cos (2 * Real.pi / 7) : ℂ) := by
  have h := (Complex.isPrimitiveRoot_exp 7 (by decide)).pow_eq_one
  have zm : z ^ 6 = z⁻¹ := by
    apply mul_right_cancel₀ (Complex.exp_ne_zero _) (b := z)
    rw [inv_mul_cancel₀ (Complex.exp_ne_zero _), ← pow_succ]; exact h
  have ex : z = exp (((2 * Real.pi / 7 : ℝ) : ℂ) * I) := by
    dsimp [z]; congr 1; push_cast
    ring
  change z + z ^ 6 = _; rw [zm, ex, ← Complex.exp_neg]
  rw [Complex.ofReal_cos, Complex.cos]; ring_nf

private lemma fixed : ℚ⟮z⟯ ⊓ Complex.ofRealHom.toRatAlgHom.fieldRange = K := by
  let E := ℚ⟮z⟯; let D := E ⊓ Complex.ofRealHom.toRatAlgHom.fieldRange
  have hz := Complex.isPrimitiveRoot_exp 7 (by decide)
  have rz : IsPrimitiveRoot z 7 := hz
  have zi : IsIntegral ℚ z := ⟨X ^ 7 - 1, by monicity!, by simp [rz.pow_eq_one]⟩
  have dE : finrank ℚ E = 6 := by
    rw [adjoin.finrank zi, ←
      rz.minpoly_eq_cyclotomic_of_irreducible
        (cyclotomic.irreducible_rat (by decide : 0 < 7)),
      natDegree_cyclotomic]
    decide
  let := FiniteDimensional.of_finrank_pos (K := ℚ) (V := E) (by rw [dE]; decide)
  have nz : z ∈ E := mem_adjoin_simple_self ℚ z
  have le : K ≤ D :=
    adjoin_simple_le_iff.mpr
      ⟨E.add_mem nz (E.pow_mem nz 6),
        ⟨2 * Real.cos (2 * Real.pi / 7), by
          change ((2 * Real.cos (2 * Real.pi / 7) : ℝ) : ℂ) = t
          rw [Complex.ofReal_mul, Complex.ofReal_ofNat]; exact realCos.symm⟩⟩
  have de : D ≤ E := inf_le_left
  let :=
    FiniteDimensional.of_injective (inclusion de).toLinearMap (inclusion de).injective
  have h1 := finrank_dvd_of_le_right le; have h2 := finrank_dvd_of_le_right de
  rw [degK] at h1; rw [dE] at h2
  have neq : D ≠ E := by
    intro eq; have mem : z ∈ D := eq ▸ mem_adjoin_simple_self ℚ z
    obtain ⟨a, ha⟩ := mem.2; change (a : ℂ) = z at ha
    have p := hz.pow_eq_one; change z ^ 7 = 1 at p; rw [← ha] at p
    have e : a ^ 7 = 1 := by exact_mod_cast p
    have a1 : a = 1 := (by decide : Odd 7).pow_injective (by simpa only [one_pow] using e)
    exact rz.ne_one (by decide) (by rw [← ha, a1]; simp)
  have not6 : finrank ℚ D ≠ 6 := fun e =>
    neq (eq_of_le_of_finrank_eq de (e.trans dE.symm))
  apply Eq.symm; apply eq_of_le_of_finrank_le le; rw [degK]; obtain ⟨n, hn⟩ := h2
  have := Nat.le_of_dvd (by decide : 0 < 6) (show finrank ℚ D ∣ 6 from ⟨n, hn⟩); omega

private abbrev vec : Fin 3 → K :=
  ![x, y, u]

private lemma gram (i j : Fin 3) :
    Algebra.trace ℚ K (vec i * vec j) = if i = j then 5 else -2 := by
  obtain ⟨e, hx, hy, _⟩ := cycle
  let T := Algebra.trace ℚ K
  have txy := Algebra.trace_eq_of_algEquiv e x
  have tyu := Algebra.trace_eq_of_algEquiv e y
  rw [hx] at txy; rw [hy] at tyu
  have tone : T 1 = 3 := by
    simpa [T, degK] using Algebra.trace_algebraMap (S := K) (1 : ℚ)
  have two : T 2 = 6 := by rw [show (2 : K) = 1 + 1 by norm_num, map_add, tone]; norm_num
  have eq : T u = -T 1 - T x - T y := by dsimp only [u]; rw [map_sub, map_sub, map_neg]
  change T y = T x at txy; change T u = T y at tyu
  have tx : T x = -1 := by linarith
  have ty : T y = -1 := txy.trans tx; have tu : T u = -1 := tyu.trans ty
  rcases xyz with ⟨xx, yy, uu, xy, xu, yu⟩
  have d0 : T (x * x) = 5 := by rw [← sq, xx, map_add, ty, two]; norm_num
  have d1 : T (y * y) = 5 := by rw [← sq, yy, map_add, tu, two]; norm_num
  have d2 : T (u * u) = 5 := by rw [← sq, uu, map_add, tx, two]; norm_num
  have c0 : T (x * y) = -2 := by rw [xy, map_add, tx, tu]; norm_num
  have c1 : T (x * u) = -2 := by rw [xu, map_add, ty, tu]; norm_num
  have c2 : T (y * u) = -2 := by rw [yu, map_add, tx, ty]; norm_num
  have c3 : T (y * x) = -2 := (congrArg T (mul_comm ..)).trans c0
  have c4 : T (u * x) = -2 := (congrArg T (mul_comm ..)).trans c1
  have c5 : T (u * y) = -2 := (congrArg T (mul_comm ..)).trans c2
  fin_cases i <;> fin_cases j <;>
    first
    | exact d0
    | exact d1
    | exact d2
    | exact c0
    | exact c1
    | exact c2
    | exact c3
    | exact c4
    | exact c5

private lemma independent : LinearIndependent ℚ vec := by
  rw [Fintype.linearIndependent_iff]; intro a h i
  have row (j : Fin 3) : ∑ l : Fin 3, a l * (if l = j then (5 : ℚ) else -2) = 0 := by
    have H := congrArg (fun w : K => Algebra.trace ℚ K (w * vec j)) h
    simpa only [Finset.sum_mul, smul_mul_assoc, map_sum, LinearMap.map_smul, smul_eq_mul,
      gram, zero_mul, map_zero] using H
  have a0 := row 0; have a1 := row 1; have a2 := row 2
  norm_num [Fin.sum_univ_succ] at a0 a1 a2
  fin_cases i
  · change a 0 = 0; linarith
  · change a 1 = 0; linarith
  · change a 2 = 0; linarith

private lemma cosMin :
    minpoly ℚ (Real.cos (2 * Real.pi / 7)) =
      X ^ 3 + C (1 / 2 : ℚ) * X ^ 2 - C (1 / 2 : ℚ) * X - C (1 / 8 : ℚ) := by
  let c : ℂ := ↑(Real.cos (2 * Real.pi / 7))
  let g : ℚ[X] := X ^ 3 + C (1 / 2 : ℚ) * X ^ 2 - C (1 / 2 : ℚ) * X - C (1 / 8 : ℚ)
  have r : t = 2 * c := realCos
  have eg : aeval c g = 0 := by
    simp [g]; have rr := rels.1; rw [r] at rr
    linear_combination rr / 8
  have kg : ℚ⟮c⟯ = K := by
    apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
    · rw [show c = t / 2 by
      rw [r]; ring]
      exact K.div_mem (mem_adjoin_simple_self ℚ t) (by norm_num)
    · rw [r]; exact ℚ⟮c⟯.mul_mem (by norm_num) (mem_adjoin_simple_self ℚ c)
  have gm : g.Monic := by dsimp [g]; monicity!
  have hint : IsIntegral ℚ c := ⟨g, gm, eg⟩
  have dg := adjoin.finrank hint; rw [kg, degK] at dg
  have d : g.natDegree = 3 := by dsimp [g]; compute_degree!
  rw [←
    minpoly.algHom_eq Complex.ofRealHom.toRatAlgHom Complex.ofReal_injective
      (Real.cos (2 * Real.pi / 7))]
  change minpoly ℚ c = g
  exact
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) gm (minpoly.dvd _ _ eg)
        (by omega)).symm

/--
**The three real periods of conductor seven form a normal basis of the real cubic field.**
Their trace Gram matrix has 5 on the diagonal and −2 elsewhere, with determinant 49.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf),
v5.10, Example 3.22, pp. 42–43. The normal basis and trace Gram matrix are derived here.
-/
public theorem seventh_cyclotomic_real_cubic_normal_basis :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / 7)
    let t := ζ + ζ ^ 6
    let K := ℚ⟮t⟯
    ℚ⟮ζ⟯ ⊓ Complex.ofRealHom.toRatAlgHom.fieldRange = K ∧
      finrank ℚ K = 3 ∧
        minpoly ℚ t = X ^ 3 + X ^ 2 - 2 * X - 1 ∧
          minpoly ℚ (Real.cos (2 * Real.pi / 7)) =
              X ^ 3 + C (1 / 2 : ℚ) * X ^ 2 - C (1 / 2 : ℚ) * X - C (1 / 8 : ℚ) ∧
            ∃ B : Basis (Fin 3) ℚ K,
              ∃ σ : K ≃ₐ[ℚ] K,
                (∀ i : Fin 3, (B i : ℂ) = ζ ^ (i.val + 1) + ζ ^ (6 - i.val)) ∧
                  (∀ i : Fin 3, σ (B i) = B (i + 1)) ∧
                    (∀ i j : Fin 3,
                        Algebra.trace ℚ K (B i * B j) = if i = j then 5 else -2) ∧
                      (Matrix.of (fun i j : Fin 3 => Algebra.trace ℚ K (B i * B j))).det =
                        49 := by
  let B :=
    basisOfLinearIndependentOfCardEqFinrank independent (by rw [Fintype.card_fin, degK])
  have hb : ⇑B = vec := coe_basisOfLinearIndependentOfCardEqFinrank ..
  obtain ⟨e, hx, hy, hu⟩ := cycle
  refine ⟨fixed, degK, xmin, cosMin, B, e, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hb]
    fin_cases i <;>
      first
      | exact rels.2.1
      | exact rels.2.2
      | simp [vec, x, t]
  · intro i; rw [hb]
    fin_cases i <;>
      first
      | exact hx
      | exact hy
      | exact hu
  · intro i j; rw [hb]; exact gram ..
  · rw [hb, Matrix.det_fin_three]; norm_num [Matrix.of_apply, gram]


end
end IntermediateField
