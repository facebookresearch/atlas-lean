/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.EssentialDimensionSymmetricLowerBound
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SplittingField.IsSplittingField

/-!
# Essential dimension of the symmetric group on five letters

Deleting one root at a time gives five unordered quadruples. Their projective invariants are
permuted with the roots, but depend only on two cross-ratios. Interpolation recovers the roots
from the invariants over the coefficient field of the generic quintic.
-/

namespace MathlibExt.FieldTheory.EssentialDimensionSymmetricWanted

open MathlibExt.FieldTheory.EssentialDimensionSymmetric IntermediateField Polynomial

private abbrev K := rootsField 5
private noncomputable abbrev B := generalBaseField 5
private noncomputable abbrev x := root 5

private theorem general_ne_zero : generalPolynomial 5 ≠ 0 := by
  have h := map_generalPolynomial 5
  intro he
  rw [he, Polynomial.map_zero] at h
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (x i))) h.symm

private theorem general_splitting : (generalPolynomial 5).IsSplittingField B K := by
  rw [isSplittingField_iff_intermediateField]
  refine ⟨?_, ?_⟩
  · rw [map_generalPolynomial]
    exact Splits.prod fun _ _ => Splits.X_sub_C _
  · apply restrictScalars_injective ℂ
    rw [restrictScalars_top]
    have hr : (generalPolynomial 5).rootSet K = {a : K | aeval a (generalPolynomial 5) = 0} := by
      ext
      simp [mem_rootSet, general_ne_zero]
    rw [hr, restrictScalars_adjoin_generalPolynomial]

private theorem general_galois : IsGalois B K := by
  let := general_splitting
  apply IsGalois.of_separable_splitting_field (p := generalPolynomial 5)
  rw [← separable_map (algebraMap B K), map_generalPolynomial]
  exact separable_prod_roots 5

private theorem coe_mem_base {a : K} (h : ∀ σ : K ≃ₐ[B] K, σ a = a) : a ∈ B := by
  let := general_splitting
  let := IsSplittingField.finiteDimensional K (generalPolynomial 5)
  let := general_galois
  have ha := (IsGalois.mem_bot_iff_fixed (F := B) a).2 h
  obtain ⟨z, hz⟩ := IntermediateField.mem_bot.mp ha
  exact hz ▸ z.property

private lemma permutes_roots (σ : K ≃ₐ[B] K) : ∃ p : Equiv.Perm (Fin 5),
    ∀ i, σ (x i) = x (p i) := by
  classical
  have permutes (i : Fin 5) : ∃ j, σ (x i) = x j := by
    have hz : aeval (σ (x i)) (generalPolynomial 5) = 0 := by
      rw [Polynomial.aeval_algHom_apply, root_mem_generalPolynomial_roots, map_zero]
    simpa [aeval_def, eval₂_eq_eval_map, map_generalPolynomial, eval_prod,
      Finset.prod_eq_zero_iff, sub_eq_zero] using hz
  choose p hp using permutes
  have hi : Function.Injective p := fun i j hij =>
    root_injective 5 (σ.injective ((hp i).trans ((congrArg x hij).trans (hp j).symm)))
  exact ⟨Equiv.ofBijective p ((Finite.injective_iff_bijective).mp hi), hp⟩

private def ratio {F : Type*} [Field F] (a b c d : F) : F :=
  (a - b) * (c - d) / ((a - c) * (b - d))

-- A projective change of coordinates on the line sends the first three labelled roots
-- to 0, 1 and infinity. The two remaining affine coordinates generate the parameter field.
private noncomputable def num (i : Fin 5) : K := (x i - x 0) * (x 1 - x 2)
private noncomputable def den (i : Fin 5) : K := (x i - x 2) * (x 1 - x 0)
private noncomputable def scaleAt (i : Fin 5) : K := if i = 2 then num i else den i
private noncomputable def u (i : Fin 5) : K := num i / scaleAt i
private noncomputable def v (i : Fin 5) : K := den i / scaleAt i
private noncomputable def params : Fin 2 → K := ![u 3, u 4]
private noncomputable abbrev E := adjoin ℂ (Set.range params)

private lemma root_sub_ne {i j : Fin 5} (h : i ≠ j) : x i - x j ≠ 0 :=
  sub_ne_zero.mpr ((root_injective 5).ne h)

private lemma scaleAt_ne (i : Fin 5) : scaleAt i ≠ 0 := by
  unfold scaleAt
  split_ifs with h
  · subst i
    exact mul_ne_zero (root_sub_ne (by decide)) (root_sub_ne (by decide))
  · exact mul_ne_zero (root_sub_ne h) (root_sub_ne (by decide))

private lemma u_mem (i : Fin 5) : u i ∈ E := by
  fin_cases i
  · simp [u, num]
  · have hd := scaleAt_ne 1
    simp [scaleAt, den] at hd
    simp [u, scaleAt, num, den, mul_comm, hd]
  · simp [u, scaleAt, div_self (show num 2 ≠ 0 by simpa [scaleAt] using scaleAt_ne 2)]
  · exact subset_adjoin ℂ _ (Set.mem_range_self (f := params) 0)
  · exact subset_adjoin ℂ _ (Set.mem_range_self (f := params) 1)

private lemma v_mem (i : Fin 5) : v i ∈ E := by
  by_cases h : i = 2
  · subst i; simp [v, den]
  · simp [v, scaleAt, h, div_self (show den i ≠ 0 by simpa [scaleAt, h] using scaleAt_ne i)]

private noncomputable def bracket (i j : Fin 5) : K := u i * v j - u j * v i
private noncomputable def weight : K := (x 0 - x 2) * (x 1 - x 0) * (x 1 - x 2)

private lemma bracket_eq (i j : Fin 5) :
    bracket i j = (x i - x j) * weight / (scaleAt i * scaleAt j) := by
  unfold bracket u v
  field_simp [scaleAt_ne]
  unfold num den weight
  ring

private lemma ratio_mem (a b c d : Fin 5) : ratio (x a) (x b) (x c) (x d) ∈ E := by
  have hw : weight ≠ 0 := mul_ne_zero (mul_ne_zero (root_sub_ne (by decide))
    (root_sub_ne (by decide))) (root_sub_ne (by decide))
  have hm (i j : Fin 5) : bracket i j ∈ E :=
    sub_mem (mul_mem (u_mem i) (v_mem j)) (mul_mem (u_mem j) (v_mem i))
  have he : ratio (x a) (x b) (x c) (x d) =
      bracket a b * bracket c d / (bracket a c * bracket b d) := by
    by_cases hac : a = c
    · subst c; simp [ratio, bracket]
    by_cases hbd : b = d
    · subst d; simp [ratio, bracket]
    simp only [bracket_eq, ratio]
    field_simp [scaleAt_ne, root_sub_ne hac, root_sub_ne hbd, hw]
  rw [he]
  exact div_mem (mul_mem (hm _ _) (hm _ _)) (mul_mem (hm _ _) (hm _ _))

-- The three pairings of four points satisfy A - B + C = 0. The numerator below
-- is symmetric in their squares, and the denominator gives the same projective weight.
private def invNum {F : Type*} [CommRing F] (a b c d : F) : F :=
  (((a - b) * (c - d)) ^ 2 + ((a - c) * (b - d)) ^ 2 + ((a - d) * (b - c)) ^ 2) ^ 3

private def invDen {F : Type*} [CommRing F] (a b c d : F) : F :=
  (((a - b) * (c - d)) * ((a - c) * (b - d)) * ((a - d) * (b - c))) ^ 2

private def quadInv {F : Type*} [Field F] (f : Fin 4 → F) : F :=
  invNum (f 0) (f 1) (f 2) (f 3) / invDen (f 0) (f 1) (f 2) (f 3)

private lemma quadInv_perm {F : Type*} [Field F] (f : Fin 4 → F) (p : Equiv.Perm (Fin 4)) :
    quadInv (f ∘ p) = quadInv f := by
  induction p using Equiv.Perm.swap_induction_on generalizing f with
  | one => rfl
  | swap_mul p i j hij ih =>
    change quadInv ((f ∘ Equiv.swap i j) ∘ p) = _
    rw [ih]
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals
      unfold quadInv invNum invDen
      congr 1 <;> norm_num [Function.comp_def, Equiv.swap_apply_def] <;> ring

private noncomputable def label (i : Fin 5) : K := quadInv (x ∘ i.succAbove)

private lemma label_mem (i : Fin 5) : label i ∈ E := by
  let f := x ∘ i.succAbove
  let a := (f 0 - f 1) * (f 2 - f 3)
  let b := (f 0 - f 2) * (f 1 - f 3)
  let c := (f 0 - f 3) * (f 1 - f 2)
  have hf : Function.Injective f := (root_injective 5).comp Fin.succAbove_right_injective
  have hab (j k : Fin 4) (hj : j ≠ k) : f j - f k ≠ 0 := sub_ne_zero.mpr (hf.ne hj)
  have ha : a ≠ 0 := mul_ne_zero (hab _ _ (by decide)) (hab _ _ (by decide))
  have hb : b ≠ 0 := mul_ne_zero (hab _ _ (by decide)) (hab _ _ (by decide))
  have hc : c ≠ 0 := mul_ne_zero (hab _ _ (by decide)) (hab _ _ (by decide))
  have hm : a / b ∈ E := ratio_mem _ _ _ _
  have he : c / b = 1 - a / b := by field_simp; dsimp [a, b, c]; ring
  have hcm : c / b ∈ E := he ▸ sub_mem E.one_mem hm
  change (a ^ 2 + b ^ 2 + c ^ 2) ^ 3 / (a * b * c) ^ 2 ∈ E
  have hn : (a ^ 2 + b ^ 2 + c ^ 2) ^ 3 / (a * b * c) ^ 2 =
      ((a / b) ^ 2 + 1 + (c / b) ^ 2) ^ 3 / ((a / b) * (c / b)) ^ 2 := by
    field_simp
  rw [hn]
  exact div_mem (pow_mem (add_mem (add_mem (pow_mem hm _) E.one_mem) (pow_mem hcm _)) _)
    (pow_mem (mul_mem hm hcm) _)


private lemma label_map {σ : K ≃ₐ[B] K} {p : Equiv.Perm (Fin 5)} (hp : ∀ i, σ (x i) = x (p i))
    (i : Fin 5) : σ (label i) = label (p i) := by
  classical
  have reorder (j : Fin 4) : ∃ k : Fin 4, (p i).succAbove k = p (i.succAbove j) :=
    Fin.exists_succAbove_eq (p.injective.ne (Fin.succAbove_ne i j))
  choose q hq using reorder
  have hqi : Function.Injective q := fun j k hjk =>
    Fin.succAbove_right_injective (p.injective ((hq j).symm.trans
      ((congrArg (p i).succAbove hjk).trans (hq k))))
  let e := Equiv.ofBijective q ((Finite.injective_iff_bijective).mp hqi)
  calc
    σ (label i) = quadInv (fun k => x (p (i.succAbove k))) := by
      simp [label, quadInv, invNum, invDen, hp]
    _ = quadInv ((x ∘ (p i).succAbove) ∘ e) := by
      congr 1
      funext j
      exact congrArg x (hq j).symm
    _ = label (p i) := quadInv_perm _ e

private lemma label_injective : Function.Injective label := by
  classical
  let y : Fin 5 → ℤ := ![0, 1, 2, 5, 17]
  let s : Fin 5 → ℂ := fun k => (y k : ℂ)
  let n (i : Fin 5) (y : Fin 5 → MvPolynomial (Fin 5) ℂ) :=
    invNum (y (i.succAbove 0)) (y (i.succAbove 1)) (y (i.succAbove 2)) (y (i.succAbove 3))
  let d (i : Fin 5) (y : Fin 5 → MvPolynomial (Fin 5) ℂ) :=
    invDen (y (i.succAbove 0)) (y (i.succAbove 1)) (y (i.succAbove 2)) (y (i.succAbove 3))
  intro i j eq
  have hden (k : Fin 5) : invDen (x (k.succAbove 0)) (x (k.succAbove 1)) (x (k.succAbove 2))
      (x (k.succAbove 3)) ≠ 0 := by
    have hn (a b : Fin 4) (hn : a ≠ b) : x (k.succAbove a) - x (k.succAbove b) ≠ 0 :=
      root_sub_ne (Fin.succAbove_right_injective.ne hn)
    simp only [invDen, ne_eq, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true,
      mul_eq_zero, not_or]
    exact ⟨⟨⟨hn 0 1 (by decide), hn 2 3 (by decide)⟩, hn 0 2 (by decide), hn 1 3 (by decide)⟩,
      hn 0 3 (by decide), hn 1 2 (by decide)⟩
  have he := (div_eq_div_iff (hden i) (hden j)).mp eq
  have hh : n i MvPolynomial.X * d j MvPolynomial.X = n j MvPolynomial.X * d i MvPolynomial.X := by
    apply IsFractionRing.injective _ K
    simpa [n, d, invNum, invDen, x, root] using he
  have hs := congrArg (MvPolynomial.eval s) hh
  simp only [n, d, invNum, invDen, map_mul, map_pow, map_add, map_sub, MvPolynomial.eval_X] at hs
  let nn (k : Fin 5) := invNum (y (k.succAbove 0)) (y (k.succAbove 1))
    (y (k.succAbove 2)) (y (k.succAbove 3))
  let dd (k : Fin 5) := invDen (y (k.succAbove 0)) (y (k.succAbove 1))
    (y (k.succAbove 2)) (y (k.succAbove 3))
  have key : ∀ i j : Fin 5, nn i * dd j = nn j * dd i → i = j := by decide +kernel
  apply key i j
  dsimp [nn, dd, invNum, invDen]
  dsimp [s] at hs
  exact_mod_cast hs

private lemma invariant_poly_maps {f : K[X]} (hf : ∀ σ : K ≃ₐ[B] K, f.map σ = f) :
    ∀ k, f.coeff k ∈ B := by
  intro k
  apply coe_mem_base
  intro σ
  simpa using congrArg (fun p : K[X] => p.coeff k) (hf σ)

private noncomputable def interp : K[X] := Lagrange.interpolate Finset.univ label x
private lemma interp_fixed (σ : K ≃ₐ[B] K) : interp.map σ = interp := by
  obtain ⟨p, hp⟩ := permutes_roots σ
  apply Lagrange.eq_interpolate_of_eval_eq x label_injective.injOn
  · exact Polynomial.degree_map_le.trans_lt (Lagrange.degree_interpolate_lt x label_injective.injOn)
  · intro i _
    obtain ⟨j, rfl⟩ := p.surjective i
    rw [← label_map hp j]
    change (interp.map σ.toRingHom).eval (σ.toRingHom (label j)) = _
    rw [Polynomial.eval_map_apply, interp,
      Lagrange.eval_interpolate_at_node x label_injective.injOn (Finset.mem_univ j)]
    exact hp j

private noncomputable abbrev L := adjoin ℂ (Set.range label)
private lemma labels_generate : L ⊔ B = ⊤ := by
  apply top_unique
  rw [← adjoin_roots_eq_top 5]
  apply adjoin_le_iff.mpr
  rintro _ ⟨i, rfl⟩
  have hz : interp.eval (label i) = x i :=
    Lagrange.eval_interpolate_at_node x label_injective.injOn (Finset.mem_univ i)
  change x i ∈ _
  rw [← hz, Polynomial.eval_eq_sum]
  apply IntermediateField.sum_mem
  intro n _
  exact mul_mem ((show B ≤ L ⊔ B from le_sup_right) (invariant_poly_maps interp_fixed n))
    (pow_mem ((show L ≤ L ⊔ B from le_sup_left) (subset_adjoin ℂ _ (Set.mem_range_self i))) _)

private noncomputable def orbitPoly : K[X] := ∏ i : Fin 5, (X - C (label i))

private lemma orbitPoly_fixed (σ : K ≃ₐ[B] K) : orbitPoly.map σ = orbitPoly := by
  obtain ⟨p, hp⟩ := permutes_roots σ
  simp only [orbitPoly, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  change (∏ i : Fin 5, (X - C (σ (label i)))) = _
  simp_rw [label_map hp]
  exact Equiv.prod_comp p (fun i => X - C (label i))

private lemma orbitPoly_separable : orbitPoly.Separable := by
  classical
  rw [orbitPoly]
  exact separable_prod_X_sub_C_iff.mpr label_injective

private lemma five_upper : edSn 5 ≤ 2 := by
  classical
  let F := L ⊓ B
  have hL : L ≤ E := adjoin_le_iff.mpr <| Set.range_subset_iff.mpr label_mem
  have degE : Algebra.trdeg ℂ E ≤ 2 := by
    open scoped algebraAdjoinAdjoin in
      rw [← trdeg_add_eq ℂ (Algebra.adjoin ℂ (Set.range params)),
        trdeg_eq_zero (R := Algebra.adjoin ℂ (Set.range params)), add_zero,
        Algebra.adjoin_range_eq_range_aeval]
      let φ := MvPolynomial.aeval (R := ℂ) params
      simpa [MvPolynomial.trdeg_of_isDomain] using
        trdeg_le_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hcoeff : ∀ k, orbitPoly.coeff k ∈ F := by
    let g (i : Fin 5) : L := ⟨label i, subset_adjoin ℂ _ (Set.mem_range_self i)⟩
    have hmap : (∏ i : Fin 5, (X - C (g i))).map (algebraMap L K) = orbitPoly := by
      simp [g, orbitPoly, Polynomial.map_prod]
    intro k
    refine ⟨?_, invariant_poly_maps orbitPoly_fixed k⟩
    rw [← hmap, coeff_map]
    exact ((∏ i : Fin 5, (X - C (g i))).coeff k).property
  have hlift : orbitPoly ∈ Polynomial.lifts (algebraMap F K) :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr fun k => ⟨⟨_, hcoeff k⟩, rfl⟩
  obtain ⟨f, hf⟩ := (Polynomial.lifts_iff_set_range _).mp hlift
  have hne : f ≠ 0 := fun h => (Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (label i)))
    (by simpa [h, orbitPoly] using hf.symm)
  have hroot : {x : K | aeval x f = 0} = Set.range label := by
    ext x
    simp [aeval_def, eval₂_eq_eval_map, hf, orbitPoly, eval_prod, Finset.prod_eq_zero_iff,
      sub_eq_zero, eq_comm (a := x)]
  have hdescent : IsDescent 5 F L := by
    refine ⟨inf_le_right, inf_le_left, rfl, labels_generate, f, hne, ?_, ?_, ?_⟩
    · rw [hf]; exact Splits.prod fun _ _ => Splits.X_sub_C _
    · rw [hf]; exact orbitPoly_separable
    · rw [hroot, restrictScalars_adjoin_eq_sup, sup_eq_right.mpr (show F ≤ L from inf_le_left)]
  apply Nat.sInf_le
  refine ⟨F, L, hdescent, ?_⟩
  have hdeg := trdeg_le_of_injective (inclusion (show F ≤ E from inf_le_left.trans hL))
    (inclusion _).injective
  simpa [transDegNat] using Cardinal.toNat_le_toNat (hdeg.trans degE) (by simp)

/-- **Essential dimension of the symmetric group on five letters.** Write
$\operatorname{ed}(S_n)$ for the essential dimension of the symmetric group $S_n$ over
$\mathbb{C}$ in the general-polynomial sense: the least transcendence degree over $\mathbb{C}$
of a subfield $F_0$ of the coefficient field $\mathbb{C}(a_1, \dots, a_n)$ of the general
polynomial of degree $n$ over which that polynomial descends up to Tschirnhaus transformation.
Then $\operatorname{ed}(S_5) = 2$.

Source: Buhler--Reichstein (1997), exact value `ed_ℂ(S₅) = 2`: their
general bounds `⌊5/2⌋ ≤ ed_ℂ(S₅) ≤ 5 - 3` coincide at `2`. The classical
Bring--Jerrard form `X^5 + pX + q` is not the descent behind that upper
bound here: producing it already requires solving auxiliary equations
over an extension of the coefficient field, and normalizing further to
`X^5 + X + a` is again only a scaling over an extension, so neither form
witnesses a descent over the original field in the sense of this file
(in particular nothing here implies `edSn 5 ≤ 1`). -/
public theorem edSn_five_wanted : edSn 5 = 2 :=
  le_antisymm five_upper (buhlerReichsteinDuncanLowerBound_wanted 5)

end MathlibExt.FieldTheory.EssentialDimensionSymmetricWanted
