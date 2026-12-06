/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.EssentialDimensionSymmetric

/-!
# Upper bound for the essential dimension of symmetric groups

Cross-ratios of the general-polynomial roots give a descent with at most `n - 3`
parameters for `n ≥ 5`. Projective normalization bounds their transcendence degree,
and their four-variable supports show that they distinguish root permutations.

Source: Buhler--Reichstein (1997), the classical Tschirnhaus bound
`ed_ℂ(Sₙ) ≤ n - 3` for `n ≥ 5`.
-/

@[expose] public section

namespace MathlibExt.FieldTheory.EssentialDimensionSymmetricWanted

open MathlibExt.FieldTheory.EssentialDimensionSymmetric IntermediateField Polynomial

private noncomputable def cross {n : ℕ} (q : Fin 4 → Fin n) : rootsField n :=
  (root n (q 0) - root n (q 1)) * (root n (q 2) - root n (q 3)) /
    ((root n (q 0) - root n (q 2)) * (root n (q 1) - root n (q 3)))

private lemma cross_support {n : ℕ} (q r : Fin 4 → Fin n)
    (hq : Function.Injective q) (hr : Function.Injective r)
    (he : cross q = cross r) : r 0 ∈ Set.range q := by
  classical
  by_contra hnot
  have hq0 (i : Fin 4) : q i ≠ r 0 := fun h => hnot ⟨i, h⟩
  have hroot (i j : Fin n) (h : i ≠ j) : root n i - root n j ≠ 0 :=
    sub_ne_zero.mpr ((root_injective n).ne h)
  have hmul := (div_eq_div_iff
    (mul_ne_zero (hroot _ _ (hq.ne (by decide))) (hroot _ _ (hq.ne (by decide))))
    (mul_ne_zero (hroot _ _ (hr.ne (by decide))) (hroot _ _ (hr.ne (by decide))))).mp he
  let P := MvPolynomial (Fin n) ℂ
  have hp :
      ((MvPolynomial.X (q 0) : P) - MvPolynomial.X (q 1)) *
          (MvPolynomial.X (q 2) - MvPolynomial.X (q 3)) *
          ((MvPolynomial.X (r 0) - MvPolynomial.X (r 2)) *
            (MvPolynomial.X (r 1) - MvPolynomial.X (r 3))) =
        (MvPolynomial.X (r 0) - MvPolynomial.X (r 1)) *
          (MvPolynomial.X (r 2) - MvPolynomial.X (r 3)) *
          ((MvPolynomial.X (q 0) - MvPolynomial.X (q 2)) *
            (MvPolynomial.X (q 1) - MvPolynomial.X (q 3))) := by
    apply (IsFractionRing.injective P (rootsField n))
    simpa only [map_mul, map_sub, root] using hmul
  let f : Fin n → Fin n := fun i => if i = r 0 then r 1 else i
  have hfq (i : Fin 4) : f (q i) = q i := ite_eq_right (hq0 i)
  have hfr (i : Fin 4) (hi : i ≠ 0) : f (r i) = r i := ite_eq_right (hr.ne hi)
  have hren := congrArg (MvPolynomial.rename f (R := ℂ)) hp
  have hzero :
      ((MvPolynomial.X (q 0) - MvPolynomial.X (q 1)) *
        (MvPolynomial.X (q 2) - MvPolynomial.X (q 3)) *
        ((MvPolynomial.X (r 1) - MvPolynomial.X (r 2)) *
          (MvPolynomial.X (r 1) - MvPolynomial.X (r 3))) : P) = 0 := by
    simpa only [map_mul, map_sub, MvPolynomial.rename_X, hfq, hfr 1 (by decide),
      hfr 2 (by decide), hfr 3 (by decide), show f (r 0) = r 1 from ite_eq_left rfl,
      sub_self, zero_mul] using hren
  have hX (i j : Fin n) (h : i ≠ j) : (MvPolynomial.X i - MvPolynomial.X j : P) ≠ 0 :=
    sub_ne_zero.mpr ((MvPolynomial.X_injective (R := ℂ)).ne h)
  exact (mul_ne_zero
    (mul_ne_zero (hX _ _ (hq.ne (by decide))) (hX _ _ (hq.ne (by decide))))
    (mul_ne_zero (hX _ _ (hr.ne (by decide))) (hX _ _ (hr.ne (by decide))))) hzero

private lemma cross_faithful {n : ℕ} (hn : 5 ≤ n) (p : Equiv.Perm (Fin n))
    (hp : ∀ q : Fin 4 → Fin n, cross q = cross (p ∘ q)) : p = 1 := by
  classical
  apply Equiv.ext
  intro i
  change p i = i
  by_contra hi
  let s := (Finset.univ : Finset (Fin n)).erase (p i)
  have hs : s.card = n - 1 := by simp [s]
  obtain ⟨b, hb, hbi⟩ := Finset.exists_mem_ne (s := s) (by omega) i
  have hs' : (s.erase b).card = n - 2 := by
    rw [Finset.card_erase_of_mem hb, hs]; omega
  obtain ⟨c, hc, hci⟩ := Finset.exists_mem_ne (s := s.erase b) (by omega) i
  have hs'' : ((s.erase b).erase c).card = n - 3 := by
    rw [Finset.card_erase_of_mem hc, hs']; omega
  obtain ⟨d, hd, hdi⟩ := Finset.exists_mem_ne (s := (s.erase b).erase c) (by omega) i
  simp only [s, Finset.mem_erase, Finset.mem_univ, and_true] at hb hc hd
  let q : Fin 4 → Fin n := ![i, b, c, d]
  have hq : Function.Injective q := by
    intro a a' he
    fin_cases a <;> fin_cases a' <;> simp [q] at he ⊢ <;> omega
  have hmem := cross_support q (p ∘ q) hq (p.injective.comp hq) (hp q)
  obtain ⟨j, hj⟩ := hmem
  fin_cases j <;> simp [q] at hj <;> omega

private noncomputable abbrev crossField (n : ℕ) : IntermediateField ℂ (rootsField n) :=
  adjoin ℂ (Set.range (cross (n := n)))

private lemma cross_permuted {n : ℕ}
    (σ : rootsField n ≃ₐ[generalBaseField n] rootsField n) :
    ∃ p : Equiv.Perm (Fin n), (∀ i, σ (root n i) = root n (p i)) ∧
      ∀ q : Fin 4 → Fin n, σ (cross q) = cross (p ∘ q) := by
  classical
  obtain ⟨p, hp⟩ : ∃ p : Equiv.Perm (Fin n), ∀ i, σ (root n i) = root n (p i) := by
    have hex (i : Fin n) : ∃ j, σ (root n i) = root n j := by
      have hz : aeval (σ (root n i)) (generalPolynomial n) = 0 := by
        rw [Polynomial.aeval_algHom_apply, root_mem_generalPolynomial_roots, map_zero]
      simpa [aeval_def, eval₂_eq_eval_map, map_generalPolynomial, eval_prod,
        Finset.prod_eq_zero_iff, sub_eq_zero] using hz
    choose f hf using hex
    have hf' : Function.Injective f := fun i j hij =>
      root_injective n (σ.injective ((hf i).trans ((congrArg (root n) hij).trans (hf j).symm)))
    exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf'), hf⟩
  refine ⟨p, hp, ?_⟩
  intro q
  simp [cross, hp]

private lemma cross_compositum {n : ℕ} (hn : 5 ≤ n)
    [IsGalois (generalBaseField n) (rootsField n)]
    [FiniteDimensional (generalBaseField n) (rootsField n)] :
    crossField n ⊔ generalBaseField n = ⊤ := by
  classical
  let J := adjoin (generalBaseField n) (Set.range (cross (n := n)))
  have hfix : J.fixingSubgroup = ⊥ := by
    apply eq_bot_iff.mpr
    intro σ hσ
    obtain ⟨p, hp, hpc⟩ := cross_permuted σ
    have hp' : p = 1 := by
      apply cross_faithful hn
      intro q
      have hx := (mem_fixingSubgroup_iff J σ).mp hσ (cross q)
        (subset_adjoin (generalBaseField n) _ (Set.mem_range_self q))
      exact hx.symm.trans (hpc q)
    have hr (i : Fin n) : σ (root n i) = root n i := by simpa [hp'] using hp i
    let T : IntermediateField ℂ (rootsField n) :=
      (σ.toRingHom.eqLocusField (RingHom.id _)).toIntermediateField
        (σ.toAlgHom.restrictScalars ℂ).commutes
    have hT : (⊤ : IntermediateField ℂ (rootsField n)) ≤ T := by
      rw [← adjoin_roots_eq_top n]
      apply adjoin_le_iff.mpr
      rintro _ ⟨i, rfl⟩
      exact hr i
    apply Subgroup.mem_bot.mpr
    apply AlgEquiv.ext
    intro z
    exact hT (Set.mem_univ z)
  have ht : J = ⊤ := by
    rw [← IsGalois.fixedField_fixingSubgroup J, hfix, fixedField_bot]
  have hr := congrArg (restrictScalars ℂ) ht
  simpa [J, restrictScalars_adjoin_eq_sup, crossField, sup_comm] using hr

private lemma cross_trdeg (n : ℕ) (hn : 3 ≤ n) : Algebra.trdeg ℂ (crossField n) ≤ (n - 3 : ℕ) := by
  classical
  let m := n - 3
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  let x := root n
  let num (i : Fin n) := (x i - x a) * (x b - x c)
  let den (i : Fin n) := (x i - x c) * (x b - x a)
  let scale (i : Fin n) := if i = c then num i else den i
  let u (i : Fin n) := num i / scale i
  let v (i : Fin n) := den i / scale i
  let idx (j : Fin m) : Fin n := ⟨j.val + 3, by omega⟩
  let params := u ∘ idx
  let E := adjoin ℂ (Set.range params)
  have hsub {i j : Fin n} (h : i ≠ j) : x i - x j ≠ 0 :=
    sub_ne_zero.mpr ((root_injective n).ne h)
  have hab : a ≠ b := by simp [a, b]
  have hac : a ≠ c := by simp [a, c]
  have hbc : b ≠ c := by simp [b, c]
  have hscale (i : Fin n) : scale i ≠ 0 := by
    dsimp [scale]
    split_ifs with hi
    · subst i; exact mul_ne_zero (hsub hac.symm) (hsub hbc)
    · exact mul_ne_zero (hsub hi) (hsub hab.symm)
  have hu (i : Fin n) : u i ∈ E := by
    by_cases hi : i = a
    · subst i; simp [u, num]
    by_cases hi' : i = b
    · subst i
      have hd : den b ≠ 0 := mul_ne_zero (hsub hbc) (hsub hab.symm)
      have hnum : num b = den b := by dsimp [num, den]; ring
      dsimp only [u, scale]
      rw [ite_eq_right hbc]
      change num b / den b ∈ E
      rw [hnum, div_self hd]
      exact one_mem E
    by_cases hi'' : i = c
    · subst i
      simp [u, scale, div_self (show num c ≠ 0 by simpa [scale] using hscale c)]
    have hval : 3 ≤ i.val := by
      have hia : i.val ≠ 0 := fun h => hi (Fin.ext h)
      have hib : i.val ≠ 1 := fun h => hi' (Fin.ext h)
      have hic : i.val ≠ 2 := fun h => hi'' (Fin.ext h)
      omega
    let j : Fin m := ⟨i.val - 3, by dsimp [m]; omega⟩
    have hij : idx j = i := by apply Fin.ext; dsimp [idx, j]; omega
    rw [← hij]
    exact subset_adjoin ℂ _ (Set.mem_range_self (f := params) j)
  have hv (i : Fin n) : v i ∈ E := by
    by_cases hi : i = c
    · subst i; simp [v, den]
    · simp [v, scale, hi, div_self (show den i ≠ 0 by simpa [scale, hi] using hscale i)]
  let bracket (i j : Fin n) := u i * v j - u j * v i
  let weight := (x a - x c) * (x b - x a) * (x b - x c)
  have hw : weight ≠ 0 := mul_ne_zero (mul_ne_zero (hsub hac) (hsub hab.symm)) (hsub hbc)
  have hbkt (i j : Fin n) : bracket i j = (x i - x j) * weight / (scale i * scale j) := by
    dsimp [bracket, u, v]
    field_simp [hscale]
    dsimp [num, den, weight]
    ring
  have hmem (i j : Fin n) : bracket i j ∈ E :=
    sub_mem (mul_mem (hu i) (hv j)) (mul_mem (hu j) (hv i))
  have hcross : crossField n ≤ E := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨q, rfl⟩
    have he : cross q = bracket (q 0) (q 1) * bracket (q 2) (q 3) /
        (bracket (q 0) (q 2) * bracket (q 1) (q 3)) := by
      by_cases h02 : q 0 = q 2
      · simp [cross, bracket, h02]
      by_cases h13 : q 1 = q 3
      · simp [cross, bracket, h13]
      change (x (q 0) - x (q 1)) * (x (q 2) - x (q 3)) /
        ((x (q 0) - x (q 2)) * (x (q 1) - x (q 3))) = _
      simp only [hbkt]
      field_simp [hscale, hsub h02, hsub h13, hw]
    rw [he]
    exact div_mem (mul_mem (hmem _ _) (hmem _ _)) (mul_mem (hmem _ _) (hmem _ _))
  have hE : Algebra.trdeg ℂ E ≤ m := by
    open scoped algebraAdjoinAdjoin in
      rw [← trdeg_add_eq ℂ (Algebra.adjoin ℂ (Set.range params)),
        trdeg_eq_zero (R := Algebra.adjoin ℂ (Set.range params)), add_zero,
        Algebra.adjoin_range_eq_range_aeval]
      let φ := MvPolynomial.aeval (R := ℂ) params
      simpa [MvPolynomial.trdeg_of_isDomain] using
        trdeg_le_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  exact (trdeg_le_of_injective (inclusion hcross) (inclusion hcross).injective).trans hE

private lemma cross_descent {n : ℕ} (hn : 5 ≤ n) :
    IsDescent n (crossField n ⊓ generalBaseField n) (crossField n) := by
  classical
  let K := rootsField n
  let B := generalBaseField n
  have hne : generalPolynomial n ≠ 0 := by
    intro he
    have hprod : (∏ i : Fin n, (X - C (root n i)) : K[X]) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (root n i))
    exact hprod (by rw [← map_generalPolynomial, he, Polynomial.map_zero])
  let : (generalPolynomial n).IsSplittingField B K := by
    rw [isSplittingField_iff_intermediateField]
    refine ⟨?_, ?_⟩
    · rw [map_generalPolynomial]
      exact Splits.prod fun _ _ => Splits.X_sub_C _
    · apply restrictScalars_injective ℂ
      rw [restrictScalars_top]
      have hr : (generalPolynomial n).rootSet K =
          {z : K | aeval z (generalPolynomial n) = 0} := by
        ext z
        simp [mem_rootSet, hne]
      rw [hr, restrictScalars_adjoin_generalPolynomial]
  let := IsSplittingField.finiteDimensional K (generalPolynomial n)
  let : IsGalois B K := by
    apply IsGalois.of_separable_splitting_field (p := generalPolynomial n)
    rw [← separable_map (algebraMap B K), map_generalPolynomial]
    exact separable_prod_roots n
  let S := Set.range (cross (n := n))
  let := (Set.finite_range (cross (n := n))).fintype
  let g : K[X] := ∏ z : S, (X - C z.val)
  have hS (σ : K ≃ₐ[B] K) : ∀ z ∈ S, σ z ∈ S := by
    obtain ⟨p, _, hp⟩ := cross_permuted σ
    rintro _ ⟨q, rfl⟩
    exact ⟨p ∘ q, (hp q).symm⟩
  have hfixed (σ : K ≃ₐ[B] K) : g.map σ = g := by
    let e : S ≃ S := Equiv.ofBijective
      (fun z : S => ⟨σ z.val, hS σ z.val z.property⟩)
      ⟨fun _ _ h => Subtype.ext (σ.injective (congrArg Subtype.val h)),
        fun z => ⟨⟨σ.symm z.val, hS σ.symm z.val z.property⟩,
          Subtype.ext (σ.apply_symm_apply z.val)⟩⟩
    simp only [g, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    change (∏ z : S, (X - C (e z).val)) = _
    exact Equiv.prod_comp e (fun z : S => X - C z.val)
  let F := crossField n ⊓ B
  have hcoeff (k : ℕ) : g.coeff k ∈ F := by
    constructor
    · let f : S → crossField n := fun z => ⟨z.val, subset_adjoin ℂ _ z.property⟩
      have hmap : (∏ z : S, (X - C (f z))).map (algebraMap (crossField n) K) = g := by
        simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
        rfl
      rw [← hmap, coeff_map]
      exact ((∏ z : S, (X - C (f z))).coeff k).property
    · have hk : ∀ σ : K ≃ₐ[B] K, σ (g.coeff k) = g.coeff k := by
        intro σ
        simpa using congrArg (fun p : K[X] => p.coeff k) (hfixed σ)
      obtain ⟨z, hz⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := B) (g.coeff k)).mpr hk
      exact hz ▸ z.property
  have hlift : g ∈ Polynomial.lifts (algebraMap F K) :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr fun k => ⟨⟨_, hcoeff k⟩, rfl⟩
  obtain ⟨f, hf⟩ := (Polynomial.lifts_iff_set_range _).mp hlift
  have hfne : f ≠ 0 := by
    intro he
    have hgne : g ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun z _ => X_sub_C_ne_zero z.val)
    exact hgne (by rw [← hf, he, Polynomial.map_zero])
  have hroots : {z : K | aeval z f = 0} = S := by
    ext z
    simp [aeval_def, eval₂_eq_eval_map, hf, g, eval_prod, Finset.prod_eq_zero_iff,
      sub_eq_zero, Subtype.exists]
  refine ⟨inf_le_right, inf_le_left, rfl, cross_compositum hn, f, hfne, ?_, ?_, ?_⟩
  · rw [hf]
    exact Splits.prod fun _ _ => Splits.X_sub_C _
  · rw [hf]
    exact separable_prod_X_sub_C_iff.mpr Subtype.val_injective
  · rw [hroots, restrictScalars_adjoin_eq_sup]
    exact sup_eq_right.mpr inf_le_left

/-- **Upper bound for the essential dimension of symmetric groups.** Write
$\operatorname{ed}(S_n)$ for the essential dimension of the symmetric group $S_n$ over
$\mathbb{C}$ in the general-polynomial sense: the least transcendence degree over $\mathbb{C}$
of a subfield $F_0$ of the coefficient field $\mathbb{C}(a_1, \dots, a_n)$ of the general
polynomial of degree $n$ over which that polynomial descends up to Tschirnhaus transformation.
Then $\operatorname{ed}(S_n) \le n - 3$ for every natural number $n \ge 5$.

Source: Buhler--Reichstein (1997), the classical Tschirnhaus bound
`ed_ℂ(Sₙ) ≤ n - 3` for `n ≥ 5`. -/
public theorem buhlerReichstein1997UpperBound_wanted :
    ∀ n ≥ 5, edSn n ≤ n - 3
    := by
  intro n hn
  let E := crossField n
  let F := E ⊓ generalBaseField n
  apply Nat.sInf_le
  refine ⟨F, E, cross_descent hn, ?_⟩
  have hdeg := trdeg_le_of_injective (inclusion (show F ≤ E from inf_le_left))
    (inclusion inf_le_left).injective
  simpa [transDegNat] using
    Cardinal.toNat_le_toNat (hdeg.trans (cross_trdeg n (by omega))) (by simp)

end MathlibExt.FieldTheory.EssentialDimensionSymmetricWanted
