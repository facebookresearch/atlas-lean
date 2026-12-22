/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

/-! # The three quadratic bases of the splitting field of a quartic radical -/

namespace MetaMathlibExt
open Polynomial IntermediateField Module Complex
private abbrev quart {K : Type*} [Ring K] (x : K) :=
  x ^ 4 - 2 * x ^ 2 - 1

private lemma radicalIrr : Irreducible (quart (X : ℚ[X])) := by
  let twoPrime : Fact (Nat.Prime 2) := ⟨by decide⟩
  let p : ℤ[X] := X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 - 2
  have M : p.Monic := by dsimp [p]; monicity!
  have D : p.natDegree = 4 := by dsimp [p]; compute_degree!
  have eisen : p.IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
    rw [isEisensteinAt_iff, M.leadingCoeff, Ideal.span_singleton_pow];
    refine ⟨fun H ↦ (by decide : ¬(2 : ℤ) ∣ 1) (Ideal.mem_span_singleton.mp H), ?_, ?_⟩
    · intro i hi; rw [D] at hi; apply Ideal.mem_span_singleton.mpr;
      interval_cases i <;>
        norm_num [p, ← C_ofNat, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C]
    · intro H; have T := Ideal.mem_span_singleton.mp H;
      norm_num [p, coeff_zero_eq_eval_zero] at T
  have irr :=
    (M.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
      (eisen.irreducible (Int.ideal_span_isMaximal_of_prime 2).isPrime M.isPrimitive
        (by omega))
  apply (MulEquiv.irreducible_iff (algEquivAevalXAddC (1 : ℚ))).mp; convert irr using 1;
  simp [p, quart, algEquivAevalXAddC_apply, map_ofNat]; ring

private noncomputable abbrev alpha : ℂ :=
  (Real.sqrt (1 + Real.sqrt 2) : ℝ)

private noncomputable abbrev rtwo : ℂ :=
  (Real.sqrt 2 : ℝ)

private noncomputable abbrev L :=
  ℚ⟮alpha, Complex.I⟯

private lemma rootsData : alpha ^ 2 = 1 + rtwo ∧ rtwo ^ 2 = 2 ∧ alpha ≠ 0 ∧ quart alpha = 0 := by
  have H : (Real.sqrt (1 + Real.sqrt 2)) ^ 2 = 1 + Real.sqrt 2 := Real.sq_sqrt (by positivity)
  have T : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have A : alpha ^ 2 = 1 + rtwo := by dsimp [alpha, rtwo]; exact_mod_cast H
  have B : rtwo ^ 2 = 2 := by exact_mod_cast T
  exact
    ⟨A, B, (by dsimp [alpha]; norm_cast; positivity), by
      dsimp [quart];
      linear_combination (alpha ^ 2 - 1 + rtwo) * A + B⟩

private lemma stem : finrank ℚ L = 8 ∧ IsSplittingField ℚ L (quart X) := by
  classical
  obtain ⟨A, B, N, F⟩ := rootsData
  let x : L := ⟨alpha, subset_adjoin ℚ _ (by simp)⟩;
  let i : L := ⟨I, subset_adjoin ℚ _ (by simp)⟩
  let y : L := i / x
  have nx : x ≠ 0 := fun h ↦ N (congrArg Subtype.val h)
  have ii : i ^ 2 = -1 := Subtype.ext I_sq
  have R : quart x = 0 := Subtype.ext F
  have M : (quart (X : ℚ[X])).Monic := by dsimp [quart]; monicity!
  have E : aeval x (quart (X : ℚ[X])) = 0 := by
    simpa only [quart, map_sub, map_mul, map_pow, map_ofNat, map_one, aeval_X] using R
  have mp := minpoly.eq_of_irreducible_of_monic radicalIrr E M
  have ix : IsIntegral ℚ x := ⟨_, M, E⟩
  let K := ℚ⟮x⟯
  have nK : finrank ℚ K = 4 := by rw [adjoin.finrank ix, ← mp]; dsimp [quart]; compute_degree!
  have generate : ℚ⟮x, i⟯ = ⊤ := by
    let H := ℚ⟮x, i⟯;
    have T : L ≤ H.map L.val :=
      adjoin_le_iff.mpr
        (by
          rintro z (rfl | h)
          · exact ⟨x, subset_adjoin ℚ _ (by simp), rfl⟩
          · obtain rfl := Set.mem_singleton_iff.mp h;
            exact ⟨i, subset_adjoin ℚ _ (by simp), rfl⟩)
    apply top_unique; intro z _; obtain ⟨w, W, eq⟩ := T z.property;
    exact (Subtype.ext eq : w = z) ▸ W
  have realField : K ≤ ((IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange).comap L.val := by
    apply adjoin_simple_le_iff.mpr; exact ⟨Real.sqrt (1 + Real.sqrt 2), rfl⟩
  have NS (z : K) : z ^ 2 ≠ -1 := by
    intro h; obtain ⟨s, S⟩ := realField z.property
    have en := congrArg (fun u : K ↦ ((u : L) : ℂ)) h; change ((z : L) : ℂ) ^ 2 = -1 at en
    change (s : ℂ) = ((z : L) : ℂ) at S; rw [← S] at en;
    have bad : s ^ 2 = -1 := by exact_mod_cast en
    nlinarith [sq_nonneg s]
  let P : K[X] := X ^ 2 + 1
  have PI : Irreducible P := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show P.natDegree = 2 by dsimp [P]; compute_degree!]; decide
    · intro z h; apply NS z; change eval z P = 0 at h; simp [P] at h; linear_combination h
  have ev : aeval i P = 0 := by simp [P, ii]
  have min := minpoly.eq_of_irreducible_of_monic PI ev (by dsimp [P]; monicity!)
  have kt : K⟮i⟯ = ⊤ := by
    apply restrictScalars_injective ℚ; rw [restrictScalars_top];
    exact (adjoin_simple_adjoin_simple ℚ x i).trans generate
  have int : IsIntegral K i := ⟨_, by dsimp [P]; monicity!, ev⟩
  let pb := PowerBasis.ofAdjoinSimpleEqTop int kt
  have d : finrank K L = 2 := by
    rw [pb.finrank, PowerBasis.ofAdjoinSimpleEqTop_dim, ← min];
    dsimp [P]; compute_degree!
  have degree : finrank ℚ L = 8 := by rw [← finrank_mul_finrank ℚ K L, nK, d]
  let finiteRadical : FiniteDimensional ℚ L :=
    finite_of_finrank_pos (degree ▸ (by decide : 0 < 8))
  have Y : y ^ 2 = 2 - x ^ 2 := by dsimp [y]; field_simp; linear_combination ii + R
  have prod :
    (quart (X : ℚ[X])).map (algebraMap ℚ L) =
      (X - C x) * (X - C (-x)) * (X - C y) * (X - C (-y)) := by
    simp only [quart, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_one, Polynomial.map_ofNat, map_neg]
    have h := congrArg (C : L →+* L[X]) Y; have r := congrArg (C : L →+* L[X]) R;
    dsimp only [quart] at r;
    simp only [map_sub, map_mul, map_ofNat, map_one, map_zero, map_pow] at h r
    linear_combination (X ^ 2 - (C x) ^ 2) * h + r
  refine
    ⟨degree,
      ⟨prod ▸
          (((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)).mul
            (Splits.X_sub_C _),
        ?_⟩⟩
  let H := adjoin ℚ ((quart (X : ℚ[X])).rootSet L)
  have mem (a : L) (Z : a = x ∨ a = y) : a ∈ H := by
    apply subset_adjoin;
    rw [mem_rootSet_of_ne M.ne_zero, ← eval_map_algebraMap, prod];
    rcases Z with rfl | rfl <;> simp
  have m := mem x (Or.inl rfl); have n := mem y (Or.inr rfl)
  have hn : i ∈ H := (show x * y = i by dsimp [y]; field_simp) ▸ mul_mem m n
  have eq : H = ⊤ :=
    top_unique
      (generate ▸
        adjoin_le_iff.mpr
          (by
            rintro z (rfl | h)
            · exact m
            · obtain rfl := Set.mem_singleton_iff.mp h; exact hn))
  rw [←
    adjoin_toSubalgebra_of_isAlgebraic (fun z _ ↦ (IsIntegral.of_finite ℚ z).isAlgebraic)];
  change H.toSubalgebra = ⊤; rw [eq]; rfl

private abbrev idx (j : Fin 8) (n : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3], ![0, 3, 2, 1], ![1, 2, 3, 0], ![1, 0, 3, 2], ![2, 3, 0, 1], ![2, 1, 0, 3],
      ![3, 0, 1, 2], ![3, 2, 1, 0]]
    j n

private abbrev compose (j k : Fin 8) : Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7], ![1, 0, 7, 6, 5, 4, 3, 2], ![2, 3, 4, 5, 6, 7, 0, 1],
      ![3, 2, 1, 0, 7, 6, 5, 4], ![4, 5, 6, 7, 0, 1, 2, 3], ![5, 4, 3, 2, 1, 0, 7, 6],
      ![6, 7, 0, 1, 2, 3, 4, 5], ![7, 6, 5, 4, 3, 2, 1, 0]]
    j k

private abbrev fixes (a : Fin 3) (j : Fin 8) : Bool :=
  ![![true, true, false, false, true, true, false, false],
      ![true, false, false, true, true, false, false, true],
      ![true, false, true, false, true, false, true, false]]
    a j

private lemma groupOfFour (S : Finset (Fin 8)) (n : S.card = 4)
    (closed : ∀ i ∈ S, ∀ j ∈ S, compose i j ∈ S) : ∃ k : Fin 3, ∀ j, j ∈ S ↔ fixes k j :=
  (by decide +kernel :
      ∀ S : Finset (Fin 8),
        S.card = 4 →
          (∀ i ∈ S, ∀ j ∈ S, compose i j ∈ S) → ∃ k : Fin 3, ∀ j, j ∈ S ↔ fixes k j)
    S n closed

private lemma topology {K : Type*} [Field K] [CharZero K] (x y : K) (D : finrank ℚ K = 8)
    (gen : ℚ⟮x, y⟯ = ⊤) (R : quart x = 0) (Y : y ^ 2 = 2 - x ^ 2) (I : (x * y) ^ 2 = -1)
    [IsGalois ℚ K] :
    let v : Fin 4 → K := ![x, y, -x, -y];
    let b : Fin 3 → K := ![x ^ 2 - 1, x * y, (x ^ 2 - 1) * (x * y)]
    ∃ g : Fin 8 ≃ (K ≃ₐ[ℚ] K),
      (∀ j n, g j (v n) = v (idx j n)) ∧
        (∀ k j, g j (b k) = b k ↔ fixes k j) ∧
          (∀ E : IntermediateField ℚ K, finrank ℚ E = 2 ↔ ∃ k, E = ℚ⟮b k⟯) := by
  classical
  intro v b;
  let finiteK : FiniteDimensional ℚ K := finite_of_finrank_pos (D ▸ (by decide : 0 < 8))
  have nx : x ≠ 0 := by intro Z; rw [Z, zero_mul, zero_pow (by decide)] at I; norm_num at I
  have ny : y ≠ 0 := by intro Z; rw [Z, mul_zero, zero_pow (by decide)] at I; norm_num at I
  have w : (x ^ 2 - 1) ^ 2 = 2 := by linear_combination R
  have wN : x ^ 2 - 1 ≠ 0 := by intro h; rw [h] at w; norm_num at w
  have diff : x ^ 2 ≠ y ^ 2 := by rw [Y]; intro H; apply wN; linear_combination H / 2
  have neq : x ≠ y := fun h ↦ diff (h ▸ rfl)
  have neg : x ≠ -y := fun H ↦ diff (by rw [H]; ring)
  have inj : Function.Injective v := by
    intro i j h; fin_cases i <;> fin_cases j
    · rfl
    · change x = y at h; exfalso; apply neq;
      first
      | linear_combination h
    · change x = -x at h; exfalso; apply nx; linear_combination h / 2
    · change x = -y at h; exfalso; apply neg;
      first
      | linear_combination h
    · change y = x at h; exfalso; apply neq;
      first
      | linear_combination h
      | linear_combination -h
    · rfl
    · change y = -x at h; exfalso; apply neg;
      first
      | linear_combination h
    · change y = -y at h; exfalso; apply ny; linear_combination h / 2
    · change -x = x at h; exfalso; apply nx; linear_combination -h / 2
    · change -x = y at h; exfalso; apply neg;
      first
      | linear_combination h
      | linear_combination -h
    · rfl
    · change -x = -y at h; exfalso; apply neq;
      first
      | linear_combination h
      | linear_combination -h
    · change -y = x at h; exfalso; apply neg;
      first
      | linear_combination h
      | linear_combination -h
    · change -y = y at h; exfalso; apply ny; linear_combination -h / 2
    · change -y = -x at h; exfalso; apply neq;
      first
      | linear_combination h
    · rfl
  have root (z : K) (H : quart z = 0) : ∃ i, v i = z := by
    have T : (z - x) * (z + x) * (z - y) * (z + y) = 0 := by
      linear_combination H - R + (x ^ 2 - z ^ 2) * Y
    rcases mul_eq_zero.mp T with T | T
    · rcases mul_eq_zero.mp T with T | T
      · rcases mul_eq_zero.mp T with T | T;
        exacts [⟨0, (sub_eq_zero.mp T).symm⟩, ⟨2, by change -x = z; linear_combination -T⟩]
      · exact ⟨1, (sub_eq_zero.mp T).symm⟩
    · exact ⟨3, by change -y = z; linear_combination -T⟩
  have yr : quart y = 0 := by dsimp [quart]; linear_combination R + (y ^ 2 - x ^ 2) * Y
  have spec (σ : K ≃ₐ[ℚ] K) : ∃ j, σ x = v (idx j 0) ∧ σ y = v (idx j 1) := by
    have keep (z : K) (Z : quart z = 0) : quart (σ z) = 0 := by
      simpa only [quart, map_pow, map_mul, map_sub, map_ofNat, map_one, map_zero] using
        congrArg σ Z
    obtain ⟨a, A⟩ := root _ (keep _ R); obtain ⟨c, C⟩ := root _ (keep _ yr)
    have different : a ≠ c := by
      intro h;
      exact neq (σ.injective (A.symm.trans ((congrArg v h).trans C)))
    have op : ∀ n : Fin 4, v (n + 2) = -v n := by intro n; fin_cases n <;> simp [v]
    have antipodal : c ≠ a + 2 := by
      rintro rfl; rw [op, A, ← map_neg] at C;
      exact neg (by linear_combination -(σ.injective C))
    obtain ⟨j, j0, j1⟩ :=
      (by decide : ∀ a c : Fin 4, a ≠ c → c ≠ a + 2 → ∃ j, idx j 0 = a ∧ idx j 1 = c) a c
        different antipodal
    exact ⟨j, j0 ▸ A.symm, j1 ▸ C.symm⟩
  have ext (σ τ : K ≃ₐ[ℚ] K) (A : σ x = τ x) (B : σ y = τ y) : σ = τ := by
    apply AlgEquiv.ext; intro z;
    apply DFunLike.congr_fun (f := σ.toAlgHom) (g := τ.toAlgHom) _ z;
    apply AlgHom.ext_of_adjoin_eq_top (s := { x, y })
    · rw [←
        adjoin_toSubalgebra_of_isAlgebraic (fun z _ ↦ (IsIntegral.of_finite ℚ z).isAlgebraic),
        gen];
      rfl
    · rintro z (rfl | h)
      · exact A
      · obtain rfl := Set.mem_singleton_iff.mp h; exact B
  choose c c0 c1 using spec
  have injc : Function.Injective c := fun A B H ↦
    ext _ _ ((c0 A).trans (H ▸ (c0 B).symm)) ((c1 A).trans (H ▸ (c1 B).symm))
  let g :=
    (Equiv.ofBijective c
        ((Nat.bijective_iff_injective_and_card c).mpr
          ⟨injc, by rw [IsGalois.card_aut_eq_finrank, D, Nat.card_fin]⟩)).symm
  have a0 (j : Fin 8) : g j x = v (idx j 0) := by
    have H := c0 (g j);
    change _ = v (idx (g.symm (g j)) 0) at H; simpa using H
  have a1 (j : Fin 8) : g j y = v (idx j 1) := by
    have H := c1 (g j);
    change _ = v (idx (g.symm (g j)) 1) at H; simpa using H
  have act (j n) : g j (v n) = v (idx j n) := by
    fin_cases n
    · exact a0 j
    · exact a1 j
    · change g j (-x) = _; rw [map_neg, a0]; fin_cases j <;> simp [idx, v]
    · change g j (-y) = _; rw [map_neg, a1]; fin_cases j <;> simp [idx, v]
  have table (k j) : g j (b k) = b k ↔ fixes k j := by
    have wp : x ^ 2 - 1 ≠ -(x ^ 2 - 1) := fun h ↦ wN (by linear_combination h / 2)
    have ip : x * y ≠ -(x * y) := fun h ↦ (mul_ne_zero nx ny) (by linear_combination h / 2)
    have zp : (x ^ 2 - 1) * (x * y) ≠ -((x ^ 2 - 1) * (x * y)) := fun h ↦
      (mul_ne_zero wN (mul_ne_zero nx ny)) (by linear_combination h / 2)
    fin_cases k <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_sub, map_pow, a0,
          idx, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val', Matrix.cons_val_fin_one,
          map_one, fixes, b, v, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk,
          Matrix.cons_val, Y, sub_left_inj, Bool.false_eq_true, iff_false, ne_eq, even_two,
          Even.neg_pow, map_mul, a1, mul_neg, iff_true, neg_mul, neg_neg] <;>
      first
      |
        (solve
          | ring)
      | intro h; apply wp; linear_combination h
      | intro h; apply wp; linear_combination -h
      | intro h; apply ip; linear_combination h
      | intro h; apply ip; linear_combination -h
      | intro h; apply zp; linear_combination h
      | intro h; apply zp; linear_combination -h
  have mulg (i j) : g (compose i j) = g i * g j := by
    apply ext <;> change _ = g i (g j _)
    · rw [a0, a0, act]; congr 1;
      exact (by decide : ∀ i j, idx (compose i j) 0 = idx i (idx j 0)) i j
    · rw [a1, a1, act]; congr 1;
      exact (by decide : ∀ i j, idx (compose i j) 1 = idx i (idx j 1)) i j
  have fix (z : K) (σ : K ≃ₐ[ℚ] K) : σ ∈ ℚ⟮z⟯.fixingSubgroup ↔ σ z = z := by
    constructor
    · intro h;
      exact (IntermediateField.mem_fixingSubgroup_iff ..).mp h _ (mem_adjoin_simple_self ℚ z)
    · intro h; rw [IntermediateField.mem_fixingSubgroup_iff]; intro t ht
      have inc : ℚ⟮z⟯.toSubalgebra ≤ σ.toAlgHom.equalizer (AlgHom.id ℚ K) := by
        rw [adjoin_toSubalgebra_of_isAlgebraic
            (fun z _ ↦ (IsIntegral.of_finite ℚ z).isAlgebraic)];
        apply Algebra.adjoin_le; exact Set.singleton_subset_iff.mpr h
      exact inc ht
  have cd (E : IntermediateField ℚ K) :
    (Finset.univ.filter (fun j ↦ g j ∈ E.fixingSubgroup)).card = finrank E K := by
    rw [← Fintype.card_coe];
    let e := g.subtypeEquiv (p := fun j ↦ g j ∈ E.fixingSubgroup) (fun _ ↦ Iff.rfl)
    have iso :
      { j // j ∈ Finset.univ.filter (fun j ↦ g j ∈ E.fixingSubgroup) } ≃ E.fixingSubgroup :=
      (Equiv.subtypeEquivRight (by simp)).trans e
    rw [Fintype.card_congr iso, ← Nat.card_eq_fintype_card,
      Nat.card_congr E.fixingSubgroupEquiv.toEquiv, IsGalois.card_aut_eq_finrank]
  refine ⟨g, act, table, ?_⟩; intro E; constructor
  · intro H; let S := Finset.univ.filter (fun j ↦ g j ∈ E.fixingSubgroup);
    have T := finrank_mul_finrank ℚ E K
    have n : S.card = 4 := by rw [H, D] at T; rw [cd]; omega
    obtain ⟨k, K⟩ :=
      groupOfFour S n
        (by
          intro i hi j hj;
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj ⊢; rw [mulg];
          exact E.fixingSubgroup.mul_mem hi hj)
    refine ⟨k, ?_⟩; apply IsGalois.intermediateFieldEquivSubgroup.injective;
    change E.fixingSubgroup = ℚ⟮b k⟯.fixingSubgroup; ext σ; obtain ⟨j, rfl⟩ := g.surjective σ
    change g j ∈ E.fixingSubgroup ↔ g j ∈ ℚ⟮b k⟯.fixingSubgroup; rw [fix, table];
    simpa [S] using K j
  · rintro ⟨k, rfl⟩; have T := finrank_mul_finrank ℚ ℚ⟮b k⟯ K
    have d : finrank ℚ⟮b k⟯ K = 4 := by
      rw [← cd];
      convert
        (by decide : ∀ k : Fin 3, (Finset.univ.filter (fun j ↦ fixes k j)).card = 4) k using
        2;
      ext j; simp [fix, table]
    rw [d, D] at T; omega

private lemma fieldFixed {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K] (z : K)
    (σ : K ≃ₐ[ℚ] K) (H : σ z = z) : ∀ w ∈ ℚ⟮z⟯, σ w = w := by
  have inc : ℚ⟮z⟯.toSubalgebra ≤ σ.toAlgHom.equalizer (AlgHom.id ℚ K) := by
    rw [adjoin_toSubalgebra_of_isAlgebraic
        (fun t _ ↦ (IsIntegral.of_finite ℚ t).isAlgebraic)];
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr H)
  exact fun _ m ↦ inc m

private lemma quadraticFactor {K : Type*} [Field K] [CharZero K] (E : IntermediateField ℚ K)
    (a : K) (s : E) (S : a ^ 2 = s) (N : a ≠ 0) (σ : K ≃ₐ[ℚ] K) (fixed : ∀ y ∈ E, σ y = y)
    (neg : σ a = -a) : Irreducible (X ^ 2 - C s) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (X ^ 2 - C s : E[X]).natDegree = 2 by compute_degree!]; decide
  · intro z h; change eval z (X ^ 2 - C s) = 0 at h;
    simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at h
    have H : (z : K) ^ 2 = a ^ 2 := (congrArg Subtype.val h).trans S.symm
    obtain e | e := sq_eq_sq_iff_eq_or_eq_neg.mp H <;> have f := fixed z z.property <;>
      rw [e] at f
    · exact N (by linear_combination (neg - f) / 2)
    · rw [map_neg, neg, neg_neg] at f; exact N (by linear_combination f / 2)

set_option maxHeartbeats 2000000 in
-- Compare the three fixed fields by evaluating all eight automorphisms.
open Classical in
/-- **Three quadratic base changes of a quartic radical.**
Let $α=√(1+√2)$, $β=i/α$ and $L=ℚ(α,i)$. In the splitting field of $X⁴-2X²-1$
there are exactly three quadratic subfields. Over $ℚ(√2)$ the two signs of $α$ and $β$
change independently, and the quartic is a product of two irreducible quadratics.
Over $ℚ(i)$ simultaneous negation and interchange generate a transitive Klein four group.
Over $ℚ(i√2)$ the rotation $(α,β)↦(β,-α)$ generates a cyclic group of order four.
The quartic stays irreducible over each of these last two fields.

Source: K. Conrad, [*Galois groups of cubics and quartics*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquartic.pdf),
Examples 4.10–4.11, p. 16. The simultaneous comparison over all three bases is derived here. -/
public theorem the_three_quadratic_base_changes_of_the_quartic_radical_one_plus_root_two :
    let a : ℂ := (Real.sqrt (1 + Real.sqrt 2) : ℝ);
    let K := ℚ⟮a, Complex.I⟯
    let x : K := ⟨a, subset_adjoin ℚ _ (by simp)⟩;
    let i : K := ⟨Complex.I, subset_adjoin ℚ _ (by simp)⟩
    let y := i / x;
    let w := x ^ 2 - 1;
    let F := ℚ⟮w⟯;
    let J := ℚ⟮i⟯;
    let T := ℚ⟮w * i⟯
    let s : F := ⟨w, mem_adjoin_simple_self ℚ w⟩
    finrank ℚ K = 8 ∧
      IsSplittingField ℚ K (X ^ 4 - 2 * X ^ 2 - 1) ∧
        (∀ E : IntermediateField ℚ K, finrank ℚ E = 2 ↔ E = F ∨ E = J ∨ E = T) ∧
          (X ^ 4 - 2 * X ^ 2 - 1 : F[X]) = (X ^ 2 - C (1 + s)) * (X ^ 2 - C (1 - s)) ∧
            Irreducible (X ^ 2 - C (1 + s)) ∧
              Irreducible (X ^ 2 - C (1 - s)) ∧
                Irreducible (X ^ 4 - 2 * X ^ 2 - 1 : J[X]) ∧
                  Irreducible (X ^ 4 - 2 * X ^ 2 - 1 : T[X]) ∧
                    (∀ u v : K,
                        (∃ σ : K ≃ₐ[ℚ] K, σ w = w ∧ σ x = u ∧ σ y = v) ↔
                          (u = x ∨ u = -x) ∧ (v = y ∨ v = -y)) ∧
                      (∀ u v : K,
                          (∃ σ : K ≃ₐ[ℚ] K, σ i = i ∧ σ x = u ∧ σ y = v) ↔
                            (u, v) ∈ [(x, y), (-x, -y), (y, x), (-y, -x)]) ∧
                        (∀ u v : K,
                          (∃ σ : K ≃ₐ[ℚ] K, σ (w * i) = w * i ∧ σ x = u ∧ σ y = v) ↔
                            (u, v) ∈ [(x, y), (y, -x), (-x, -y), (-y, x)]) := by
  intro a K x i y w F J T s
  obtain ⟨degree, spl⟩ := stem;
  let finiteK : FiniteDimensional ℚ K := finite_of_finrank_pos (degree ▸ (by decide : 0 < 8))
  let galSpl : IsSplittingField ℚ K (quart X) := spl
  let galoisK : IsGalois ℚ K := IsGalois.of_separable_splitting_field radicalIrr.separable
  have R : quart x = 0 := Subtype.ext rootsData.2.2.2;
  have N : x ≠ 0 := fun h ↦ rootsData.2.2.1 (congrArg Subtype.val h)
  have ii : i ^ 2 = -1 := Subtype.ext I_sq;
  have Y : y ^ 2 = 2 - x ^ 2 := by dsimp only [y]; field_simp; linear_combination ii + R
  have xy : x * y = i := by dsimp only [y]; field_simp
  have nw : w ≠ 0 := by
    have H : w ^ 2 = 2 := by dsimp [w]; linear_combination R
    intro Z; rw [Z] at H; norm_num at H
  have ny : y ≠ 0 := by intro Z; rw [Z, mul_zero] at xy; rw [← xy] at ii; norm_num at ii
  have top (S : IntermediateField ℚ K) (X : x ∈ S) (I : i ∈ S) : S = ⊤ := by
    have inc : K ≤ S.map K.val :=
      adjoin_le_iff.mpr
        (by
          rintro z (rfl | h)
          · exact ⟨x, X, rfl⟩
          · obtain rfl := Set.mem_singleton_iff.mp h; exact ⟨i, I, rfl⟩)
    apply top_unique; intro z _; obtain ⟨b, B, h⟩ := inc z.property;
    exact (Subtype.ext h : b = z) ▸ B
  have G : ℚ⟮x, y⟯ = ⊤ :=
    top _ (subset_adjoin ℚ _ (by simp))
      (xy ▸ mul_mem (subset_adjoin ℚ _ (by simp)) (subset_adjoin ℚ _ (by simp)))
  obtain ⟨g, act, table, cl⟩ := topology x y degree G R Y (xy ▸ ii)
  let roots : Fin 4 → K := ![x, y, -x, -y]; let B : Fin 3 → K := ![w, i, w * i]
  have tab (k j) : g j (B k) = B k ↔ fixes k j := by simpa only [B, w, xy] using table k j
  have xg (j) : g j x = roots (idx j 0) := act j 0;
  have yg (j) : g j y = roots (idx j 1) := act j 1
  have cls (E : IntermediateField ℚ K) : finrank ℚ E = 2 ↔ E = F ∨ E = J ∨ E = T := by
    rw [cl]; constructor
    · rintro ⟨k, h⟩; fin_cases k <;> simp_all [F, J, T, w]
    · rintro (rfl | rfl | rfl);
      exacts [⟨0, rfl⟩, ⟨1, by simp [J, xy]⟩, ⟨2, by simp [T, w, xy]⟩]
  have quartic (E : IntermediateField ℚ K) (dim : finrank ℚ E = 2) (full : E⟮x⟯ = ⊤) :
    Irreducible (quart (X : E[X])) := by
    have eval : aeval x (quart (X : E[X])) = 0 := by
      simpa only [quart, map_pow, map_mul, map_sub, map_one, map_ofNat, aeval_X] using R
    have H : IsIntegral E x := IsIntegral.of_finite ..; have f := finrank_mul_finrank ℚ E K
    have d : finrank E K = 4 := by rw [dim, degree] at f; omega
    have mp : quart (X : E[X]) = minpoly E x :=
      eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic H) (by dsimp [quart]; monicity!)
        (minpoly.dvd _ _ eval)
        (by rw [← adjoin.finrank H, full, finrank_top', d]; dsimp [quart]; compute_degree)
    exact mp ▸ minpoly.irreducible H
  have genJ : J⟮x⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := ℚ)];
    apply
      top _ (mem_adjoin_simple_self J x)
        (show i ∈ J⟮x⟯ from (J⟮x⟯).algebraMap_mem ⟨i, mem_adjoin_simple_self ℚ i⟩)
  have genT : T⟮x⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := ℚ)]; apply top _ (mem_adjoin_simple_self T x)
    have W : w ∈ T⟮x⟯ := sub_mem (pow_mem (mem_adjoin_simple_self T x) 2) (one_mem _)
    have I : w * i ∈ T⟮x⟯ :=
      (T⟮x⟯).algebraMap_mem (⟨w * i, mem_adjoin_simple_self ℚ (w * i)⟩ : T)
    exact (show w * i / w = i by field_simp) ▸ div_mem I W
  have fixed := fieldFixed w (g 4) ((tab 0 4).mpr (by decide))
  have rephrase (k : Fin 3) (u v : K) :
    (∃ σ : K ≃ₐ[ℚ] K, σ (B k) = B k ∧ σ x = u ∧ σ y = v) ↔
      ∃ j, fixes k j ∧ roots (idx j 0) = u ∧ roots (idx j 1) = v := by
    constructor
    · rintro ⟨σ, h, a, b⟩; obtain ⟨j, rfl⟩ := g.surjective σ;
      exact ⟨j, (tab _ _).mp h, (xg j).symm.trans a, (yg j).symm.trans b⟩
    · rintro ⟨j, h, a, b⟩; exact ⟨g j, (tab _ _).mpr h, (xg j).trans a, (yg j).trans b⟩
  refine
    ⟨degree, spl, cls, ?_,
      quadraticFactor F x (1 + s) (by change x ^ 2 = 1 + w; dsimp [w]; ring) N (g 4) fixed
        (xg 4),
      quadraticFactor F y (1 - s) (by change y ^ 2 = 1 - w; dsimp [w]; linear_combination Y)
        ny (g 4) fixed (yg 4),
      quartic J ((cls J).mpr (by tauto)) genJ, quartic T ((cls T).mpr (by tauto)) genT, ?_,
      ?_, ?_⟩
  · have W : s ^ 2 = 2 := Subtype.ext (show w ^ 2 = 2 by dsimp [w]; linear_combination R)
    simp only [map_add, map_sub, map_one]; have V := congrArg (C : F →+* F[X]) W;
    simp only [map_pow, map_ofNat] at V; linear_combination V
  · intro u v; rw [show w = B 0 from rfl, rephrase];
    simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false];
    simp [idx, fixes, roots, eq_comm]; tauto
  · intro u v; rw [show i = B 1 from rfl, rephrase];
    simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false];
    simp [idx, fixes, roots, Prod.mk.injEq, eq_comm]; tauto
  · intro u v; rw [show (w * i) = B 2 from rfl, rephrase];
    simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false];
    simp [idx, fixes, roots, Prod.mk.injEq, eq_comm]

end MetaMathlibExt
