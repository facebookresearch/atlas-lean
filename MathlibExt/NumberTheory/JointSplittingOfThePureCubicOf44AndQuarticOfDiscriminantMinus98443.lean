/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib

/-! # Simultaneous splitting in a cubic and a quartic field -/
namespace MetaMathlibExt
namespace JointCubicQuartic
open Polynomial NumberField Module
noncomputable section
private abbrev cub {A : Type*} [CommRing A] : A[X] :=
  X ^ 3 + 44

private abbrev qua {A : Type*} [CommRing A] : A[X] :=
  X ^ 4 - 2 * X ^ 2 + 3 * X - 7

private abbrev prodF {A : Type*} [CommRing A] : A[X] :=
  cub * qua

private lemma maps {A B : Type*} [CommRing A] [CommRing B] (h : A →+* B) :
    (cub (A := A)).map h = cub ∧
      (qua (A := A)).map h = qua ∧ (prodF (A := A)).map h = prodF :=
  by simp [cub, qua, prodF]

private lemma mons {A : Type*} [CommRing A] [Nontrivial A] :
    (cub (A := A)).Monic ∧ (qua (A := A)).Monic ∧ (prodF (A := A)).Monic := by
  dsimp [prodF, cub, qua]; constructor; · monicity!
  constructor <;> monicity!

private lemma degs {A : Type*} [CommRing A] [Nontrivial A] :
    (cub (A := A)).natDegree = 3 ∧ (qua (A := A)).natDegree = 4 := by
  dsimp [cub, qua];
  constructor <;> compute_degree!

private lemma sepC {k : Type*} [Field k] (H : (132 : k) ≠ 0) : (cub (A := k)).Separable := by
  let a : k[X] := (3); let b : k[X] := (-1) * X ^ 1;
  have eq : a * cub + b * cub.derivative = C (132 : k) := by
    dsimp [a, b, cub, qua];
    norm_num [derivative_add, derivative_sub, derivative_mul, derivative_X_pow,
        derivative_ofNat, derivative_X, Polynomial.C_ofNat]
    ring
  use C ((132 : k)⁻¹) * a, C ((132 : k)⁻¹) * b;
  rw [mul_assoc, mul_assoc, ← mul_add, eq, ← map_mul, inv_mul_cancel₀ H, map_one]

private lemma sepQ {k : Type*} [Field k] (H : (98443 : k) ≠ 0) : (qua (A := k)).Separable := by
  let a : k[X] := (-14656) + (-3840) * X ^ 1 + (752) * X ^ 2;
  let b : k[X] := (-1383) + (3852) * X ^ 1 + (960) * X ^ 2 + (-188) * X ^ 3;
  have eq : a * qua + b * qua.derivative = C (98443 : k) := by
    dsimp [a, b, cub, qua];
    norm_num [derivative_add, derivative_sub, derivative_mul, derivative_X_pow,
        derivative_ofNat, derivative_X, Polynomial.C_ofNat]
    ring
  use C ((98443 : k)⁻¹) * a, C ((98443 : k)⁻¹) * b;
  rw [mul_assoc, mul_assoc, ← mul_add, eq, ← map_mul, inv_mul_cancel₀ H, map_one]

private lemma cop {k : Type*} [Field k] (H : (2940925 : k) ≠ 0) :
    IsCoprime (cub (A := k)) qua := by
  let a : k[X] := (67421) + (-323) * X ^ 1 + (463) * X ^ 2 + (-1667) * X ^ 3;
  let b : k[X] := (3657) + (-463) * X ^ 1 + (1667) * X ^ 2;
  have eq : a * cub + b * qua = C (2940925 : k) := by
    dsimp [a, b, cub, qua];
    norm_num [derivative_add, derivative_sub, derivative_mul, derivative_X_pow,
        derivative_ofNat, derivative_X, Polynomial.C_ofNat]
    ring
  use C ((2940925 : k)⁻¹) * a, C ((2940925 : k)⁻¹) * b;
  rw [mul_assoc, mul_assoc, ← mul_add, eq, ← map_mul, inv_mul_cancel₀ H, map_one]

private abbrev L :=
  (prodF (A := ℚ)).SplittingField

private instance numberL : NumberField L :=
  NumberField.of_module_finite ℚ L

private lemma sep : (prodF (A := ℚ)).Separable :=
  (sepC (by norm_num)).mul (sepQ (by norm_num)) (cop (by norm_num))

private instance normalL : IsGalois ℚ L :=
  IsGalois.of_separable_splitting_field sep

private abbrev pol (c : Bool) {k : Type*} [CommRing k] : k[X] :=
  if c then cub else qua

private abbrev num (c : Bool) : ℕ :=
  if c then 3 else 4

private lemma monPol (c : Bool) {k : Type*} [CommRing k] [Nontrivial k] :
    (pol c (k := k)).Monic := by cases c <;> [exact mons.2.1; exact mons.1]

private lemma mapPol (c : Bool) {A B : Type*} [CommRing A] [CommRing B] (h : A →+* B) :
    (pol c (k := A)).map h = pol c := by cases c <;> [exact (maps h).2.1; exact (maps h).1]

private lemma degPol (c : Bool) {k : Type*} [CommRing k] [Nontrivial k] :
    (pol c (k := k)).natDegree = num c := by cases c <;> [exact degs.2; exact degs.1]

private lemma sepPol (c : Bool) : (pol c (k := ℚ)).Separable := by
  cases c;
  · exact sepQ (by norm_num)
  · exact sepC (by norm_num)

private lemma splitPol (c : Bool) : ((pol c).map (algebraMap ℚ L)).Splits := by
  have sp := SplittingField.splits (prodF (A := ℚ));
  change ((prodF : ℚ[X]).map _).Splits at sp;
  rw [prodF, Polynomial.map_mul,
    Polynomial.splits_mul (map_ne_zero (mons.1.ne_zero))
      (map_ne_zero (mons.2.1.ne_zero))] at sp;
  cases c <;> [exact sp.2; exact sp.1]

private instance splitFact (c : Bool) : Fact (((pol c).map (algebraMap ℚ L)).Splits) :=
  ⟨splitPol c⟩

private def label (c : Bool) : Fin (num c) ≃ (pol c (k := ℚ)).rootSet L :=
  (Fintype.equivFinOfCardEq
      (by rw [card_rootSet_eq_natDegree (sepPol c) (splitPol c), degPol])).symm

private def w (c : Bool) (i : Fin (num c)) : L :=
  (label c i).val

private def action (c : Bool) : Gal(L/ℚ) →* Equiv.Perm (Fin (num c)) :=
  (label c).symm.permCongrHom.toMonoidHom.comp
    ((Gal.galActionHom (pol c) L).comp (Gal.restrict (pol c) L))

private lemma actw (c : Bool) (g : Gal(L/ℚ)) (i : Fin (num c)) :
    w c (action c g i) = g (w c i) := by
  change (label c ((label c).symm _) : L) = _;
  rw [(label c).apply_symm_apply]; exact Gal.galActionHom_restrict _ _ _ _

private lemma wi (c : Bool) (i : Fin (num c)) : IsIntegral ℤ (w c i) := by
  refine ⟨pol c, monPol _, ?_⟩;
  have H : aeval (w c i) (pol c (k := ℚ)) = 0 := (mem_rootSet.mp (label c i).prop).2;
  change aeval (w c i) (pol c (k := ℤ)) = 0;
  cases c <;>
    simpa only [pol, Bool.false_eq_true, ite_false, ite_true, cub, qua, map_add, map_sub,
      map_mul, map_pow, map_ofNat, aeval_X] using H

private def ow (c : Bool) (i : Fin (num c)) : 𝓞 L :=
  ⟨w c i, wi c i⟩

private lemma splitO (c : Bool) : pol c (k := 𝓞 L) = ∏ i : Fin (num c), (X - C (ow c i)) := by
  classical
  apply Polynomial.map_injective (algebraMap (𝓞 L) L) (FaithfulSMul.algebraMap_injective _ _);
  rw [mapPol, Polynomial.map_prod]; simp only [Polynomial.map_sub, map_X, map_C];
  change pol c (k := L) = ∏ i, (X - C (w c i))
  have I : Function.Injective (w c) := Subtype.val_injective.comp (label c).injective
  have D : (∏ i, (X - C (w c i))) ∣ pol c := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ H; exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (I.ne H)).isUnit
    · intro i _; apply dvd_iff_isRoot.mpr; change (pol c (k := L)).eval (w c i) = 0;
      rw [← mapPol c (algebraMap ℚ L), eval_map]; exact (mem_rootSet.mp (label c i).prop).2
  apply
    eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _)
      (monPol c) D;
  rw [degPol, natDegree_prod _ _ fun _ _ ↦ X_sub_C_ne_zero _]; simp

private def pairAction : Gal(L/ℚ) →* (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 4)) :=
  (action true).prod (action false)

private lemma injPair : Function.Injective pairAction := by
  intro a b H;
  have h (c : Bool) : action c a = action c b := by
    cases c <;> [exact congrArg Prod.snd H; exact congrArg Prod.fst H]
  apply AlgEquiv.ext; intro x; apply (AlgHom.mem_equalizer a.toAlgHom b.toAlgHom _).mp;
  apply
    (show (⊤ : Subalgebra ℚ L) ≤ AlgHom.equalizer a.toAlgHom b.toAlgHom from ?_)
      Algebra.mem_top
  rw [← SplittingField.adjoin_rootSet (prodF (A := ℚ))]; apply Algebra.adjoin_le_iff.mpr;
  intro z Z; have Q := aeval_eq_zero_of_mem_rootSet Z;
  change aeval z (cub * qua : ℚ[X]) = 0 at Q; rw [map_mul, mul_eq_zero] at Q
  have ix (c : Bool) (E : aeval z (pol c (k := ℚ)) = 0) : a z = b z := by
    have T : z ∈ (pol c (k := ℚ)).rootSet L := mem_rootSet.mpr ⟨(monPol c).ne_zero, E⟩;
    obtain ⟨i, I⟩ := (label c).surjective ⟨z, T⟩;
    have V : w c i = z := congrArg Subtype.val I; rw [← V, ← actw, ← actw, h]
  rcases Q with C | C <;> [exact ix true C; exact ix false C]

private lemma fixed_base {p : ℕ} [P : Fact p.Prime] (T : Type*) [Field T] [Algebra (ZMod p) T]
    (x : T) : x ^ p = x ↔ ∃ a : ZMod p, algebraMap (ZMod p) T a = x := by
  classical
  let F := (X ^ p - X : (ZMod p)[X]);
  have M : F.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast P.out.one_lt)
  have H : F.roots = Finset.univ.val := by
    simpa [F, ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have eq : (∏ i : ZMod p, (X - C i)) = F := by
    rw [Finset.prod_eq_multiset_prod, ← H];
    apply prod_multiset_X_sub_C_of_monic_of_roots_card_eq M;
    rw [H, Finset.card_val, Finset.card_univ, ZMod.card, natDegree_X_pow_sub_X P.out.one_lt]
  have e := congrArg (Polynomial.aeval x) eq;
  change _ = aeval x (X ^ p - X : (ZMod p)[X]) at e;
  simp only [map_prod, map_sub, map_pow, aeval_X, aeval_C] at e
  rw [← sub_eq_zero, ← e, Finset.prod_eq_zero_iff];
  simp only [Finset.mem_univ, true_and, sub_eq_zero]; exact exists_congr fun a ↦ eq_comm

private lemma fixed_count {p n : ℕ} [Fact p.Prime] [NeZero n] (T : Type) [Field T]
    [Algebra (ZMod p) T] (f : (ZMod p)[X]) (M : f.Monic) (S : f.Separable) (r : Fin n → T)
    (split : f.map (algebraMap _ T) = ∏ i, (X - C (r i))) (g : Equiv.Perm (Fin n))
    (P : ∀ i, r (g i) = r i ^ p) :
    g.support.card = n - (Finset.univ.filter (fun a : ZMod p ↦ f.eval a = 0)).card := by
  classical
  let ρ := algebraMap (ZMod p) T
  have rr : (f.map ρ).roots = Finset.univ.val.map r := by
    rw [split, roots_prod _ _ (by rw [← split]; exact (M.map _).ne_zero)]; simp
  have I : Function.Injective r := by
    have h : (f.map ρ).roots.Nodup := nodup_roots S.map;
    rw [rr] at h; intro i j E;
    exact
      (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mp h i (Finset.mem_univ i) j
        (Finset.mem_univ j) E
  let U := Finset.univ.filter (fun a : ZMod p ↦ f.eval a = 0); let D := g.supportᶜ
  have root (i : Fin n) : (f.map ρ).eval (r i) = 0 := by
    rw [split, eval_prod];
    apply Finset.prod_eq_zero (Finset.mem_univ i); simp
  have J : U.image ρ = D.image r := by
    ext z; constructor
    · rintro V; obtain ⟨a, A, rfl⟩ := Finset.mem_image.mp V;
      have Z : (f.map ρ).eval (ρ a) = 0 := by
        rw [eval_map_apply, show f.eval a = 0 from (Finset.mem_filter.mp A).2, map_zero]
      have mem : (ρ a) ∈ (f.map ρ).roots := (mem_roots (M.map _).ne_zero).mpr Z;
      rw [rr] at mem; obtain ⟨i, _, E⟩ := Multiset.mem_map.mp mem; apply Finset.mem_image.mpr;
      use i, ?_, E; change i ∈ g.supportᶜ;
      rw [Finset.mem_compl, Equiv.Perm.mem_support, not_not]; apply I;
      rw [P, E, ← map_pow, ZMod.pow_card]
    · rintro V; obtain ⟨i, A, rfl⟩ := Finset.mem_image.mp V; change i ∈ g.supportᶜ at A;
      rw [Finset.mem_compl, Equiv.Perm.mem_support, not_not] at A;
      obtain ⟨a, E⟩ := (fixed_base T (r i)).mp (by rw [← P, A]); apply Finset.mem_image.mpr;
      use a, ?_, E; apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ρ.injective ?_⟩;
      rw [map_zero, ← eval_map_apply, show ρ a = r i from E]; exact root _
  have C := congrArg Finset.card J;
  rw [Finset.card_image_of_injective _ ρ.injective, Finset.card_image_of_injective _ I,
    Finset.card_compl, Fintype.card_fin] at C;
  have L := Finset.card_le_univ g.support; rw [Fintype.card_fin] at L;
  change U.card = n - g.support.card at C; change g.support.card = n - U.card; omega

private lemma pureCounts (p : ℕ) [P : Fact p.Prime] (hc : (132 : ZMod p) ≠ 0)
    (hq : (98443 : ZMod p) ≠ 0) :
    ∃ g : Gal(L/ℚ),
      ∀ c : Bool,
        (action c g).support.card =
          num c - (Finset.univ.filter (fun a : ZMod p ↦ (pol c).eval a = 0)).card := by
  classical
  let S := 𝓞 L; let G := Gal(L/ℚ); let I : Ideal ℤ := Ideal.span {(p : ℤ)};
  let primeI := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨J, mJ, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S) I;
  let pm := mJ; let lo := lies; let fI := Ideal.Quotient.field I;
  let fJ := Ideal.Quotient.field J
  let T := S ⧸ J; let B := ℤ ⧸ I; let e := Int.quotientSpanNatEquivZMod p;
  let fb := Fintype.ofEquiv (ZMod p) e.symm.toEquiv;
  have C : Fintype.card B = p := (Fintype.card_congr e.toEquiv).trans (ZMod.card _)
  have jnz : J ≠ ⊥ := by
    intro H; have X := Ideal.map_le_of_le_comap (J.over_def I).le;
    rw [H] at X; simp [I, Ideal.map_span, NeZero.ne p] at X
  let ft := Fintype.ofFinite T; let group := IsGaloisGroup.of_isFractionRing G ℤ S ℚ L;
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic B T;
  obtain ⟨a, E⟩ := Ideal.Quotient.stabilizerHom_surjective G I J τ
  let ρ : ZMod p →+* T := (algebraMap B T).comp e.symm.toRingHom; let alg := ρ.toAlgebra;
  let π := Ideal.Quotient.mk J; use a.val; intro c; let r (i : Fin (num c)) := π (ow c i);
  let nz : NeZero (num c) := ⟨by cases c <;> decide⟩;
  apply fixed_count T (pol c) (monPol c) (by cases c <;> [exact sepQ hq; exact sepC hc]) r ?_ _ ?_
  · rw [mapPol]; have H := congrArg (Polynomial.map π) (splitO c);
    rw [mapPol, Polynomial.map_prod] at H;
    simpa only [Polynomial.map_sub, map_X, map_C, r] using H
  · intro i;
    have X : ow c (action c a.val i) = a.val • ow c i := by
      apply Subtype.ext;
      exact actw c _ i
    dsimp [r]; rw [X]; have V := Ideal.Quotient.stabilizerHom_apply J I G a (ow c i);
    rw [E] at V;
    exact V.symm.trans (by change π (ow c i) ^ Fintype.card B = π (ow c i) ^ p; rw [C])

private abbrev S3 :=
  Equiv.Perm (Fin 3)

private abbrev S4 :=
  Equiv.Perm (Fin 4)

private abbrev H3 : Subgroup S3 :=
  pairAction.range.comap (MonoidHom.inl S3 S4)

private abbrev H4 : Subgroup S4 :=
  pairAction.range.comap (MonoidHom.inr S3 S4)

private def witness : Fin 5 → ℕ :=
  ![1117, 503, 43, 229, 13]

private instance prw (i : Fin 5) : Fact (Nat.Prime (witness i)) :=
  ⟨(by decide +kernel : ∀ i : Fin 5, Nat.Prime (witness i)) i⟩

private lemma types (i : Fin 5) :
    ∃ g : Gal(L/ℚ),
      (action true g).support.card = (![3, 2, 0, 0, 0] : Fin 5 → ℕ) i ∧
        (action false g).support.card = (![0, 0, 4, 3, 2] : Fin 5 → ℕ) i := by
  obtain ⟨g, G⟩ :=
    pureCounts (witness i) ((by decide +kernel : ∀ j : Fin 5, (132 : ZMod (witness j)) ≠ 0) i)
      ((by decide +kernel : ∀ j : Fin 5, (98443 : ZMod (witness j)) ≠ 0) i);
  use g; rw [G, G]
  have countEq (c : Bool) :
    Finset.univ.filter (fun a : ZMod (witness i) ↦ (pol c).eval a = 0) =
      Finset.univ.filter
        (fun a : ZMod (witness i) ↦
          if c then a ^ 3 + 44 = 0 else a ^ 4 - 2 * a ^ 2 + 3 * a - 7 = 0) :=
    by ext x; cases c <;> simp [pol, cub, qua]
  rw [countEq, countEq]; fin_cases i <;> decide +kernel

private lemma full3 : H3 = ⊤ := by
  classical
  obtain ⟨g, A, B⟩ := types 0; obtain ⟨h, C, D⟩ := types 1
  have t (g : Gal(L/ℚ)) (B : (action false g).support.card = 0) : action true g ∈ H3 := by
    use g; change (action true g, action false g) = (action true g, 1);
    rw [Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp B)]
  let a : S3 := action true g; let b : S3 := action true h;
  have ac : a.IsCycle := (card_support_eq_three_iff.mp A).isCycle;
  have bs : b.IsSwap := Equiv.Perm.card_support_eq_two.mp C;
  have all : a.support = Finset.univ :=
    Finset.eq_univ_of_card _ (by change a.support.card = 3; exact A)
  have T : Subgroup.closure ({ a, b } : Set S3) = ⊤ :=
    Equiv.Perm.closure_prime_cycle_swap (by rw [Fintype.card_fin]; decide) ac all bs
  apply top_unique;
  rw [← T, Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff];
  exact ⟨t _ B, t _ D⟩

private lemma full4 : H4 = ⊤ := by
  classical
  obtain ⟨g, M, N⟩ := types 2; obtain ⟨h, A, B⟩ := types 3; obtain ⟨k, C, D⟩ := types 4
  have t (g : Gal(L/ℚ)) (A : (action true g).support.card = 0) : action false g ∈ H4 := by
    use g; change (action true g, action false g) = (1, action false g);
    rw [Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp A)]
  let a : S4 := action false h; let b : S4 := action false g; let c : S4 := action false k;
  have am : a ∈ H4 := t _ A; have bm : b ∈ H4 := t _ M; have cm : c ∈ H4 := t _ C
  have ac : a.IsCycle := (card_support_eq_three_iff.mp B).isCycle;
  have bs : b.support = Finset.univ :=
    Finset.eq_univ_of_card _ (by change b.support.card = 4; exact N);
  obtain ⟨r, s, rs, ec⟩ := Equiv.Perm.card_support_eq_two.mp D
  have fix : a.supportᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, show a.support.card = 3 from B]
  obtain ⟨x, X⟩ := Finset.card_eq_one.mp fix;
  have single (y : Fin 4) : y ∈ a.support ↔ y ≠ x := by
    have J := Finset.ext_iff.mp X y;
    simpa only [Finset.mem_compl, Finset.mem_singleton, not_not] using not_congr J
  have movable (y z : Fin 4) (Y : y ≠ x) (Z : z ≠ x) : ∃ v ∈ H4, v x = x ∧ v y = z := by
    obtain ⟨l, L⟩ :=
      ac.sameCycle (Equiv.Perm.mem_support.mp ((single y).mpr Y))
        (Equiv.Perm.mem_support.mp ((single z).mpr Z));
    use a ^ l, H4.zpow_mem am l;
    exact
      ⟨Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self
          (by by_contra! J; exact (single x).mp (Equiv.Perm.mem_support.mpr J) rfl) _,
        L⟩
  have trans (y : Fin 4) : ∃ v ∈ H4, v x = y := by
    by_cases E : y = x; · subst y; use 1, H4.one_mem; rfl
    have P : b x ≠ x := Equiv.Perm.mem_support.mp (bs ▸ Finset.mem_univ x);
    obtain ⟨w, W, _, J⟩ := movable _ _ P E; use w * b, H4.mul_mem W bm; exact J
  have pair (i j : Fin 4) (ij : i ≠ j) : ∃ v ∈ H4, v x = i ∧ v (b x) = j := by
    obtain ⟨u, U, I⟩ := trans i;
    have bx : b x ≠ x := Equiv.Perm.mem_support.mp (bs ▸ Finset.mem_univ x);
    have inv : u⁻¹ j ≠ x := by intro hh; apply ij; rw [← I, ← hh]; simp
    obtain ⟨w, W, X, J⟩ := movable _ _ bx inv; use u * w, H4.mul_mem U W; constructor;
    · change u (w x) = i; rw [X, I]
    change u (w (b x)) = j; rw [J]; exact u.apply_symm_apply j
  obtain ⟨u, U, I, J⟩ := pair r s rs;
  have swap (i j : Fin 4) (ij : i ≠ j) : Equiv.swap i j ∈ H4 := by
    obtain ⟨v, V, P, Q⟩ := pair i j ij; let w := v * u⁻¹;
    have W : w ∈ H4 := H4.mul_mem V (H4.inv_mem U);
    have F : w r = i := by rw [← I]; change v (u.symm (u x)) = i; rw [u.symm_apply_apply, P]
    have G : w s = j := by
      rw [← J]; change v (u.symm (u (b x))) = j;
      rw [u.symm_apply_apply, Q]
    have T := H4.mul_mem (H4.mul_mem W cm) (H4.inv_mem W); change c = Equiv.swap r s at ec;
    rw [ec, Equiv.mul_swap_eq_swap_mul w r s, mul_inv_cancel_right, F, G] at T; exact T
  apply top_unique; intro z _; suffices Z : ∀ v : S4, v ∈ H4 from Z z; intro v;
  induction v using Equiv.Perm.swap_induction_on with
  | one => exact H4.one_mem
  | swap_mul p a b h ih => exact H4.mul_mem (swap _ _ h) ih

private lemma bij : Function.Bijective pairAction := by
  refine ⟨injPair, ?_⟩; rintro ⟨a, b⟩;
  have A : a ∈ H3 := full3 ▸ trivial; have B : b ∈ H4 := full4 ▸ trivial;
  have W := pairAction.range.mul_mem A B;
  exact
    (show (a, b) ∈ pairAction.range by
      simpa [MonoidHom.inl_apply, MonoidHom.inr_apply] using W)

private def gal : Gal(L/ℚ) ≃* (S3 × S4) :=
  MulEquiv.ofBijective pairAction bij

private lemma rank : Module.finrank ℚ L = 144 := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr gal.toEquiv, Nat.card_prod,
    Nat.card_perm, Nat.card_perm, Nat.card_fin, Nat.card_fin];
  decide

private def sub (c : Bool) : IntermediateField ℚ L :=
  IntermediateField.adjoin ℚ (Set.range (w c))

private lemma inFix (c : Bool) (g : Gal(L/ℚ)) : g ∈ (sub c).fixingSubgroup ↔ action c g = 1 := by
  classical
  rw [IntermediateField.mem_fixingSubgroup_iff]; constructor
  · intro H; apply Equiv.ext; intro i;
    apply (Subtype.val_injective.comp (label c).injective : Function.Injective (w c));
    change w c (action c g i) = w c i; rw [actw];
    exact H _ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  · intro E; have A (i : Fin (num c)) : g (w c i) = w c i := by rw [← actw, E]; rfl
    intro z Z;
    have S : (sub c).toSubalgebra ≤ AlgHom.equalizer g.toAlgHom (AlgHom.id ℚ L) := by
      rw [sub, IntermediateField.adjoin_toSubalgebra]; apply Algebra.adjoin_le_iff.mpr;
      rintro _ ⟨i, rfl⟩; exact A i
    exact S Z

private lemma subRank (c : Bool) : Module.finrank ℚ (sub c) = if c then 6 else 24 := by
  have H := IntermediateField.finrank_fixedField_eq_card (sub c).fixingSubgroup;
  rw [IsGalois.fixedField_fixingSubgroup] at H;
  have T : Module.finrank ℚ (sub c) * Nat.card (sub c).fixingSubgroup = 144 := by
    rw [← H, Module.finrank_mul_finrank, rank]
  have B (c : Bool) : Nat.card (sub c).fixingSubgroup = (if c then 24 else 6) := by
    cases c
    · let e : (sub false).fixingSubgroup ≃ S3 :=
        ⟨fun g ↦ (gal g.val).1, fun p ↦
          ⟨gal.symm (p, 1),
            (inFix false _).mpr (congrArg Prod.snd (gal.apply_symm_apply (p, 1)))⟩,
          fun g ↦
          Subtype.ext
            (gal.injective
              (by
                rw [gal.apply_symm_apply];
                exact Prod.ext (by rfl) ((inFix false _).mp g.prop).symm)),
          fun p ↦ congrArg Prod.fst (gal.apply_symm_apply (p, 1))⟩;
      rw [Nat.card_congr e, Nat.card_perm, Nat.card_fin]; decide
    · let e : (sub true).fixingSubgroup ≃ S4 :=
        ⟨fun g ↦ (gal g.val).2, fun p ↦
          ⟨gal.symm (1, p),
            (inFix true _).mpr (congrArg Prod.fst (gal.apply_symm_apply (1, p)))⟩,
          fun g ↦
          Subtype.ext
            (gal.injective
              (by
                rw [gal.apply_symm_apply];
                exact Prod.ext ((inFix true _).mp g.prop).symm (by rfl))),
          fun p ↦ congrArg Prod.snd (gal.apply_symm_apply (1, p))⟩;
      rw [Nat.card_congr e, Nat.card_perm, Nat.card_fin]; decide
  rw [B] at T; cases c <;> simp at T ⊢ <;> omega

private lemma fullSub : sub true ⊔ sub false = ⊤ := by
  apply top_unique; have H := SplittingField.adjoin_rootSet (prodF (A := ℚ));
  have E : (⊤ : Subalgebra ℚ L) ≤ (sub true ⊔ sub false).toSubalgebra := by
    rw [← H]; apply Algebra.adjoin_le_iff.mpr; intro x hx;
    have W := aeval_eq_zero_of_mem_rootSet hx; change aeval x (cub * qua : ℚ[X]) = 0 at W;
    rw [map_mul, mul_eq_zero] at W
    have inside (c : Bool) (A : aeval x (pol c (k := ℚ)) = 0) : x ∈ sub c := by
      have z : x ∈ (pol c (k := ℚ)).rootSet L := mem_rootSet.mpr ⟨(monPol c).ne_zero, A⟩;
      obtain ⟨i, H⟩ := (label c).surjective ⟨x, z⟩;
      exact IntermediateField.subset_adjoin _ _ ⟨i, congrArg Subtype.val H⟩
    rcases W with w | w;
    · exact (le_sup_left : sub true ≤ sub true ⊔ sub false) (inside true w)
    exact (le_sup_right : sub false ≤ sub true ⊔ sub false) (inside false w)
  intro x _; exact E Algebra.mem_top

private lemma disj : (sub true).LinearDisjoint (sub false) := by
  apply IntermediateField.LinearDisjoint.of_finrank_sup;
  rw [fullSub, IntermediateField.finrank_top', rank, subRank, subRank]; decide

private def delta (c : Bool) : L :=
  ∏ i : Fin (num c), ∏ j ∈ Finset.Ioi i, (w c j - w c i)

private lemma actDelta (c : Bool) (g : Gal(L/ℚ)) :
    g (delta c) = ((Equiv.Perm.sign (action c g) : ℤˣ) : ℤ) * delta c := by
  have map (c : Bool) (g : Gal(L/ℚ)) :
    g (delta c) = (Matrix.vandermonde ((w c) ∘ (action c g))).det := by
    rw [Matrix.det_vandermonde];
    simp only [delta, map_prod, map_sub, Function.comp_apply, actw]
  rw [map,
    show delta c = (Matrix.vandermonde (w c)).det from (Matrix.det_vandermonde _).symm];
  exact Matrix.det_permute (action c g) (Matrix.vandermonde (w c))

private lemma splitL (c : Bool) : pol c (k := L) = ∏ i : Fin (num c), (X - C (w c i)) := by
  have H := congrArg (Polynomial.map (algebraMap (𝓞 L) L)) (splitO c);
  rw [mapPol, Polynomial.map_prod] at H; simp only [Polynomial.map_sub, map_X, map_C] at H;
  exact H

private lemma disc3gen {k : Type*} [Field k] (a b c : k) (e1 : a + b + c = (0 : k))
    (e2 : a * b + a * c + b * c = (0 : k)) (e3 : a * b * c = (-44 : k)) :
    ((b - a) * (c - a) * (c - b)) ^ 2 = (-52272 : k) := by
  have z : c = -(a + b) := by linear_combination e1
  have eq :
    ((b - a) * (c - a) * (c - b)) ^ 2 =
      -4 * (a * b + a * c + b * c) ^ 3 - 27 * (-(a * b * c)) ^ 2 :=
    by rw [z]; ring
  rw [eq, e2, e3]; norm_num

private lemma disc3 : delta true ^ 2 = (-52272 : L) := by
  let a := w true (0 : Fin 3); let b := w true (1 : Fin 3); let c := w true (2 : Fin 3)
  have E := splitL true; change cub (A := L) = ∏ i : Fin 3, (X - C (w true i)) at E;
  rw [Fin.prod_univ_three] at E
  change cub (A := L) = (X - C a) * (X - C b) * (X - C c) at E;
  rw [show
      (X - C a) * (X - C b) * (X - C c) =
        X ^ 3 - C (a + b + c) * X ^ 2 + C (a * b + a * c + b * c) * X ^ 1 - C (a * b * c)
      by simp only [map_add, map_mul]; ring] at E
  have e1 : a + b + c = (0 : L) := by
    have W := congrArg (fun f : L[X] ↦ f.coeff 2) E;
    norm_num [cub, coeff_mul_X_pow', coeff_X_pow, coeff_C, coeff_X] at W; linear_combination W
  have e2 : a * b + a * c + b * c = (0 : L) := by
    have W := congrArg (fun f : L[X] ↦ f.coeff 1) E;
    norm_num [cub, coeff_mul_X_pow', coeff_X_pow, coeff_C, coeff_X] at W;
    linear_combination -W
  have e3 : a * b * c = (-44 : L) := by
    have W := congrArg (fun f : L[X] ↦ f.coeff 0) E;
    norm_num [cub, coeff_mul_X_pow', coeff_X_pow, coeff_C, coeff_X] at W; linear_combination W
  have eq : delta true = (b - a) * (c - a) * (c - b) := by
    dsimp [delta];
    change (∏ i : Fin 3, ∏ j ∈ Finset.Ioi i, (w true j - w true i)) = _;
    rw [Fin.prod_univ_three];
    rw [show (Finset.Ioi (0 : Fin 3)) = ({ 1, 2 } : Finset (Fin 3)) by decide];
    rw [show (Finset.Ioi (1 : Fin 3)) = ({ 2 } : Finset (Fin 3)) by decide];
    rw [show (Finset.Ioi (2 : Fin 3)) = (∅ : Finset (Fin 3)) by decide]; simp [a, b, c]
  rw [eq]; exact disc3gen a b c e1 e2 e3

private lemma disc4gen {k : Type*} [Field k] (a b c d : k) (e1 : a + b + c + d = (0 : k))
    (e2 : a * b + a * c + a * d + b * c + b * d + c * d = (-2 : k))
    (e3 : a * b * c + a * b * d + a * c * d + b * c * d = (-3 : k))
    (e4 : a * b * c * d = (-7 : k)) :
    ((b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c)) ^ 2 = (-98443 : k) := by
  have z : d = -(a + b + c) := by linear_combination e1
  have eq :
    ((b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c)) ^ 2 =
      256 * (a * b * c * d) ^ 3 -
                128 * (a * b + a * c + a * d + b * c + b * d + c * d) ^ 2 *
                  (a * b * c * d) ^ 2 +
              144 * (a * b + a * c + a * d + b * c + b * d + c * d) *
                  (-(a * b * c + a * b * d + a * c * d + b * c * d)) ^ 2 *
                (a * b * c * d) -
            27 * (-(a * b * c + a * b * d + a * c * d + b * c * d)) ^ 4 +
          16 * (a * b + a * c + a * d + b * c + b * d + c * d) ^ 4 * (a * b * c * d) -
        4 * (a * b + a * c + a * d + b * c + b * d + c * d) ^ 3 *
          (-(a * b * c + a * b * d + a * c * d + b * c * d)) ^ 2 :=
    by rw [z]; ring
  rw [eq, e2, e3, e4]; norm_num

private lemma disc4 : delta false ^ 2 = (-98443 : L) := by
  let a := w false (0 : Fin 4); let b := w false (1 : Fin 4); let c := w false (2 : Fin 4);
  let d := w false (3 : Fin 4)
  have E := splitL false; change qua (A := L) = ∏ i : Fin 4, (X - C (w false i)) at E;
  rw [Fin.prod_univ_four] at E
  change qua (A := L) = (X - C a) * (X - C b) * (X - C c) * (X - C d) at E;
  rw [show
      (X - C a) * (X - C b) * (X - C c) * (X - C d) =
        X ^ 4 - C (a + b + c + d) * X ^ 3 +
              C (a * b + a * c + a * d + b * c + b * d + c * d) * X ^ 2 -
            C (a * b * c + a * b * d + a * c * d + b * c * d) * X ^ 1 +
          C (a * b * c * d)
      by simp only [map_add, map_mul]; ring] at E
  have e1 : a + b + c + d = (0 : L) := by
    have W := congrArg (fun f : L[X] ↦ f.coeff 3) E;
    norm_num [qua, coeff_mul_X_pow', coeff_X_pow, coeff_C, coeff_X] at W; linear_combination W
  have e2 : a * b + a * c + a * d + b * c + b * d + c * d = (-2 : L) := by
    have W := congrArg (fun f : L[X] ↦ f.coeff 2) E;
    norm_num [qua, coeff_mul_X_pow', coeff_X_pow, coeff_C, coeff_X] at W;
    linear_combination -W
  have e3 : a * b * c + a * b * d + a * c * d + b * c * d = (-3 : L) := by
    have W := congrArg (fun f : L[X] ↦ f.coeff 1) E;
    norm_num [qua, coeff_mul_X_pow', coeff_X_pow, coeff_C, coeff_X] at W; linear_combination W
  have e4 : a * b * c * d = (-7 : L) := by
    have W := congrArg (fun f : L[X] ↦ f.coeff 0) E;
    norm_num [qua, coeff_mul_X_pow', coeff_X_pow, coeff_C, coeff_X] at W;
    linear_combination -W
  have eq : delta false = (b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c) := by
    dsimp [delta]; change (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, (w false j - w false i)) = _;
    rw [Fin.prod_univ_four];
    rw [show (Finset.Ioi (0 : Fin 4)) = ({ 1, 2, 3 } : Finset (Fin 4)) by decide];
    rw [show (Finset.Ioi (1 : Fin 4)) = ({ 2, 3 } : Finset (Fin 4)) by decide];
    rw [show (Finset.Ioi (2 : Fin 4)) = ({ 3 } : Finset (Fin 4)) by decide];
    rw [show (Finset.Ioi (3 : Fin 4)) = (∅ : Finset (Fin 4)) by decide];
    norm_num [a, b, c, d, Finset.prod_insert, Fin.reduceFinMk]; ring; simp
  rw [eq]; exact disc4gen a b c d e1 e2 e3 e4

private lemma signedFix {c : Bool} {v : L} (N : v ≠ 0)
    (act : ∀ g : Gal(L/ℚ), g v = ((Equiv.Perm.sign (action c g) : ℤˣ) : ℤ) * v) :
    (IntermediateField.adjoin ℚ { v }).fixingSubgroup =
      (Equiv.Perm.sign.comp (action c)).ker := by
  ext g;
  rw [IntermediateField.mem_fixingSubgroup_iff, MonoidHom.mem_ker, MonoidHom.comp_apply];
  constructor
  · intro H; have E := H v (IntermediateField.subset_adjoin ℚ { v } (Set.mem_singleton _));
    rw [act] at E; rcases Int.units_eq_one_or (Equiv.Perm.sign (action c g)) with h | h;
    · exact h
    · rw [h] at E; norm_num at E; exfalso; apply N; linear_combination -E / 2
  · intro H x X; have root : g v = v := by rw [act, H]; simp
    have S :
      (IntermediateField.adjoin ℚ { v }).toSubalgebra ≤
        AlgHom.equalizer g.toAlgHom (AlgHom.id ℚ L) :=
      by
      rw [IntermediateField.adjoin_toSubalgebra]; apply Algebra.adjoin_le;
      exact Set.singleton_subset_iff.mpr root
    exact S X

private lemma zsign :
    let a := delta true / 132;
    let b := delta false;
    a ^ 2 = -3 ∧
      b ^ 2 = -98443 ∧
        (IntermediateField.adjoin ℚ { a }) =
            IntermediateField.fixedField (Equiv.Perm.sign.comp (action true)).ker ∧
          (IntermediateField.adjoin ℚ { b }) =
              IntermediateField.fixedField (Equiv.Perm.sign.comp (action false)).ker ∧
            IntermediateField.adjoin ℚ { a } ≠ IntermediateField.adjoin ℚ { b } := by
  let a := delta true / 132; let b := delta false;
  have A : a ^ 2 = -3 := by dsimp [a]; rw [div_pow, disc3]; norm_num
  have B : b ^ 2 = -98443 := disc4; have n : a ≠ 0 := by intro E; rw [E] at A; norm_num at A
  have m : b ≠ 0 := by intro E; rw [E] at B; norm_num at B
  have af :
    (IntermediateField.adjoin ℚ { a }).fixingSubgroup =
      (Equiv.Perm.sign.comp (action true)).ker :=
    signedFix n (by intro g; dsimp [a]; rw [map_div₀, map_ofNat, actDelta]; ring)
  have bf :
    (IntermediateField.adjoin ℚ { b }).fixingSubgroup =
      (Equiv.Perm.sign.comp (action false)).ker :=
    signedFix m (actDelta false)
  refine ⟨A, B, ?_, ?_, ?_⟩
  · rw [← af, IsGalois.fixedField_fixingSubgroup]
  · rw [← bf, IsGalois.fixedField_fixingSubgroup]
  · intro H; rw [H, bf] at af; let s := Equiv.swap (0 : Fin 3) 1; let g := gal.symm (s, 1);
    have E : pairAction g = (s, 1) := gal.apply_symm_apply _;
    have G : action true g = s := congrArg Prod.fst E;
    have J : action false g = 1 := congrArg Prod.snd E
    have h : g ∈ (Equiv.Perm.sign.comp (action false)).ker := by
      change Equiv.Perm.sign (action false g) = 1; rw [J, map_one]
    have I : g ∈ (Equiv.Perm.sign.comp (action true)).ker := af ▸ h;
    change Equiv.Perm.sign (action true g) = 1 at I;
    rw [G, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)] at I; norm_num at I

private lemma eqsub (c : Bool) :
    sub c = IntermediateField.adjoin ℚ ((pol c (k := ℚ)).rootSet L) := by
  rw [sub]; congr 1; ext x; constructor; · rintro ⟨i, rfl⟩; exact (label c i).prop
  intro H; obtain ⟨i, E⟩ := (label c).surjective ⟨x, H⟩; use i; exact congrArg Subtype.val E

private lemma splittingSub (c : Bool) : (pol c (k := ℚ)).IsSplittingField ℚ (sub c) := by
  rw [eqsub]; exact IntermediateField.adjoin_rootSet_isSplittingField (splitPol c)


private structure Fc where
  d : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

private def fc {p : ℕ} (f : Fc) : (ZMod p)[X] :=
  match f.d with
  | 1 => X + C (f.a : ZMod p)
  | 2 => X ^ 2 + C (f.b : ZMod p) * X + C (f.a : ZMod p)
  | 3 => X ^ 3 + C (f.c : ZMod p) * X ^ 2 + C (f.b : ZMod p) * X + C (f.a : ZMod p)
  | _ => qua

private def ev {p : ℕ} (f : Fc) (x : ZMod p) : ZMod p :=
  match f.d with
  | 1 => x + f.a
  | 2 => x ^ 2 + f.b * x + f.a
  | 3 => x ^ 3 + f.c * x ^ 2 + f.b * x + f.a
  | _ => x ^ 4 - 2 * x ^ 2 + 3 * x - 7

private def resol {p : ℕ} (a : ZMod p) :=
  a ^ 2 * ((a ^ 2 - 2) ^ 2 + 28) - 9

private def goodFc (p : ℕ) (f : Fc) : Bool :=
  decide (1 ≤ f.d ∧ f.d ≤ 4) &&
    (f.d == 1 ||
      (List.range p).all (fun x ↦ ev f (x : ZMod p) ≠ 0 ∧ (f.d = 4 → resol (x : ZMod p) ≠ 0)))

private lemma fEval {p : ℕ} (f : Fc) (x : ZMod p) : (fc f).eval x = ev f x := by
  unfold fc ev;
  split <;> simp [qua]

private lemma fMon {p : ℕ} [P : Fact p.Prime] (f : Fc) : (fc (p := p) f).Monic := by
  unfold fc; split
  · monicity!
  · monicity!
  · monicity!
  · exact mons.2.1

private lemma fDeg {p : ℕ} [P : Fact p.Prime] (f : Fc) (D : 1 ≤ f.d ∧ f.d ≤ 4) :
    (fc (p := p) f).natDegree = f.d := by
  obtain ⟨lo, hi⟩ := D;
  interval_cases v : f.d <;> simp only [fc, v, qua] <;> compute_degree!

private lemma quartI {p : ℕ} [P : Fact p.Prime]
    (T : ∀ x : ZMod p, x ^ 4 - 2 * x ^ 2 + 3 * x - 7 ≠ 0) (S : ∀ x : ZMod p, resol x ≠ 0) :
    Irreducible (qua (A := ZMod p)) := by
  let g := qua (A := ZMod p); have hd : g.natDegree = 4 := degs.2; change Irreducible g;
  have mon : g.Monic := mons.2.1;
  apply (mon.irreducible_iff_lt_natDegree_lt (by intro h; simp [h] at hd)).mpr;
  intro q hq D dvd; rw [Finset.mem_Ioc, hd] at D;
  have Q : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases Q with Q | Q
  · let z := -q.coeff 0;
    have Z : q.eval z = 0 := by
      nth_rw 1 [q.as_sum_range_C_mul_X_pow' (n := 2) (by omega)];
      have l : q.coeff 1 = 1 := Q ▸ hq.coeff_natDegree; simp [Finset.sum_range_succ, z, l]
    have H : q.eval z ∣ g.eval z := (Polynomial.evalRingHom z).map_dvd dvd;
    rw [Z, zero_dvd_iff] at H; exact T z (by simpa [g, qua] using H)
  · obtain ⟨v, V⟩ := dvd; have vm : v.Monic := hq.of_mul_monic_left (V ▸ mon);
    have vd : v.natDegree = 2 := by
      rw [V, natDegree_mul hq.ne_zero vm.ne_zero, Q] at hd;
      omega
    have shape (f : (ZMod p)[X]) (M : f.Monic) (D : f.natDegree = 2) :
      f = C (f.coeff 0) + C (f.coeff 1) * X + X ^ 2 := by
      nth_rw 1 [f.as_sum_range_C_mul_X_pow' (n := 3) (by omega)];
      have l : f.coeff 2 = 1 := D ▸ M.coeff_natDegree; simp [Finset.sum_range_succ, l]
    let a := q.coeff 1; let b := q.coeff 0; let c := v.coeff 1; let d := v.coeff 0
    have E :
      (X ^ 4 - 2 * X ^ 2 + 3 * X - 7 : (ZMod p)[X]) =
        (C b + C a * X + X ^ 2) * (C d + C c * X + X ^ 2) :=
      V.trans (congrArg₂ (· * ·) (shape q hq Q) (shape v vm vd))
    have exp :
      (C b + C a * X + X ^ 2) * (C d + C c * X + X ^ 2) =
        C (b * d) + C (a * d + b * c) * X + C (b + a * c + d) * X ^ 2 + C (a + c) * X ^ 3 +
          X ^ 4 :=
      by simp only [map_add, map_mul]; ring
    rw [exp] at E; have val (k : ℕ) : _ = _ := congrArg (fun f : (ZMod p)[X] ↦ f.coeff k) E
    have G0 : b * d = -7 := by
      simpa [coeff_X_pow, coeff_X, coeff_C, coeff_mul_X_pow'] using (val 0).symm
    have G1 : a * d + b * c = 3 := by
      simpa [coeff_X_pow, coeff_X, coeff_C, coeff_mul_X_pow'] using (val 1).symm
    have G2 : b + a * c + d = -2 := by
      simpa [coeff_X_pow, coeff_X, coeff_C, coeff_mul_X_pow'] using (val 2).symm
    have G3 : a + c = 0 := by
      simpa [coeff_X_pow, coeff_X, coeff_C, coeff_mul_X_pow'] using (val 3).symm
    have cc : c = -a := by linear_combination G3
    rw [cc] at G1 G2; have dd : d = a ^ 2 - 2 - b := by linear_combination G2
    rw [dd] at G0 G1
    apply S a; dsimp [resol];
    linear_combination 4 * a ^ 2 * G0 + (a ^ 3 - 2 * a - 2 * a * b + 3) * G1

private lemma fIrr {p : ℕ} [P : Fact p.Prime] (f : Fc) (F : goodFc p f = true) :
    Irreducible (fc (p := p) f) := by
  simp only [goodFc, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    List.all_eq_true, List.mem_range] at F;
  obtain ⟨D, N⟩ := F; rcases N with A | A;
  · apply irreducible_of_degree_eq_one;
    rw [Polynomial.degree_eq_natDegree (fMon f).ne_zero, fDeg f D, A]; rfl
  have H (x : ZMod p) : ev f x ≠ 0 ∧ (f.d = 4 → resol x ≠ 0) := by
    have J := A x.val x.val_lt;
    simp only [ZMod.natCast_zmod_val] at J; exact J
  by_cases Q : f.d = 4
  · rw [fc, Q]; apply quartI
    · intro x; simpa [ev, Q] using (H x).1
    · intro x; exact (H x).2 Q
  · apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [fDeg f D, Finset.mem_Icc]; omega
    · intro x; change (fc f).eval x ≠ 0; rw [fEval]; exact (H x).1

private def checkL (p : ℕ) (L : List Fc) (cubic : Bool) : Bool :=
  L.all (goodFc p) && ((L.map Fc.d).sum == (if cubic then 3 else 4)) &&
    (List.range 5).all
      (fun n ↦
        let x : ZMod p := n;
        (L.map (fun f ↦ ev f x)).prod =
          (if cubic then x ^ 3 + 44 else x ^ 4 - 2 * x ^ 2 + 3 * x - 7))

private lemma eval_many {p : ℕ} [pr : Fact p.Prime] (P : 5 ≤ p) (h k : (ZMod p)[X])
    (H : h.natDegree ≤ 4) (K : k.natDegree ≤ 4)
    (V : ∀ i : Fin 5, h.eval (i.val : ZMod p) = k.eval (i.val : ZMod p)) : h = k := by
  by_contra N; let F := h - k; have ne : F ≠ 0 := sub_ne_zero.mpr N;
  let S : Finset (ZMod p) := Finset.univ.image (fun i : Fin 5 ↦ (i.val : ZMod p));
  have C : S.card = 5 := by
    rw [Finset.card_image_of_injective]; · simp
    intro i j H; apply Fin.ext; have Q := congrArg ZMod.val H;
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : i.val < p),
      Nat.mod_eq_of_lt (by omega : j.val < p)] using Q
  have J : S.val ≤ F.roots :=
    Finset.val_le_iff_val_subset.mpr
      (by
        intro x X;
        change x ∈ (Finset.univ : Finset (Fin 5)).image (fun i ↦ (i.val : ZMod p)) at X;
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp X;
        exact (mem_roots ne).mpr (by simp [F, V i]))
  have L := Multiset.card_le_card J; have D := F.card_roots';
  have B : F.natDegree ≤ max h.natDegree k.natDegree := natDegree_sub_le h k;
  change S.card ≤ F.roots.card at L; omega

private lemma degprod {p : ℕ} [Fact p.Prime] (L : List Fc) :
    ((L.map (fc (p := p))).prod).natDegree =
      ((L.map (fc (p := p))).map Polynomial.natDegree).sum := by
  have hm (l : List Fc) : ((l.map (fc (p := p))).prod).Monic := by
    induction l with
    | nil => simp
    | cons a l h => exact (fMon a).mul h
  induction L with
  | nil => simp
  | cons a l IH =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons];
    rw [natDegree_mul (fMon a).ne_zero (hm l).ne_zero, IH]

private lemma check_sound {p : ℕ} [pr : Fact p.Prime] (P : 5 ≤ p) (L : List Fc) (c : Bool)
    (H : checkL p L c = true) :
    let l := L.map (fc (p := p));
    l.prod = (if c then cub else qua) ∧
      (∀ f ∈ l, Irreducible f ∧ f.Monic) ∧ l.map Polynomial.natDegree = L.map Fc.d := by
  simp only [checkL, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at H;
  obtain ⟨⟨T, D⟩, S⟩ := H;
  have I (q : Fc) (Q : q ∈ L) : 1 ≤ q.d ∧ q.d ≤ 4 := by
    have h := T q Q; unfold goodFc at h;
    exact of_decide_eq_true ((Bool.and_eq_true_iff.mp h).1)
  have E : (L.map (fc (p := p))).map Polynomial.natDegree = L.map Fc.d := by
    rw [List.map_map]; apply List.map_congr_left; intro f F; exact fDeg f (I f F)
  refine ⟨?_, ?_, E⟩
  · apply eval_many P
    · rw [degprod L, E, D]; split <;> decide
    · split <;>
        first
        | rw [degs.1]; decide
        | rw [degs.2]
    · intro i; have J := S i.val i.isLt; rw [decide_eq_true_eq] at J;
      rw [← Polynomial.coe_evalRingHom, map_list_prod, List.map_map];
      cases c <;> simpa [cub, qua, Function.comp_def, fEval] using J
  · intro f F; obtain ⟨a, M, rfl⟩ := List.mem_map.mp F; exact ⟨fIrr a (T a M), fMon a⟩

private def cp (i : Fin 3) : List ℕ :=
  ![[3], [1, 2], [1, 1, 1]] i

private def qp (i : Fin 5) : List ℕ :=
  ![[4], [1, 3], [2, 2], [1, 1, 2], [1, 1, 1, 1]] i

private def primeAt (i : Fin 5) (j : Fin 3) : ℕ :=
  ![![37, 23, 43], ![67, 41, 229], ![97, 17, 151], ![7, 5, 13], ![1117, 503, 3301]] i j

private def counts (i : Fin 5) (j : Fin 3) : ℕ :=
  ![![16, 21, 8], ![23, 29, 8], ![4, 10, 3], ![13, 21, 5], ![0, 4, 0]] i j


private def certs : List (ℕ × List Fc × List Fc) :=
  [(5, [⟨1, 4, 0, 0⟩, ⟨2, 1, 1, 0⟩], [⟨1, 4, 0, 0⟩, ⟨1, 2, 0, 0⟩, ⟨2, 1, 4, 0⟩]),
    (7, [⟨3, 2, 0, 0⟩], [⟨1, 0, 0, 0⟩, ⟨1, 5, 0, 0⟩, ⟨2, 2, 2, 0⟩]),
    (13, [⟨1, 11, 0, 0⟩, ⟨1, 8, 0, 0⟩, ⟨1, 7, 0, 0⟩],
      [⟨1, 10, 0, 0⟩, ⟨1, 7, 0, 0⟩, ⟨2, 9, 9, 0⟩]),
    (17, [⟨1, 3, 0, 0⟩, ⟨2, 9, 14, 0⟩], [⟨2, 13, 2, 0⟩, ⟨2, 6, 15, 0⟩]),
    (19, [⟨3, 6, 0, 0⟩], [⟨1, 13, 0, 0⟩, ⟨1, 9, 0, 0⟩, ⟨2, 4, 16, 0⟩]),
    (23, [⟨1, 7, 0, 0⟩, ⟨2, 3, 16, 0⟩], [⟨4, 16, 3, 21⟩]),
    (29, [⟨1, 19, 0, 0⟩, ⟨2, 13, 10, 0⟩], [⟨4, 22, 3, 27⟩]),
    (31, [⟨3, 13, 0, 0⟩], [⟨1, 14, 0, 0⟩, ⟨1, 8, 0, 0⟩, ⟨2, 29, 9, 0⟩]),
    (37, [⟨3, 7, 0, 0⟩], [⟨4, 30, 3, 35⟩]),
    (41, [⟨1, 27, 0, 0⟩, ⟨2, 32, 14, 0⟩], [⟨1, 4, 0, 0⟩, ⟨3, 29, 14, 37⟩]),
    (43, [⟨1, 36, 0, 0⟩, ⟨1, 6, 0, 0⟩, ⟨1, 1, 0, 0⟩], [⟨4, 36, 3, 41⟩]),
    (47, [⟨1, 19, 0, 0⟩, ⟨2, 32, 28, 0⟩], [⟨1, 37, 0, 0⟩, ⟨1, 3, 0, 0⟩, ⟨2, 30, 7, 0⟩]),
    (53, [⟨1, 24, 0, 0⟩, ⟨2, 46, 29, 0⟩], [⟨1, 48, 0, 0⟩, ⟨1, 12, 0, 0⟩, ⟨2, 1, 46, 0⟩]),
    (59, [⟨1, 40, 0, 0⟩, ⟨2, 7, 19, 0⟩], [⟨1, 26, 0, 0⟩, ⟨3, 2, 25, 33⟩]),
    (61, [⟨3, 44, 0, 0⟩], [⟨4, 54, 3, 59⟩]),
    (67, [⟨3, 44, 0, 0⟩], [⟨1, 9, 0, 0⟩, ⟨3, 29, 12, 58⟩]),
    (71, [⟨1, 68, 0, 0⟩, ⟨2, 9, 3, 0⟩], [⟨1, 51, 0, 0⟩, ⟨1, 25, 0, 0⟩, ⟨2, 26, 66, 0⟩]),
    (73, [⟨3, 44, 0, 0⟩], [⟨4, 66, 3, 71⟩]),
    (79, [⟨3, 44, 0, 0⟩], [⟨1, 34, 0, 0⟩, ⟨1, 5, 0, 0⟩, ⟨2, 6, 40, 0⟩]),
    (83, [⟨1, 70, 0, 0⟩, ⟨2, 3, 13, 0⟩], [⟨1, 11, 0, 0⟩, ⟨3, 22, 36, 72⟩]),
    (89, [⟨1, 50, 0, 0⟩, ⟨2, 8, 39, 0⟩], [⟨2, 64, 38, 0⟩, ⟨2, 43, 51, 0⟩]),
    (97, [⟨3, 44, 0, 0⟩], [⟨2, 35, 17, 0⟩, ⟨2, 58, 80, 0⟩]),
    (101, [⟨1, 32, 0, 0⟩, ⟨2, 14, 69, 0⟩], [⟨4, 94, 3, 99⟩]),
    (103, [⟨3, 44, 0, 0⟩], [⟨1, 78, 0, 0⟩, ⟨3, 25, 5, 25⟩]),
    (107, [⟨1, 42, 0, 0⟩, ⟨2, 52, 65, 0⟩], [⟨4, 100, 3, 105⟩]),
    (109, [⟨3, 44, 0, 0⟩], [⟨1, 6, 0, 0⟩, ⟨3, 17, 34, 103⟩]),
    (113, [⟨1, 95, 0, 0⟩, ⟨2, 98, 18, 0⟩], [⟨4, 106, 3, 111⟩]),
    (127, [⟨3, 44, 0, 0⟩], [⟨1, 18, 0, 0⟩, ⟨1, 8, 0, 0⟩, ⟨2, 22, 101, 0⟩]),
    (131, [⟨1, 94, 0, 0⟩, ⟨2, 59, 37, 0⟩], [⟨1, 122, 0, 0⟩, ⟨1, 27, 0, 0⟩, ⟨2, 41, 113, 0⟩]),
    (137, [⟨1, 9, 0, 0⟩, ⟨2, 81, 128, 0⟩], [⟨1, 17, 0, 0⟩, ⟨3, 56, 13, 120⟩]),
    (139, [⟨1, 131, 0, 0⟩, ⟨1, 81, 0, 0⟩, ⟨1, 66, 0, 0⟩], [⟨4, 132, 3, 137⟩]),
    (149, [⟨1, 105, 0, 0⟩, ⟨2, 148, 44, 0⟩], [⟨1, 134, 0, 0⟩, ⟨3, 70, 74, 15⟩]),
    (151, [⟨1, 86, 0, 0⟩, ⟨1, 34, 0, 0⟩, ⟨1, 31, 0, 0⟩], [⟨2, 42, 62, 0⟩, ⟨2, 25, 89, 0⟩]),
    (157, [⟨3, 44, 0, 0⟩], [⟨1, 53, 0, 0⟩, ⟨3, 68, 138, 104⟩]),
    (163, [⟨3, 44, 0, 0⟩], [⟨2, 5, 25, 0⟩, ⟨2, 129, 138, 0⟩]),
    (167, [⟨1, 132, 0, 0⟩, ⟨2, 56, 35, 0⟩], [⟨1, 149, 0, 0⟩, ⟨3, 121, 155, 18⟩]),
    (173, [⟨1, 42, 0, 0⟩, ⟨2, 34, 131, 0⟩], [⟨1, 11, 0, 0⟩, ⟨3, 78, 119, 162⟩]),
    (179, [⟨1, 69, 0, 0⟩, ⟨2, 107, 110, 0⟩], [⟨4, 172, 3, 177⟩]),
    (181, [⟨3, 44, 0, 0⟩], [⟨4, 174, 3, 179⟩]),
    (191, [⟨1, 116, 0, 0⟩, ⟨2, 86, 75, 0⟩], [⟨4, 184, 3, 189⟩]),
    (193, [⟨3, 44, 0, 0⟩], [⟨1, 140, 0, 0⟩, ⟨1, 99, 0, 0⟩, ⟨2, 27, 147, 0⟩]),
    (197, [⟨1, 31, 0, 0⟩, ⟨2, 173, 166, 0⟩], [⟨4, 190, 3, 195⟩]),
    (199, [⟨3, 44, 0, 0⟩], [⟨1, 174, 0, 0⟩, ⟨3, 56, 26, 25⟩]),
    (211, [⟨3, 44, 0, 0⟩], [⟨4, 204, 3, 209⟩]), (223, [⟨3, 44, 0, 0⟩], [⟨4, 216, 3, 221⟩]),
    (227, [⟨1, 116, 0, 0⟩, ⟨2, 63, 111, 0⟩], [⟨1, 65, 0, 0⟩, ⟨3, 178, 137, 162⟩]),
    (229, [⟨1, 149, 0, 0⟩, ⟨1, 43, 0, 0⟩, ⟨1, 37, 0, 0⟩], [⟨1, 225, 0, 0⟩, ⟨3, 59, 14, 4⟩]),
    (233, [⟨1, 179, 0, 0⟩, ⟨2, 120, 54, 0⟩], [⟨1, 58, 0, 0⟩, ⟨3, 28, 100, 175⟩]),
    (239, [⟨1, 10, 0, 0⟩, ⟨2, 100, 229, 0⟩], [⟨1, 190, 0, 0⟩, ⟨3, 205, 9, 49⟩]),
    (241, [⟨1, 130, 0, 0⟩, ⟨1, 89, 0, 0⟩, ⟨1, 22, 0, 0⟩], [⟨4, 234, 3, 239⟩]),
    (251, [⟨1, 33, 0, 0⟩, ⟨2, 85, 218, 0⟩], [⟨4, 244, 3, 249⟩]),
    (257, [⟨1, 222, 0, 0⟩, ⟨2, 197, 35, 0⟩],
      [⟨1, 234, 0, 0⟩, ⟨1, 50, 0, 0⟩, ⟨2, 78, 230, 0⟩]),
    (263, [⟨1, 248, 0, 0⟩, ⟨2, 225, 15, 0⟩],
      [⟨1, 157, 0, 0⟩, ⟨1, 147, 0, 0⟩, ⟨2, 166, 222, 0⟩]),
    (269, [⟨1, 172, 0, 0⟩, ⟨2, 263, 97, 0⟩], [⟨2, 102, 24, 0⟩, ⟨2, 203, 245, 0⟩]),
    (271, [⟨1, 195, 0, 0⟩, ⟨1, 40, 0, 0⟩, ⟨1, 36, 0, 0⟩],
      [⟨1, 207, 0, 0⟩, ⟨1, 39, 0, 0⟩, ⟨2, 138, 25, 0⟩]),
    (277, [⟨3, 44, 0, 0⟩], [⟨2, 231, 70, 0⟩, ⟨2, 235, 207, 0⟩]),
    (281, [⟨1, 95, 0, 0⟩, ⟨2, 33, 186, 0⟩], [⟨4, 274, 3, 279⟩]),
    (283, [⟨3, 44, 0, 0⟩], [⟨1, 176, 0, 0⟩, ⟨3, 8, 127, 107⟩]),
    (293, [⟨1, 30, 0, 0⟩, ⟨2, 21, 263, 0⟩], [⟨1, 234, 0, 0⟩, ⟨1, 45, 0, 0⟩, ⟨2, 212, 14, 0⟩]),
    (307, [⟨3, 44, 0, 0⟩], [⟨1, 34, 0, 0⟩, ⟨3, 63, 233, 273⟩]),
    (311, [⟨1, 238, 0, 0⟩, ⟨2, 42, 73, 0⟩], [⟨2, 232, 64, 0⟩, ⟨2, 130, 247, 0⟩]),
    (313, [⟨1, 132, 0, 0⟩, ⟨1, 103, 0, 0⟩, ⟨1, 78, 0, 0⟩],
      [⟨1, 264, 0, 0⟩, ⟨3, 179, 208, 49⟩]),
    (317, [⟨1, 94, 0, 0⟩, ⟨2, 277, 223, 0⟩], [⟨2, 273, 96, 0⟩, ⟨2, 65, 221, 0⟩]),
    (331, [⟨3, 44, 0, 0⟩], [⟨1, 324, 0, 0⟩, ⟨3, 1, 47, 7⟩]),
    (337, [⟨3, 44, 0, 0⟩], [⟨1, 322, 0, 0⟩, ⟨3, 315, 223, 15⟩]),
    (347, [⟨1, 43, 0, 0⟩, ⟨2, 114, 304, 0⟩], [⟨1, 245, 0, 0⟩, ⟨3, 228, 339, 102⟩]),
    (349, [⟨3, 44, 0, 0⟩], [⟨1, 189, 0, 0⟩, ⟨3, 168, 121, 160⟩]),
    (353, [⟨1, 176, 0, 0⟩, ⟨2, 265, 177, 0⟩], [⟨2, 177, 85, 0⟩, ⟨2, 339, 268, 0⟩]),
    (359, [⟨1, 200, 0, 0⟩, ⟨2, 151, 159, 0⟩], [⟨1, 151, 0, 0⟩, ⟨3, 164, 182, 208⟩]),
    (367, [⟨1, 222, 0, 0⟩, ⟨1, 76, 0, 0⟩, ⟨1, 69, 0, 0⟩], [⟨4, 360, 3, 365⟩]),
    (373, [⟨3, 44, 0, 0⟩], [⟨1, 116, 0, 0⟩, ⟨3, 344, 26, 257⟩]),
    (379, [⟨1, 188, 0, 0⟩, ⟨1, 113, 0, 0⟩, ⟨1, 78, 0, 0⟩],
      [⟨2, 228, 146, 0⟩, ⟨2, 241, 233, 0⟩]),
    (383, [⟨1, 141, 0, 0⟩, ⟨2, 348, 242, 0⟩],
      [⟨1, 227, 0, 0⟩, ⟨1, 84, 0, 0⟩, ⟨2, 285, 72, 0⟩]),
    (389, [⟨1, 264, 0, 0⟩, ⟨2, 65, 125, 0⟩], [⟨4, 382, 3, 387⟩]),
    (397, [⟨3, 44, 0, 0⟩], [⟨4, 390, 3, 395⟩]),
    (401, [⟨1, 247, 0, 0⟩, ⟨2, 57, 154, 0⟩], [⟨1, 215, 0, 0⟩, ⟨3, 41, 108, 186⟩]),
    (409, [⟨3, 44, 0, 0⟩], [⟨4, 402, 3, 407⟩]),
    (419, [⟨1, 120, 0, 0⟩, ⟨2, 154, 299, 0⟩], [⟨1, 28, 0, 0⟩, ⟨3, 314, 363, 391⟩]),
    (421, [⟨1, 240, 0, 0⟩, ⟨1, 169, 0, 0⟩, ⟨1, 12, 0, 0⟩],
      [⟨1, 352, 0, 0⟩, ⟨1, 173, 0, 0⟩, ⟨2, 17, 317, 0⟩]),
    (431, [⟨1, 389, 0, 0⟩, ⟨2, 40, 42, 0⟩], [⟨1, 292, 0, 0⟩, ⟨3, 214, 355, 139⟩]),
    (433, [⟨3, 44, 0, 0⟩], [⟨1, 214, 0, 0⟩, ⟨1, 122, 0, 0⟩, ⟨2, 186, 97, 0⟩]),
    (439, [⟨3, 44, 0, 0⟩], [⟨1, 349, 0, 0⟩, ⟨3, 83, 196, 90⟩]),
    (443, [⟨1, 431, 0, 0⟩, ⟨2, 144, 12, 0⟩], [⟨2, 4, 38, 0⟩, ⟨2, 109, 405, 0⟩]),
    (449, [⟨1, 23, 0, 0⟩, ⟨2, 80, 426, 0⟩], [⟨1, 339, 0, 0⟩, ⟨3, 396, 424, 110⟩]),
    (457, [⟨1, 255, 0, 0⟩, ⟨1, 105, 0, 0⟩, ⟨1, 97, 0, 0⟩],
      [⟨1, 171, 0, 0⟩, ⟨3, 171, 448, 286⟩]),
    (461, [⟨1, 432, 0, 0⟩, ⟨2, 380, 29, 0⟩],
      [⟨1, 268, 0, 0⟩, ⟨1, 153, 0, 0⟩, ⟨2, 240, 40, 0⟩]),
    (463, [⟨1, 208, 0, 0⟩, ⟨1, 201, 0, 0⟩, ⟨1, 54, 0, 0⟩], [⟨4, 456, 3, 461⟩]),
    (467, [⟨1, 431, 0, 0⟩, ⟨2, 362, 36, 0⟩],
      [⟨1, 191, 0, 0⟩, ⟨1, 127, 0, 0⟩, ⟨2, 277, 149, 0⟩]),
    (479, [⟨1, 27, 0, 0⟩, ⟨2, 250, 452, 0⟩], [⟨1, 190, 0, 0⟩, ⟨3, 184, 173, 289⟩]),
    (487, [⟨1, 273, 0, 0⟩, ⟨1, 188, 0, 0⟩, ⟨1, 26, 0, 0⟩],
      [⟨1, 421, 0, 0⟩, ⟨1, 250, 0, 0⟩, ⟨2, 193, 303, 0⟩]),
    (491, [⟨1, 215, 0, 0⟩, ⟨2, 71, 276, 0⟩],
      [⟨1, 386, 0, 0⟩, ⟨1, 188, 0, 0⟩, ⟨2, 113, 408, 0⟩]),
    (499, [⟨3, 44, 0, 0⟩], [⟨1, 429, 0, 0⟩, ⟨3, 50, 407, 70⟩]),
    (503, [⟨1, 92, 0, 0⟩, ⟨2, 416, 411, 0⟩],
      [⟨1, 482, 0, 0⟩, ⟨1, 335, 0, 0⟩, ⟨1, 114, 0, 0⟩, ⟨1, 75, 0, 0⟩]),
    (509, [⟨1, 403, 0, 0⟩, ⟨2, 38, 106, 0⟩], [⟨4, 502, 3, 507⟩]),
    (521, [⟨1, 196, 0, 0⟩, ⟨2, 383, 325, 0⟩], [⟨1, 80, 0, 0⟩, ⟨3, 306, 146, 441⟩]),
    (523, [⟨3, 44, 0, 0⟩], [⟨1, 473, 0, 0⟩, ⟨1, 360, 0, 0⟩, ⟨2, 84, 213, 0⟩]),
    (541, [⟨1, 495, 0, 0⟩, ⟨1, 29, 0, 0⟩, ⟨1, 17, 0, 0⟩],
      [⟨1, 153, 0, 0⟩, ⟨3, 152, 144, 388⟩]),
    (547, [⟨1, 319, 0, 0⟩, ⟨1, 179, 0, 0⟩, ⟨1, 49, 0, 0⟩],
      [⟨1, 310, 0, 0⟩, ⟨1, 269, 0, 0⟩, ⟨2, 229, 515, 0⟩]),
    (557, [⟨1, 136, 0, 0⟩, ⟨2, 115, 421, 0⟩],
      [⟨1, 437, 0, 0⟩, ⟨1, 43, 0, 0⟩, ⟨2, 504, 77, 0⟩]),
    (563, [⟨1, 141, 0, 0⟩, ⟨2, 176, 422, 0⟩], [⟨1, 531, 0, 0⟩, ⟨3, 53, 459, 32⟩]),
    (569, [⟨1, 359, 0, 0⟩, ⟨2, 287, 210, 0⟩], [⟨4, 562, 3, 567⟩]),
    (571, [⟨3, 44, 0, 0⟩], [⟨1, 364, 0, 0⟩, ⟨1, 233, 0, 0⟩, ⟨2, 370, 545, 0⟩]),
    (577, [⟨3, 44, 0, 0⟩], [⟨1, 566, 0, 0⟩, ⟨1, 333, 0, 0⟩, ⟨2, 23, 255, 0⟩]),
    (587, [⟨1, 473, 0, 0⟩, ⟨2, 82, 114, 0⟩],
      [⟨1, 496, 0, 0⟩, ⟨1, 493, 0, 0⟩, ⟨2, 428, 185, 0⟩]),
    (593, [⟨1, 553, 0, 0⟩, ⟨2, 414, 40, 0⟩], [⟨4, 586, 3, 591⟩]),
    (599, [⟨1, 131, 0, 0⟩, ⟨2, 389, 468, 0⟩], [⟨1, 555, 0, 0⟩, ⟨3, 41, 137, 44⟩]),
    (601, [⟨3, 44, 0, 0⟩], [⟨1, 549, 0, 0⟩, ⟨3, 474, 298, 52⟩]),
    (607, [⟨1, 473, 0, 0⟩, ⟨1, 389, 0, 0⟩, ⟨1, 352, 0, 0⟩],
      [⟨2, 139, 213, 0⟩, ⟨2, 310, 394, 0⟩]),
    (613, [⟨3, 44, 0, 0⟩], [⟨1, 241, 0, 0⟩, ⟨3, 206, 457, 372⟩]),
    (617, [⟨1, 274, 0, 0⟩, ⟨2, 419, 343, 0⟩], [⟨1, 174, 0, 0⟩, ⟨3, 273, 41, 443⟩]),
    (619, [⟨1, 261, 0, 0⟩, ⟨1, 200, 0, 0⟩, ⟨1, 158, 0, 0⟩], [⟨4, 612, 3, 617⟩]),
    (631, [⟨1, 599, 0, 0⟩, ⟨1, 517, 0, 0⟩, ⟨1, 146, 0, 0⟩],
      [⟨1, 64, 0, 0⟩, ⟨3, 483, 308, 567⟩]),
    (641, [⟨1, 123, 0, 0⟩, ⟨2, 386, 518, 0⟩], [⟨1, 414, 0, 0⟩, ⟨3, 305, 247, 227⟩]),
    (643, [⟨3, 44, 0, 0⟩], [⟨4, 636, 3, 641⟩]),
    (647, [⟨1, 340, 0, 0⟩, ⟨2, 434, 307, 0⟩], [⟨1, 30, 0, 0⟩, ⟨3, 237, 251, 617⟩]),
    (653, [⟨1, 207, 0, 0⟩, ⟨2, 404, 446, 0⟩], [⟨1, 413, 0, 0⟩, ⟨3, 166, 134, 240⟩]),
    (659, [⟨1, 302, 0, 0⟩, ⟨2, 262, 357, 0⟩], [⟨2, 93, 219, 0⟩, ⟨2, 418, 440, 0⟩]),
    (661, [⟨3, 44, 0, 0⟩], [⟨1, 305, 0, 0⟩, ⟨3, 91, 483, 356⟩]),
    (673, [⟨3, 44, 0, 0⟩], [⟨1, 445, 0, 0⟩, ⟨1, 281, 0, 0⟩, ⟨2, 248, 620, 0⟩]),
    (677, [⟨1, 447, 0, 0⟩, ⟨2, 94, 230, 0⟩],
      [⟨1, 590, 0, 0⟩, ⟨1, 216, 0, 0⟩, ⟨2, 227, 548, 0⟩]),
    (683, [⟨1, 506, 0, 0⟩, ⟨2, 594, 177, 0⟩], [⟨4, 676, 3, 681⟩]),
    (691, [⟨3, 44, 0, 0⟩], [⟨1, 425, 0, 0⟩, ⟨1, 75, 0, 0⟩, ⟨2, 458, 191, 0⟩]),
    (701, [⟨1, 335, 0, 0⟩, ⟨2, 65, 366, 0⟩],
      [⟨1, 269, 0, 0⟩, ⟨1, 169, 0, 0⟩, ⟨2, 573, 263, 0⟩]),
    (709, [⟨1, 513, 0, 0⟩, ⟨1, 175, 0, 0⟩, ⟨1, 21, 0, 0⟩],
      [⟨1, 466, 0, 0⟩, ⟨3, 391, 200, 243⟩]),
    (719, [⟨1, 53, 0, 0⟩, ⟨2, 652, 666, 0⟩], [⟨1, 429, 0, 0⟩, ⟨3, 662, 694, 290⟩]),
    (727, [⟨1, 677, 0, 0⟩, ⟨1, 490, 0, 0⟩, ⟨1, 287, 0, 0⟩],
      [⟨1, 620, 0, 0⟩, ⟨3, 564, 542, 107⟩]),
    (733, [⟨1, 663, 0, 0⟩, ⟨1, 500, 0, 0⟩, ⟨1, 303, 0, 0⟩], [⟨4, 726, 3, 731⟩]),
    (739, [⟨3, 44, 0, 0⟩], [⟨4, 732, 3, 737⟩]),
    (743, [⟨1, 621, 0, 0⟩, ⟨2, 24, 122, 0⟩], [⟨1, 491, 0, 0⟩, ⟨3, 516, 347, 252⟩]),
    (751, [⟨3, 44, 0, 0⟩], [⟨1, 10, 0, 0⟩, ⟨3, 525, 98, 741⟩]),
    (757, [⟨3, 44, 0, 0⟩], [⟨1, 593, 0, 0⟩, ⟨3, 337, 399, 164⟩]),
    (761, [⟨1, 266, 0, 0⟩, ⟨2, 744, 495, 0⟩], [⟨2, 481, 35, 0⟩, ⟨2, 742, 726, 0⟩]),
    (769, [⟨3, 44, 0, 0⟩], [⟨4, 762, 3, 767⟩]),
    (773, [⟨1, 764, 0, 0⟩, ⟨2, 81, 9, 0⟩], [⟨2, 645, 22, 0⟩, ⟨2, 610, 751, 0⟩]),
    (787, [⟨1, 368, 0, 0⟩, ⟨1, 246, 0, 0⟩, ⟨1, 173, 0, 0⟩],
      [⟨1, 100, 0, 0⟩, ⟨3, 480, 554, 687⟩]),
    (797, [⟨1, 501, 0, 0⟩, ⟨2, 743, 296, 0⟩],
      [⟨1, 789, 0, 0⟩, ⟨1, 533, 0, 0⟩, ⟨1, 141, 0, 0⟩, ⟨1, 131, 0, 0⟩]),
    (809, [⟨1, 239, 0, 0⟩, ⟨2, 491, 570, 0⟩],
      [⟨1, 699, 0, 0⟩, ⟨1, 673, 0, 0⟩, ⟨1, 219, 0, 0⟩, ⟨1, 27, 0, 0⟩]),
    (811, [⟨3, 44, 0, 0⟩], [⟨2, 724, 323, 0⟩, ⟨2, 606, 488, 0⟩]),
    (821, [⟨1, 191, 0, 0⟩, ⟨2, 357, 630, 0⟩],
      [⟨1, 187, 0, 0⟩, ⟨1, 18, 0, 0⟩, ⟨2, 70, 616, 0⟩]),
    (823, [⟨3, 44, 0, 0⟩], [⟨4, 816, 3, 821⟩]),
    (827, [⟨1, 596, 0, 0⟩, ⟨2, 433, 231, 0⟩],
      [⟨1, 228, 0, 0⟩, ⟨1, 117, 0, 0⟩, ⟨2, 550, 482, 0⟩]),
    (829, [⟨3, 44, 0, 0⟩], [⟨1, 562, 0, 0⟩, ⟨3, 621, 822, 267⟩]),
    (839, [⟨1, 314, 0, 0⟩, ⟨2, 433, 525, 0⟩], [⟨4, 832, 3, 837⟩]),
    (853, [⟨3, 44, 0, 0⟩], [⟨1, 637, 0, 0⟩, ⟨1, 540, 0, 0⟩, ⟨2, 687, 529, 0⟩]),
    (857, [⟨1, 790, 0, 0⟩, ⟨2, 204, 67, 0⟩],
      [⟨1, 458, 0, 0⟩, ⟨1, 302, 0, 0⟩, ⟨2, 498, 97, 0⟩]),
    (859, [⟨3, 44, 0, 0⟩], [⟨1, 443, 0, 0⟩, ⟨3, 254, 395, 416⟩]),
    (863, [⟨1, 403, 0, 0⟩, ⟨2, 165, 460, 0⟩], [⟨4, 856, 3, 861⟩]),
    (877, [⟨3, 44, 0, 0⟩], [⟨1, 423, 0, 0⟩, ⟨3, 736, 19, 454⟩]),
    (881, [⟨1, 855, 0, 0⟩, ⟨2, 676, 26, 0⟩], [⟨4, 874, 3, 879⟩]),
    (883, [⟨3, 44, 0, 0⟩], [⟨1, 698, 0, 0⟩, ⟨3, 148, 669, 185⟩]),
    (887, [⟨1, 47, 0, 0⟩, ⟨2, 435, 840, 0⟩], [⟨1, 779, 0, 0⟩, ⟨3, 846, 131, 108⟩]),
    (907, [⟨3, 44, 0, 0⟩], [⟨4, 900, 3, 905⟩]),
    (911, [⟨1, 88, 0, 0⟩, ⟨2, 456, 823, 0⟩],
      [⟨1, 674, 0, 0⟩, ⟨1, 436, 0, 0⟩, ⟨1, 401, 0, 0⟩, ⟨1, 311, 0, 0⟩]),
    (919, [⟨3, 44, 0, 0⟩], [⟨4, 912, 3, 917⟩]),
    (929, [⟨1, 227, 0, 0⟩, ⟨2, 434, 702, 0⟩], [⟨4, 922, 3, 927⟩]),
    (937, [⟨3, 44, 0, 0⟩], [⟨1, 520, 0, 0⟩, ⟨3, 200, 542, 417⟩]),
    (941, [⟨1, 140, 0, 0⟩, ⟨2, 780, 801, 0⟩],
      [⟨1, 575, 0, 0⟩, ⟨1, 294, 0, 0⟩, ⟨2, 807, 72, 0⟩]),
    (947, [⟨1, 601, 0, 0⟩, ⟨2, 394, 346, 0⟩],
      [⟨1, 528, 0, 0⟩, ⟨1, 413, 0, 0⟩, ⟨2, 727, 6, 0⟩]),
    (953, [⟨1, 48, 0, 0⟩, ⟨2, 398, 905, 0⟩], [⟨1, 334, 0, 0⟩, ⟨3, 408, 53, 619⟩]),
    (967, [⟨3, 44, 0, 0⟩], [⟨4, 960, 3, 965⟩]),
    (971, [⟨1, 537, 0, 0⟩, ⟨2, 953, 434, 0⟩], [⟨1, 120, 0, 0⟩, ⟨3, 623, 804, 851⟩]),
    (977, [⟨1, 271, 0, 0⟩, ⟨2, 166, 706, 0⟩], [⟨4, 970, 3, 975⟩]),
    (983, [⟨1, 323, 0, 0⟩, ⟨2, 131, 660, 0⟩], [⟨4, 976, 3, 981⟩]),
    (991, [⟨1, 857, 0, 0⟩, ⟨1, 714, 0, 0⟩, ⟨1, 411, 0, 0⟩], [⟨4, 984, 3, 989⟩]),
    (997, [⟨3, 44, 0, 0⟩], [⟨4, 990, 3, 995⟩]),
    (1117, [⟨3, 44, 0, 0⟩], [⟨1, 957, 0, 0⟩, ⟨1, 563, 0, 0⟩, ⟨1, 463, 0, 0⟩, ⟨1, 251, 0, 0⟩]),
    (3301, [⟨1, 3094, 0, 0⟩, ⟨1, 2527, 0, 0⟩, ⟨1, 981, 0, 0⟩],
      [⟨1, 2616, 0, 0⟩, ⟨1, 2518, 0, 0⟩, ⟨1, 990, 0, 0⟩, ⟨1, 478, 0, 0⟩])]

private def checkEntry (x : ℕ × List Fc × List Fc) : Bool :=
  checkL x.1 x.2.1 true && checkL x.1 x.2.2 false

private def groupRows (i : Fin 5) (j : Fin 3) : List (ℕ × List Fc × List Fc) :=
  certs.filter fun x ↦ x.2.1.map Fc.d = cp j ∧ x.2.2.map Fc.d = qp i

private def rowPrimes (i : Fin 5) (j : Fin 3) : Finset ℕ :=
  ((groupRows i j).map Prod.fst).toFinset

private def Good (n : ℕ) : Prop :=
  n.Prime ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 11 ∧ n ≠ 98443

private instance decGood (n : ℕ) : Decidable (Good n) :=
  inferInstanceAs (Decidable (n.Prime ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 11 ∧ n ≠ 98443))

private lemma soundAll : certs.all checkEntry = true := by decide +kernel

set_option maxRecDepth 8192 in
-- The census traverses 1,001 candidate primes.
set_option maxHeartbeats 1200000 in
-- All fifteen cells of the finite table are checked here.
private lemma data (i : Fin 5) (j : Fin 3) :
    (∀ x ∈ certs, Good x.1 ∧ 5 ≤ x.1) ∧
      primeAt i j ∈ rowPrimes i j ∧
        ((rowPrimes i j).filter (· ≤ 1000)).card = counts i j ∧
          (((certs.map Prod.fst).toFinset).filter (· ≤ 1000)) =
              (Finset.range 1001).filter Good ∧
            ((Finset.range 1001).filter Good).card = 165 := by
  refine ⟨by decide +kernel, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · fin_cases i <;> fin_cases j <;> decide +kernel
  · fin_cases i <;> fin_cases j <;> decide +kernel

private def pattern (p : ℕ) (c q : List ℕ) : Prop :=
  ∃ a b : List (ZMod p)[X],
    a.prod = cub ∧
      b.prod = qua ∧
        (∀ f ∈ a ++ b, Irreducible f ∧ f.Monic) ∧
          a.map Polynomial.natDegree = c ∧ b.map Polynomial.natDegree = q

private lemma uniqueFac {p : ℕ} [Fact p.Prime] {a b : List (ZMod p)[X]}
    (A : ∀ f ∈ a, Irreducible f ∧ f.Monic) (B : ∀ f ∈ b, Irreducible f ∧ f.Monic)
    (E : a.prod = b.prod) : a.Perm b := by
  induction a generalizing b with
  | nil =>
    symm; apply List.perm_nil.mpr
    cases b with
    | nil => rfl
    | cons x b =>
      have H : (x :: b).prod = 1 := E.symm;
      exact False.elim ((B x (by simp)).1.not_isUnit (isUnit_of_dvd_one ⟨b.prod, H.symm⟩))
  | cons x a ih =>
    have X := A x (by simp); have D : x ∣ b.prod := E ▸ dvd_mul_right _ _;
    obtain ⟨y, Y, D⟩ :=
      X.1.prime.exists_mem_multiset_dvd (s := (b : Multiset _)) (by simpa using D);
    have P : x = y :=
      eq_of_monic_of_dvd_of_natDegree_le (B y Y).2 X.2
        (X.1.associated_of_dvd (B y Y).1 D).dvd' (natDegree_le_of_dvd D (B y Y).1.ne_zero);
    subst y
    have j : b.Perm (x :: b.erase x) := List.perm_cons_erase Y; have W := j.prod_eq;
    rw [E.symm] at W; have Q : a.prod = (b.erase x).prod := mul_left_cancel₀ X.1.ne_zero W;
    exact
      (List.Perm.cons x
            (ih (fun f F ↦ A _ (by simp [F])) (fun f F ↦ B _ (List.mem_of_mem_erase F))
              Q)).trans
        j.symm

private lemma patuniq {p : ℕ} [Fact p.Prime] {i I : Fin 5} {j J : Fin 3}
    (H : pattern p (cp j) (qp i)) (E : pattern p (cp J) (qp I)) : i = I ∧ j = J := by
  obtain ⟨a, b, A, B, U, V, W⟩ := H; obtain ⟨c, d, C, D, F, G, H⟩ := E;
  have X :=
    (uniqueFac (fun f h ↦ U _ (List.mem_append_left _ h))
          (fun f h ↦ F _ (List.mem_append_left _ h)) (A.trans C.symm)).map
      Polynomial.natDegree;
  have Y :=
    (uniqueFac (fun f h ↦ U _ (List.mem_append_right _ h))
          (fun f h ↦ F _ (List.mem_append_right _ h)) (B.trans D.symm)).map
      Polynomial.natDegree;
  rw [V, G] at X; rw [W, H] at Y;
  exact
    (by decide +kernel :
        ∀ (i I : Fin 5) (j J : Fin 3),
          (cp j).Perm (cp J) → (qp i).Perm (qp I) → i = I ∧ j = J)
      i I j J X Y

private lemma pat (m : ℕ) (i : Fin 5) (j : Fin 3) :
    m ∈ rowPrimes i j → Good m ∧ pattern m (cp j) (qp i) := by
  intro M; obtain ⟨⟨n, a, b⟩, h, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp M);
  obtain ⟨J, S⟩ := List.mem_filter.mp h;
  change decide (a.map Fc.d = cp j ∧ b.map Fc.d = qp i) = true at S;
  rw [decide_eq_true_eq] at S; obtain ⟨G, P⟩ := (data i j).1 _ J;
  let _p : Fact n.Prime := ⟨G.1⟩; have T := List.all_eq_true.mp soundAll _ J;
  change (checkL n a true && checkL n b false) = true at T;
  obtain ⟨A, B⟩ := Bool.and_eq_true_iff.mp T; obtain ⟨A, F, V⟩ := check_sound P a true A;
  obtain ⟨B, H, W⟩ := check_sound P b false B; use G, a.map fc, b.map fc, A, B;
  refine ⟨?_, V.trans S.1, W.trans S.2⟩; intro f h; rcases List.mem_append.mp h with e | e;
  · exact F _ e
  exact H _ e

private lemma covered {n : ℕ} (B : n ≤ 1000) (N : Good n) :
    ∃ (i : Fin 5) (j : Fin 3), n ∈ rowPrimes i j := by
  have V : n ∈ (Finset.range 1001).filter Good :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), N⟩;
  rw [← (data 0 0).2.2.2.1] at V;
  obtain ⟨x, X, J⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp V).1)
  have S :
    ∀ x ∈ certs, ∃ (i : Fin 5) (j : Fin 3), x.2.1.map Fc.d = cp j ∧ x.2.2.map Fc.d = qp i :=
    by decide +kernel
  obtain ⟨i, j, A, B⟩ := S _ X;
  refine
    ⟨i, j,
      List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨X, decide_eq_true ⟨A, B⟩⟩, J⟩)⟩

private lemma exactCensus (i : Fin 5) (j : Fin 3) :
    Nat.card { n : Fin 1001 // Good n.val ∧ pattern n.val (cp j) (qp i) } = counts i j := by
  let S := (rowPrimes i j).filter (· ≤ 1000);
  have iff (n : Fin 1001) : n.val ∈ S ↔ Good n.val ∧ pattern n.val (cp j) (qp i) := by
    constructor
    · intro N; exact pat _ _ _ (Finset.mem_filter.mp N).1
    · rintro ⟨N, P⟩; have L : n.val ≤ 1000 := by omega
      let pr : Fact n.val.Prime := ⟨N.1⟩; obtain ⟨a, b, H⟩ := covered L N;
      obtain ⟨rfl, rfl⟩ := patuniq P (pat _ _ _ H).2; exact Finset.mem_filter.mpr ⟨H, L⟩
  let e : { n : Fin 1001 // Good n.val ∧ pattern n.val (cp j) (qp i) } ≃ ↥S :=
    ⟨fun n ↦ ⟨n.val.val, (iff n.val).mpr n.prop⟩, fun n ↦
      let v : Fin 1001 :=
        ⟨n.val, by have L : n.val ≤ 1000 := (Finset.mem_filter.mp n.prop).2; omega⟩;
      ⟨v, (iff v).mp n.prop⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]; exact (data i j).2.2.1

private lemma witnessSeparable (i : Fin 5) (j : Fin 3) [Fact (primeAt i j).Prime] :
    (cub (A := ZMod (primeAt i j))).Separable ∧ (qua (A := ZMod (primeAt i j))).Separable := by
  have C : ∀ u v, (132 : ZMod (primeAt u v)) ≠ 0 := by decide +kernel
  have Q : ∀ u v, (98443 : ZMod (primeAt u v)) ≠ 0 := by decide +kernel
  exact ⟨sepC (C i j), sepQ (Q i j)⟩

end
end JointCubicQuartic
open JointCubicQuartic Polynomial

/-- **Disjoint cubic and quartic splitting fields.**

Over the rational numbers the splitting fields of $X^3+44$ and $X^4-2X^2+3X-7$ are
linearly disjoint. Their degrees are six and twenty-four, and their compositum has degree
144 with Galois group $S_3\times S_4$. On the two root sets, the sign characters cut out
the distinct fields $\mathbb Q(\sqrt{-3})$ and $\mathbb Q(\sqrt{-98443})$. The proof uses
simultaneous Frobenius permutations to obtain the full product, and Vandermonde
determinants to identify the sign fields.

Source: P. Stevenhagen, [The arithmetic of number rings](https://library.slmath.org/books/Book44/files/08psh.pdf#page=52),
MSRI Publications 44 (2008), Examples 15.3, 15.6, 15.8 and 15.12–15.13, pp. 259–263. The
two polynomials are studied separately there; the joint splitting-field result is derived here. -/
public theorem disjoint_splitting_fields_for_the_pure_cubic_and_quartic :
    let c : ℚ[X] := X ^ 3 + 44;
    let q : ℚ[X] := X ^ 4 - 2 * X ^ 2 + 3 * X - 7;
    let L := (c * q).SplittingField;
    let A := IntermediateField.adjoin ℚ (c.rootSet L);
    let B := IntermediateField.adjoin ℚ (q.rootSet L)
    c.IsSplittingField ℚ A ∧
      q.IsSplittingField ℚ B ∧
        A.LinearDisjoint B ∧
          A ⊔ B = ⊤ ∧
            Module.finrank ℚ A = 6 ∧
              Module.finrank ℚ B = 24 ∧
                Module.finrank ℚ L = 144 ∧
                  ∃ g : (L ≃ₐ[ℚ] L) ≃* (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 4)),
                    ∃ a b : L,
                      a ^ 2 = -3 ∧
                        b ^ 2 = -98443 ∧
                          (IntermediateField.adjoin ℚ { a }) =
                              IntermediateField.fixedField
                                (Equiv.Perm.sign.comp
                                    ((MonoidHom.fst _ _).comp g.toMonoidHom)).ker ∧
                            (IntermediateField.adjoin ℚ { b }) =
                                IntermediateField.fixedField
                                  (Equiv.Perm.sign.comp
                                      ((MonoidHom.snd _ _).comp g.toMonoidHom)).ker ∧
                              IntermediateField.adjoin ℚ { a } ≠
                                IntermediateField.adjoin ℚ { b } := by
  have c := eqsub true; have q := eqsub false;
  change sub true = IntermediateField.adjoin ℚ (cub.rootSet L) at c;
  change sub false = IntermediateField.adjoin ℚ (qua.rootSet L) at q
  refine
    ⟨c ▸ splittingSub true, q ▸ splittingSub false, ?_, ?_, ?_, ?_, rank, gal,
      (delta true / (132 : L) : L), delta false, ?_⟩
  · have H := disj; rw [c, q] at H; exact H
  · have H := fullSub; rw [c, q] at H; exact H
  · have H := subRank true; rw [c] at H; exact H
  · have H := subRank false; rw [q] at H; exact H
  · exact zsign

/-- **Fifteen joint factorization patterns and their finite prime census.**

Consider $X^3+44$ and $X^4-2X^2+3X-7$ at primes other than $2,3,11,98443$.
In cubic-type order $(3),(1,2),(1,1,1)$, all three possibilities occur with each quartic
type. Witness primes for $(4)$ are $37,23,43$; for $(1,3)$ they are $67,41,229$; for
$(2,2)$ they are $97,17,151$; for $(1,1,2)$ they are $7,5,13$; and for $(1,1,1,1)$
they are $1117,503,3301$. Among the 165 good primes through 1000, the corresponding
counts are $(16,21,8),(23,29,8),(4,10,3),(13,21,5),(0,4,0)$. These are exact finite
counts, not density estimates.

Source: P. Stevenhagen, [The arithmetic of number rings](https://library.slmath.org/books/Book44/files/08psh.pdf#page=52),
MSRI Publications 44 (2008), Examples 15.3, 15.6, 15.8 and 15.12–15.13, pp. 259–263.
The examples in the article concern the two fields separately. The simultaneous witnesses
and the census are derived from verified monic irreducible factorizations. -/
public theorem joint_prime_factorizations_of_the_pure_cubic_and_quartic :
    let good (n : ℕ) : Prop := n.Prime ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 11 ∧ n ≠ 98443
    let cubs : Fin 3 → List ℕ := ![[3], [1, 2], [1, 1, 1]];
    let quartics : Fin 5 → List ℕ := ![[4], [1, 3], [2, 2], [1, 1, 2], [1, 1, 1, 1]]
    let primes : Fin 5 → Fin 3 → ℕ :=
      ![![37, 23, 43], ![67, 41, 229], ![97, 17, 151], ![7, 5, 13], ![1117, 503, 3301]]
    let sizes : Fin 5 → Fin 3 → ℕ :=
      ![![16, 21, 8], ![23, 29, 8], ![4, 10, 3], ![13, 21, 5], ![0, 4, 0]]
    let hasDegrees (n : ℕ) (i : Fin 5) (j : Fin 3) : Prop :=
      ∃ a b : List (ZMod n)[X],
        a.prod = X ^ 3 + 44 ∧
          b.prod = X ^ 4 - 2 * X ^ 2 + 3 * X - 7 ∧
            (∀ f ∈ a ++ b, Irreducible f ∧ f.Monic) ∧
              a.map Polynomial.natDegree = cubs j ∧ b.map Polynomial.natDegree = quartics i
    ((Finset.range 1001).filter (fun n ↦ n.Prime ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 11 ∧ n ≠ 98443)).card = 165 ∧
      ∀ (i : Fin 5) (j : Fin 3),
        let p := primes i j;
        good p ∧
          (X ^ 3 + 44 : (ZMod p)[X]).Separable ∧
            (X ^ 4 - 2 * X ^ 2 + 3 * X - 7 : (ZMod p)[X]).Separable ∧
              hasDegrees p i j ∧
                Nat.card { n : Fin 1001 // good n.val ∧ hasDegrees n.val i j } = sizes i j :=
  by
  refine ⟨(data 0 0).2.2.2.2, ?_⟩; intro i j; have h := pat _ i j (data i j).2.1;
  let pr : Fact (primeAt i j).Prime := ⟨h.1.1⟩;
  have W := witnessSeparable i j
  exact ⟨h.1, W.1, W.2, h.2, exactCensus i j⟩

end MetaMathlibExt
