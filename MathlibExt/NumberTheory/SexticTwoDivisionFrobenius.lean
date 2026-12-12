/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Frobenius
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.Tactic

/-!
# A sextic two-division field and two Frobenius polynomials

The first two roots of the cubic recover the sextic generator, and explicit rational
polynomials recover the roots in turn. The labels of the three nonzero points determine
the mod-two action; residue calculations distinguish the actions at two and three.
-/

namespace MetaMathlibExt
open NumberField Module Polynomial Ideal
noncomputable section
private def rootPerm {F : Type*} [Field F] [Algebra ℚ F] (r : Fin 3 → F)
    (inj : Function.Injective r) (stable : ∀ (σ : Gal(F/ℚ)) i, ∃ j, r j = σ (r i)) :
    Gal(F/ℚ) →* Equiv.Perm (Fin 3) := by
  let idx (σ : Gal(F/ℚ)) i := (stable σ i).choose
  have E (σ i) : r (idx σ i) = σ (r i) := (stable σ i).choose_spec
  exact { toFun := fun σ ↦ {
            toFun := idx σ, invFun := idx σ⁻¹
            left_inv := fun i ↦ inj (by rw [E, E]; exact σ.symm_apply_apply _)
            right_inv := fun i ↦ inj (by rw [E, E]; exact σ.apply_symm_apply _) }
          map_one' := Equiv.ext fun i ↦ inj (E 1 i)
          map_mul' := fun a b ↦ Equiv.ext fun i ↦ inj (by
            change r (idx (a * b) i) = r (idx a (idx b i)); rw [E, E, E]; rfl) }

private lemma rootPerm_apply {F : Type*} [Field F] [Algebra ℚ F] (r : Fin 3 → F) (inj) (stable)
    (σ : Gal(F/ℚ)) (i) : r (rootPerm r inj stable σ i) = σ (r i) := (stable σ i).choose_spec

private lemma fullAction {F : Type*} [Field F] [NumberField F] [IsGalois ℚ F] (r : Fin 3 → F)
    (inj : Function.Injective r) (stable : ∀ (σ : Gal(F/ℚ)) i, ∃ j, r j = σ (r i))
    (gen : Algebra.adjoin ℚ (Set.range r) = ⊤) (tw : 2 ∣ finrank ℚ F) (th : 3 ∣ finrank ℚ F) :
    ∃ ρ : Gal(F/ℚ) ≃* Equiv.Perm (Fin 3), ∀ σ i, r (ρ σ i) = σ (r i) := by
  classical
  let f := rootPerm r inj stable
  have faithful : Function.Injective f := by
    intro a b h; apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top gen; rintro _ ⟨i, rfl⟩
    exact (rootPerm_apply r inj stable a i).symm.trans ((congrArg (fun u : Equiv.Perm
      (Fin 3) ↦ r (u i)) h).trans (rootPerm_apply r inj stable b i))
  have bound := Nat.card_le_card_of_injective f faithful
  have size : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
  rw [size, IsGalois.card_aut_eq_finrank] at bound
  have six := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd tw th
  have pos := Module.finrank_pos (R:=ℚ) (M:=F)
  have card : Nat.card Gal(F/ℚ) = Nat.card (Equiv.Perm (Fin 3)) := by
    rw [size, IsGalois.card_aut_eq_finrank]; omega
  have card' : Fintype.card Gal(F/ℚ) = Fintype.card (Equiv.Perm (Fin 3)) := by
    simpa only [Nat.card_eq_fintype_card] using card
  let ρ := MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).2 ⟨faithful, card'⟩)
  exact ⟨ρ, rootPerm_apply r inj stable⟩

private lemma two_dvd {F : Type*} [Field F] [NumberField F] (x : F) (n : ℕ) (hn : 0 < n)
    (hx : x ^ 2 = -(n : F)) : 2 ∣ finrank ℚ F := by
  let g : ℚ[X] := X ^ 2 + C (n : ℚ)
  have d : g.natDegree = 2 := by dsimp [g]; compute_degree!
  have irr : Irreducible g := irreducible_of_degree_le_three_of_not_isRoot (by simp [d])
    (fun y ↦ by simp only [IsRoot, g, eval_add, eval_pow, eval_X, eval_C]; positivity)
  have v : aeval x g = 0 := by simp [g, hx]
  have min := minpoly.eq_of_irreducible_of_monic irr v (show g.Monic by dsimp [g]; monicity!)
  rw [←d, min]; exact minpoly.degree_dvd (Algebra.IsIntegral.isIntegral x)

private def f (R : Type*) [CommRing R] : R[X] := X ^ 3 + X + 1

private lemma two_action {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (r : Fin 3 → 𝓞 K) (su : r 0 + r 1 + r 2 = 0) (pa : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = 1)
    (pr : r 0 * r 1 * r 2 = -1) (gen : Algebra.adjoin ℚ (Set.range (fun i ↦ (r i : K))) = ⊤) :
    ∃ ρ : Gal(K/ℚ) ≃* Equiv.Perm (Fin 3), ∀ σ i, r (ρ σ i) = σ • r i := by
  let v (i : Fin 3) := (r i : K)
  have s : v 0 + v 1 + v 2 = 0 := congrArg Subtype.val su
  have a : v 0 * v 1 + v 0 * v 2 + v 1 * v 2 = 1 := congrArg Subtype.val pa
  have b : v 0 * v 1 * v 2 = -1 := congrArg Subtype.val pr
  let Δ := (v 0 - v 1) * (v 0 - v 2) * (v 1 - v 2)
  have disc : Δ ^ 2 = -(31:K) := by
    calc _ = (v 0 + v 1 + v 2) ^ 2 * (v 0 * v 1 + v 0 * v 2 + v 1 * v 2) ^ 2 -
               4 * (v 0 * v 1 + v 0 * v 2 + v 1 * v 2) ^ 3 - 4 * (v 0 + v 1 + v 2) ^ 3 * (v 0
                 * v 1 * v 2) -
               27 * (v 0 * v 1 * v 2) ^ 2 + 18 * (v 0 + v 1 + v 2) * (v 0 * v 1 + v 0 * v 2
                 + v 1 * v 2) * (v 0 * v 1 * v 2) := by dsimp [Δ]; ring
         _ = _ := by rw [s, a, b]; norm_num
  have dif : Δ ≠ 0 := by intro e; rw [e] at disc; norm_num at disc
  have inj : Function.Injective v := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; apply dif; dsimp [Δ]; simp_all)
  have eq (x : K) : x ^ 3 + x + 1 = (x - v 0) * (x - v 1) * (x - v 2) := by
    linear_combination x ^ 2 * s - x * a + b
  have root (i) : v i ^ 3 + v i + 1 = 0 := by rw [eq]; fin_cases i <;> simp
  have stable (σ : Gal(K/ℚ)) (i) : ∃ j, v j = σ (v i) := by
    have h := congrArg σ (root i)
    simp only [map_add, map_pow, map_one, map_zero] at h; rw [eq] at h
    rcases mul_eq_zero.mp h with h|h
    · rcases mul_eq_zero.mp h with h|h; exacts [⟨0, (sub_eq_zero.mp h).symm⟩, ⟨1,
      (sub_eq_zero.mp h).symm⟩]
    · exact ⟨2, (sub_eq_zero.mp h).symm⟩
  have mon : (f ℤ).Monic := by dsimp [f]; monicity!
  have modIrr : Irreducible (f (ZMod 2)) := irreducible_of_degree_le_three_of_not_isRoot
    (by have d : (f (ZMod 2)).natDegree = 3 := by dsimp [f]; compute_degree!
        simp [d]) (by
          intro t; simpa [f,IsRoot] using (by decide : ∀ x : ZMod 2, x^3+x+1 ≠ 0) t)
  have intIrr := mon.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ (by simpa [f]
    using modIrr)
  have ratIrr : Irreducible (f ℚ) := by
    simpa [f] using (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      mon.isPrimitive).mp intIrr
  have van : aeval (v 0) (f ℚ)=0 := by simpa [f] using root 0
  have m := minpoly.eq_of_irreducible_of_monic ratIrr van (show (f ℚ).Monic by dsimp [f]; monicity!)
  have deg : (f ℚ).natDegree = 3 := by dsimp [f]; compute_degree!
  have th : 3 ∣ finrank ℚ K := by
    rw [←deg, m]; exact minpoly.degree_dvd (Algebra.IsIntegral.isIntegral _)
  obtain ⟨ρ, H⟩ := fullAction v inj stable gen (two_dvd Δ 31 (by decide) disc) th
  exact ⟨ρ, fun σ i ↦ RingOfIntegers.ext (H σ i)⟩

private def coordA {K : Type*} [Field K] (b : K) :=
  (60 * b ^ 5 + 441 * b ^ 4 + 700 * b ^ 3 + 3945 * b ^ 2 + 5368 * b + 4004) / 28983
private def coordB {K : Type*} [Field K] (b : K) :=
  (60 * b ^ 5 + 441 * b ^ 4 + 700 * b ^ 3 + 3945 * b ^ 2 - 23615 * b + 4004) / 57966

/-- The short Weierstrass model $y^2=x^3+x+1$. -/
public def steinTwoCurve (F : Type*) [Field F] : WeierstrassCurve F := ⟨0, 0, 0, 1, 1⟩

private def vec : Fin 3 → Fin 2 → ZMod 2 := ![![1, 0], ![0, 1], ![1, 1]]
/-- Matrix in the basis of the first two nonidentity points, with the third their sum. -/
public def steinTwoMatrix (τ : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ vec (τ (Fin.castSucc j)) i

private lemma matrixFull : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2),
    M.det = 1 ↔ ∃ τ : Equiv.Perm (Fin 3), steinTwoMatrix τ = M := by decide +kernel
private lemma char2 (τ : Equiv.Perm (Fin 3)) (h : ∀ i, τ i ≠ i) :
    (steinTwoMatrix τ).charpoly = X ^ 2 + X + 1 := by
  have cert := (by decide +kernel : ∀ u : Equiv.Perm (Fin 3), (∀ i, u i ≠ i) →
    (steinTwoMatrix u).trace = 1 ∧ (steinTwoMatrix u).det = 1) τ h
  rw [Matrix.charpoly_fin_two, cert.1, cert.2]; simp; ring_nf; reduce_mod_char
private lemma char3 (τ : Equiv.Perm (Fin 3)) (h : ∃! i, τ i = i) :
    (steinTwoMatrix τ).charpoly = (X + 1) ^ 2 := by
  have cert := (by decide +kernel : ∀ u : Equiv.Perm (Fin 3), ∀ i, u i = i →
    (∀ j, u j = j → j = i) → (steinTwoMatrix u).trace = 0 ∧ (steinTwoMatrix u).det = 1)
  obtain ⟨i, fix, uniq⟩ := h; obtain ⟨t, d⟩ := cert τ i fix uniq
  rw [Matrix.charpoly_fin_two, t, d]; simp; ring_nf; reduce_mod_char

private lemma torsion {F : Type*} [Field F] [CharZero F] [DecidableEq F] (r : Fin 3 → F)
    (inj : Function.Injective r) (factor : ∀ x : F, x ^ 3 + x + 1 = (x - r 0) * (x - r 1) *
      (x - r 2)) :
    ∃ t : Fin 3 → (steinTwoCurve F).toAffine.Point,
      (∀ i, ∃ h, t i=.some (r i) 0 h) ∧ t 0 + t 1 = t 2 ∧
      ∀ P : (steinTwoCurve F).toAffine.Point, P + P = 0 ↔ P = 0 ∨ ∃ i, t i = P := by
  let W := (steinTwoCurve F).toAffine
  have d : (steinTwoCurve F).Δ ≠ 0 := by
    norm_num [steinTwoCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have eq (i) : W.Equation (r i) 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    change 0 ^ 2 + 0 * r i * 0 + 0 * 0 = r i ^ 3 + 0 * r i ^ 2 + 1 * r i + 1
    simp only [zero_mul, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      add_zero, one_mul]; rw [factor]; fin_cases i <;> simp
  let t (i) : W.Point := .some (r i) 0
    ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero d).1 (eq i))
  have two (i) : t i + t i = 0 := WeierstrassCurve.Affine.Point.add_self_of_Y_eq (W:=W)
    (x₁:=r i) (y₁:=0) (by simp [W, steinTwoCurve, WeierstrassCurve.Affine.negY])
  have ids (P : W.Point) : P + P = 0 ↔ P = 0 ∨ ∃ i, t i = P := by
    constructor
    · intro h; cases P with
      | zero => exact Or.inl rfl
      | some x y hy =>
        right; have y0 : y = 0 := by
          have neg : y = W.negY x y := by
            by_contra hn; rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hn] at h
            exact WeierstrassCurve.Affine.Point.some_ne_zero _ h
          change y = -y - 0 * x - 0 at neg; linear_combination neg / 2
        subst y; have e := (WeierstrassCurve.Affine.equation_iff x 0).mp hy.1
        change 0 ^ 2 + 0 * x * 0 + 0 * 0 = x ^ 3 + 0 * x ^ 2 + 1 * x + 1 at e
        simp only [zero_mul, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          add_zero, one_mul] at e
        rw [factor] at e; rcases mul_eq_zero.mp e.symm with h|h
        · rcases mul_eq_zero.mp h with h|h
          · obtain rfl := sub_eq_zero.mp h; exact ⟨0, rfl⟩
          · obtain rfl := sub_eq_zero.mp h; exact ⟨1, rfl⟩
        · obtain rfl := sub_eq_zero.mp h; exact ⟨2, rfl⟩
    · rintro (rfl|⟨i, rfl⟩)
      · simp
      · exact two i
  refine ⟨t, fun i ↦ ⟨_, rfl⟩, ?_, ids⟩
  have distinct : Function.Injective t := by
    intro i j h; exact inj ((WeierstrassCurve.Affine.Point.some.inj h).1)
  have ht (i) : t i ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  have order : t 0 + t 1 + (t 0 + t 1) = 0 := by rw [add_add_add_comm, two, two, add_zero]
  rcases (ids _).1 order with h|⟨i, hi⟩
  · have same : t 0 = t 1 := add_right_cancel (h.trans (two 1).symm); exact (Fin.zero_ne_one
    (distinct same)).elim
  · fin_cases i
    · exact (ht 1 (add_left_cancel (hi.symm.trans (add_zero _).symm))).elim
    · exact (ht 0 (add_right_cancel (hi.symm.trans (zero_add _).symm))).elim
    · exact hi.symm

private lemma residue {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (r : Fin 3 → 𝓞 K) (ρ : Gal(K/ℚ) ≃* Equiv.Perm (Fin 3)) (act : ∀ σ i, r (ρ σ i) = σ • r i)
    (su : r 0 + r 1 + r 2 = 0) (pa : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = 1) (pr : r 0 * r 1
      * r 2 = -1)
    (disc : ((r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2)) ^ 2 = -31)
    (p : ℕ) [Fact p.Prime] (hp : p = 2 ∨ p = 3) (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver
      (span {(p : ℤ)})] :
    P.ramificationIdx ℤ = 1 ∧ ∃ σ : Gal(K/ℚ), IsArithFrobAt ℤ σ P ∧
      (∀ τ : Gal(K/ℚ), IsArithFrobAt ℤ τ P → τ = σ) ∧
      (steinTwoMatrix (ρ σ)).charpoly = if p = 2 then X ^ 2 + X + 1 else (X + 1) ^ 2 := by
  classical
  let I : Ideal ℤ := span {(p : ℤ)}
  have pmx : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let F := 𝓞 K ⧸ P; let w i := Ideal.Quotient.mk P (r i)
  have pm : (p : 𝓞 K) ∈ P := by
    simpa using (P.mem_of_liesOver I (p : ℤ)).mp (mem_span_singleton_self _)
  have ch : CharP F p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    rw [←map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]; exact pm)
  have d := congrArg (Ideal.Quotient.mk P) disc
  change _ at d; simp only [map_pow, map_mul, map_sub, map_neg, map_ofNat] at d
  have dn : (31:F) ≠ 0 := by
    intro h
    have dv := (CharP.cast_eq_zero_iff F p 31).mp h; rcases hp with rfl|rfl <;> norm_num at dv
  have neq : Function.Injective w := by
    intro i j h
    have D : ((w 0-w 1)*(w 0-w 2)*(w 1-w 2))^2= -31 := d
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; apply dn; simp_all)
  have ie : P.inertia Gal(K/ℚ) = ⊥ := by
    apply le_antisymm _ bot_le; intro σ h; change σ = 1; apply ρ.injective; apply Equiv.ext; intro i
    rw [map_one]
    change ρ σ i = i; apply neq; change Ideal.Quotient.mk P (r (ρ σ i)) = Ideal.Quotient.mk P (r i)
    rw [act, Ideal.Quotient.eq]; exact h (r i)
  have rank := Ideal.card_inertia_eq_ramificationIdxIn (G:=Gal(K/ℚ)) I P
  rw [ie, Subgroup.card_bot, Ideal.ramificationIdxIn_eq_ramificationIdx I P Gal(K/ℚ)] at rank
  have p0 : P ≠ ⊥ := by
    intro eq
    rw [eq, Ideal.mem_bot] at pm; exact (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero) pm
  have fin : Finite F := Ideal.finiteQuotientOfFreeOfNeBot P p0
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (R:=ℤ) (G:=Gal(K/ℚ)) (Q:=P)
  have card : Nat.card (ℤ ⧸ P.under ℤ) = p := by
    rw [←P.over_def I, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  have frob (i) : w (ρ σ i) = w i ^ p := by
    change Ideal.Quotient.mk P (r (ρ σ i)) = _
    rw [act]; have H := hσ.mk_apply (r i); rw [card] at H; exact H
  refine ⟨rank.symm, σ, hσ, ?_, ?_⟩
  · intro τ hτ; have h := hτ.mul_inv_mem_inertia hσ; rw [ie] at h; exact mul_inv_eq_one.mp h
  · have FF (x : F) : x ^ 3 + x + 1 = (x - w 0) * (x - w 1) * (x - w 2) := by
      have S := congrArg (Ideal.Quotient.mk P) su
      have A := congrArg (Ideal.Quotient.mk P) pa; have B := congrArg (Ideal.Quotient.mk P) pr
      simp only [map_add, map_mul, map_zero, map_one, map_neg] at S A B
      dsimp [w]; linear_combination x ^ 2 * S - x * A + B
    have RR (i) : w i ^ 3 + w i + 1 = 0 := by rw [FF]; fin_cases i <;> simp
    rcases hp with rfl|rfl
    · rw [ite_eq_left rfl]; apply char2; intro i hi
      have fix : (w i) ^ 2 = w i := (frob i).symm.trans (congrArg w hi)
      have v := RR i
      rcases eq_zero_or_one_of_sq_eq_self fix with e|e <;> rw [e] at v <;> norm_num at v
      exact (by decide : ¬2 ∣ 3) ((CharP.cast_eq_zero_iff F 2 3).mp v)
    · rw [ite_eq_right (by decide)]; apply char3
      have c3 : (3:F) = 0 := CharP.cast_eq_zero F 3
      have z : (1 - w 0) * (1 - w 1) * (1 - w 2) = 0 := by rw [←FF]; linear_combination c3
      have E : ∃ i, w i = 1 := by
        rcases mul_eq_zero.mp z with h|h
        · rcases mul_eq_zero.mp h with h|h
          · exact ⟨0, (sub_eq_zero.mp h).symm⟩
          · exact ⟨1, (sub_eq_zero.mp h).symm⟩
        · exact ⟨2, (sub_eq_zero.mp h).symm⟩
      obtain ⟨i, hi⟩ := E; refine ⟨i, neq (by rw [frob, hi, one_pow]), ?_⟩; intro j hj
      apply neq; rw [hi]; have e : w j ^ 3 = w j := (frob j).symm.trans (congrArg w hj)
      have h := RR j; rw [e] at h; linear_combination c3 * (w j) - h

private lemma inverseCoordinates {K : Type*} [Field K] [CharZero K] (x y : K)
    (hx : x ^ 3 + x + 1 = 0) (hy : y ^ 2 + x * y + x ^ 2 + 1 = 0) :
    coordA (x - 2 * y) = x ∧ coordB (x - 2 * y) = y ∧
    (x - 2 * y) ^ 6 + 14 * (x - 2 * y) ^ 4 - 20 * (x - 2 * y) ^ 3 + 49 * (x - 2 * y) ^ 2 - 140
      * (x - 2 * y) + 379 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp [coordA]; apply (div_eq_iff (by norm_num)).mpr; linear_combination (-4720 + -7056
    * y ^ 1 + -24255 * x ^ 1 + 3720 * x ^ 1 * y ^ 1 + -5220 * x ^ 2) * hx + (8724 + -3680
      * y ^ 1 + 7056 * y ^ 2 + -1920 * y ^ 3 + 5360 * x ^ 1 + -21168 * x ^ 1 * y ^ 1 + 6720
        * x ^ 1 * y ^ 2 + 24696 * x ^ 2 + -9600 * x ^ 2 * y ^ 1 + 5280 * x ^ 3) * hy
  · dsimp [coordB]; apply (div_eq_iff (by norm_num)).mpr; linear_combination (-4720 + -7056
    * y ^ 1 + -24255 * x ^ 1 + 3720 * x ^ 1 * y ^ 1 + -5220 * x ^ 2) * hx + (8724 + -3680
      * y ^ 1 + 7056 * y ^ 2 + -1920 * y ^ 3 + 5360 * x ^ 1 + -21168 * x ^ 1 * y ^ 1 + 6720
        * x ^ 1 * y ^ 2 + 24696 * x ^ 2 + -9600 * x ^ 2 * y ^ 1 + 5280 * x ^ 3) * hy
  · linear_combination (343 + 120 * y ^ 1 + -83 * x ^ 1 + 360 * x ^ 2 * y ^ 1 + 37 * x ^ 3)
    * hx + (36 + 160 * y ^ 1 + 160 * y ^ 2 + 64 * y ^ 4 + -400 * x ^ 1 + -352 * x ^ 1 * y ^ 1
      + -256 * x ^ 1 * y ^ 3 + 96 * x ^ 2 + 432 * x ^ 2 * y ^ 2 + -336 * x ^ 3 * y ^ 1 + -36
        * x ^ 4) * hy

/-- **A sextic two-division field and its Frobenius polynomials at two and three.**
Let $E:y^2=x^3+x+1$ and let $K$ be the splitting field of $x^3+x+1$, of degree $6$, generated by
$e_1-2e_2$ for two of its roots $e_1,e_2$. Over any extension of $K$ the nonzero $2$-torsion points
are $(e_i,0)$, with the third the sum of the first two. For Frobenius on this basis the
characteristic polynomials are $T^2+T+1$ at two and $(T+1)^2$ at three. Both primes are unramified
in the two-division field.

Source: William Stein, *Algebraic Number Theory, a Computational Approach* (November 14, 2012),
§10.2, p. 116, <https://wstein.org/books/ant/ant.pdf#page=116>. The Galois action and Frobenius
computations are posed as an exercise in Exercise 44(a–f), p. 208. The inverse expression
for the generator and the proof are derived here. -/
public theorem sextic_two_division_field_and_frobenius {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (r : Fin 3 → 𝓞 K) (su : r 0 + r 1 + r 2 = 0)
    (pa : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = 1) (pr : r 0 * r 1 * r 2 = -1)
    (gen : Algebra.adjoin ℚ (Set.range (fun i ↦ (r i : K))) = ⊤) :
    let b : K := r 0 - 2 * (r 1:K)
    minpoly ℚ b = X ^ 6 + 14 * X ^ 4 - 20 * X ^ 3 + 49 * X ^ 2 - 140 * X + 379 ∧
      Algebra.adjoin ℚ {b} = ⊤ ∧
    (r 0:K) = (60 * b ^ 5 + 441 * b ^ 4 + 700 * b ^ 3 + 3945 * b ^ 2 + 5368 * b + 4004) / 28983 ∧
    (r 1:K) = (60 * b ^ 5 + 441 * b ^ 4 + 700 * b ^ 3 + 3945 * b ^ 2 - 23615 * b + 4004) / 57966 ∧
    (∀ (F : Type*) [Field F] [Algebra K F] [DecidableEq F], ∃ t : Fin 3 →
      (steinTwoCurve F).toAffine.Point,
      (∀ i, ∃ h, t i=.some (algebraMap K F (r i : K)) 0 h) ∧ t 0 + t 1 = t 2 ∧
      ∀ P, P + P = 0 ↔ P = 0 ∨ ∃ i, t i = P) ∧
    ∃ ρ : Gal(K/ℚ) ≃* Equiv.Perm (Fin 3), (∀ σ i, r (ρ σ i) = σ • r i) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), M.det = 1 ↔ ∃ σ, steinTwoMatrix (ρ σ) = M) ∧
      ∀ p ∈ ({2, 3}:Finset ℕ), ∀ P : (span {(p : ℤ)}).primesOver (𝓞 K),
        P.val.ramificationIdx ℤ = 1 ∧ ∃ σ : Gal(K/ℚ), IsArithFrobAt ℤ σ P.val ∧
          (∀ τ : Gal(K/ℚ), IsArithFrobAt ℤ τ P.val → τ = σ) ∧
          (steinTwoMatrix (ρ σ)).charpoly = if p = 2 then X ^ 2 + X + 1 else (X + 1) ^ 2 := by
  classical
  intro b; let x : K := r 0; let y : K := r 1; let z : K := r 2
  have S : x + y + z = 0 := congrArg Subtype.val su
  have A : x * y + x * z + y * z = 1 := congrArg Subtype.val pa
  have B : x * y * z = -1 := congrArg Subtype.val pr
  have eq (u : K) : u ^ 3 + u + 1 = (u - x) * (u - y) * (u - z) := by
    linear_combination u ^ 2 * S - u * A + B
  have hx : x ^ 3 + x + 1 = 0 := by rw [eq]; ring
  have hy : y ^ 2 + x * y + x ^ 2 + 1 = 0 := by linear_combination (x + y) * S - A
  have eqs := inverseCoordinates x y hx hy
  have D : ((r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2)) ^ 2 = -31 := by
    calc _ = (r 0 + r 1 + r 2) ^ 2 * (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ^ 2 -
               4 * (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ^ 3 - 4 * (r 0 + r 1 + r 2) ^ 3 * (r 0
                 * r 1 * r 2)-
               27 * (r 0 * r 1 * r 2) ^ 2 + 18 * (r 0 + r 1 + r 2) * (r 0 * r 1 + r 2 * r 0
                 + r 1 * r 2) * (r 0 * r 1 * r 2) := by ring
         _ = _ := by rw [mul_comm (r 2) (r 0), su, pa, pr]; norm_num
  have ad : Algebra.adjoin ℚ {b} = ⊤ := by
    rw [←top_le_iff, ←gen]; apply Algebra.adjoin_le; rintro _ ⟨i, rfl⟩
    let C := Algebra.adjoin ℚ {b}; have bc : b ∈ C := Algebra.self_mem_adjoin_singleton _ _
    have ax : coordA b ∈ C := by
      let t : C := ⟨b, bc⟩
      let a := (60 * t ^ 5 + 441 * t ^ 4 + 700 * t ^ 3 + 3945 * t ^ 2 + 5368 * t + 4004) *
        algebraMap ℚ C ((28983 : ℚ)⁻¹)
      have E : (a:K) = coordA b := by change C.val a = _; simp [a, t, coordA, div_eq_mul_inv]; rfl
      exact E ▸ a.2
    have ay : coordB b ∈ C := by
      let t : C := ⟨b, bc⟩
      let a := (60 * t ^ 5 + 441 * t ^ 4 + 700 * t ^ 3 + 3945 * t ^ 2 - 23615 * t + 4004) *
        algebraMap ℚ C ((57966 : ℚ)⁻¹)
      have E : (a:K) = coordB b := by change C.val a = _; simp [a, t, coordB, div_eq_mul_inv]; rfl
      exact E ▸ a.2
    have xx : x ∈ C := eqs.1 ▸ ax
    have yy : y ∈ C := eqs.2.1 ▸ ay
    fin_cases i
    · exact xx
    · exact yy
    · change z ∈ C; rw [show z = -(x+y) by linear_combination S]; exact C.neg_mem (C.add_mem xx yy)
  obtain ⟨ρ, act⟩ := two_action r su pa pr gen
  have rank : finrank ℚ K = 6 := by
    rw [←IsGalois.card_aut_eq_finrank, Nat.card_congr ρ.toEquiv, Nat.card_eq_fintype_card]; decide
  let g : ℚ[X] := X ^ 6 + 14 * X ^ 4 - 20 * X ^ 3 + 49 * X ^ 2 - 140 * X + 379
  have zero : aeval b g = 0 := by
    dsimp [g]; simp only [map_add, map_mul, map_pow, map_sub, aeval_X, map_ofNat]; exact eqs.2.2
  have dg : g.natDegree = 6 := by dsimp [g]; compute_degree!
  have hint := Algebra.IsIntegral.isIntegral (R:=ℚ) b
  let pb := PowerBasis.ofAdjoinEqTop hint ad
  have dm : (minpoly ℚ b).natDegree = 6 := by
    change (minpoly ℚ pb.gen).natDegree = _
    rw [pb.natDegree_minpoly, ←Fintype.card_fin pb.dim, ←finrank_eq_card_basis pb.basis, rank]
  have mon : g.Monic := by dsimp [g]; monicity!
  have he := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) mon
    (minpoly.dvd ℚ b zero) (dg.trans dm.symm).le
  refine ⟨he.symm, ad, eqs.1.symm, eqs.2.1.symm, ?_, ρ, act, ?_, ?_⟩
  · intro F inst alg dec; let v i := algebraMap K F (r i : K)
    have charF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    have DK : ((x - y) * (x - z) * (y - z)) ^ 2 = -(31:K) := by
      simpa only [map_pow, map_mul, map_sub, map_neg, map_ofNat] using congrArg (algebraMap
        (𝓞 K) K) D
    have d := congrArg (algebraMap K F) DK
    have diff : ((v 0 - v 1) * (v 0 - v 2) * (v 1 - v 2)) ^ 2 = -31 := by
      simpa only [map_pow, map_mul, map_sub, map_neg, map_ofNat] using d
    have nz : (v 0 - v 1) * (v 0 - v 2) * (v 1 - v 2) ≠ 0 := by
      intro h; rw [h] at diff; norm_num at diff
    have inj : Function.Injective v := by
      intro i j e; fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; apply nz; simp_all)
    apply torsion v inj; intro u
    have s := congrArg (algebraMap K F) S
    have a := congrArg (algebraMap K F) A; have b' := congrArg (algebraMap K F) B
    simp only [map_add, map_mul, map_zero, map_one, map_neg] at s a b'
    dsimp [v]; linear_combination u ^ 2 * s - u * a + b'
  · intro M; rw [matrixFull]; exact ⟨fun ⟨τ, h⟩ ↦ ⟨ρ.symm τ, by simpa using h⟩, fun ⟨σ, h⟩ ↦
    ⟨ρ σ, h⟩⟩
  · intro p hp V; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    have prime : Fact p.Prime := ⟨by rcases hp with rfl|rfl <;> decide⟩
    have prV := V.2.1; have lie := V.2.2
    exact residue r ρ act su pa pr D p hp V.val

end
end MetaMathlibExt
