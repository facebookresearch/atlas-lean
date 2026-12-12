/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Algebra.CharP.Quotient
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Trace.Basic
import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.Tactic

/-! # The consecutive quartics with a power of six -/

namespace MetaMathlibExt
namespace ConsecutiveQuartics
open Polynomial QuadraticAlgebra Module
noncomputable section
-- The odd exponents of six modulo 31 give a nonsquare obstruction.
private lemma nonsquare (n : ℕ) (N : 0 < n) : ¬IsSquare ((9 : ℚ) + 16 * 6 ^ n) := by
  have eq : (9 : ℚ) + 16 * 6 ^ n = ((9 + 16 * 6 ^ n : ℕ) : ℚ) := by push_cast; rfl
  rw [eq, Rat.isSquare_natCast_iff]; rintro ⟨z, Z⟩
  rcases Nat.even_or_odd n with ⟨k, h⟩ | ⟨k, h⟩
  · subst n; let a := 4 * 6 ^ k;
    have A : 9 + 16 * 6 ^ (k + k) = a * a + 9 := by dsimp [a]; rw [pow_add]; ring
    rw [A] at Z; have P : 6 ≤ 6 ^ k := by exact Nat.le_self_pow (by omega) 6
    have L : a < z := by nlinarith [Nat.zero_le a, Nat.zero_le z]
    have U : z < a + 1 := by
      by_contra! H
      have B : 24 ≤ a := by dsimp [a]; omega
      nlinarith [Nat.mul_self_le_mul_self H]
    omega
  · have p6 : (6 : ZMod 31) ^ 6 = 1 := by decide
    have W : (9 : ZMod 31) + 16 * 6 ^ n = (z : ZMod 31) * z := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        congrArg (fun x : ℕ ↦ (x : ZMod 31)) Z
    have e : (6 : ZMod 31) ^ n = 6 ^ (n % 6) := by
      conv_lhs => rw [← Nat.mod_add_div n 6, pow_add, pow_mul, p6, one_pow, mul_one]
    rw [e] at W
    have chk : ∀ i : Fin 6, i.val % 2 = 1 → ∀ x : ZMod 31, 9 + 16 * 6 ^ i.val ≠ x * x := by
      decide +kernel
    exact chk ⟨n % 6, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) (z : ZMod 31) W

private abbrev c (n : ℕ) : ℚ :=
  6 ^ (n + 1)

private abbrev d (n : ℕ) : ℚ :=
  1 - c n

private abbrev F (n : ℕ) :=
  QuadraticAlgebra ℚ (d n) 0

private lemma negD (n : ℕ) : d n < 0 := by
  dsimp [d, c];
  have h : 1 < (6 : ℚ) ^ (n + 1) := one_lt_pow₀ (by norm_num) (by omega); linarith

private instance nq (n : ℕ) : Fact (¬IsSquare (d n)) :=
  ⟨by rintro ⟨x, X⟩; nlinarith [negD n, sq_nonneg x]⟩

private abbrev w (n : ℕ) : F n :=
  omega

private abbrev A (n : ℕ) : F n :=
  5 + 4 * w n

private abbrev B (n : ℕ) : F n :=
  5 - 4 * w n

private abbrev D (n : ℕ) : ℚ :=
  9 + 16 * c n

private lemma prodAB (n : ℕ) : A n * B n = algebraMap ℚ (F n) (D n) := by
  apply QuadraticAlgebra.ext
  · change
      (5 + 4 * (w n)).re * (5 - 4 * (w n)).re +
          d n * (5 + 4 * (w n)).im * (5 - 4 * (w n)).im =
        D n;
    simp [w, D, d, c, re_mul, im_mul]; ring
  · change (A n * B n).im = 0; simp [A, B, w, im_mul]; ring

private lemma normA (n : ℕ) :
    QuadraticAlgebra.norm (A n) = D n ∧ QuadraticAlgebra.norm (B n) = D n := by
  constructor <;> simp [A, B, d, D, c, w, QuadraticAlgebra.norm_def, re_mul, im_mul] <;> ring

private lemma notD (n : ℕ) : ¬IsSquare (D n) :=
  nonsquare (n + 1) (by omega)

private instance nA (n : ℕ) : Fact (¬IsSquare (A n)) :=
  ⟨fun h ↦ notD n ((normA n).1 ▸ h.map QuadraticAlgebra.norm)⟩

private lemma nB (n : ℕ) : ¬IsSquare (B n) := fun h ↦
  notD n ((normA n).2 ▸ h.map QuadraticAlgebra.norm)

private lemma notProd (n : ℕ) : ¬IsSquare (A n * B n) := by
  rw [prodAB]; rintro ⟨x, X⟩; have hr := congrArg QuadraticAlgebra.re X;
  have hi := congrArg QuadraticAlgebra.im X
  change D n = x.re * x.re + d n * x.im * x.im at hr;
  change 0 = x.re * x.im + x.im * x.re + 0 * x.im * x.im at hi
  have z : x.re * x.im = 0 := by linarith
  rcases mul_eq_zero.mp z with h | h
  · rw [h] at hr; have H : D n > 0 := by dsimp [D, c]; positivity
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (negD n).le (sq_nonneg x.im)]
  · exact notD n ⟨x.re, by simpa [h] using hr⟩

private abbrev R (n : ℕ) :=
  QuadraticAlgebra (F n) (A n) 0

private abbrev b (n : ℕ) : R n :=
  algebraMap (F n) _ (B n)

private instance nb (n : ℕ) : Fact (¬IsSquare (b n)) :=
  ⟨by
    rintro ⟨x, X⟩; have hr := congrArg QuadraticAlgebra.re X;
    have hi := congrArg QuadraticAlgebra.im X
    change B n = x.re * x.re + A n * x.im * x.im at hr;
    change 0 = x.re * x.im + x.im * x.re + 0 * x.im * x.im at hi
    have z : x.re * x.im = 0 := by linear_combination -hi / 2
    rcases mul_eq_zero.mp z with h | h
    · apply notProd n; refine ⟨A n * x.im, ?_⟩; rw [hr, h]; ring
    · exact nB n ⟨x.re, by simpa [h] using hr⟩⟩

private abbrev L (n : ℕ) :=
  QuadraticAlgebra (R n) (b n) 0

private abbrev f (n : ℕ) : ℚ[X] :=
  X * (X - 1) * (X - 2) * (X - 3) + C (c n)

private lemma omega_sq {k : Type*} [CommRing k] (d : k) :
    (omega : QuadraticAlgebra k d 0) ^ 2 = algebraMap k _ d := by
  rw [pow_two, omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]

private lemma fullQuad {T E : Type*} [Field T] [Field E] [Algebra ℚ E] {g : T}
    (φ : QuadraticAlgebra T g 0 →+* E) (S : Subalgebra ℚ E)
    (h : ∀ x : T, φ (algebraMap T _ x) ∈ S) (w : φ omega ∈ S) (z : QuadraticAlgebra T g 0) :
    φ z ∈ S := by
  rw [← re_smul_add_im_smul z];
  simp only [Algebra.smul_def, mul_one, map_add, map_mul];
  exact S.add_mem (h _) (S.mul_mem (h _) w)

private abbrev p (n : ℕ) : R n :=
  (3 + (omega : R n)) / 2

private abbrev U (n : ℕ) : L n :=
  algebraMap (R n) _ omega

private abbrev V (n : ℕ) : L n :=
  omega

private abbrev W (n : ℕ) : L n :=
  (algebraMap (R n) _) (algebraMap (F n) _ (w n))

private lemma w_rel (n : ℕ) : (W n) ^ 2 = (algebraMap ℚ (L n)) (d n) := by
  rw [W, ← map_pow, ← map_pow, omega_sq]; rfl

private lemma u_rel (n : ℕ) : (U n) ^ 2 = 5 + 4 * W n := by
  rw [U, ← map_pow, omega_sq];
  simp [A, W, map_ofNat]

private lemma v_rel (n : ℕ) : (V n) ^ 2 = 5 - 4 * W n := by
  rw [V, omega_sq];
  simp [b, B, W, map_ofNat]

private lemma rank4 (n : ℕ) : finrank ℚ (R n) = 4 := by
  rw [← finrank_mul_finrank ℚ (F n) (R n), QuadraticAlgebra.finrank_eq_two,
    QuadraticAlgebra.finrank_eq_two]

private lemma rank8 (n : ℕ) : finrank ℚ (L n) = 8 := by
  rw [← finrank_mul_finrank ℚ (R n) (L n), rank4, QuadraticAlgebra.finrank_eq_two]

private lemma topR (n : ℕ) : Algebra.adjoin ℚ {p n} = ⊤ := by
  let S := Algebra.adjoin ℚ {p n};
  have P : p n ∈ S := Algebra.self_mem_adjoin_singleton ℚ (p n)
  have root : (omega : R n) ∈ S := by
    rw [show (omega : R n) = 2 * p n - 3 by dsimp [p]; ring];
    exact S.sub_mem (S.mul_mem (S.natCast_mem _) P) (S.natCast_mem _)
  have E : (omega : R n) ^ 2 = 5 + 4 * algebraMap (F n) (R n) (w n) := by
    rw [omega_sq];
    simp [A, map_ofNat]
  have base : algebraMap (F n) (R n) (w n) ∈ S := by
    have q : algebraMap (F n) (R n) (w n) = ((1 / 4 : ℚ) : R n) * ((omega : R n) ^ 2 - 5) :=
      by push_cast; linear_combination -E / 4
    rw [q];
    exact S.mul_mem (S.algebraMap_mem _) (S.sub_mem (S.pow_mem root _) (S.natCast_mem _))
  apply Algebra.eq_top_iff.mpr; intro z
  exact
    fullQuad (RingHom.id (R n)) S
      (fun x ↦ fullQuad (algebraMap (F n) (R n)) S (fun q ↦ S.algebraMap_mem q) base x) root z

private lemma quartIdentity {T : Type*} [CommRing T] (x k : T) :
    16 * (x * (x - 1) * (x - 2) * (x - 3) + k) = ((2 * x - 3) ^ 2 - 5) ^ 2 - 16 * (1 - k) :=
  by ring

private lemma rootQuad {T : Type*} [Field T] [CharZero T] (x z k : T)
    (h : (2 * x - 3) ^ 2 = 5 + 4 * z) (H : z ^ 2 = 1 - k) :
    x * (x - 1) * (x - 2) * (x - 3) + k = 0 := by
  linear_combination (quartIdentity x k + (((2 * x - 3) ^ 2 - 5) + 4 * z) * h + 16 * H) / 16

private lemma evalP (n : ℕ) : aeval (p n) (f n) = 0 := by
  simp only [f, map_add, map_sub, map_mul, map_ofNat, map_one, aeval_X, aeval_C]
  let z := algebraMap (F n) (R n) (w n)
  have hr : (omega : R n) ^ 2 = 5 + 4 * z := by rw [omega_sq]; simp [A, z, map_ofNat]
  apply rootQuad _ z _
  · rw [show 2 * p n - 3 = (omega : R n) by dsimp [p]; ring]; exact hr
  · dsimp [z]; rw [← map_pow, omega_sq]; simp [d, c, map_ofNat]

private lemma mon (n : ℕ) : (f n).Monic := by dsimp [f]; monicity!

private lemma deg (n : ℕ) : (f n).natDegree = 4 := by dsimp [f]; compute_degree!

private lemma minimal (n : ℕ) : minpoly ℚ (p n) = f n := by
  have dim : FiniteDimensional ℚ (R n) := Module.Finite.trans (F n) (R n)
  have h := IsIntegral.of_finite ℚ (p n)
  have eq : IntermediateField.adjoin ℚ {p n} = ⊤ := by
    apply SetLike.coe_injective;
    change ((IntermediateField.adjoin ℚ {p n}).toSubalgebra : Set (R n)) = _;
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h.isAlgebraic, topR]; rfl
  have d := IntermediateField.adjoin.finrank h; rw [eq] at d
  have e : finrank ℚ (↥(⊤ : IntermediateField ℚ (R n))) = 4 :=
    IntermediateField.topEquiv.toLinearEquiv.finrank_eq.trans (rank4 n)
  exact
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic h) (mon n)
        (minpoly.dvd ℚ _ (evalP n)) (by rw [deg, ← d, e])).symm

private def roots (n : ℕ) : Fin 4 → L n :=
  ![(3 + U n) / 2, (3 - U n) / 2, (3 + V n) / 2, (3 - V n) / 2]

private lemma rootvals (n : ℕ) (i : Fin 4) : aeval (roots n i) (f n) = 0 := by
  have h := w_rel n; change (W n) ^ 2 = algebraMap ℚ (L n) (1 - c n) at h;
  rw [map_sub, map_one] at h
  have h' : (-W n) ^ 2 = 1 - algebraMap ℚ _ (c n) := by simpa only [neg_sq] using h
  simp only [f, map_add, map_sub, map_mul, map_ofNat, map_one, aeval_X, aeval_C]
  fin_cases i
  · apply rootQuad _ (W n) _ _ h; dsimp [roots]; linear_combination u_rel n
  · apply rootQuad _ (W n) _ _ h; dsimp [roots]; linear_combination u_rel n
  · apply rootQuad _ (-W n) _ _ h'; dsimp [roots]; linear_combination v_rel n
  · apply rootQuad _ (-W n) _ _ h'; dsimp [roots]; linear_combination v_rel n

private lemma U0 (n : ℕ) : U n ≠ 0 := by
  intro h; apply (zero_ne_one : (0 : F n) ≠ 1);
  have t :=
    congrArg (fun x : R n ↦ x.im)
      ((algebraMap (R n) (L n)).injective (h.trans (map_zero _).symm));
  exact t.symm

private lemma rootinj (n : ℕ) : Function.Injective (roots n) := by
  have V0 : V n ≠ 0 := fun h ↦ (one_ne_zero : (1 : R n) ≠ 0) (congrArg QuadraticAlgebra.im h)
  have ne : U n ≠ V n := fun h ↦
    (zero_ne_one : (0 : R n) ≠ 1) (congrArg QuadraticAlgebra.im h)
  have neg : U n ≠ -V n := fun h ↦
    (by norm_num : (0 : R n) ≠ -1) (congrArg QuadraticAlgebra.im h)
  intro i j H;
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exfalso; dsimp [roots] at H;
      first
      | apply U0 n; linear_combination H
      | apply V0; linear_combination H
      | apply ne; linear_combination 2 * H
      | apply neg; linear_combination 2 * H
      | apply ne; linear_combination -2 * H
      | apply neg; linear_combination -2 * H
      | apply U0 n; linear_combination -H
      | apply V0; linear_combination -H

private lemma irr (n : ℕ) : Irreducible (f n) := by
  rw [← minimal]; apply minpoly.irreducible;
  exact ⟨_, mon n, evalP n⟩

private def rt {T : Type*} [Field T] [Algebra ℚ T] (n : ℕ) (r : Fin 4 → T)
    (h : ∀ i, aeval (r i) (f n) = 0) (i : Fin 4) : (f n).rootSet T :=
  ⟨r i, Polynomial.mem_rootSet.mpr ⟨(mon n).ne_zero, h i⟩⟩

private lemma splitAt {T : Type*} [Field T] [Algebra ℚ T] (n : ℕ) (r : Fin 4 → T)
    (I : Function.Injective r) (h : ∀ i, aeval (r i) (f n) = 0) :
    ((f n).map (algebraMap ℚ T)).Splits := by
  classical
  let q := (f n).map (algebraMap ℚ T)
  have inj : Function.Injective (rt n r h) := fun _ _ H ↦ I (congrArg Subtype.val H)
  have l := Fintype.card_le_of_injective _ inj
  change Fintype.card (Fin 4) ≤ Fintype.card ↥(q.roots.toFinset) at l
  rw [Fintype.card_fin, Fintype.card_coe] at l
  apply splits_iff_card_roots.mpr; apply le_antisymm q.card_roots';
  rw [(mon n).natDegree_map, deg]; exact l.trans q.roots.toFinset_card_le

private instance splitting (n : ℕ) : IsSplittingField ℚ (L n) (f n)
    where
  splits' := splitAt n _ (rootinj n) (rootvals n)
  adjoin_rootSet' := by
    let S := Algebra.adjoin ℚ ((f n).rootSet (L n) : Set (L n))
    have mem (i : Fin 4) : roots n i ∈ S := Algebra.subset_adjoin (rt n _ (rootvals n) i).2
    have u : U n ∈ S := by
      rw [show U n = 2 * roots n 0 - 3 by dsimp [roots]; ring];
      exact S.sub_mem (S.mul_mem (S.natCast_mem _) (mem 0)) (S.natCast_mem _)
    have v : V n ∈ S := by
      rw [show V n = 2 * roots n 2 - 3 by dsimp [roots]; ring];
      exact S.sub_mem (S.mul_mem (S.natCast_mem _) (mem 2)) (S.natCast_mem _)
    have w : W n ∈ S := by
      rw [show W n = ((1 / 4 : ℚ) : L n) * (U n ^ 2 - 5) by
          push_cast;
          linear_combination -u_rel n / 4];
      exact S.mul_mem (S.algebraMap_mem _) (S.sub_mem (S.pow_mem u _) (S.natCast_mem _))
    apply Algebra.eq_top_iff.mpr; intro z; let φ := algebraMap (R n) (L n);
    let ψ := φ.comp (algebraMap (F n) (R n));
    exact
      fullQuad (RingHom.id (L n)) S
        (fun x ↦ fullQuad φ S (fun y ↦ fullQuad ψ S (fun q ↦ S.algebraMap_mem q) w y) u x) v z

private lemma rankSF (n : ℕ) : finrank ℚ (f n).SplittingField = 8 :=
  (IsSplittingField.algEquiv (L n) (f n)).symm.toLinearEquiv.finrank_eq.trans (rank8 n)

private abbrev Z :=
  ZMod 4

private abbrev G :=
  DihedralGroup 4

private def action : G → Z → Z
  | .r k, x => x + k
  | .sr k, x => -(x + k)

private def perm (g : G) : Equiv.Perm Z
    where
  toFun := action g
  invFun := action g⁻¹
  left_inv := by revert g; decide +kernel
  right_inv := by revert g; decide +kernel

private def drep : G →* Equiv.Perm Z where
  toFun := perm
  map_one' := by ext x; exact (by decide +kernel : ∀ i : Z, action 1 i = i) x
  map_mul' := by
    intro a b; ext x;
    exact
      (by decide +kernel : ∀ a b : G, ∀ i : Z, action (a * b) i = action a (action b i)) a b x

private lemma dinj : Function.Injective drep := by
  intro a b e;
  exact
    (by decide +kernel : ∀ a b : G, (∀ i : Z, action a i = action b i) → a = b) a b
      (Equiv.congr_fun e)

private lemma inRange (π : Equiv.Perm Z) (H : ∀ i : Z, π (i + 2) = π i + 2) :
    π ∈ drep.range := by
  have check :
    ∀ m : Z → Z,
      Function.Injective m → (∀ i, m (i + 2) = m i + 2) → ∃ g : G, ∀ i, m i = action g i :=
    by unfold Function.Injective; decide +kernel
  obtain ⟨g, G⟩ := check π π.injective H; exact ⟨g, Equiv.ext fun i ↦ (G i).symm⟩

private def idx (i : Z) : Fin 4 :=
  ![0, 2, 1, 3] i

private def flip (j : Fin 4) : Fin 4 :=
  ![1, 0, 3, 2] j

private lemma flipVal (n : ℕ) (j : Fin 4) : roots n (flip j) = 3 - roots n j := by
  fin_cases j <;> dsimp [flip, roots] <;> ring

private lemma idxOpp (i : Z) : idx (i + 2) = flip (idx i) :=
  (by decide +kernel : ∀ j : Z, idx (j + 2) = flip (idx j)) i

private lemma lab (n : ℕ) :
    ∃ e : Z ≃ (f n).rootSet (f n).SplittingField, ∀ i : Z, (e (i + 2)).val = 3 - (e i).val := by
  classical
  let E := IsSplittingField.algEquiv (L n) (f n)
  let r : Z → (f n).rootSet (f n).SplittingField := fun i ↦
    ⟨E (roots n (idx i)),
      Polynomial.rootSet_mapsTo E.toAlgHom (rt n _ (rootvals n) (idx i)).2⟩
  have inj : Function.Injective r := fun _ _ H ↦
    (by decide +kernel : Function.Injective idx)
      (rootinj n (E.injective (congrArg Subtype.val H)))
  have card : Fintype.card Z = Fintype.card ((f n).rootSet (f n).SplittingField) := by
    rw [Polynomial.card_rootSet_eq_natDegree (irr n).separable (SplittingField.splits _),
      deg];
    rfl
  let e := Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨inj, card⟩);
  use e; intro i; change E (roots n (idx (i + 2))) = 3 - E (roots n (idx i));
  rw [← map_ofNat E 3, ← map_sub]; rw [idxOpp, flipVal]

private lemma group (n : ℕ) : Nonempty ((f n).Gal ≃* DihedralGroup 4) := by
  classical
  obtain ⟨e, E⟩ := lab n
  let q : (f n).Gal →* Equiv.Perm Z :=
    e.symm.permCongrHom.toMonoidHom.comp
      (MulAction.toPermHom (f n).Gal ((f n).rootSet (f n).SplittingField))
  have law (σ : (f n).Gal) (i : Z) : (e (q σ i)).val = σ (e i).val := by
    change (e (e.symm _)).val = _; rw [e.apply_symm_apply]; rfl
  have qr (σ : (f n).Gal) : q σ ∈ drep.range := by
    apply inRange; intro i; apply e.injective;
    apply Subtype.ext; rw [law, E, E, law, map_sub, map_ofNat]
  have inj : Function.Injective q := by
    intro x y H; apply Polynomial.Gal.ext; intro v hv;
    obtain ⟨i, I⟩ := e.surjective ⟨v, hv⟩; have h := congrArg Subtype.val I;
    change (e i).val = v at h; rw [← h, ← law, ← law, H]
  let z := q.codRestrict drep.range qr; let d := MonoidHom.ofInjective dinj
  have J : Function.Injective z := fun x y h ↦ inj (congrArg Subtype.val h)
  have card : Nat.card (f n).Gal = 8 :=
    (Polynomial.Gal.card_of_separable (irr n).separable).trans (rankSF n)
  have equal : Fintype.card (f n).Gal = Fintype.card drep.range := by
    rw [← Nat.card_eq_fintype_card, card, ← Fintype.card_congr d.toEquiv]; decide
  exact
    ⟨(MulEquiv.ofBijective z
            ((Fintype.bijective_iff_injective_and_card z).mpr ⟨J, equal⟩)).trans
        d.symm⟩

end
end ConsecutiveQuartics
open ConsecutiveQuartics Polynomial

/-- **The dihedral normal closures of the consecutive quartics.**

For every positive $n$, the polynomial $X(X-1)(X-2)(X-3)+6^n$ is irreducible over the
rationals. Its splitting field has degree eight, and the Galois group is the dihedral group
of the square. The involution $x\mapsto 3-x$ pairs opposite roots.

Source: Keith Conrad, [Dedekind’s Index Theorem](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekind-index-thm.pdf#page=14),
Example 5.10, introduces the family and discusses irreducibility for small exponents.
Irreducibility for all positive exponents and the dihedral group follow from two quadratic
radicals over $\mathbb Q(\sqrt{1-6^n})$. -/
public theorem consecutive_quartic_dihedral_normal_closure (n : ℕ) (hn : 0 < n) :
    let q : ℚ[X] := X * (X - 1) * (X - 2) * (X - 3) + C (6 ^ n)
    Irreducible q ∧
      Module.finrank ℚ q.SplittingField = 8 ∧ Nonempty (q.Gal ≃* DihedralGroup 4) :=
  by obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; exact ⟨irr m, rankSF m, group m⟩

end MetaMathlibExt
namespace MetaMathlibExt
namespace QuarticResidues
open Polynomial Finset Module Ideal
noncomputable section
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
private lemma evalMap {B T : Type*} [CommRing B] [CommRing T] (q : B →+* T) (x : B)
    (H : ℤ[X]) : q (aeval x H) = aeval (q x) H :=
  (Polynomial.aeval_algHom_apply q.toIntAlgHom x H).symm

private lemma firstLayer (P : Ideal R) [P.IsMaximal] (nz : P ≠ ⊥) {u : R} (hu : u ∈ P)
    (no : u ∉ P ^ 2) : P = Ideal.span { u } ⊔ P ^ 2 := by
  symm; apply Ideal.eq_prime_pow_of_succ_lt_of_le (i := 1) nz _ _ |>.trans (pow_one _)
  · apply lt_of_le_of_ne le_sup_right; intro E; apply no; rw [E];
    exact
      (show Ideal.span { u } ≤ Ideal.span { u } ⊔ P ^ 2 from le_sup_left)
        (Ideal.mem_span_singleton_self _)
  · rw [pow_one]; apply sup_le ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hu)));
    exact Ideal.pow_le_self (by decide)

private lemma approx (P : Ideal R) [P.IsMaximal] (nz : P ≠ ⊥) (x : R) (H : ℤ[X])
    (t : aeval x H ∈ P) (n : aeval x H ∉ P ^ 2)
    (base : ∀ r : R, ∃ F : ℤ[X], r - aeval x F ∈ P) (d : ℕ) :
    ∀ r : R, ∃ F : ℤ[X], r - aeval x F ∈ P ^ d := by
  let u := aeval x H; have e := firstLayer P nz t n
  induction d with
  | zero => intro r; exact ⟨0, by simp⟩
  | succ d ih =>
    intro r; obtain ⟨f, z⟩ := base r
    have en : P ≤ Ideal.span { u } ⊔ P ^ (d + 1) := by
      clear ih
      induction d with
      | zero => simp
      | succ l hi =>
        calc
          P = Ideal.span { u } ⊔ P * P := by simpa [pow_two] using e
          _ ≤ Ideal.span { u } ⊔ P * (Ideal.span { u } ⊔ P ^ (l + 1)) :=
            sup_le_sup_left (mul_le_mul_right hi P) _
          _ ≤ _ := by
            rw [Ideal.mul_sup, ← sup_assoc, ← pow_succ'];
            exact sup_le_sup (sup_le le_rfl Ideal.mul_le_right) le_rfl
    obtain ⟨a, ha, b, hb, E⟩ := Submodule.mem_sup.mp (en z);
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨g, G⟩ := ih q; refine ⟨f + H * g, ?_⟩; rw [map_add, map_mul];
    change r - (aeval x f + u * aeval x g) ∈ P ^ (d + 1)
    rw [show r - (aeval x f + u * aeval x g) = b + u * (q - aeval x g) by
        linear_combination -E];
    apply (P ^ (d + 1)).add_mem hb; rw [pow_succ']; exact Ideal.mul_mem_mul t G

private lemma uniform (P : Ideal R) [P.IsMaximal] (nz : P ≠ ⊥) (x : R) (h : ℤ[X])
    (z : aeval x h ∈ P) (der : aeval x h.derivative ∉ P) :
    ∃ y : R, y - x ∈ P ∧ aeval y h ∈ P ∧ aeval y h ∉ P ^ 2 := by
  classical
  by_cases ok : aeval x h ∈ P ^ 2
  case neg => exact ⟨x, by simp, z, ok⟩
  obtain ⟨v, hv, nv⟩ :=
    P.exists_mem_pow_notMem_pow_succ nz (Ideal.IsMaximal.ne_top inferInstance) 1;
  rw [pow_one] at hv
  let q := Ideal.Quotient.mk (P ^ 2);
  have dq : IsUnit (q (aeval x h.derivative)) :=
    (Ideal.Quotient.isUnit_mk_pow_iff_notMem P (by decide : 2 ≠ 0)).mpr der
  have eq : q (aeval (x + v) h) = q (aeval x h.derivative) * q v := by
    rw [evalMap, map_add, Polynomial.aeval_add_of_sq_eq_zero, ← evalMap, ← evalMap,
      Ideal.Quotient.eq_zero_iff_mem.mpr ok, zero_add];
    rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hv 2)
  refine ⟨x + v, by simpa, ?_, ?_⟩
  · apply Ideal.Quotient.eq_zero_iff_mem.mp;
    rw [evalMap, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hv, add_zero, ← evalMap];
    exact Ideal.Quotient.eq_zero_iff_mem.mpr z
  · intro bad;
    exact
      nv
        (Ideal.Quotient.eq_zero_iff_mem.mp
          (dq.mul_right_eq_zero.mp (eq.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr bad))))

private lemma generator {p : ℕ} [Fact p.Prime] (E : Type*) [Field E] [Finite E]
    [Algebra (ZMod p) E] (u : ZMod p) (hp : finrank (ZMod p) E < p) :
    ∃ x : E,
      Function.Surjective (aeval x : Polynomial (ZMod p) →ₐ[ZMod p] E) ∧
        (minpoly (ZMod p) x).nextCoeff = u := by
  let k := ZMod p; let _ := Module.Finite.of_finite (R := k) (M := E)
  obtain ⟨b, B⟩ := Field.exists_primitive_element k E; let d : ℕ := finrank k E;
  have pos : 0 < d := finrank_pos
  have ne : (d : k) ≠ 0 := by
    apply (ZMod.natCast_eq_zero_iff _ _).not.mpr;
    exact Nat.not_dvd_of_pos_of_lt pos hp
  let c := (-u - Algebra.trace k E b) / (d : k); let x := b + algebraMap k E c
  have ad : Algebra.adjoin k { x } = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra,
      show IntermediateField.adjoin k { x } = ⊤ from
        (IntermediateField.adjoin_simple_add_algebraMap b c).trans B];
    rfl
  let pb := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite k x) ad;
  have gen : pb.gen = x := rfl
  have T := pb.trace_gen_eq_nextCoeff_minpoly; rw [gen] at T
  have H : Algebra.trace k E x = -u := by
    dsimp only [x];
    rw [map_add, Algebra.trace_algebraMap, nsmul_eq_mul]; change _ + (d : k) * c = -u;
    dsimp only [c]; field_simp; ring
  refine ⟨x, ?_, by rw [H, neg_inj] at T; exact T.symm⟩
  intro y; have hy : y ∈ Algebra.adjoin k { x } := ad ▸ Algebra.mem_top;
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy; exact hy

private lemma glue {I : Type*} [Finite I] {A : I → Type*} [∀ i, CommRing (A i)]
    (x : ∀ i, A i) (H : I → ℤ[X]) (d : I → ℕ)
    (loc : ∀ i, Function.Surjective (aeval (x i) : ℤ[X] →ₐ[ℤ] A i))
    (kill : ∀ i, (aeval (x i) (H i)) ^ (d i) = 0)
    (unit : ∀ i j, i ≠ j → IsUnit (aeval (x i) (H j))) :
    Function.Surjective (aeval x : ℤ[X] →ₐ[ℤ] (∀ i, A i)) := by
  classical
  let _ := Fintype.ofFinite I
  intro y; let D (i : I) : ℤ[X] := ∏ j ∈ univ.erase i, (H j) ^ d j
  have U (i : I) : IsUnit (aeval (x i) (D i)) := by
    dsimp [D]; rw [map_prod];
    apply Finset.prod_induction _ _ (fun _ _ ↦ IsUnit.mul) isUnit_one; intro j hj;
    rw [map_pow]; exact (unit i j (Finset.ne_of_mem_erase hj).symm).pow _
  have Z (i j : I) (ne : i ≠ j) : aeval (x i) (D j) = 0 := by
    dsimp [D]; rw [map_prod];
    apply Finset.prod_eq_zero (mem_erase.mpr ⟨ne, mem_univ _⟩); rw [map_pow, kill]
  choose u hu using fun i ↦ (U i).exists_right_inv
  choose g G using fun i ↦ loc i (y i * u i)
  use ∑ i, D i * g i; funext i
  let q := Pi.evalRingHom A i; change q (aeval x (∑ i, D i * g i)) = y i;
  refine (evalMap q x (∑ j, D j * g j)).trans ?_; change aeval (x i) (∑ j, D j * g j) = _;
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_mul, G, mul_left_comm, hu, mul_one]
  · intro j _ ne; rw [map_mul, Z _ _ ne.symm, zero_mul]
  · simp

open UniqueFactorizationMonoid
-- Distinct traces separate the local generators for the Chinese remainder theorem.
private lemma large (p : ℕ) [Fact p.Prime] (four : 4 < p) (I : Ideal R) (nz : I ≠ ⊥)
    (mem : (p : R) ∈ I) (card : Nat.card (R ⧸ I) = p ^ 4) :
    ∃ a : R, ∀ z : R, ∃ h : ℤ[X], z - aeval a h ∈ I := by
  classical
  let k := ZMod p; have pp : p.Prime := Fact.out; let S := (factors I).toFinset; let J := ↥S;
  let P (i : J) : Ideal R := i.val
  let e (i : J) : ℕ := (factors I).count i.val;
  have ep (i : J) : 0 < e i := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp i.prop)
  have pr (i : J) : Prime (P i) := prime_of_factor _ (Multiset.mem_toFinset.mp i.prop)
  let mx (i : J) : (P i).IsMaximal :=
    (Ideal.isPrime_of_prime (pr i)).isMaximal (pr i).ne_zero
  let E (i : J) := R ⧸ P i; let A (i : J) := R ⧸ (P i) ^ e i;
  let q (i : J) : R →+* E i := Ideal.Quotient.mk _;
  let Q (i : J) : R →+* A i := Ideal.Quotient.mk _
  let fld (i : J) : Field (E i) := Ideal.Quotient.field (P i)
  let et : R ⧸ I ≃+* (∀ i : J, A i) := IsDedekindDomain.quotientEquivPiFactors nz
  let proj (i : J) : A i →+* E i := Ideal.Quotient.factor (Ideal.pow_le_self (ep i).ne');
  have sur (i : J) : Function.Surjective (proj i) := Ideal.Quotient.factor_surjective _
  have pi (i : J) : (p : R) ∈ P i :=
    (Ideal.dvd_iff_le.mp (dvd_of_mem_factors (Multiset.mem_toFinset.mp i.prop))) mem
  let ch (i : J) : CharP (E i) p :=
    (CharP.charP_iff_prime_eq_zero pp).mpr
      (by rw [← map_natCast (q i)]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (pi i))
  let al (i : J) : Algebra k (E i) := ZMod.algebra _ _
  have : Finite (R ⧸ I) := Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero 4 pp.ne_zero)
  have project := (Function.Surjective.piMap sur).comp et.surjective
  have onto (i : J) : Function.Surjective (fun w : (∀ j, E j) ↦ w i) := fun x ↦
    ⟨Function.update (fun j : J ↦ (0 : E j)) i x, Function.update_self ..⟩
  let fin (i : J) : Finite (E i) := Finite.of_surjective _ ((onto i).comp project)
  let fd (i : J) : Module.Finite k (E i) := Module.Finite.of_finite
  let dim (i : J) := finrank k (E i)
  have sum : ∑ i : J, dim i ≤ 4 := by
    have hcard (i : J) : Nat.card (E i) = p ^ (dim i) := by
      rw [Module.natCard_eq_pow_finrank (K := k), Nat.card_zmod]
    have H := Nat.card_le_card_of_surjective _ project; rw [card, Nat.card_pi] at H;
    simp_rw [hcard] at H; rw [Finset.prod_pow_eq_pow_sum] at H;
    exact (Nat.pow_le_pow_iff_right pp.one_lt).mp H
  have le : Fintype.card J ≤ p := by
    calc
      Fintype.card J = ∑ _i : J, 1 := by simp
      _ ≤ ∑ i : J, dim i := sum_le_sum (fun i _ ↦ (finrank_pos (R := k) (M := E i)))
      _ ≤ p := sum.trans four.le
  let idx : J ↪ k :=
    ((Fintype.equivFin J).toEmbedding.trans (Fin.castLEEmb le)).trans
      (ZMod.finEquiv p).toEquiv.toEmbedding
  choose v gens coeff using fun i : J ↦
    generator (p := p) (E i) (idx i)
      (lt_of_le_of_lt
        (le_trans (single_le_sum (f := dim) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)) sum) four)
  let m (i : J) : k[X] := minpoly k (v i)
  choose H hH using fun i : J ↦
    Polynomial.map_surjective (algebraMap ℤ k) ZMod.intCast_surjective (m i)
  choose b hb using fun i : J ↦ (Ideal.Quotient.mk_surjective (I := P i)) (v i)
  have mapE (i : J) (f : ℤ[X]) (x : R) :
    q i (aeval x f) = aeval (q i x) (f.map (algebraMap ℤ k)) :=
    (evalMap (q i) x f).trans (Polynomial.aeval_map_algebraMap k (q i x) f).symm
  have z (i : J) : aeval (b i) (H i) ∈ P i := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp;
    change q i _ = 0; rw [mapE, hb, hH]; exact minpoly.aeval ..
  have der (i : J) : aeval (b i) (H i).derivative ∉ P i := by
    intro h;
    have T := Ideal.Quotient.eq_zero_iff_mem.mpr h; change q i _ = 0 at T;
    rw [mapE, hb, ← Polynomial.derivative_map, hH] at T;
    exact
      ((Algebra.IsSeparable.isSeparable k (v i)).aeval_derivative_ne_zero (minpoly.aeval ..))
        T
  choose y Y h0 h1 using fun i : J ↦ uniform (P i) (pr i).ne_zero (b i) (H i) (z i) (der i)
  have same (i : J) : q i (y i) = v i := (Ideal.Quotient.eq.mpr (Y i)).trans (hb i)
  have base (i : J) (u : R) : ∃ F : ℤ[X], u - aeval (y i) F ∈ P i := by
    obtain ⟨f, F⟩ := gens i (q i u);
    obtain ⟨g, hg⟩ := Polynomial.map_surjective (algebraMap ℤ k) ZMod.intCast_surjective f;
    use g; apply Ideal.Quotient.eq.mp; change q i u = q i _; rw [mapE, same, hg]; exact F.symm
  let x (i : J) : A i := Q i (y i)
  have loc (i : J) : Function.Surjective (aeval (x i) : ℤ[X] →ₐ[ℤ] A i) := by
    intro u;
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u;
    obtain ⟨g, G⟩ := approx (P i) (pr i).ne_zero (y i) (H i) (h0 i) (h1 i) (base i) (e i) r;
    use g; rw [← show Q i (aeval (y i) g) = aeval (x i) g from evalMap ..];
    exact (Ideal.Quotient.eq.mpr G).symm
  have kill (i : J) : aeval (x i) (H i) ^ e i = 0 := by
    refine (congrArg (fun z : A i ↦ z ^ e i) (evalMap (Q i) (y i) (H i))).symm.trans ?_;
    rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (h0 i) _)
  have unit (i j : J) (ne : i ≠ j) : IsUnit (aeval (x i) (H j)) := by
    apply (congrArg IsUnit (evalMap (Q i) (y i) (H j))).mp;
    apply (Ideal.Quotient.isUnit_mk_pow_iff_notMem (P i) (ep i).ne').mpr; intro Z;
    have T := Ideal.Quotient.eq_zero_iff_mem.mpr Z; change q i _ = 0 at T;
    rw [mapE, same, hH] at T
    have D := minpoly.dvd k (v i) T;
    have ri (l : J) : Irreducible (m l) := minpoly.irreducible (IsIntegral.of_finite k (v l));
    have assoc : Associated (m i) (m j) := (ri i).associated_of_dvd (ri j) D
    have M : m i = m j :=
      (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
          (minpoly.monic (IsIntegral.of_finite k (v i)))
          (minpoly.monic (IsIntegral.of_finite k (v j))) D
          (Polynomial.natDegree_le_of_dvd assoc.dvd' (ri i).ne_zero)).symm;
    apply ne; apply idx.injective; rw [← coeff i, ← coeff j];
    exact congrArg Polynomial.nextCoeff M
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (et.symm x); refine ⟨a, ?_⟩; intro z;
  obtain ⟨g, G⟩ := glue x H e loc kill unit (et (Ideal.Quotient.mk I z)); use g;
  apply Ideal.Quotient.eq.mp; apply et.injective;
  have V := (evalMap (et.toRingHom.comp (Ideal.Quotient.mk I)) a g);
  change et (Ideal.Quotient.mk I (aeval a g)) = aeval (et (Ideal.Quotient.mk I a)) g at V;
  rw [ha, et.apply_symm_apply] at V; exact G.symm.trans V.symm

end
end QuarticResidues
end MetaMathlibExt
namespace MetaMathlibExt
namespace ConsecutiveIndex
open NumberField Module Matrix Finset Algebra Polynomial
noncomputable section
private abbrev J :=
  Fin 4

-- Multiplication corrections for the degree-three Lagrange polynomials at 0, 1, 2 and 3.
private def tab : J → J → J → ℤ :=
  ![![![-11, -6, -3, -2], ![18, 6, 0, 0], ![-9, 0, 3, 0], ![2, 0, 0, 2]],
    ![![18, 6, 0, 0], ![-18, 9, 18, 9], ![0, -18, -18, 0], ![0, 3, 0, -9]],
    ![![-9, 0, 3, 0], ![0, -18, -18, 0], ![9, 18, 9, -18], ![0, 0, 6, 18]],
    ![![2, 0, 0, 2], ![0, 3, 0, -9], ![0, 0, 6, 18], ![-2, -3, -6, -11]]]

private noncomputable abbrev ix {R : Type*} [CommRing R] (a : R) :=
  (Algebra.adjoin ℤ { a }).toSubmodule.toAddSubgroup.index

private abbrev cols {R : Type*} [CommRing R] (a : R) (j : J) :=
  a ^ j.val

private lemma spanEq {R : Type*} [CommRing R] (b : Basis J ℤ R) (a : R) :
    Submodule.span ℤ (Set.range (cols a)) = (Algebra.adjoin ℤ { a }).toSubmodule := by
  classical
  let A := Algebra.leftMulMatrix b a
  have E :
    (Finset.range A.charpoly.natDegree).image (fun n ↦ a ^ n) = (univ.image (cols a)) := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; ext x;
    simp only [Finset.mem_image, mem_range, mem_univ, true_and];
    exact ⟨fun ⟨i, H, E⟩ ↦ ⟨⟨i, H⟩, E⟩, fun ⟨i, E⟩ ↦ ⟨_, i.isLt, E⟩⟩
  change Submodule.span ℤ (Set.range (cols a)) = (Algebra.adjoin ℤ { a }).toSubmodule
  have H :=
    Submodule.span_range_natDegree_eq_adjoin A.charpoly_monic
      (Algebra.aeval_charpoly_leftMulMatrix b a);
  rw [E] at H; simpa using H

private lemma indexDet {R : Type*} [CommRing R] (b : Module.Basis J ℤ R) (a : R) :
    ix a = (b.toMatrix (cols a)).det.natAbs := by
  classical
  let M := b.toMatrix (cols a); let S := (Algebra.adjoin ℤ { a }).toSubmodule
  have span : Submodule.span ℤ (Set.range (cols a)) = S := spanEq b a
  by_cases H : M.det = 0
  · rw [H, Int.natAbs_zero]; by_contra! nz
    have V (i : J) : ∃ c : J → ℤ, ∑ j, c j • cols a j = (ix a) • b i := by
      have D := S.toAddSubgroup.nsmul_index_mem (b i); change ix a • b i ∈ S at D;
      rw [← span, Submodule.mem_span_range_iff_exists_fun] at D; exact D
    choose c C using V; let N : Matrix J J ℤ := of fun j i ↦ c i j
    have mn : M * N = (ix a : ℤ) • (1 : Matrix J J ℤ) := by
      ext i j; rw [Matrix.mul_apply]; let g := b.coord i
      have V : ∑ l, c j l • cols a l = (ix a : ℤ) • b j := by
        simpa only [natCast_zsmul] using C j
      have T := congrArg g V; rw [map_sum, g.map_smul] at T; simp_rw [g.map_smul] at T
      by_cases e : i = j <;>
        simpa [g, M, N, Basis.toMatrix_apply, Basis.repr_self_apply, Matrix.one_apply, e,
          Ne.symm, mul_comm] using T
    have P := congrArg Matrix.det mn;
    rw [Matrix.det_mul, H, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at P;
    exact (pow_ne_zero 4 (Int.natCast_ne_zero.mpr nz)) P.symm
  · have li : LinearIndependent ℤ (cols a) :=
      LinearIndependent.of_comp b.equivFun.toLinearMap
        (Matrix.linearIndependent_cols_of_det_ne_zero H)
    let B := Module.Basis.span li; let _ := Module.Free.of_basis b;
    let _ := Module.Finite.of_basis b
    have V := Submodule.natAbs_det_basis_change b (Submodule.span ℤ (Set.range (cols a))) B
    rw [← show Nat.card (R ⧸ S) = ix a from rfl, ← span, ← V, Module.Basis.det_apply];
    have E : (Subtype.val ∘ ⇑B) = cols a := by
      funext i;
      exact congrArg Subtype.val (Module.Basis.span_apply li i)
    rw [E]

private def lag {T : Type*} [Field T] (a : T) : J → T :=
  ![-((a - 1) * (a - 2) * (a - 3)) / 6, a * (a - 2) * (a - 3) / 2,
    -(a * (a - 1) * (a - 3)) / 2, a * (a - 1) * (a - 2) / 6]

private lemma interp {T : Type*} [Field T] [CharZero T] (a : T) (j : J) :
    a ^ j.val = ∑ i : J, (i.val : T) ^ j.val * lag a i := by
  fin_cases j <;> simp [Fin.sum_univ_four, lag] <;> ring

private def tbl (t : ℤ) (i j k : J) : ℤ :=
  (if i = j ∧ i = k then 1 else 0) + 6 * t * tab i j k

private lemma multi {T : Type*} [Field T] [CharZero T] {a : T} {t : ℤ}
    (E : a * (a - 1) * (a - 2) * (a - 3) + 216 * t = 0) (i j : J) :
    lag a i * lag a j = ∑ k : J, (tbl t i j k : T) * lag a k := by
  have T6 : 6 * (t : T) = -(a * (a - 1) * (a - 2) * (a - 3)) / 36 := by
    linear_combination E / 36
  simp only [tbl, Int.cast_add, Int.cast_mul, Int.cast_ofNat, T6]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_four, lag, tab] <;> ring

variable {K : Type*} [Field K] [NumberField K]
private lemma integral_table (a : K) (t : ℤ)
    (E : a * (a - 1) * (a - 2) * (a - 3) + 216 * t = 0) (β : Basis J ℚ K)
    (B : ∀ i, β i = a ^ i.val) :
    ∀ i : J, IsIntegral ℤ (lag a i) ∧ Algebra.trace ℚ K (lag a i) = 1 := by
  classical
  let S := Submodule.span ℚ (Set.range (lag a))
  have sp : ⊤ ≤ S := by
    rw [← β.span_eq]; apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; rw [B, interp a j];
    apply S.sum_mem; intro i _
    convert
      S.smul_mem ((i.val : ℚ) ^ j.val) (Submodule.subset_span (Set.mem_range_self i)) using 1;
    simp [Algebra.smul_def]
  let b :=
    Basis.mk
      (linearIndependent_of_top_le_span_of_card_eq_finrank sp (finrank_eq_card_basis β).symm)
      sp
  have basis_eq (i : J) : b i = lag a i := Basis.mk_apply ..
  intro i; let M : Matrix J J ℤ := Matrix.of fun k j ↦ tbl t i j k
  have mult (j : J) : lag a i * b j = ∑ k : J, ((tbl t i j k : ℤ) : ℚ) • b k := by
    rw [basis_eq, multi E]; apply Finset.sum_congr rfl; intro k _;
    rw [basis_eq, Algebra.smul_def, map_intCast]
  have eq : Algebra.leftMulMatrix b (lag a i) = M.map (Int.castRingHom ℚ) := by
    ext k j;
    rw [Algebra.leftMulMatrix_eq_repr_mul, mult];
    simp [M, Finsupp.single_apply, eq_comm]
  have V := Algebra.aeval_charpoly_leftMulMatrix b (lag a i);
  rw [eq, Matrix.charpoly_map] at V
  constructor
  · refine ⟨M.charpoly, M.charpoly_monic, ?_⟩; change aeval (lag a i) M.charpoly = 0;
    exact (Polynomial.aeval_map_algebraMap ℚ (lag a i) M.charpoly).symm.trans V
  · rw [Algebra.trace_eq_matrix_trace b, eq, Matrix.trace, Fin.sum_univ_four];
    fin_cases i <;> norm_num [Matrix.diag_apply, M, tbl, tab] <;> ring

private def integralVec (a : K) (H : ∀ i : J, IsIntegral ℤ (lag a i)) (i : J) : 𝓞 K :=
  ⟨_, H i⟩

private lemma lagData (a : K) (t : ℤ) (E : a * (a - 1) * (a - 2) * (a - 3) + 216 * t = 0)
    (β : Basis J ℚ K) (B : ∀ i, β i = a ^ i.val) :
    ∃ (h : IsIntegral ℤ a) (v : J → 𝓞 K),
      (∀ j : J, (⟨a, h⟩ : 𝓞 K) ^ j.val = ∑ i : J, (i.val : 𝓞 K) ^ j.val * v i) ∧
        (∀ i, Algebra.trace ℤ (𝓞 K) (v i) = 1) ∧
          ∀ i j : J, (6 : 𝓞 K) ∣ v i * v j - (if i = j then v i else 0) := by
  classical
  have D := integral_table a t E β B; let v := integralVec a fun i ↦ (D i).1
  have av : IsIntegral ℤ a := by
    have H := interp a (1 : J); change a ^ 1 = _ at H;
    rw [pow_one] at H; rw [H]; apply IsIntegral.sum; intro i _;
    exact ((isIntegral_natCast i.val).pow _).mul (D i).1
  refine ⟨av, v, ?_, ?_, ?_⟩
  · intro j; let x : 𝓞 K := ⟨a, av⟩; change x ^ j.val = _;
    apply IsFractionRing.injective (𝓞 K) K;
    simp only [map_pow, map_sum, map_mul, map_natCast]; exact interp a j
  · intro i; apply (Int.cast_inj (α := ℚ)).mp; rw [Algebra.coe_trace_int]; exact (D i).2
  · intro i j; let z := ∑ k : J, (t : 𝓞 K) * (tab i j k : 𝓞 K) * v k
    use z; apply IsFractionRing.injective (𝓞 K) K
    have T :
      (∑ k : J, (tbl t i j k : K) * lag a k) =
        (if i = j then lag a i else 0) + 6 * (∑ k : J, (t : K) * (tab i j k : K) * lag a k) := by
      simp only [tbl, Int.cast_add, Int.cast_mul, Int.cast_ofNat, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum];
      congr 1
      · by_cases h : i = j <;> simp [h, ite_mul]
      · apply Finset.sum_congr rfl; intro k _; ring
    have M := (multi E i j).trans T;
    have V (k : J) : (algebraMap (𝓞 K) K) (v k) = lag a k := rfl
    dsimp only [z];
    by_cases H : i = j <;>
        simp only [H, ite_true, ite_false, map_sub, map_mul, map_ofNat, map_sum, map_intCast,
          map_zero, V] at M ⊢ <;>
      exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using M)

private abbrev O (K : Type*) [Field K] :=
  𝓞 K

private abbrev piIdeal (p : ℕ) : Ideal (O K) :=
  Ideal.span {(p : O K)}

private lemma splitMod (v : J → O K) (p : ℕ) [Fact p.Prime] (hp : p ∣ 6) (b : Basis J ℤ (O K))
    (oneV : (1 : O K) = ∑ j : J, v j) (tr : ∀ i, Algebra.trace ℤ (O K) (v i) = 1)
    (mul : ∀ i j : J, (6 : O K) ∣ v i * v j - (if i = j then v i else 0)) :
    ∃ e : (O K ⧸ piIdeal p) ≃+* (J → ZMod p),
      ∀ i j : J, e (Ideal.Quotient.mk _ (v i)) j = if i = j then 1 else 0 := by
  classical
  let T := O K ⧸ piIdeal p; let k := ZMod p; let q := Ideal.Quotient.mk (piIdeal p (K := K));
  let w (i : J) : T := q (v i)
  have rank : finrank ℤ (O K) = 4 := (finrank_eq_card_basis b).trans rfl
  have norm : Ideal.absNorm (piIdeal p (K := K)) = p ^ 4 := by
    rw [piIdeal, Ideal.absNorm_span_natCast, rank]
  have P : Nat.Prime p := Fact.out
  have nu : ¬IsUnit (p : O K) := by
    intro h;
    have u := Ideal.absNorm_eq_one_iff.mpr (Ideal.span_singleton_eq_top.mpr h);
    rw [norm] at u; exact (ne_of_gt (one_lt_pow₀ P.one_lt (by decide : 4 ≠ 0))) u
  have : CharP T p := CharP.quotient (O K) p nu
  have : Infinite (O K) := Infinite.of_injective (fun n : ℕ ↦ (n : O K)) Nat.cast_injective
  have ncard : Nat.card T = p ^ 4 := by rw [Ideal.absNorm_eq_natCard] at norm; exact norm
  have pos : 0 < Nat.card T := ncard ▸ pow_pos P.pos _
  have : Finite T := Nat.finite_of_card_ne_zero pos.ne'; let _ := Fintype.ofFinite T
  have nz (i : J) : w i ≠ 0 := by
    intro h;
    obtain ⟨z, Z⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have EQ : v i = p • z := by simpa only [nsmul_eq_mul] using Z
    have E := tr i; rw [EQ, map_nsmul, nsmul_eq_mul] at E
    exact P.not_dvd_one (Int.natCast_dvd.mp ⟨_, E.symm⟩)
  have : Nontrivial T := nontrivial_of_ne _ _ (nz 0)
  let f := ZMod.castHom (dvd_refl p) T
  have zp : q (p : O K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have six : q 6 = 0 := by
    obtain ⟨u, H⟩ := hp; have EQ : (6 : O K) = (p : O K) * u := by exact_mod_cast H
    rw [EQ, map_mul, zp, zero_mul]
  have pair (i j : J) : w i * w j = if i = j then w i else 0 := by
    obtain ⟨u, H⟩ := mul i j;
    have EQ := congrArg q H; rw [map_sub, map_mul, map_mul, six, zero_mul, sub_eq_zero] at EQ;
    simpa only [apply_ite q, map_zero] using EQ
  let lift : (J → k) →+* T :=
    { toFun := fun x ↦ ∑ i, f (x i) * w i
      map_zero' := by simp
      map_one' := by
        change (∑ i, f 1 * w i) = 1;
        simp only [map_one, one_mul, w, ← map_sum, ← oneV]
      map_add' := by intro x y; simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_mul' := by
        intro x y;
        classical
        change (∑ i, f (x i * y i) * w i) = (∑ i, f (x i) * w i) * (∑ j, f (y j) * w j)
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum];
        simp_rw [show ∀ j, f (x i) * w i * (f (y j) * w j) = f (x i) * f (y j) * (w i * w j)
            by intro j; ring,
          pair];
        simp [mul_ite] }
  have mul_coord (x : J → k) (i : J) : lift x * w i = f (x i) * w i := by
    change (∑ j, f (x j) * w j) * w i = _; rw [Finset.sum_mul]; simp_rw [mul_assoc, pair];
    simp [mul_ite, eq_comm]
  have inj : Function.Injective lift := by
    intro x y h; funext i;
    have E : f (x i - y i) * w i = 0 := by
      rw [map_sub, sub_mul, ← mul_coord, ← mul_coord, h, sub_self]
    by_contra ne;
    have hunit : IsUnit (f (x i - y i)) :=
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map _;
    exact nz i (hunit.mul_right_eq_zero.mp E)
  have eq : Fintype.card (J → k) = Fintype.card T := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_zmod,
      ncard, Nat.card_fin]
  let e :=
    RingEquiv.ofBijective lift ((Fintype.bijective_iff_injective_and_card lift).mpr ⟨inj, eq⟩)
  refine ⟨e.symm, ?_⟩; intro i j;
  have H : lift (fun j ↦ if i = j then 1 else 0) = w i := by
    change (∑ j : J, f (if i = j then 1 else 0) * w j) = w i;
    simp [apply_ite f, ite_mul]
  exact congrFun (e.symm_apply_eq.mpr H.symm) j

private def shear (p : ℕ) : Matrix J J ℤ :=
  if p = 2 then !![1, 0, 0, 0; 0, 1, -1, 0; 0, 0, 1, -1; 0, 0, 0, 1]
  else !![1, 0, 0, 0; 0, 1, 0, -1; 0, 0, 1, 0; 0, 0, 0, 1]

private lemma sheardet (p : ℕ) : (shear p).det = 1 := by
  by_cases h : p = 2 <;> simp only [shear, h, ite_true, ite_false] <;> decide +kernel

omit [NumberField K] in
private lemma dx {p : ℕ} [Fact p.Prime] (e : (O K ⧸ piIdeal p) ≃+* (J → ZMod p)) (x : O K) :
    (p : O K) ∣ x ^ p - x := by
  apply Ideal.mem_span_singleton.mp;
  apply Ideal.Quotient.eq_zero_iff_mem.mp; apply e.injective; ext j;
  simp only [map_sub, map_zero, map_pow, Pi.sub_apply, Pi.pow_apply, Pi.zero_apply,
    ZMod.pow_card, sub_self]

omit [NumberField K] in
private lemma low2 (b : Basis J ℤ (O K)) (e : (O K ⧸ piIdeal 2) ≃+* (J → ZMod 2)) (x : O K) :
    4 ∣ ix x := by
  obtain ⟨z, Z⟩ := dx e x;
  have Z' : x ^ 3 - x ^ 2 = 2 * (x * z) := by linear_combination x * Z
  let M := b.toMatrix (cols x); let N := b.toMatrix ![1, x, z, x * z]
  let D : Matrix J J ℤ := Matrix.diagonal ![1, 1, 2, 2]
  have P : M * shear 2 = N * D := by
    ext i j; let g := b.coord i
    have A : x ^ 2 - x = (2 : ℤ) • z := by simpa [zsmul_eq_mul] using Z
    have A' : x ^ 3 - x ^ 2 = (2 : ℤ) • (x * z) := by simpa [zsmul_eq_mul] using Z'
    have T := congrArg g A; have T' := congrArg g A'; rw [g.map_sub, g.map_smul] at T T';
    change (b.repr (x ^ 2)) i - (b.repr x) i = 2 * (b.repr z) i at T;
    change (b.repr (x ^ 3)) i - (b.repr (x ^ 2)) i = 2 * (b.repr (x * z)) i at T'
    fin_cases j <;>
        simp [M, N, D, shear, Matrix.mul_apply, Fin.sum_univ_four, Basis.toMatrix_apply,
          cols] <;>
      omega
  have d : D.det = 4 := by decide +kernel
  have A := congrArg Matrix.det P;
  rw [Matrix.det_mul, Matrix.det_mul, sheardet, mul_one, d] at A;
  rw [indexDet, ← Int.natCast_dvd]; exact ⟨_, A.trans (mul_comm ..)⟩

omit [NumberField K] in
private lemma low3 (b : Basis J ℤ (O K)) (e : (O K ⧸ piIdeal 3) ≃+* (J → ZMod 3)) (x : O K) :
    3 ∣ ix x := by
  obtain ⟨z, Z⟩ := dx e x; let M := b.toMatrix (cols x);
  let N := b.toMatrix ![1, x, x ^ 2, z]; let D : Matrix J J ℤ := Matrix.diagonal ![1, 1, 1, 3]
  have P : M * shear 3 = N * D := by
    ext i j; let g := b.coord i;
    have A : x ^ 3 - x = (3 : ℤ) • z := by simpa [zsmul_eq_mul] using Z
    have T := congrArg g A; rw [g.map_sub, g.map_smul] at T;
    change (b.repr (x ^ 3)) i - (b.repr x) i = 3 * (b.repr z) i at T
    fin_cases j <;>
        simp [M, N, D, shear, Matrix.mul_apply, Fin.sum_univ_four, Basis.toMatrix_apply,
          cols]
    omega
  have d : D.det = 3 := by decide +kernel
  have A := congrArg Matrix.det P;
  rw [Matrix.det_mul, Matrix.det_mul, sheardet, mul_one, d] at A;
  rw [indexDet, ← Int.natCast_dvd]; exact ⟨_, A.trans (mul_comm ..)⟩

omit [NumberField K] in
private lemma undeformed (b : Basis J ℤ (O K)) {v : J → O K} {a : O K}
    (H : ∀ j : J, a ^ j.val = ∑ i : J, (i.val : O K) ^ j.val * v i) :
    ix a = 12 * (b.toMatrix v).det.natAbs := by
  let V : Matrix J J ℤ := Matrix.vandermonde fun i : J ↦ (i.val : ℤ)
  have eq : b.toMatrix (cols a) = b.toMatrix v * V := by
    ext i j;
    change (b.repr (a ^ j.val)) i = _; rw [H];
    simp only [Matrix.mul_apply, V, Matrix.vandermonde_apply, Basis.toMatrix_apply];
    let g := b.coord i; change g (∑ k : J, (k.val : O K) ^ j.val * v k) = _; rw [map_sum];
    apply Finset.sum_congr rfl; intro k _;
    rw [show (k.val : O K) ^ j.val * v k = ((k.val : ℤ) ^ j.val) • v k by simp [zsmul_eq_mul],
      g.map_smul];
    exact mul_comm ..
  have d : V.det = 12 := by decide +kernel
  rw [indexDet, eq, Matrix.det_mul, d, Int.natAbs_mul, mul_comm]; rfl

omit [NumberField K] in
private lemma unimod (b : Basis J ℤ (O K)) {v : J → O K} (p : ℕ) [Fact p.Prime]
    (e : (O K ⧸ piIdeal p) ≃+* (J → ZMod p))
    (W : ∀ i j : J, e (Ideal.Quotient.mk _ (v i)) j = if i = j then 1 else 0) :
    ¬p ∣ (b.toMatrix v).det.natAbs := by
  let q := e.toRingHom.comp (Ideal.Quotient.mk _);
  let M : Matrix J J (ZMod p) := Matrix.of fun i j ↦ q (b j) i;
  let f := Int.castRingHom (ZMod p)
  have eq : M * f.mapMatrix (b.toMatrix v) = 1 := by
    ext i j; have T := congrFun (congrArg q (b.sum_repr (v j))) i;
    change (q (∑ k : J, (b.repr (v j)) k • b k)) i = q (v j) i at T
    rw [map_sum] at T;
    simp only [Finset.sum_apply, zsmul_eq_mul, map_mul, map_intCast, Pi.mul_apply,
      Pi.intCast_apply] at T;
    rw [show q (v j) i = if j = i then 1 else 0 from W j i] at T;
    simpa [M, f, Matrix.mul_apply, Basis.toMatrix_apply, Matrix.one_apply, eq_comm,
      mul_comm] using T
  have H := congrArg Matrix.det eq;
  rw [Matrix.det_mul, ← RingHom.map_det, Matrix.det_one] at H; intro D;
  have z : ((b.toMatrix v).det : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (Int.natCast_dvd.mpr D);
  change (M.det * ((b.toMatrix v).det : ZMod p)) = 1 at H; rw [z, mul_zero] at H;
  exact zero_ne_one H

omit [NumberField K] in
private lemma primeAvoid (b : Basis J ℤ (O K)) (p : ℕ) [Fact p.Prime] {x : O K}
    (good : ∀ z : O K, ∃ h : ℤ[X], z - aeval x h ∈ piIdeal p) : ¬p ∣ ix x := by
  classical
  let M := b.toMatrix (cols x); let f := Int.castRingHom (ZMod p)
  have col (j : J) : ∃ c : J → ℤ, ∃ z : O K, b j - ∑ l : J, (c l) • cols x l = p • z := by
    obtain ⟨h, H⟩ := good (b j); obtain ⟨z, Z⟩ := Ideal.mem_span_singleton.mp H
    have A : aeval x h ∈ Submodule.span ℤ (Set.range (cols x)) := by
      rw [spanEq b, Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval];
      exact ⟨h, rfl⟩
    obtain ⟨c, C⟩ := (Submodule.mem_span_range_iff_exists_fun ..).mp A;
    exact ⟨c, z, by rw [C, nsmul_eq_mul]; exact Z⟩
  choose c z T using col; let N : Matrix J J ℤ := Matrix.of fun i j ↦ c j i
  have eq : f.mapMatrix M * f.mapMatrix N = 1 := by
    rw [← map_mul]; ext i j; let g := b.coord i; have A := congrArg g (T j);
    rw [g.map_sub, map_sum, map_nsmul] at A; simp_rw [g.map_smul] at A
    have B := congrArg f A;
    simp only [map_sub, map_sum, map_mul, smul_eq_mul, nsmul_eq_mul] at B
    by_cases hij : i = j
    · simp only [hij, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, eq_intCast,
        Int.cast_one, map_natCast, CharP.cast_eq_zero, zero_mul, eq_comm,
        RingHom.mapMatrix_apply, Int.coe_castRingHom, map_apply, Matrix.mul_apply,
        Basis.toMatrix_apply, of_apply, mul_comm, Int.cast_sum, Int.cast_mul, Matrix.one_apply,
        ↓reduceIte, f, g, M, N] at B ⊢
      linear_combination -B
    · simp only [Basis.coord_apply, Basis.repr_self, ne_eq, hij, not_false_eq_true,
        Finsupp.single_eq_of_ne, eq_intCast, Int.cast_zero, zero_sub, map_natCast,
        CharP.cast_eq_zero, zero_mul, eq_comm, zero_eq_neg, RingHom.mapMatrix_apply,
        Int.coe_castRingHom, map_apply, Matrix.mul_apply, Basis.toMatrix_apply, of_apply,
        mul_comm, Int.cast_sum, Int.cast_mul, one_apply_ne, f, g, M, N] at B ⊢
      linear_combination B
  have D := congrArg Matrix.det eq;
  rw [Matrix.det_mul, ← RingHom.map_det, Matrix.det_one] at D; intro H; rw [indexDet b] at H;
  have Z : f M.det = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (Int.natCast_dvd.mpr H);
  rw [Z, zero_mul] at D; exact zero_ne_one D

private lemma primitive {a x : O K} (A : Algebra.adjoin ℚ {(a : K)} = ⊤) (h : ix x ≠ 0) :
    Algebra.adjoin ℚ {(x : K)} = ⊤ := by
  let S := Algebra.adjoin ℚ {(x : K)}; apply top_unique; rw [← A]; apply Algebra.adjoin_le;
  apply Set.singleton_subset_iff.mpr
  let d := ix x;
  have H := (Algebra.adjoin ℤ { x }).toSubmodule.toAddSubgroup.nsmul_index_mem a;
  change d • a ∈ Algebra.adjoin ℤ { x } at H
  rw [Algebra.adjoin_singleton_eq_range_aeval] at H; obtain ⟨g, G⟩ := H;
  let m := algebraMap (O K) K;
  have V : aeval (m x) g = d • (m a) :=
    (QuarticResidues.evalMap m x g).symm.trans ((congrArg m G).trans (map_nsmul ..));
  rw [nsmul_eq_mul] at V
  have mem : aeval (m x) g ∈ S := by
    change _ ∈ Algebra.adjoin ℚ {(m x)};
    rw [Algebra.adjoin_singleton_eq_range_aeval];
    exact ⟨_, Polynomial.aeval_map_algebraMap ℚ (m x) g⟩
  have e : (a : K) = (d : ℚ)⁻¹ • aeval (m x) g := by
    rw [V, Algebra.smul_def, map_inv₀, map_natCast];
    change _ = (d : K)⁻¹ * ((d : K) * (a : K));
    rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr h)]
  rw [e]; exact S.smul_mem mem _

private abbrev indices (K : Type*) [Field K] [NumberField K] :=
  {n : ℕ | ∃ x : 𝓞 K, Algebra.adjoin ℚ {(x : K)} = ⊤ ∧ ix x = n}

private lemma total (a : O K) (prim : Algebra.adjoin ℚ {(a : K)} = ⊤) (b : Basis J ℤ (O K))
    (v : J → O K) (H : ∀ j : J, a ^ j.val = ∑ i : J, (i.val : O K) ^ j.val * v i)
    (oneV : (1 : O K) = ∑ i : J, v i) (tr : ∀ i, Algebra.trace ℤ (O K) (v i) = 1)
    (mul : ∀ i j : J, (6 : O K) ∣ v i * v j - (if i = j then v i else 0)) :
    Nonempty ((O K ⧸ piIdeal 2) ≃+* (J → ZMod 2)) ∧
      Nonempty ((O K ⧸ piIdeal 3) ≃+* (J → ZMod 3)) ∧ Nat.setGcd (indices K) = 12 := by
  classical
  obtain ⟨e2, U2⟩ := splitMod v 2 (by decide) b oneV tr mul;
  obtain ⟨e3, U3⟩ := splitMod v 3 (by decide) b oneV tr mul
  refine ⟨⟨e2⟩, ⟨e3⟩, ?_⟩; let s := indices K
  have lo : 12 ∣ Nat.setGcd s :=
    Nat.dvd_setGcd_iff.mpr fun _ ⟨x, _, E⟩ ↦
      E ▸ (show Nat.Coprime 4 3 by decide).mul_dvd_of_dvd_of_dvd (low2 b e2 x) (low3 b e3 x)
  obtain ⟨d, D⟩ := lo;
  have orig : Nat.setGcd s ∣ ix a := Nat.setGcd_dvd_of_mem ⟨a, prim, rfl⟩;
  rw [D, undeformed b H] at orig
  have rem : d ∣ (b.toMatrix v).det.natAbs := Nat.dvd_of_mul_dvd_mul_left (by decide) orig
  suffices d = 1 by simpa [this] using D
  by_contra bad; obtain ⟨p, P, hp⟩ := Nat.exists_prime_and_dvd bad
  have dp := hp.trans rem; have np2 : p ≠ 2 := fun E ↦ unimod b 2 e2 U2 (E ▸ dp);
  have np3 : p ≠ 3 := fun E ↦ unimod b 3 e3 U3 (E ▸ dp)
  have gt : 4 < p := by by_contra! L; interval_cases p <;> norm_num at *
  let _ : Fact p.Prime := ⟨P⟩;
  have R : finrank ℤ (O K) = 4 := (finrank_eq_card_basis b).trans rfl
  have : Infinite (O K) := Infinite.of_injective (fun n : ℕ ↦ (n : O K)) Nat.cast_injective
  have card : Nat.card (O K ⧸ piIdeal p) = p ^ 4 := by
    rw [← Ideal.absNorm_eq_natCard, piIdeal, Ideal.absNorm_span_natCast, R]
  have nz : piIdeal (K := K) p ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr P.ne_zero)
  obtain ⟨x, G⟩ :=
    QuarticResidues.large p gt (piIdeal p) nz (Ideal.mem_span_singleton_self _) card;
  have avoid := primeAvoid b p G
  have prz := primitive (x := x) prim (fun Z ↦ avoid (Z ▸ dvd_zero p)); apply avoid;
  apply dvd_trans _ (Nat.setGcd_dvd_of_mem (s := s) ⟨x, prz, rfl⟩); rw [D];
  exact dvd_mul_of_dvd_right hp _

end
end ConsecutiveIndex
open ConsecutiveIndex NumberField Polynomial Module

/-- **Complete splitting at two and three and a common index of twelve.**

Let $K$ be generated over the rationals by a root of
$X(X-1)(X-2)(X-3)+6^n$, with $n\geq 3$. For $p=2,3$, the quotient of the ring of integers
by $p$ is a product of four copies of the prime field, so $p$ splits completely. The gcd of
all indices of primitive power orders is exactly twelve. This does not assert that one
generator attains that index.

Source: Keith Conrad, [Dedekind’s Index Theorem](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekind-index-thm.pdf#page=14),
Theorem 5.3 and Example 5.10, gives the splitting conditional on irreducibility and the
criterion for a common prime divisor. The exact valuations, two at 2 and one at 3, follow
from interpolation at the four consecutive integers. -/
public theorem consecutive_quartic_splitting_and_common_index (n : ℕ) (hn : 3 ≤ n) (K : Type*)
    [Field K] [NumberField K] (a : K) (gen : Algebra.adjoin ℚ { a } = ⊤)
    (root : a * (a - 1) * (a - 2) * (a - 3) + 6 ^ n = 0) :
    Nonempty ((𝓞 K ⧸ Ideal.span {(2 : 𝓞 K)}) ≃+* (Fin 4 → ZMod 2)) ∧
      Nonempty ((𝓞 K ⧸ Ideal.span {(3 : 𝓞 K)}) ≃+* (Fin 4 → ZMod 3)) ∧
        Nat.setGcd
            {d : ℕ |
              ∃ x : 𝓞 K,
                Algebra.adjoin ℚ {(x : K)} = ⊤ ∧
                  (Algebra.adjoin ℤ { x }).toSubmodule.toAddSubgroup.index = d} =
          12 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  let q : ℚ[X] := X * (X - 1) * (X - 2) * (X - 3) + C (6 ^ (3 + m));
  have M : q.Monic := by dsimp [q]; monicity!
  have ir : Irreducible q :=
    (consecutive_quartic_dihedral_normal_closure (3 + m) (by omega)).1
  have eq : aeval a q = 0 := by simpa [q, map_ofNat] using root
  let w := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ a) gen; have G : w.gen = a := rfl
  have dim : w.dim = 4 := by
    rw [← w.natDegree_minpoly, G, ← minpoly.eq_of_irreducible_of_monic ir eq M]; dsimp [q];
    compute_degree!
  let β := w.basis.reindex (finCongr dim);
  have B (i : Fin 4) : β i = a ^ i.val := by rw [Basis.reindex_apply, w.basis_eq_pow, G]; rfl
  let t : ℤ := 6 ^ m;
  have E : a * (a - 1) * (a - 2) * (a - 3) + 216 * t = 0 := by
    norm_num [t, pow_add] at root ⊢; exact root
  obtain ⟨h, v, H, T, U⟩ := lagData a t E β B; let a' : 𝓞 K := ⟨a, h⟩
  have oneV : (1 : 𝓞 K) = ∑ i : Fin 4, v i := by
    have h0 := H (0 : Fin 4);
    change a' ^ 0 = (∑ i : Fin 4, (i.val : 𝓞 K) ^ 0 * v i) at h0;
    simpa only [pow_zero, one_mul] using h0
  let b :=
    Module.finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans (w.finrank.trans dim))
  exact total a' gen b v H oneV T U

end MetaMathlibExt
