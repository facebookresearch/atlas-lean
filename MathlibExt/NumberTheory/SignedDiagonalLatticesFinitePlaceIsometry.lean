/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import MathlibExt.NumberTheory.Padics.SumTwoSquares
public import MathlibExt.NumberTheory.Padics.SquareClasses
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic

/-!
# Finite-place isometry of signed diagonal lattices
-/

namespace QuadraticForm
private instance signedDiagonalTwoPrime : Fact (Nat.Prime 2) :=
  ⟨by decide⟩

private abbrev W (R : Type*) (n : ℕ) :=
  Fin n → R

private abbrev weight (R : Type*) [CommRing R] {n : ℕ} (t : ℕ) (i : Fin n) : R :=
  if i.val < t then -1 else 1

private noncomputable abbrev Q (R : Type*) [CommRing R] (n t : ℕ) :=
  QuadraticMap.weightedSumSquares R (weight R (n := n) t)

private lemma evalQ {R : Type*} [CommRing R] {n : ℕ} (t : ℕ) (v : W R n) :
    Q R n t v = ∑ i, weight R t i * (v i) ^ 2 := by
  simp [Q, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, pow_two]

private lemma ordered {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n t u : ℕ} (ht : t ≤ n) (hu : u ≤ n) : (Q R n t).Equivalent (Q R n u) ↔ t = u := by
  have sig (k : ℕ) (hk : k ≤ n) : sigNeg (Q R n k) = k := by
    rw [QuadraticForm.sigNeg_weightedSumSquares]
    have h : {i : Fin n | weight R k i < 0} = {i | i.val < k} := by
      ext i
      change (if i.val < k then (-1 : R) else 1) < 0 ↔ i.val < k
      by_cases h : i.val < k <;> simp [h]
    rw [h, ← Nat.card_coe_set_eq]
    let e : { i : Fin n // i.val < k } ≃ Fin k :=
      { toFun := fun i => ⟨i.val.val, i.property⟩,
        invFun := fun i => ⟨⟨i.val, i.isLt.trans_le hk⟩, i.isLt⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (Nat.card_fin k)
  exact
    ⟨fun h => (sig t ht).symm.trans (h.sigNeg_eq.trans (sig u hu)), fun eq =>
      eq ▸ QuadraticMap.Equivalent.refl _⟩

private noncomputable abbrev rot {R : Type*} [CommRing R] (a b c d : R) (x : W R 4) :
    W R 4 :=
  ![a * x 0 - b * x 1 - c * x 2 - d * x 3, a * x 1 + b * x 0 + c * x 3 - d * x 2,
    a * x 2 - b * x 3 + c * x 0 + d * x 1, a * x 3 + b * x 2 - c * x 1 + d * x 0]

private lemma flipping {R : Type*} [CommRing R] (a b c d : R)
    (norm : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) :
    ∃ e : W R 4 ≃ₗ[R] W R 4, ∀ x, (∑ i, (e x i) ^ 2) = -(∑ i, (x i) ^ 2) := by
  let e : W R 4 ≃ₗ[R] W R 4 :=
    { toFun := rot a b c d, invFun := rot (-a) b c d,
      map_add' := by intro x y; funext i; fin_cases i <;> simp [rot] <;> ring,
      map_smul' := by
        intro k x; funext i
        fin_cases i <;> simp [rot, smul_eq_mul] <;> ring,
      left_inv := by
        intro x; funext i
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
            Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul] <;>
          first
          | linear_combination -(x 0) * norm
          | linear_combination -(x 1) * norm
          | linear_combination -(x 2) * norm
          | linear_combination -(x 3) * norm,
      right_inv := by
        intro x; funext i
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
            Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul] <;>
          first
          | linear_combination -(x 0) * norm
          | linear_combination -(x 1) * norm
          | linear_combination -(x 2) * norm
          | linear_combination -(x 3) * norm }
  refine ⟨e, fun x => ?_⟩; change (∑ i, rot a b c d x i ^ 2) = _
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  change _ + _ + _ + _ = -(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)
  exact
    (euler_four_squares a b c d (x 0) (x 1) (x 2) (x 3)).trans (by rw [norm, neg_one_mul])

private lemma signZero (R : Type*) [CommRing R] :
    weight R (n := 4) 0 = (fun _ => (1 : R)) :=
  funext (fun i => ite_eq_right (Nat.not_lt_zero i.val))

private lemma signFour (R : Type*) [CommRing R] :
    weight R (n := 4) 4 = (fun _ => (-1 : R)) :=
  funext (fun i => ite_eq_left i.isLt)

private lemma dyadicRoot : ∃ a : ℤ_[2], a ^ 2 = -7 := by
  have unit : IsUnit (-7 : ℤ_[2]) := by
    apply PadicInt.isUnit_iff.mpr; rw [norm_neg]
    exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 2 7)
  have h : IsSquare (-7 : ℤ_[2]) :=
    (PadicInt.isSquare_unit_iff_toZModPow_three_eq_one unit.unit).mpr
      (by rw [unit.unit_spec, map_neg, map_ofNat]; decide)
  obtain ⟨a, ha⟩ := h; exact ⟨a, by simpa [pow_two] using ha.symm⟩

private lemma localFour (p : ℕ) [Fact p.Prime] :
    ∃ a b c d : ℤ_[p], a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1 := by
  by_cases two : p = 2
  · subst p; obtain ⟨a, h⟩ := dyadicRoot; exact ⟨a, 1, 1, 2, by rw [h]; norm_num⟩
  · have odd : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left two
    have proof : ∃ a b : ℤ_[p], a ^ 2 + b ^ 2 = -1 := by
      rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h
      · exact PadicInt.exists_sq_add_sq_of_mod_four_eq_one h _
      · apply
          (PadicInt.exists_sq_add_sq_iff_even_valuation h
              (by norm_num : (-1 : ℤ_[p]) ≠ 0)).mpr
        have eq :=
          PadicInt.valuation_mul (show (-1 : ℤ_[p]) ≠ 0 by norm_num)
            (show (-1 : ℤ_[p]) ≠ 0 by norm_num)
        norm_num at eq; exact ⟨0, by omega⟩
    obtain ⟨a, b, h⟩ := proof; exact ⟨a, b, 0, 0, by simpa using h⟩

private def chop (R : Type*) [CommRing R] (a b : ℕ) : W R (a + b) ≃ₗ[R] W R a × W R b
    where
  toFun v := (fun i => v (Fin.castAdd b i), fun i => v (Fin.natAdd a i))
  invFun v := Fin.append v.1 v.2
  left_inv x := by funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  right_inv
    x :=
    Prod.ext (funext fun i => Fin.append_left ..) (funext fun i => Fin.append_right ..)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable abbrev ss {R : Type*} [CommRing R] {n : ℕ} (v : W R n) : R :=
  ∑ i, (v i) ^ 2

private lemma zeroWeight {R : Type*} [CommRing R] {n : ℕ} (v : W R n) :
    Q R n 0 v = ss v := by rw [evalQ]; simp [ss, weight]

private lemma initialBlock {R : Type*} [CommRing R] (a b t : ℕ) (v : W R (a + b)) :
    Q R (a + b) (a + t) v = -ss ((chop R a b v).1) + Q R b t (chop R a b v).2 := by
  rw [evalQ, Fin.sum_univ_add, evalQ, ← Finset.sum_neg_distrib]; apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl; intro i _
    change (if i.val < a + t then (-1 : R) else 1) * _ = -_
    rw [ite_eq_left (by omega : i.val < a + t), neg_one_mul]; rfl
  · apply Finset.sum_congr rfl; intro i _
    change
      (if a + i.val < a + t then (-1 : R) else 1) * _ = (if i.val < t then -1 else 1) * _
    simp only [Nat.add_lt_add_iff_left]; rfl

private lemma plusSplit {R : Type*} [CommRing R] (a b : ℕ) (v : W R (a + b)) :
    ss v = ss (chop R a b v).1 + ss (chop R a b v).2 :=
  Fin.sum_univ_add _

private lemma stepFour {R : Type*} [CommRing R] (e : W R 4 ≃ₗ[R] W R 4)
    (he : ∀ v, ss (e v) = -ss v) (n t : ℕ) (h : t + 4 ≤ n) :
    (Q R n t).Equivalent (Q R n (t + 4)) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h; rw [Nat.add_assoc] at hr; subst n
  let f := chop R t (4 + r); let g := chop R 4 r
  let change4 := g.trans ((e.prodCongr (LinearEquiv.refl R (W R r))).trans g.symm)
  let H := f.trans (((LinearEquiv.refl R (W R t)).prodCongr change4).trans f.symm)
  refine ⟨{ H with map_app' := fun x => ?_ }⟩; change Q R _ (t + 4) (H x) = Q R _ t x
  rw [initialBlock t (4 + r) 4,
    show Q R (t + (4 + r)) t x = -ss (f x).1 + ss (f x).2 from
      (initialBlock t (4 + r) 0 x).trans (by rw [zeroWeight])]
  have one : f (H x) = ((f x).1, change4 (f x).2) := f.apply_symm_apply _
  change -ss (f (H x)).1 + Q R (4 + r) 4 (f (H x)).2 = _; rw [one]
  change -ss (f x).1 + Q R (4 + r) (4 + 0) (change4 (f x).2) = _
  rw [initialBlock 4 r 0, zeroWeight, plusSplit 4 r (f x).2]
  have two : g (change4 (f x).2) = (e (g (f x).2).1, (g (f x).2).2) :=
    g.apply_symm_apply _
  change -ss (f x).1 + (-ss (g (change4 (f x).2)).1 + ss (g (change4 (f x).2)).2) = _
  rw [two]; change -ss (f x).1 + (-ss (e (g (f x).2).1) + ss (g (f x).2).2) = _
  rw [he, neg_neg]

private lemma congruent {R : Type*} [CommRing R] (e : W R 4 ≃ₗ[R] W R 4)
    (he : ∀ v, ss (e v) = -ss v) {n t u : ℕ} (ht : t ≤ n) (hu : u ≤ n)
    (cong : t % 4 = u % 4) : (Q R n t).Equivalent (Q R n u) := by
  have forward {t u : ℕ} (le : t ≤ u) (hu : u ≤ n) (mod : t % 4 = u % 4) :
    (Q R n t).Equivalent (Q R n u) := by
    have ex : ∃ k : ℕ, u = t + 4 * k := ⟨u / 4 - t / 4, by omega⟩; obtain ⟨k, rfl⟩ := ex
    induction k with
    | zero => simp [QuadraticMap.Equivalent.refl]
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc] at hu ⊢
      exact (ih (by omega) (by omega) (by omega)).trans (stepFour e he _ _ hu)
  rcases le_total t u with h | h
  · exact forward h hu cong
  · exact (forward h ht cong.symm).symm

private noncomputable abbrev bil {R : Type*} [CommRing R] {n : ℕ} (t : ℕ) (x y : W R n) :
    R :=
  ∑ i, weight R t i * x i * y i

private lemma polarization {R : Type*} [CommRing R] {n : ℕ} (t : ℕ) (x y : W R n) :
    Q R n t (x + y) - Q R n t x - Q R n t y = 2 * bil t x y := by
  rw [evalQ, evalQ, evalQ, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  change _ * (x i + y i) ^ 2 - _ * x i ^ 2 - _ * y i ^ 2 = _; ring

private abbrev R₂ :=
  ℤ_[2]

private noncomputable abbrev high : R₂ →+* ZMod 8 :=
  PadicInt.toZModPow 3

private noncomputable abbrev low : R₂ →+* ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)).comp high

private lemma signsSum (R : Type*) [CommRing R] {n : ℕ} (t : ℕ) (ht : t ≤ n) :
    (∑ i : Fin n, weight R t i) = (n : R) - 2 * t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; rw [Fin.sum_univ_add]
  have lo (i : Fin t) : weight R t (Fin.castAdd k i) = -1 := ite_eq_left i.isLt
  have hi (i : Fin k) : weight R t (Fin.natAdd t i) = 1 :=
    ite_eq_right (by change ¬t + i.val < t; omega)
  simp only [lo, hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add]
  ring

private lemma mapWeight {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (t : ℕ) (i : Fin n) : f (weight R t i) = weight S t i := by
  dsimp only [weight]
  split_ifs <;> simp

private lemma oddVector {n : ℕ} (t : ℕ) (x : W R₂ n) :
    low (bil t (fun _ => 1) x) = low (Q R₂ n t x) := by
  rw [evalQ, map_sum, map_sum]
  apply Finset.sum_congr rfl; intro i _; simp only [mul_one, map_mul, map_pow]
  rw [show (low (x i)) ^ 2 = low (x i) from (by decide : ∀ a : ZMod 2, a ^ 2 = a) _]

private lemma detected {n t u : ℕ} (ht : t ≤ n) (hu : u ≤ n)
    (eq : (Q R₂ n t).Equivalent (Q R₂ n u)) : t % 4 = u % 4 := by
  classical
  obtain ⟨e⟩ := eq; let v : W R₂ n := fun _ => 1; let w := e v
  have preserves (x y : W R₂ n) : bil u (e x) (e y) = bil t x y := by
    apply mul_left_cancel₀ (by norm_num : (2 : R₂) ≠ 0)
    rw [← polarization, ← polarization, ←
      show e (x + y) = e x + e y from e.toLinearEquiv.map_add x y, e.map_app, e.map_app,
      e.map_app]
  have char (y : W R₂ n) : low (bil u w y) = low (Q R₂ n u y) := by
    obtain ⟨x, rfl⟩ := e.toLinearEquiv.surjective y
    change low (bil u (e v) (e x)) = low (Q R₂ n u (e x)); rw [preserves, e.map_app]
    exact oddVector t x
  have coordinate (i : Fin n) : low (w i) = 1 := by
    let y : W R₂ n := Pi.single i 1; have h := char y
    have d : bil u w y = weight R₂ u i * w i := by
      change (∑ j, weight R₂ u j * w j * y j) = _; rw [Finset.sum_eq_single i]
      · simp [y]
      · intro j _ ne; simp [y, Pi.single_eq_of_ne ne]
      · simp
    have q : Q R₂ n u y = weight R₂ u i := by
      rw [evalQ, Finset.sum_eq_single i]
      · simp [y]
      · intro j _ ne; simp [y, Pi.single_eq_of_ne ne]
      · simp
    rw [d, q, map_mul, mapWeight] at h
    have wt : weight (ZMod 2) u i = 1 := by dsimp [weight]; split_ifs <;> decide
    rwa [wt, one_mul] at h
  have squares (i : Fin n) : (high (w i)) ^ 2 = 1 :=
    (show ∀ z : ZMod 8, ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) z = 1 → z ^ 2 = 1 by
        decide)
      _ (coordinate i)
  have wm : high (Q R₂ n u w) = (n : ZMod 8) - 2 * u := by
    rw [evalQ, map_sum]
    calc
      _ = ∑ i : Fin n, weight (ZMod 8) u i :=
        Finset.sum_congr rfl
          (fun i _ => by rw [map_mul, mapWeight, map_pow, squares, mul_one])
      _ = _ := signsSum _ _ hu
  have vm : high (Q R₂ n t v) = (n : ZMod 8) - 2 * t := by
    rw [evalQ, map_sum]
    calc
      _ = ∑ i : Fin n, weight (ZMod 8) t i :=
        Finset.sum_congr rfl (fun i _ => by simp only [v, one_pow, mul_one, mapWeight])
      _ = _ := signsSum _ _ ht
  have same := wm.symm.trans ((congrArg high (e.map_app v)).trans vm)
  have zero : ((2 * ((t : ℤ) - u) : ℤ) : ZMod 8) = 0 := by
    push_cast
    linear_combination same
  have div := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zero
  change (8 : ℤ) ∣ 2 * ((t : ℤ) - u) at div; omega

/-- **When signed diagonal lattices are isometric at every finite prime.**
Consider two diagonal forms of the same rank, with each coefficient equal to one or minus
one. Over the integers of every prime-adic field the forms are isometric exactly when the
numbers of minus signs agree modulo four. Over the rationals, or over the reals, isometry
instead requires the numbers of minus signs to agree. Rank four is the first discrepancy.

The dyadic necessity uses a characteristic vector: each coordinate of the image of the
all-ones vector is odd, so its squared norm modulo eight is the rank minus twice the
number of minus signs. Sufficiency uses integral quaternion multiplication on blocks of
four coordinates. Its norm multiplier is minus one; at two a quaternion with coordinates
√−7, 1, 1, 2 works. No classification of integral forms or local-to-global implication is
assumed; the only restrictions on the two counts are that they lie between zero and the rank.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, Chapter VIII, Theorem 6.10, p. 255, and the real-signature calculation immediately
before Theorem 6.12, p. 256. The integral finite-place equivalence is a deduction. -/
public theorem signed_diagonal_lattices_finite_place_isometry {n t u : ℕ} (ht : t ≤ n)
    (hu : u ≤ n) :
    let q (R : Type) [CommRing R] (k : ℕ) :=
      QuadraticMap.weightedSumSquares R
        (fun i : Fin n => if i.val < k then (-1 : R) else 1)
    ((∀ (p : ℕ) [Fact p.Prime], (q ℤ_[p] t).Equivalent (q ℤ_[p] u)) ↔ t % 4 = u % 4) ∧
      ((q ℤ_[2] t).Equivalent (q ℤ_[2] u) ↔ t % 4 = u % 4) ∧
        ((q ℚ t).Equivalent (q ℚ u) ↔ t = u) ∧
          ((q ℝ t).Equivalent (q ℝ u) ↔ t = u) ∧
            (n < 4 → (t % 4 = u % 4 ↔ t = u)) ∧
              (∃ a : ℤ_[2], a ^ 2 = -7 ∧ a ^ 2 + 1 ^ 2 + 1 ^ 2 + 2 ^ 2 = -1) ∧
                ((∀ (p : ℕ) [Fact p.Prime],
                    (QuadraticMap.weightedSumSquares ℤ_[p]
                          (fun _ : Fin 4 => (1 : ℤ_[p]))).Equivalent
                      (QuadraticMap.weightedSumSquares ℤ_[p]
                        (fun _ : Fin 4 => (-1 : ℤ_[p])))) ∧
                  ¬(QuadraticMap.weightedSumSquares ℝ
                          (fun _ : Fin 4 => (1 : ℝ))).Equivalent
                      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin 4 => (-1 : ℝ)))) := by
  classical
  intro q
  have build (p : ℕ) [Fact p.Prime] {n t u : ℕ} (ht : t ≤ n) (hu : u ≤ n)
    (eq : t % 4 = u % 4) : (Q ℤ_[p] n t).Equivalent (Q ℤ_[p] n u) := by
    obtain ⟨a, b, c, d, h⟩ := localFour p; obtain ⟨e, he⟩ := flipping a b c d h
    exact congruent e he ht hu eq
  refine
    ⟨⟨fun h => detected ht hu (h 2), fun h p _ => build p ht hu h⟩,
      ⟨detected ht hu, build 2 ht hu⟩, ordered ht hu, ordered ht hu, fun h => by omega,
      ?_, ?_, ?_⟩
  · obtain ⟨a, h⟩ := dyadicRoot; exact ⟨a, h, by rw [h]; norm_num⟩
  · intro p _
    have eq := build p (n := 4) (t := 0) (u := 4) (by decide) (by decide) (by decide)
    simpa only [Q, signZero, signFour] using eq
  · have eq := ordered (R := ℝ) (n := 4) (t := 0) (u := 4) (by decide) (by decide)
    simpa [Q, signZero, signFour] using eq


end QuadraticForm
