/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Int
public import Mathlib.RingTheory.QuadraticAlgebra
public import Mathlib.RingTheory.Conductor
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.QuadraticAlgebra.Integral
import Mathlib.Tactic

/-! # Four orders in a cyclic quartic field -/

namespace MetaMathlibExt
namespace TernaryQuarticOrders
open QuadraticAlgebra Ideal Algebra Module
private abbrev B :=
  QuadraticAlgebra ℤ 10 0

private abbrev F :=
  QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) ((0 : ℤ) : ℚ)

private abbrev O :=
  QuadraticAlgebra B (10 + 3 * omega) 0

private abbrev K :=
  QuadraticAlgebra F (10 + 3 * omega) 0

private abbrev a : O :=
  omega

private abbrev b : O :=
  algebraMap B O omega

private abbrev V (R : Type*) :=
  Fin 4 → R

private def ov (v : V ℤ) : O :=
  ⟨⟨v 0, v 1⟩, ⟨v 2, v 3⟩⟩

private def kv (v : V ℚ) : K :=
  ⟨⟨v 0, v 1⟩, ⟨v 2, v 3⟩⟩

private def vc (x : K) : V ℚ :=
  ![x.re.re, x.re.im, x.im.re, x.im.im]

private def oc (x : O) : V ℤ :=
  ![x.re.re, x.re.im, x.im.re, x.im.im]

private lemma kvc (x : K) : kv (vc x) = x :=
  rfl

private lemma ovc (x : O) : ov (oc x) = x :=
  rfl

private noncomputable abbrev castB :=
  algebraMap B F

private noncomputable def toK : O →+* K
    where
  toFun x := ⟨castB x.re, castB x.im⟩
  map_zero' := by ext <;> simp [castB]
  map_one' := by ext <;> simp [castB]
  map_add' := by intro x y; ext <;> simp [castB]
  map_mul' := by
    intro x y;
    apply QuadraticAlgebra.ext <;> simp [re_mul, im_mul, castB, map_ofNat]

private lemma liftint (x : O) : IsIntegral ℤ (toK x) := by
  let _ : Module.Finite ℤ O := Module.Finite.trans B O
  exact (IsIntegral.of_finite ℤ x).map toK.toIntAlgHom

private abbrev grid (v : V ℚ) : Prop :=
  ∀ i, ∃ z : ℤ, v i = (z : ℚ)

private lemma kv_grid (v : V ℚ) (h : grid v) : ∃ x : O, toK x = kv v := by
  choose z Z using h;
  exact ⟨ov z, by ext <;> simp [ov, kv, toK, castB, Z]⟩

private lemma gridInt {v : V ℚ} (h : grid v) : IsIntegral ℤ (kv v) := by
  obtain ⟨x, X⟩ := kv_grid v h; exact X ▸ liftint x

private lemma fieldModel : IsField K := by
  have hF : IsField F :=
    QuadraticAlgebra.isField_iff_not_isSquare_discr.mpr
      (by
        rw [show QuadraticAlgebra.discr ((10 : ℤ) : ℚ) ((0 : ℤ) : ℚ) = ((40 : ℤ) : ℚ) by
            norm_num [QuadraticAlgebra.discr_def],
          Rat.isSquare_intCast_iff];
        decide +kernel)
  have D :
    QuadraticAlgebra.norm (QuadraticAlgebra.discr (10 + 3 * (omega : F)) 0) =
      ((160 : ℤ) : ℚ) := by
    norm_num [QuadraticAlgebra.norm_def, QuadraticAlgebra.discr_def, re_mul, im_mul, pow_two]
  let _ := hF.toField
  apply QuadraticAlgebra.isField_iff_not_isSquare_discr.mpr
  rintro ⟨x, X⟩; have Z := congrArg QuadraticAlgebra.norm X
  rw [D, map_mul] at Z;
  exact (by rw [Rat.isSquare_intCast_iff]; decide +kernel : ¬IsSquare ((160 : ℤ) : ℚ)) ⟨_, Z⟩

private def n4 {R : Type*} [CommRing R] (x y u v : R) : R :=
  let c := x ^ 2 + 10 * y ^ 2 - 10 * (u ^ 2 + 10 * v ^ 2) - 60 * u * v
  let d := 2 * x * y - 3 * (u ^ 2 + 10 * v ^ 2) - 20 * u * v
  c ^ 2 - 10 * d ^ 2

private lemma normV (v : V ℚ) :
    QuadraticAlgebra.norm (QuadraticAlgebra.norm (kv v)) = n4 (v 0) (v 1) (v 2) (v 3) := by
  simp [kv, QuadraticAlgebra.norm_def, re_mul, im_mul, pow_two, n4]; ring

private lemma normInt {v : V ℚ} (h : IsIntegral ℤ (kv v)) :
    ∃ z : ℤ, n4 (v 0) (v 1) (v 2) (v 3) = (z : ℚ) := by
  have hn : IsIntegral ℤ (QuadraticAlgebra.norm (kv v)) := by
    apply IsIntegral.tower_bot (A := F) QuadraticAlgebra.algebraMap_injective;
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star];
    exact h.mul (QuadraticAlgebra.isIntegral_star_iff.mpr h)
  obtain ⟨z, Z⟩ := QuadraticAlgebra.norm_mem_range_of_isIntegral hn;
  exact ⟨z, (normV v).symm.trans Z.symm⟩

private lemma trI {z : K} (h : IsIntegral ℤ z) : ∃ u : ℤ, 4 * z.re.re = (u : ℚ) := by
  have ht : IsIntegral ℤ (QuadraticAlgebra.trace z) := by
    apply IsIntegral.tower_bot (A := F) QuadraticAlgebra.algebraMap_injective;
    rw [QuadraticAlgebra.algebraMap_trace_eq_add_star];
    exact h.add (QuadraticAlgebra.isIntegral_star_iff.mpr h)
  obtain ⟨u, U⟩ := QuadraticAlgebra.trace_mem_range_of_isIntegral ht; use u;
  convert U.symm using 1; simp [QuadraticAlgebra.trace_def, re_mul]; ring

private lemma bounds {v : V ℚ} (h : IsIntegral ℤ (kv v)) : grid (fun i ↦ 40 * v i) := by
  let z := kv v; obtain ⟨r, R⟩ := trI h; obtain ⟨s, S⟩ := trI (h.mul (liftint b));
  obtain ⟨t, T⟩ := trI (h.mul (liftint a)); obtain ⟨u, U⟩ := trI (h.mul (liftint (a * b)))
  have R' : 4 * v 0 = (r : ℚ) := R
  have S' : 4 * (10 * v 1) = (s : ℚ) := by simpa [kv, toK, castB, b, re_mul, im_mul] using S
  have T' : 4 * (10 * v 2 + 10 * 3 * v 3) = (t : ℚ) := by
    simpa [kv, toK, castB, a, re_mul, im_mul] using T
  have U' : 4 * (10 * (10 * v 3 + 3 * v 2)) = (u : ℚ) := by
    simpa [kv, toK, castB, a, b, re_mul, im_mul] using U
  intro i; fin_cases i
  · exact ⟨10 * r, by push_cast; linarith⟩
  · exact ⟨s, by change 40 * v 1 = (s : ℚ); linear_combination S'⟩
  · exact ⟨10 * t - 3 * u, by push_cast; linarith⟩
  · exact ⟨u - 3 * t, by push_cast; linarith⟩

private lemma sat (p : ℕ) (hp : 0 < p)
    (cert :
      ∀ (x y u v : Fin p),
        (p : ℤ) ^ 4 ∣ n4 (x.val : ℤ) y.val u.val v.val →
          x.val = 0 ∧ y.val = 0 ∧ u.val = 0 ∧ v.val = 0)
    (v : V ℚ) (h : IsIntegral ℤ (kv v)) (g : grid (fun i ↦ p * v i)) : grid v := by
  choose z Z using g
  let q : V ℤ := fun i ↦ z i / (p : ℤ)
  let w : V ℚ := fun i ↦ v i - (q i : ℚ)
  let c : Fin 4 → Fin p := fun i ↦
    ⟨((z i) % (p : ℤ)).toNat, by
      have A := Int.emod_lt_of_pos (z i) (show 0 < (p : ℤ) by exact_mod_cast hp);
      have B := Int.emod_nonneg (z i) (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne'); omega⟩
  have E (i : Fin 4) : (p : ℚ) * w i = (c i).val := by
    have d : (((c i).val : ℕ) : ℤ) = z i % (p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))
    have D := Int.emod_add_mul_ediv (z i) (p : ℤ)
    have Q : ((z i % (p : ℤ) : ℤ) : ℚ) + (p : ℚ) * ((z i / (p : ℤ) : ℤ) : ℚ) = (z i : ℚ) := by
      exact_mod_cast D
    have dc : (((c i).val : ℕ) : ℚ) = ((z i % (p : ℤ) : ℤ) : ℚ) := by exact_mod_cast d
    dsimp [w, q]; rw [dc]; linear_combination Z i - Q
  have W : kv w = kv v - toK (ov q) := by ext <;> simp [kv, ov, toK, castB, w]
  obtain ⟨n, N⟩ := normInt (W ▸ h.sub (liftint (ov q)) : IsIntegral ℤ (kv w))
  have div : (p : ℤ) ^ 4 ∣ n4 ((c 0).val : ℤ) (c 1).val (c 2).val (c 3).val := by
    use n; apply (Int.cast_inj (α := ℚ)).mp
    simp only [n4, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
      Int.cast_natCast, ← E, ← N];
    ring
  obtain ⟨c0, c1, c2, c3⟩ := cert _ _ _ _ div
  intro i; use q i; have C : (c i).val = 0 := by fin_cases i <;> assumption
  have H := E i; rw [C, Nat.cast_zero, mul_eq_zero] at H;
  exact sub_eq_zero.mp (H.resolve_left (by exact_mod_cast hp.ne'))

private lemma scale (n : ℕ) (v : V ℚ) (h : IsIntegral ℤ (kv v)) :
    IsIntegral ℤ (kv (fun i ↦ n * v i)) := by
  have eq : kv (fun i ↦ n * v i) = (n : K) * kv v := by ext <;> simp [kv]
  rw [eq]; exact (isIntegral_natCast n).mul h

private lemma maxO (z : K) : IsIntegral ℤ z ↔ z ∈ Set.range toK := by
  refine ⟨fun H ↦ ?_, fun ⟨x, h⟩ ↦ h ▸ liftint x⟩
  let v := vc z; have h : IsIntegral ℤ (kv v) := H
  have c2 :
    ∀ (x y u w : Fin 2),
      (2 : ℤ) ^ 4 ∣ n4 (x.val : ℤ) y.val u.val w.val →
        x.val = 0 ∧ y.val = 0 ∧ u.val = 0 ∧ w.val = 0 :=
    by decide +kernel
  have c5 :
    ∀ (x y u w : Fin 5),
      (5 : ℤ) ^ 4 ∣ n4 (x.val : ℤ) y.val u.val w.val →
        x.val = 0 ∧ y.val = 0 ∧ u.val = 0 ∧ w.val = 0 :=
    by decide +kernel
  have step (m n : ℕ) (hm : 0 < m)
    (c :
      ∀ (x y u w : Fin m),
        (m : ℤ) ^ 4 ∣ n4 (x.val : ℤ) y.val u.val w.val →
          x.val = 0 ∧ y.val = 0 ∧ u.val = 0 ∧ w.val = 0)
    (G : grid (fun i ↦ ((m * n : ℕ) : ℚ) * v i)) : grid (fun i ↦ n * v i) := by
    apply sat m hm c _ (scale n v h); simpa only [Nat.cast_mul, mul_assoc] using G
  have g20 := step 2 20 (by decide) c2 (by simpa using bounds h);
  have g10 := step 2 10 (by decide) c2 (by simpa using g20);
  have g5 := step 2 5 (by decide) c2 (by simpa using g10)
  apply kv_grid v; simpa using step 5 1 (by decide) c5 (by simpa using g5)

private abbrev k :=
  ZMod 3

private abbrev B₃ :=
  QuadraticAlgebra k ((10 : ℤ) : k) ((0 : ℤ) : k)

private abbrev rB :=
  QuadraticAlgebra.mapRingHom (Int.castRingHom k) (10 : ℤ) 0

private abbrev O₃ :=
  QuadraticAlgebra B₃ (rB (10 + 3 * (omega : B))) (rB 0)

private abbrev rO : O →+* O₃ :=
  QuadraticAlgebra.mapRingHom rB _ _

private instance finiteQA {R : Type*} [Fintype R] {s t : R} :
    Fintype (QuadraticAlgebra R s t) :=
  Fintype.ofEquiv (R × R)
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun z ↦ (z.re, z.im), left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl }

private abbrev H :=
  Fin 2 → Fin 2 → k

private def sign (i : Fin 2) : k :=
  if i = 0 then 1 else -1

private def rv (x : O₃) (i j : Fin 2) : k :=
  x.re.re + sign j * x.re.im + sign i * (x.im.re + sign j * x.im.im)

private def rr : O₃ →+* H where
  toFun := rv
  map_zero' := by decide +kernel
  map_one' := by decide +kernel
  map_add' := by intro x y; funext i j; simp [rv, re_add, im_add]; ring
  map_mul' := by
    intro x y; funext i j
    have c : rB (10 + 3 * (omega : B)) = 1 := by decide +kernel
    have ten : ((10 : ℤ) : k) = 1 := by decide
    fin_cases i <;> fin_cases j <;>
        simp [rv, sign, re_mul, im_mul, c, show (10 : k) = 1 by decide] <;>
      ring

private def red : O →+* H :=
  rr.comp rO

private def rep₃ (z : O₃) : O :=
  ⟨⟨z.re.re.val, z.re.im.val⟩, ⟨z.im.re.val, z.im.im.val⟩⟩

private lemma surj : Function.Surjective red := by
  have Q : ∀ z : O₃, rO (rep₃ z) = z := by decide +kernel
  have R : ∀ h : H, ∃ z : O₃, rr z = h := by decide +kernel
  intro h; obtain ⟨z, Z⟩ := R h; exact ⟨rep₃ z, (congrArg rr (Q z)).trans Z⟩

private lemma ker_three : RingHom.ker red = Ideal.span {(3 : O)} := by
  ext x; rw [RingHom.mem_ker, Ideal.mem_span_singleton]; change rr (rO x) = 0 ↔ _
  have J : ∀ z : O₃, rr z = 0 ↔ z = 0 := by decide +kernel
  rw [J]; constructor
  · intro h; have v (n : ℤ) (H : (n : k) = 0) := (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp H
    obtain ⟨c, C⟩ := v x.re.re (congrArg (fun z : O₃ ↦ z.re.re) h);
    obtain ⟨d, D⟩ := v x.re.im (congrArg (fun z : O₃ ↦ z.re.im) h);
    obtain ⟨e, E⟩ := v x.im.re (congrArg (fun z : O₃ ↦ z.im.re) h);
    obtain ⟨f, F⟩ := v x.im.im (congrArg (fun z : O₃ ↦ z.im.im) h)
    exact ⟨⟨⟨c, d⟩, ⟨e, f⟩⟩, by ext <;> simp [re_mul, im_mul, C, D, E, F]⟩
  · rintro ⟨z, rfl⟩;
    exact (map_mul rO _ _).trans (by rw [show rO (3 : O) = 0 by decide +kernel, zero_mul])

private abbrev powO :=
  Algebra.adjoin ℤ { a }

private def glued (s : Finset (Fin 2)) : Subalgebra ℤ O
    where
  carrier := {x | ∀ i ∈ s, red x i 0 = red x i 1}
  algebraMap_mem' := by intro r i hi; rw [Algebra.algebraMap_eq_smul_one]; simp
  add_mem' := by
    intro x y h g i hi; change red (x + y) i 0 = red (x + y) i 1; rw [map_add];
    exact congrArg₂ (· + ·) (h i hi) (g i hi)
  mul_mem' := by
    intro x y h g i hi; change red (x * y) i 0 = red (x * y) i 1; rw [map_mul];
    exact congrArg₂ (· * ·) (h i hi) (g i hi)

private lemma memGl (s : Finset (Fin 2)) (x : O) :
    x ∈ glued s ↔ ∀ i ∈ s, red x i 0 = red x i 1 :=
  Iff.rfl

private lemma pow_eq : powO = glued Finset.univ := by
  apply le_antisymm
  · apply Algebra.adjoin_le; rintro x (rfl : x = a);
    exact (by decide +kernel : ∀ i ∈ (Finset.univ : Finset (Fin 2)), red a i 0 = red a i 1)
  · intro x h;
    have rule : ∀ z : O₃, (∀ i : Fin 2, rr z i 0 = rr z i 1) → z.re.im = 0 ∧ z.im.im = 0 := by
      decide +kernel
    obtain ⟨Y, Z⟩ := rule (rO x) (fun i ↦ h i (Finset.mem_univ _))
    obtain ⟨u, U⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.re.im 3).mp Y;
    obtain ⟨v, V⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.im.im 3).mp Z
    have A : a ∈ powO := Algebra.subset_adjoin (Set.mem_singleton _);
    have J : 3 * b ∈ powO := by
      rw [show 3 * b = a ^ 2 - 10 by decide +kernel];
      exact powO.sub_mem (powO.pow_mem A _) (powO.natCast_mem _)
    have eq :
      x = (x.re.re : O) + (u : O) * (3 * b) + (x.im.re : O) * a + (v : O) * (3 * b) * a := by
      ext <;> simp [a, b, re_mul, im_mul, U, V] <;> ring
    rw [eq];
    exact
      powO.add_mem
        (powO.add_mem
          (powO.add_mem (powO.intCast_mem _) (powO.mul_mem (powO.intCast_mem _) J))
          (powO.mul_mem (powO.intCast_mem _) A))
        (powO.mul_mem (powO.mul_mem (powO.intCast_mem _) J) A)

private lemma same_mem {U : Subalgebra ℤ O} (h : powO ≤ U) {x y : O} (e : red x = red y)
    (hy : y ∈ U) : x ∈ U := by
  have S : x - y ∈ powO := by rw [pow_eq, memGl, map_sub, e, sub_self]; simp
  exact (sub_add_cancel x y) ▸ U.add_mem (h S) hy

private noncomputable def flag (U : Subalgebra ℤ O) : Finset (Fin 2) := by
  classical exact Finset.univ.filter (fun i ↦ ∀ x ∈ U, red x i 0 = red x i 1)

private lemma diagLift (f : Fin 2 → k) : ∃ x ∈ powO, red x = (fun i _ ↦ f i) := by
  obtain ⟨x, X⟩ := surj (fun i _ ↦ f i); exact ⟨x, by rw [pow_eq, memGl, X]; simp, X⟩

private lemma classify (U : Subalgebra ℤ O) (H : powO ≤ U) : U = glued (flag U) := by
  classical
  have iff (i : Fin 2) : i ∈ flag U ↔ ∀ x ∈ U, red x i 0 = red x i 1 := by simp [flag]
  apply le_antisymm
  · intro x hx i hi; exact ((iff i).mp hi) x hx
  · intro x hx
    have pick (i : Fin 2) : ∃ v ∈ U, red v i 0 = red v i 1 → red x i 0 = red x i 1 := by
      by_cases h : i ∈ flag U
      · exact ⟨0, U.zero_mem, fun _ ↦ hx i h⟩
      · rw [iff] at h; push Not at h; obtain ⟨v, V, N⟩ := h; exact ⟨v, V, fun q ↦ (N q).elim⟩
    choose v hv condition using pick
    have interp : ∀ p q r t : k, (p = q → r = t) → ∃ c d : k, c + d * p = r ∧ c + d * q = t :=
      by decide +kernel
    choose c d hc using fun i ↦ interp _ _ _ _ (condition i)
    obtain ⟨y, Y, E⟩ := diagLift c
    obtain ⟨d0, D0, F0⟩ := diagLift (fun i ↦ if i = 0 then d 0 else 0)
    obtain ⟨d1, D1, F1⟩ := diagLift (fun i ↦ if i = 1 then d 1 else 0)
    apply
      same_mem H (y := y + d0 * v 0 + d1 * v 1) _
        (U.add_mem (U.add_mem (H Y) (U.mul_mem (H D0) (hv 0))) (U.mul_mem (H D1) (hv 1)))
    rw [map_add, map_add, map_mul, map_mul, E, F0, F1]; funext i j;
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Pi.add_apply, Pi.mul_apply,
        ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, add_zero] <;>
      first
      | exact (hc _).1.symm
      | exact (hc _).2.symm

private lemma flagGlued (s : Finset (Fin 2)) : flag (glued s) = s := by
  classical
  ext i; simp only [flag, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
  · intro h; by_contra N; obtain ⟨x, X⟩ := surj (fun l j ↦ if l = i ∧ j = 0 then 1 else 0)
    have H : x ∈ glued s := by intro l hl; have L : l ≠ i := fun e ↦ N (e ▸ hl); simp [X, L]
    have Y := h x H; simp [X] at Y
  · intro hi x hx; exact hx i hi

private def diff (s : Finset (Fin 2)) : O →+ (s → k)
    where
  toFun x i := red x i 0 - red x i 1
  map_zero' := by ext i; simp
  map_add' := by intro x y; ext i; simp; ring

private lemma idx (s : Finset (Fin 2)) :
    (glued s).toSubmodule.toAddSubgroup.index = 3 ^ s.card := by
  classical
  have ker : (glued s).toSubmodule.toAddSubgroup = (diff s).ker := by
    ext x; change (∀ i ∈ s, red x i 0 = red x i 1) ↔ (fun i : s ↦ red x i 0 - red x i 1) = 0
    constructor
    · intro h; funext i; exact sub_eq_zero.mpr (h _ i.2)
    · intro h i hi; exact sub_eq_zero.mp (congrFun h ⟨i, hi⟩)
  have U : Function.Surjective (diff s) := by
    intro h;
    obtain ⟨x, X⟩ := surj (fun i j ↦ if e : i ∈ s then if j = 0 then h ⟨i, e⟩ else 0 else 0)
    refine ⟨x, ?_⟩; funext i; change red x i 0 - red x i 1 = _; simp [X, i.2]
  rw [ker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr U, AddSubgroup.card_top,
    Nat.card_eq_fintype_card];
  simp

private def hom (i j : Fin 2) : O →+* k :=
  (Pi.evalRingHom _ j).comp ((Pi.evalRingHom _ i).comp red)

private abbrev prim (i j : Fin 2) :=
  RingHom.ker (hom i j)

private lemma comax (i : Fin 2) : IsCoprime (prim i 0) (prim i 1) := by
  apply Ideal.isCoprime_iff_sup_eq.mpr; apply (Ideal.eq_top_iff_one _).mpr
  obtain ⟨x, X⟩ := surj (fun _ j ↦ if j = 0 then 0 else 1)
  have u : x ∈ prim i 0 := by change red x i 0 = 0; simp [X]
  have v : 1 - x ∈ prim i 1 := by change red (1 - x) i 1 = 0; rw [map_sub, map_one, X]; simp
  exact Submodule.mem_sup.mpr ⟨x, u, 1 - x, v, by abel⟩

private lemma conductorG (s : Finset (Fin 2)) (x : O) :
    (∀ y : O, x * y ∈ glued s) ↔ ∀ i ∈ s, x ∈ prim i 0 * prim i 1 := by
  constructor
  · intro h i hi; rw [Ideal.mul_eq_inf_of_isCoprime (comax i)]
    obtain ⟨y, Y⟩ := surj (fun _ j ↦ if j = 0 then 1 else 0);
    obtain ⟨z, Z⟩ := surj (fun _ j ↦ if j = 0 then 0 else 1)
    have A := h y i hi; have B := h z i hi; rw [map_mul, Y] at A; rw [map_mul, Z] at B
    change red x i 0 = 0 ∧ red x i 1 = 0; constructor
    · simpa using A
    · simpa using B.symm
  · intro g y i hi; have t := g i hi; rw [Ideal.mul_eq_inf_of_isCoprime (comax i)] at t
    change red x i 0 = 0 ∧ red x i 1 = 0 at t; rw [map_mul];
    change red x i 0 * red y i 0 = red x i 1 * red y i 1; rw [t.1, t.2, zero_mul, zero_mul]

private lemma cond3 : conductor ℤ a = Ideal.span {(3 : O)} := by
  rw [← ker_three]; ext x; rw [mem_conductor_iff]; change (∀ y, x * y ∈ powO) ↔ red x = 0
  rw [pow_eq, conductorG]; constructor
  · intro g; funext i j; have h := g i (Finset.mem_univ _);
    rw [Ideal.mul_eq_inf_of_isCoprime (comax i)] at h; fin_cases j
    · exact h.1
    · exact h.2
  · intro g i hi; rw [Ideal.mul_eq_inf_of_isCoprime (comax i)];
    change red x i 0 = 0 ∧ red x i 1 = 0; rw [g]; exact ⟨rfl, rfl⟩

private lemma maxP (i j : Fin 2) : (prim i j).IsMaximal := by
  have s : Function.Surjective (hom i j) := by
    intro u; obtain ⟨x, X⟩ := surj (fun _ _ ↦ u);
    exact ⟨x, congrFun (congrFun X i) j⟩
  exact RingHom.ker_isMaximal_of_surjective (hom i j) s

private noncomputable def basis : Module.Basis (Fin 4) ℤ O :=
  Module.Basis.ofEquivFun
    ({ toFun := oc, invFun := ov, left_inv := ovc,
          right_inv := by intro x; ext i; fin_cases i <;> rfl,
          map_add' := by intro x y; ext i; fin_cases i <;> rfl } :
        O ≃+ V ℤ).toIntLinearEquiv

private lemma basisEq : ⇑basis = ![1, b, a, a * b] := by
  rw [basis, Module.Basis.coe_ofEquivFun]; funext i; fin_cases i <;> decide +kernel

private def cycHom : K →+* K
    where
  toFun z := ⟨star z.re, star z.im * ((omega : F) - 3)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' := by intro x y; apply QuadraticAlgebra.ext <;> simp [add_mul]
  map_mul' := by
    intro x y
    have J : star (10 + 3 * (omega : F)) = (10 + 3 * omega) * (omega - 3) ^ 2 := by
      ext <;> norm_num [star, re_mul, im_mul, pow_two]
    apply QuadraticAlgebra.ext <;> simp [re_mul, im_mul, J, star_add, star_mul, pow_two] <;>
      ring

private lemma cyc2 (z : K) : cycHom (cycHom z) = ⟨z.re, -z.im⟩ := by
  have J : star ((omega : F) - 3) * (omega - 3) = -1 := by
    ext <;> norm_num [star, re_mul, im_mul]
  apply QuadraticAlgebra.ext
  · change star (star z.re) = _; rw [star_star]
  · change star (star z.im * (omega - 3)) * (omega - 3) = _; rw [star_mul, star_star];
    linear_combination z.im * J

private def cycE : K ≃+* K where
  __ := cycHom
  invFun x := cycHom (cycHom (cycHom x))
  left_inv x := by change cycHom (cycHom (cycHom (cycHom x))) = x; rw [cyc2, cyc2]; simp
  right_inv x := by change cycHom (cycHom (cycHom (cycHom x))) = x; rw [cyc2, cyc2]; simp

private lemma cyclic :
    (∀ z : K, cycE (cycE (cycE (cycE z))) = z) ∧ cycE (cycE (omega : K)) ≠ omega := by
  constructor
  · intro z; change cycHom (cycHom (cycHom (cycHom z))) = _; simp only [cyc2, neg_neg]
  · change cycHom (cycHom (omega : K)) ≠ _; rw [cyc2]; intro h;
    have H := congrArg (fun z : K ↦ z.im.re) h; norm_num at H

end TernaryQuarticOrders
open TernaryQuarticOrders QuadraticAlgebra Ideal Module

/-- **The maximal order of the cyclic quartic with polynomial $X^4-20X^2+10$.**

Write $b^2=10$ and $a^2=10+3b$. The field has an automorphism of order four, and its full
ring of integers has basis $1,b,a,ab$. The powers of $a$ generate an order of index nine
with conductor three times the maximal order.

Source: Keith Conrad, [Dedekind’s Index Theorem](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekind-index-thm.pdf#page=4),
Examples 1.3 and 2.8, identifies the index prime. The basis, index and conductor follow
from the absolute trace and norm and the four residue maps at three. -/
public theorem cyclic_quartic_maximal_order_at_three :
    let B := QuadraticAlgebra ℤ 10 0
    let O := QuadraticAlgebra B (10 + 3 * omega) 0
    let F := QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) ((0 : ℤ) : ℚ)
    let K := QuadraticAlgebra F (10 + 3 * omega) 0
    let a : O := omega;
    let b : O := algebraMap B O omega
    IsField K ∧
      (∃ τ : K ≃+* K, (∀ z, τ (τ (τ (τ z))) = z) ∧ τ (τ (omega : K)) ≠ omega) ∧
        a ^ 4 - 20 * a ^ 2 + 10 = 0 ∧
          a ^ 2 = 10 + 3 * b ∧
            b ^ 2 = 10 ∧
              (∃ f : O →+* K,
                  Function.Injective f ∧
                    f a = omega ∧
                      f b = algebraMap F K omega ∧
                        ∀ z : K, IsIntegral ℤ z ↔ z ∈ Set.range f) ∧
                (∃ β : Basis (Fin 4) ℤ O, ⇑β = ![1, b, a, a * b]) ∧
                  (Algebra.adjoin ℤ { a }).toSubmodule.toAddSubgroup.index = 9 ∧
                    conductor ℤ a = Ideal.span {(3 : O)} := by
  intro B' O' F' K' a' b'
  refine
    ⟨fieldModel, ⟨cycE, cyclic⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      ⟨toK, ?_, rfl, rfl, maxO⟩, ⟨basis, basisEq⟩, ?_, cond3⟩
  · intro x y h; apply QuadraticAlgebra.ext
    · exact FaithfulSMul.algebraMap_injective B F (congrArg QuadraticAlgebra.re h)
    · exact FaithfulSMul.algebraMap_injective B F (congrArg QuadraticAlgebra.im h)
  · change powO.toSubmodule.toAddSubgroup.index = 9; rw [pow_eq, idx]; decide

/-- **The four overorders and their conductors at three.**

Reduction at three gives four coordinates, with independent signs of $a$ and $b$.
For each sign of $a$ one may either identify the two $b$-coordinates or keep them separate.
These four choices give all orders containing the powers of $a$, exactly once. Each
identification contributes a factor of three to the index. For one identified pair its
conductor is the product of the two maximal ideals belonging to the pair.

Source: Keith Conrad, [Dedekind’s Index Theorem](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekind-index-thm.pdf#page=4),
Example 2.8, gives the repeated factors modulo three. The residue coordinates, the four
orders and their conductors are derived here. -/
public theorem four_overorders_cyclic_quartic_at_three :
    let B := QuadraticAlgebra ℤ 10 0;
    let O := QuadraticAlgebra B (10 + 3 * omega) 0
    let a : O := omega;
    let b : O := algebraMap B O omega
    let S := Algebra.adjoin ℤ { a };
    let k := ZMod 3
    ∃ (r : O →+* (Fin 2 → Fin 2 → k)) (U : Finset (Fin 2) → Subalgebra ℤ O) (P :
      Fin 2 → Fin 2 → Ideal O),
      Function.Surjective r ∧
        RingHom.ker r = Ideal.span {(3 : O)} ∧
          (∀ i j, r a i j = (if i = 0 then 1 else -1) ∧ r b i j = (if j = 0 then 1 else -1)) ∧
            (∀ i j, (P i j).IsMaximal ∧ ∀ x, x ∈ P i j ↔ r x i j = 0) ∧
              (∀ s x, x ∈ U s ↔ ∀ i ∈ s, r x i 0 = r x i 1) ∧
                S = U Finset.univ ∧
                  Function.Injective U ∧
                    (∀ V : Subalgebra ℤ O, S ≤ V ↔ ∃ s, V = U s) ∧
                      ∀ s,
                        (U s).toSubmodule.toAddSubgroup.index = 3 ^ s.card ∧
                          ∀ x, (∀ y : O, x * y ∈ U s) ↔ ∀ i ∈ s, x ∈ P i 0 * P i 1 := by
  intro B' O' a' b' S' k'
  refine
    ⟨red, glued, prim, surj, ker_three, by decide +kernel, fun i j ↦
      ⟨maxP i j, fun _ ↦ Iff.rfl⟩, memGl, pow_eq, ?_, ?_, fun s ↦ ⟨idx s, conductorG s⟩⟩
  · intro s t H; simpa only [flagGlued] using congrArg flag H
  · intro V; constructor
    · intro h; exact ⟨_, classify V h⟩
    · rintro ⟨s, rfl⟩; change powO ≤ glued s; rw [pow_eq]; intro x hx i hi;
      exact hx i (Finset.mem_univ _)

end MetaMathlibExt
