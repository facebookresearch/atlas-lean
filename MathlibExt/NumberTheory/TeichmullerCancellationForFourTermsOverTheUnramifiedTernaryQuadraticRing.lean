/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Four Teichmüller terms over the unramified quadratic extension at three
-/
namespace TernaryTeichmullerCancellation
open Polynomial Finset
private instance primeThree : Fact (Nat.Prime 3) :=
  ⟨by decide⟩

private abbrev Q (A : Type*) [CommRing A] :=
  QuadraticAlgebra A (-1) 0

private abbrev Z :=
  ℤ_[3]

private abbrev R :=
  Q Z

private abbrev k :=
  Q (ZMod 3)

private abbrev W :=
  Q (ZMod 81)

private abbrev I :=
  Fin 9

private abbrev J :=
  Fin 4

private def liftMap {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) : Q A →+* Q B
    where
  toFun v := ⟨f v.re, f v.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

private noncomputable def r81 : R →+* W :=
  liftMap (PadicInt.toZModPow 4)

private def down : W →+* k :=
  liftMap (ZMod.castHom (by decide : 3 ∣ 81) _)

private noncomputable def red : R →+* k :=
  down.comp r81

private lemma root : ∃ s : Z, 2 * s ^ 2 + 1 = 0 ∧ PadicInt.toZModPow 4 s = 70 := by
  let f : ℤ[X] := C 2 * X ^ 2 + 1
  have val (x : Z) : aeval x f = 2 * x ^ 2 + 1 := by
    unfold f
    rw [map_add, map_mul, map_pow, aeval_C, aeval_X, map_one]; norm_num
  have d : aeval (1 : Z) f.derivative = 4 := by
    unfold f
    rw [derivative_add, derivative_C_mul, derivative_X_pow, derivative_one, add_zero,
      map_mul, aeval_C, map_mul, map_ofNat, map_pow, aeval_X]
    norm_num; rw [map_ofNat]; norm_num
  have dn : ‖(4 : Z)‖ = 1 := by
    exact (PadicInt.norm_natCast_eq_one_iff (p := 3) (n := 4)).mpr (by decide)
  have hh : ‖aeval (1 : Z) f‖ < ‖aeval (1 : Z) f.derivative‖ ^ 2 := by
    rw [d, dn, val]
    norm_num
    exact_mod_cast (PadicInt.norm_natCast_lt_one_iff (p := 3) (n := 3)).mpr (by decide)
  obtain ⟨s, e, h, _, _⟩ := hensels_lemma hh; rw [val] at e
  rw [d, dn, PadicInt.norm_lt_one_iff_dvd] at h; obtain ⟨u, hu⟩ := h
  let g : Z →+* ZMod 81 := PadicInt.toZModPow 4; have z := congrArg g e
  have c := congrArg g hu; change g (2 * s ^ 2 + 1) = g 0 at z
  change g (s - 1) = g (3 * u) at c
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, map_ofNat] at z c
  exact
    ⟨s, e,
      (by decide +kernel : ∀ x y : ZMod 81, 2 * x ^ 2 + 1 = 0 → x - 1 = 3 * y → x = 70) _
        _ z c⟩

private def table : I → W :=
  ![⟨0, 0⟩, ⟨1, 0⟩, ⟨70, 70⟩, ⟨0, 80⟩, ⟨70, 11⟩, ⟨80, 0⟩, ⟨11, 11⟩, ⟨0, 1⟩, ⟨11, 70⟩]

private def residues (i : I) : k :=
  down (table i)

private def idx (x : k) : I :=
  Fin.ofNat 9 ((#[0, 1, 5, 7, 2, 8, 3, 4, 6] : Array ℕ).getD (x.re.val + 3 * x.im.val) 0)

private lemma indexOK : (∀ x : k, residues (idx x) = x) ∧ ∀ i : I, idx (residues i) = i := by
  constructor
  · rintro ⟨a, b⟩
    exact (by decide +kernel : ∀ a b : ZMod 3, residues (idx ⟨a, b⟩) = ⟨a, b⟩) a b
  · decide +kernel

private def E : I ≃ k :=
  ⟨residues, idx, indexOK.2, indexOK.1⟩

private def product (a b : I) : I :=
  if a = 0 ∨ b = 0 then 0 else Fin.ofNat 9 (1 + (a.val + b.val - 2) % 8)

private lemma eMul :
    (∀ a b : I, E (product a b) = E a * E b) ∧ E 0 = 0 ∧ E 1 = 1 ∧ E 5 = -1 := by
  decide +kernel

private def normalized (v : J → I) : Prop :=
  ∃ j : J, v j = 1 ∧ ∀ l : J, l < j → v l = 0

private def size (v : J → I) : ℕ :=
  let w := table (v 0) + 2 * table (v 1) + 3 * table (v 2) + 21 * table (v 3)
  if w.re.val % 3 ≠ 0 ∨ w.im.val % 3 ≠ 0 then 0
  else
    if w.re.val % 9 ≠ 0 ∨ w.im.val % 9 ≠ 0 then 1
    else if w.re.val % 27 ≠ 0 ∨ w.im.val % 27 ≠ 0 then 2 else if w ≠ 0 then 3 else 4

private abbrev N :=
  Fin 820

private def digit (n : ℕ) : I :=
  Fin.ofNat 9 n

private def rep (i : N) : J → I :=
  let n := i.val
  if n < 729 then ![1, digit (n / 81), digit (n / 9), digit n]
  else
    if n < 810 then ![0, 1, digit ((n - 729) / 9), digit (n - 729)]
    else if n < 819 then ![0, 0, 1, digit (n - 810)] else ![0, 0, 0, 1]

private def rev (v : J → I) : N :=
  Fin.ofNat 820
    (if v 0 = 1 then 81 * (v 1).val + 9 * (v 2).val + (v 3).val
    else
      if v 1 = 1 then 729 + 9 * (v 2).val + (v 3).val
      else if v 2 = 1 then 810 + (v 3).val else 819)

private instance instNormalized (v : J → I) : Decidable (normalized v) := by
  unfold normalized; infer_instance

private lemma repOK : ∀ i : N, normalized (rep i) ∧ rev (rep i) = i := by decide +kernel

private lemma revOK (v : J → I) (h : normalized v) : rep (rev v) = v := by
  have z (a b c d : I) :
    normalized ![a, b, c, d] → rep (rev ![a, b, c, d]) = ![a, b, c, d] := by
    fin_cases a <;> revert b c d <;> decide +kernel
  have eq : v = ![v 0, v 1, v 2, v 3] := by funext j; fin_cases j <;> rfl
  exact ((congrArg (fun x => rep (rev x)) eq).trans (z _ _ _ _ (eq ▸ h))).trans eq.symm

private lemma counts (j : Fin 5) :
    (univ.filter (fun i : N => size (rep i) = j.val)).card =
      (![729, 81, 8, 1, 1] : Fin 5 → ℕ) j :=
  by fin_cases j <;> decide +kernel

private lemma rare :
    ∀ i : N,
      (size (rep i) = 3 ↔ rep i = ![1, 1, 1, 1]) ∧
        (size (rep i) = 4 ↔ rep i = ![1, 1, 5, 0]) :=
  by decide +kernel

private noncomputable def ζ (s : Z) : R :=
  ⟨s, s⟩

private lemma z4 (s : Z) (e : 2 * s ^ 2 + 1 = 0) : ζ s ^ 4 = -1 := by
  have z : ζ s ^ 2 = (⟨0, -1⟩ : R) := by
    apply QuadraticAlgebra.ext
    · rw [pow_two, QuadraticAlgebra.re_mul]; change s * s + (-1) * s * s = 0; ring
    · rw [pow_two, QuadraticAlgebra.im_mul]; change s * s + s * s + 0 * s * s = -1
      linear_combination e
  rw [show 4 = 2 * 2 by
  decide, pow_mul, z]
  apply QuadraticAlgebra.ext <;>
    norm_num [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private noncomputable def term (s : Z) (i : I) : R :=
  if i = 0 then 0 else ζ s ^ (i.val - 1)

private def t81 (i : I) : W :=
  if i = 0 then 0 else (⟨70, 70⟩ : W) ^ (i.val - 1)

private lemma tMap (s : Z) (e : PadicInt.toZModPow 4 s = 70) (i : I) :
    r81 (term s i) = table i := by
  have eq : r81 (ζ s) = (⟨70, 70⟩ : W) := by ext <;> exact e
  have h : r81 (term s i) = t81 i := by unfold term t81; split_ifs <;> simp [eq]
  exact h.trans ((by decide +kernel : ∀ j : I, t81 j = table j) i)

private lemma tMul (s : Z) (e : 2 * s ^ 2 + 1 = 0) (i j : I) :
    term s (product i j) = term s i * term s j := by
  have z : ζ s ^ 8 = 1 := by rw [show 8 = 4 * 2 by decide, pow_mul, z4 s e]; norm_num
  by_cases a : i = 0
  · subst i; simp [product, term]
  by_cases b : j = 0
  · subst j; simp [product, term]
  have h : (product i j) ≠ 0 ∧ (product i j).val - 1 = ((i.val - 1) + (j.val - 1)) % 8 :=
    (by decide +kernel :
        ∀ i j : I,
          i ≠ 0 →
            j ≠ 0 →
              (product i j) ≠ 0 ∧ (product i j).val - 1 = ((i.val - 1) + (j.val - 1)) % 8)
      i j a b
  simp only [term, ite_eq_right h.1, ite_eq_right a, ite_eq_right b, h.2, ← pow_add]
  let n := (i.val - 1) + (j.val - 1); change ζ s ^ (n % 8) = ζ s ^ n
  conv_rhs => rw [← Nat.mod_add_div n 8, pow_add, pow_mul, z, one_pow, mul_one]

private def value (v : J → I) : W :=
  table (v 0) + 2 * table (v 1) + 3 * table (v 2) + 21 * table (v 3)

private def mods (n : ℕ) (v : W) : Prop :=
  3 ^ n ∣ v.re.val ∧ 3 ^ n ∣ v.im.val

private instance instMods (n : ℕ) (v : W) : Decidable (mods n v) := by
  unfold mods
  infer_instance

private def level (v : W) : ℕ :=
  if v.re.val % 3 ≠ 0 ∨ v.im.val % 3 ≠ 0 then 0
  else
    if v.re.val % 9 ≠ 0 ∨ v.im.val % 9 ≠ 0 then 1
    else if v.re.val % 27 ≠ 0 ∨ v.im.val % 27 ≠ 0 then 2 else if v ≠ 0 then 3 else 4

private lemma levelSpec (v : W) (j : Fin 5) : mods j.val v ↔ j.val ≤ level v := by
  obtain ⟨a, b⟩ := v; fin_cases j <;> revert a b <;> decide +kernel

private lemma divCoord (x : Z) (j : Fin 5) :
    (3 : Z) ^ j.val ∣ x ↔ 3 ^ j.val ∣ (PadicInt.toZModPow 4 x).val := by
  have h : j.val ≤ 4 := by omega
  have ker :
    RingHom.ker (PadicInt.toZModPow (p := 3) j.val) = Ideal.span {((3 : Z) ^ j.val)} := by
    simpa only [Nat.cast_ofNat] using (PadicInt.ker_toZModPow (p := 3) j.val)
  rw [← Ideal.mem_span_singleton, ← ker, RingHom.mem_ker, ←
    PadicInt.cast_toZModPow j.val 4 h]
  change ZMod.cast (PadicInt.toZModPow 4 x) = (0 : ZMod (3 ^ j.val)) ↔ _
  rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

private lemma divR (z : R) (j : Fin 5) : (3 : R) ^ j.val ∣ z ↔ mods j.val (r81 z) := by
  have a : (3 : R) ^ j.val = algebraMap Z R ((3 : Z) ^ j.val) := by
    rw [map_pow, map_ofNat]
  rw [a]; change (∃ v : R, z = algebraMap Z R ((3 : Z) ^ j.val) * v) ↔ _
  change _ ↔ _ ∣ (PadicInt.toZModPow 4 z.re).val ∧ _ ∣ (PadicInt.toZModPow 4 z.im).val
  rw [← divCoord, ← divCoord]; constructor
  · rintro ⟨v, rfl⟩; refine ⟨⟨v.re, ?_⟩, ⟨v.im, ?_⟩⟩
    · change ((⟨(3 : Z) ^ j.val, 0⟩ : R) * v).re = _; rw [QuadraticAlgebra.re_mul]; simp
    · change ((⟨(3 : Z) ^ j.val, 0⟩ : R) * v).im = _; rw [QuadraticAlgebra.im_mul]; simp
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; refine ⟨⟨a, b⟩, ?_⟩
    change z = (⟨(3 : Z) ^ j.val, 0⟩ : R) * ⟨a, b⟩; apply QuadraticAlgebra.ext
    · rw [QuadraticAlgebra.re_mul]; simpa only [mul_zero, zero_mul, add_zero] using ha
    · rw [QuadraticAlgebra.im_mul]; simpa only [mul_zero, zero_mul, add_zero] using hb

private def normK (v : J → k) : Prop :=
  ∃ j : J, v j = 1 ∧ ∀ l : J, l < j → v l = 0

private def profile (i : N) : J → k :=
  E ∘ rep i

private lemma normE (v : J → I) : normK (E ∘ v) ↔ normalized v := by
  unfold normK normalized
  change (∃ j : J, E (v j) = 1 ∧ ∀ l : J, l < j → E (v l) = 0) ↔ _
  simp only [← eMul.2.2.1, ← eMul.2.1, E.injective.eq_iff]

private lemma complete (v : J → k) : normK v ↔ ∃! i : N, profile i = v := by
  let u := E.symm ∘ v; have eu : E ∘ u = v := by funext j; exact E.apply_symm_apply _
  constructor
  · intro h; have n := (normE u).mp (eu.symm ▸ h); refine ⟨rev u, ?_, ?_⟩
    · change E ∘ rep (rev u) = v; rw [revOK u n, eu]
    · intro i hi
      have e : rep i = u := by
        funext j; apply E.injective
        exact (congrFun hi j).trans (congrFun eu j).symm
      exact (repOK i).2.symm.trans (congrArg rev e)
  · rintro ⟨i, rfl, _⟩; exact (normE _).mpr (repOK i).1

private noncomputable def T (s : Z) (x : k) : R :=
  term s (E.symm x)

private lemma atTerm (s : Z) (i : I) : T s (E i) = term s i := by
  unfold T
  rw [Equiv.symm_apply_apply]

private def linear {A : Type*} [CommRing A] (f : k → A) (v : J → k) : A :=
  f (v 0) + 2 * f (v 1) + 3 * f (v 2) + 21 * f (v 3)

private lemma reducedValue (s : Z) (e : PadicInt.toZModPow 4 s = 70) (i : N) :
    r81 (linear (T s) (profile i)) = value (rep i) := by
  unfold linear value profile
  simp only [Function.comp_apply, atTerm, map_add, map_mul, map_ofNat, tMap s e]

private lemma termOne (s : Z) : T s 1 = 1 := by rw [← eMul.2.2.1, atTerm]; simp [term]

private lemma termZero (s : Z) : T s 0 = 0 := by rw [← eMul.2.1, atTerm]; simp [term]

private lemma termProd (s : Z) (h : 2 * s ^ 2 + 1 = 0) (a b : k) :
    T s (a * b) = T s a * T s b := by
  obtain ⟨u, rfl⟩ := E.surjective a
  obtain ⟨v, rfl⟩ := E.surjective b; rw [← eMul.1, atTerm, atTerm, atTerm, tMul s h]

private lemma ninth (s : Z) (h : 2 * s ^ 2 + 1 = 0) (x : k) : T s x ^ 9 = T s x := by
  obtain ⟨i, rfl⟩ := E.surjective x; rw [atTerm]; unfold term; split_ifs
  · norm_num
  · have e : ζ s ^ 8 = 1 := by rw [show 8 = 4 * 2 by decide, pow_mul, z4 s h]; norm_num
    rw [pow_succ, ← pow_mul, Nat.mul_comm, pow_mul, e, one_pow, one_mul]

private lemma shape (i : N) (j : Fin 5) (s : Z) (e : PadicInt.toZModPow 4 s = 70) :
    (3 : R) ^ j.val ∣ linear (T s) (profile i) ↔ j.val ≤ size (rep i) := by
  rw [divR, reducedValue s e]; exact levelSpec ..

private lemma lastZero (i : N) (s : Z) (h : 2 * s ^ 2 + 1 = 0)
    (e : PadicInt.toZModPow 4 s = 70) : linear (T s) (profile i) = 0 ↔ size (rep i) = 4 := by
  constructor
  · intro z; have a := (shape i 4 s e).mp (z ▸ dvd_zero _)
    have b : size (rep i) ≤ 4 := by
      change level (value (rep i)) ≤ 4; unfold level
      split_ifs <;> decide
    omega
  · intro b; have v : rep i = ![1, 1, 5, 0] := (rare i).2.mp b; unfold linear profile
    rw [v]; simp only [Function.comp_apply, atTerm]
    change term s 1 + 2 * term s 1 + 3 * term s 5 + 21 * term s 0 = 0
    have a : term s 1 = 1 := by simp [term]
    have n : term s 5 = -1 := z4 s h; rw [a, n]; norm_num [term]

private lemma scaleL (s : Z) (h : 2 * s ^ 2 + 1 = 0) (a : k) (w : J → k) :
    linear (T s) (fun j => a * w j) = T s a * linear (T s) w := by
  unfold linear
  rw [termProd s h, termProd s h, termProd s h, termProd s h]; ring

/--
**A sharp ternary cancellation bound for four Teichmüller terms.** Let $K=\mathbf Q_3(i)$
with $i^2=-1$, let $v(3)=1$, and write $[x]$ for the Teichmüller lift of $x\in\mathbf F_9$
to the integers of $K$, with $[0]=0$. On $\mathbf P^3(\mathbf F_9)$ consider the valuation
of
$$[x]+2[y]+3[z]+21[w].$$
Scaling the four coordinates by a common nonzero element does not change this valuation.

Exactly $729,81,8,1$ projective points have valuation $0,1,2,3$, respectively. The unique
point with valuation three is $(1:1:1:1)$. The only exact zero is $(1:1:-1:0)$. In
particular congruence to zero modulo $81$ forces an exact zero; modulo $27$ this implication
fails.

Source: José Felipe Voloch, [The Brill-Segre formula and the abc conjecture](https://swc-math.github.io/aws/1998/98VolochLN.pdf#page=4), p. 4, the local theorem on linear forms in Teichmüller representatives. The coefficients, exact bound and projective counts are derived here.
-/
public theorem
  teichmuller_cancellation_for_four_terms_over_the_unramified_ternary_quadratic_ring :
    let k := QuadraticAlgebra (ZMod 3) (-1) 0
    let R := QuadraticAlgebra ℤ_[3] (-1) 0
    let red (z : R) : k :=
      ⟨(ZMod.cast (PadicInt.toZModPow 4 z.re)), (ZMod.cast (PadicInt.toZModPow 4 z.im))⟩
    ∃ (T : k → R) (v : Fin 820 → Fin 4 → k) (e : Fin 820 → Fin 5),
      (∀ a, red (T a) = a ∧ (T a) ^ 9 = T a) ∧
        T 0 = 0 ∧
          T 1 = 1 ∧
            (∀ a b, T (a * b) = T a * T b) ∧
              (∀ w : Fin 4 → k,
                  (∃ j : Fin 4, w j = 1 ∧ ∀ l : Fin 4, l < j → w l = 0) ↔
                    ∃! i : Fin 820, v i = w) ∧
                let L (w : Fin 4 → k) :=
                  T (w 0) + 2 * T (w 1) + 3 * T (w 2) + 21 * T (w 3)
                (∀ i, ∀ j : Fin 5, (3 : R) ^ j.val ∣ L (v i) ↔ j ≤ e i) ∧
                  (∀ i, L (v i) = 0 ↔ e i = 4) ∧
                    (∀ j : Fin 5,
                        (univ.filter (fun i => e i = j)).card =
                          (![729, 81, 8, 1, 1] : Fin 5 → ℕ) j) ∧
                      (∀ i,
                          (e i = 3 ↔ v i = ![1, 1, 1, 1]) ∧
                            (e i = 4 ↔ v i = ![1, 1, -1, 0])) ∧
                        (∀ a w, L (fun j => a * w j) = T a * L w) := by
  intro k0 R0 r; obtain ⟨s, h, e⟩ := root
  have b (i : N) : size (rep i) < 5 := by
    change level (value (rep i)) < 5; unfold level
    split_ifs <;> decide
  let n (i : N) : Fin 5 := ⟨size (rep i), b i⟩
  refine ⟨T s, profile, n, ?_, termZero s, termOne s, termProd s h, complete, ?_⟩
  · intro x; obtain ⟨i, rfl⟩ := E.surjective x; refine ⟨?_, ninth s h _⟩
    change red (T s (E i)) = E i; rw [atTerm]
    change down (r81 (term s i)) = down (table i); rw [tMap s e]
  · intro L; refine ⟨fun i j => shape i j s e, ?_, ?_, ?_, ?_⟩
    · intro i; change linear (T s) (profile i) = 0 ↔ n i = 4
      rw [lastZero i s h e, Fin.ext_iff]; rfl
    · intro j; simpa only [Fin.ext_iff] using counts j
    · intro i
      have aux (u : J → I) : profile i = E ∘ u ↔ rep i = u := by
        constructor
        · intro z; funext l; exact E.injective (congrFun z l)
        · intro z; unfold profile; rw [z]
      have a : E ∘ (![1, 1, 1, 1] : J → I) = (![1, 1, 1, 1] : J → k) := by
        funext l
        fin_cases l <;> exact eMul.2.2.1
      have c : E ∘ (![1, 1, 5, 0] : J → I) = (![1, 1, -1, 0] : J → k) := by
        funext l
        fin_cases l <;>
          first
          | exact eMul.2.2.1
          | exact eMul.2.2.2
          | exact eMul.2.1
      change (n i = 3 ↔ _) ∧ (n i = 4 ↔ _)
      rw [← a, ← c, aux, aux, Fin.ext_iff, Fin.ext_iff]; exact rare i
    · exact scaleL s h


end TernaryTeichmullerCancellation
