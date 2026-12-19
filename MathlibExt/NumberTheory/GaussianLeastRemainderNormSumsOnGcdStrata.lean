/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GaussianResidueCardinality
public import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import MathlibExt.NumberTheory.ZsqrtdNormFactorization
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic

/-! # Least Gaussian norms on residue classes and divisibility strata -/

namespace MetaMathlibExt
namespace GaussianRemainderSum
open Finset Ideal
private abbrev G :=
  GaussianInt

private abbrev norm (z : G) :=
  z.norm.natAbs

private abbrev Q (z : G) :=
  G ⧸ Ideal.span { z }

private abbrev mk (z : G) :=
  Ideal.Quotient.mk (Ideal.span { z })

private noncomputable abbrev small (z : G) (q : Q z) :=
  sInf {n : ℕ | ∃ w : G, mk z w = q ∧ norm w = n}

private lemma attains (z : G) (q : Q z) : ∃ w : G, mk z w = q ∧ norm w = small z q := by
  apply Nat.sInf_mem (s := {n : ℕ | ∃ w : G, mk z w = q ∧ norm w = n});
  obtain ⟨v, V⟩ := Ideal.Quotient.mk_surjective q; exact ⟨_, v, V, rfl⟩

private lemma leNorm (z w : G) : small z (mk z w) ≤ norm w :=
  Nat.sInf_le ⟨w, rfl, rfl⟩

private lemma normZ (w : G) : (norm w : ℤ) = w.re ^ 2 + w.im ^ 2 := by
  rw [Int.natCast_natAbs, abs_of_nonneg (GaussianInt.norm_nonneg w)]; simp [Zsqrtd.norm_def];
  ring

private lemma cardQ (z : G) : Nat.card (Q z) = norm z :=
  (GaussianInt.card_quotient_span z).trans (by simp [GaussianInt.natAbs_norm_eq, pow_two])

private lemma finQ (z : G) (N : z ≠ 0) : Finite (Q z) :=
  Nat.card_pos_iff.mp
      (by rw [cardQ]; exact Int.natAbs_pos.mpr (GaussianInt.norm_pos.mpr N).ne') |>.2

private lemma sumFiber {X Y : Type*} [AddGroup X] [AddGroup Y] [Finite X] [Finite Y]
    (f : X →+ Y) (S : Function.Surjective f) (w : Y → ℤ) :
    (Nat.card Y : ℤ) * (∑ᶠ x, w (f x)) = (Nat.card X : ℤ) * (∑ᶠ y, w y) := by
  classical
  let _ := Fintype.ofFinite X; let _ := Fintype.ofFinite Y
  have C (y : Y) : (univ.filter (fun x ↦ f x = y)).card = Nat.card f.ker := by
    obtain ⟨x, rfl⟩ := S y; rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card];
    exact Nat.card_congr (f.fiberEquivKer x)
  have V (w : Y → ℤ) : (∑ x, w (f x)) = (Nat.card f.ker : ℤ) * ∑ y, w y := by
    rw [← Finset.sum_fiberwise univ f, mul_sum]; apply sum_congr rfl; intro y _;
    rw [sum_congr rfl (g := fun _ ↦ w y) (by intro x H; rw [(mem_filter.mp H).2]), sum_const,
      C, nsmul_eq_mul]
  have O := V (fun _ ↦ (1 : ℤ));
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card] at O;
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, V, O]; ring

private lemma sumSq (m : ℕ) :
    6 * (∑ i ∈ range m, (i : ℤ) ^ 2) = m * (m - 1 : ℤ) * (2 * m - 1 : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ]; push_cast; linear_combination ih

private lemma moment (d : ℕ) [NeZero d] :
    12 * (∑ᶠ x : ZMod d, x.valMinAbs ^ 2) =
      (d : ℤ) * ((d : ℤ) ^ 2 + (if Even d then 2 else -1)) := by
  classical
  let f (i : ℕ) := ((i : ZMod d).valMinAbs) ^ 2
  have S : (∑ᶠ x : ZMod d, x.valMinAbs ^ 2) = ∑ i ∈ range d, f i := by
    rw [finsum_eq_sum_of_fintype, ← Fin.sum_univ_eq_sum_range];
    cases d with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ d =>
      apply Fintype.sum_congr; intro i
      change _ = ((i.val : ZMod (d + 1)).valMinAbs) ^ 2; rw [ZMod.natCast_zmod_val]
  rw [S]; let h := d / 2 + 1; let b := d - h;
  have D : d = h + b := by dsimp [h, b]; have := NeZero.pos d; omega
  have cut := sum_range_add f h b; rw [← D] at cut; rw [cut]
  have A : (∑ i ∈ range h, f i) = ∑ i ∈ range h, (i : ℤ) ^ 2 := by
    apply sum_congr rfl;
    intro i H; dsimp only [f];
    rw [ZMod.valMinAbs_natCast_of_le_half
        (by have := mem_range.mp H; dsimp [h] at this; omega)]
  have B : (∑ i ∈ range b, f (h + i)) = ∑ i ∈ range (b + 1), (i : ℤ) ^ 2 := by
    rw [sum_range_succ', Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), add_zero, ←
      sum_range_reflect];
    apply sum_congr rfl; intro i H; have I := mem_range.mp H; dsimp only [f];
    rw [ZMod.valMinAbs_natCast_of_half_lt (by dsimp [h]; omega) (by omega)];
    have T : ((h + (b - 1 - i) : ℕ) : ℤ) - (d : ℤ) = -((i + 1 : ℕ) : ℤ) := by omega
    rw [T, neg_sq]
  rw [A, B]; have L := sumSq h; have R := sumSq (b + 1); push_cast at L R; by_cases E : Even d
  · rw [ite_eq_left E]; obtain ⟨k, K⟩ := E; have H : (h : ℤ) = k + 1 := by dsimp [h]; omega
    have T : (b : ℤ) = k - 1 := by have := NeZero.pos d; omega
    rw [H] at L; rw [T] at R; push_cast [K]; linear_combination 2 * L + 2 * R
  · rw [ite_eq_right E]; have K := Nat.not_even_iff_odd.mp E; obtain ⟨k, K⟩ := K;
    have H : (h : ℤ) = k + 1 := by dsimp [h]; omega
    have T : (b : ℤ) = k := by omega
    rw [H] at L; rw [T] at R; push_cast [K]; linear_combination 2 * L + 2 * R

private def rot (b : Bool) (x : G) : ℤ :=
  if b then x.im else x.re

private def lin (z : G) (b : Bool) (x : G) : ℤ :=
  rot b (x * star z)

private lemma linmul (z x : G) (b : Bool) : lin z b (z * x) = (norm z : ℤ) * rot b x := by
  rw [normZ]; cases b <;> simp [lin, rot, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

private lemma linNorm (z x : G) :
    lin z false x ^ 2 + lin z true x ^ 2 = (norm z : ℤ) * norm x := by
  rw [normZ, normZ];
  simp [lin, rot, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring

private lemma linscale (g : ℕ) (b : Bool) (z x : G) :
    lin z b ((g : G) * x) = (g : ℤ) * lin z b x := by
  cases b <;> simp [lin, rot, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

private def res (w : G) (g : ℕ) (b : Bool) : Q ((g : G) * w) →+ ZMod (g * norm w) := by
  let f : G →+ ZMod (g * norm w) :=
    { toFun := fun x ↦ (lin w b x : ZMod (g * norm w)),
      map_zero' := by cases b <;> simp [lin, rot],
      map_add' := by intro x y; cases b <;> simp [lin, rot, add_mul] }
  apply QuotientAddGroup.lift _ f; intro x X; obtain ⟨v, V⟩ := Ideal.mem_span_singleton.mp X;
  change (lin w b x : ZMod (g * norm w)) = 0;
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr; use rot b v;
  rw [V, mul_assoc, linscale, linmul, Nat.cast_mul, mul_assoc]

private lemma resMk (w : G) (g : ℕ) (b : Bool) (x : G) :
    res w g b (mk (g * w) x) = (lin w b x : ZMod (g * norm w)) :=
  rfl

private lemma resSur (w : G) (C : w.re.gcd w.im = 1) (g : ℕ) (b : Bool) :
    Function.Surjective (res w g b) := by
  intro v; obtain ⟨t, rfl⟩ := ZMod.intCast_surjective v
  let a := Int.gcdA w.re w.im; let c := Int.gcdB w.re w.im;
  have E := Int.gcd_eq_gcd_ab w.re w.im; rw [C, Int.natCast_one] at E
  cases b
  · use mk _ ⟨t * a, t * c⟩; rw [resMk]; congr 1; change _ + _ = t;
    simp; linear_combination -t * E
  · use mk _ ⟨-t * c, t * a⟩; rw [resMk]; congr 1;
    simp [lin, rot, Zsqrtd.im_mul]; linear_combination -t * E

private lemma normMin (w : G) (g : ℕ) (G₀ : 0 < g) (W : w ≠ 0) (q : Q ((g : G) * w)) :
    (norm w : ℤ) * (small ((g : G) * w) q : ℤ) =
      (res w g false q).valMinAbs ^ 2 + (res w g true q).valMinAbs ^ 2 := by
  let z := (g : G) * w; let d := g * norm w;
  have P : 0 < norm w := Int.natAbs_pos.mpr (GaussianInt.norm_pos.mpr W).ne';
  let _ : NeZero d := ⟨(Nat.mul_pos G₀ P).ne'⟩
  obtain ⟨x, X, N⟩ := attains z q; let u := lin w false x; let v := lin w true x;
  let r := (res w g false q).valMinAbs; let s := (res w g true q).valMinAbs
  have Same (b : Bool) : ((res w g b q).valMinAbs : ZMod d) = (lin w b x : ZMod d) := by
    rw [ZMod.coe_valMinAbs, ← X, resMk]
  have lo (b : Bool) : ((res w g b q).valMinAbs) ^ 2 ≤ lin w b x ^ 2 := by
    have T := ZMod.natAbs_min_of_le_div_two d _ _ (Same b) (ZMod.natAbs_valMinAbs_le _);
    have U := pow_le_pow_left₀ (Nat.zero_le _) T 2; have V := Int.ofNat_le.mpr U;
    simpa only [Nat.cast_pow, Int.natCast_natAbs, sq_abs] using V
  obtain ⟨a, A⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub r u d).mp (Same false);
  obtain ⟨b, B⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub s v d).mp (Same true)
  let y := x - z * (⟨a, b⟩ : G);
  have Y : mk z y = q := by
    rw [← X, Ideal.Quotient.eq]; apply Ideal.mem_span_singleton.mpr;
    use -(⟨a, b⟩ : G); dsimp [y]; ring
  have E (e : Bool) : lin w e y = lin w e x - (d : ℤ) * rot e ⟨a, b⟩ := by
    dsimp only [y, z]; rw [mul_assoc];
    have F : ∀ i j : G, lin w e (i - j) = lin w e i - lin w e j := by
      intro i j;
      cases e <;> simp [lin, rot, sub_mul]
    rw [F, linscale, linmul]; push_cast [d]; ring
  have R : lin w false y = r := by
    have T := E false; change lin w false y = u - d * a at T;
    omega
  have S : lin w true y = s := by
    have T := E true; change lin w true y = v - d * b at T;
    omega
  have H := linNorm w x; have I := linNorm w y; rw [R, S] at I; rw [N] at H;
  have M := leNorm z y; rw [Y] at M; have L := lo false; have V := lo true;
  change _ = r ^ 2 + s ^ 2;
  exact
    le_antisymm (I ▸ (mul_le_mul_of_nonneg_left (by exact_mod_cast M) (by positivity)))
      (by linarith only [H, L, V])

private lemma totalFormulaAux (w : G) (g : ℕ) (C : w.re.gcd w.im = 1) (P : 0 < g)
    (W : w ≠ 0) :
    6 * (∑ᶠ q : Q ((g : G) * w), (small ((g : G) * w) q : ℤ)) =
      (norm ((g : G) * w) : ℤ) ^ 2 + (g : ℤ) ^ 2 * (if Even (g * norm w) then 2 else -1) := by
  let z := (g : G) * w; let d := g * norm w;
  have wp : 0 < norm w := Int.natAbs_pos.mpr (GaussianInt.norm_pos.mpr W).ne';
  let _ : NeZero d := ⟨(Nat.mul_pos P wp).ne'⟩;
  let _ : Finite (Q z) := finQ z (mul_ne_zero (by exact_mod_cast P.ne') W);
  let _ := Fintype.ofFinite (Q z)
  have N : (norm z : ℤ) = g ^ 2 * (norm w : ℤ) := by
    rw [normZ, normZ];
    simp [z, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
  let T := ∑ᶠ x : ZMod d, x.valMinAbs ^ 2; let O := ∑ᶠ q : Q z, (small z q : ℤ)
  have E (b : Bool) := sumFiber (res w g b) (resSur w C g b) (fun x ↦ x.valMinAbs ^ 2)
  have A := E false; have B := E true; simp only [Nat.card_zmod, cardQ] at A B
  have M :
    (norm w : ℤ) * O =
      (∑ᶠ q, (res w g false q).valMinAbs ^ 2) + (∑ᶠ q, (res w g true q).valMinAbs ^ 2) :=
    by
    simp only [O, finsum_eq_sum_of_fintype, mul_sum]; rw [← sum_add_distrib];
    exact sum_congr rfl (fun q _ ↦ normMin w g P W q)
  have L := moment d; change 12 * T = _ at L; change 6 * O = _; rw [N];
  apply mul_left_cancel₀ (show (d : ℤ) * (norm w : ℤ) ≠ 0 by positivity);
  have D : (d : ℤ) = g * (norm w : ℤ) := by simp [d]
  have H :
    (d : ℤ) * (norm w : ℤ) * (6 * O) =
      (norm z : ℤ) * (d * ((d : ℤ) ^ 2 + (if Even d then 2 else -1))) :=
    by linear_combination 6 * d * M + 6 * A + 6 * B + (norm z : ℤ) * L
  rw [H, N, D]; ring

private lemma totalFormula (z : G) (Z : z ≠ 0) :
    let g := z.re.gcd z.im;
    let d := norm z / g
    6 * (∑ᶠ q : Q z, (small z q : ℤ)) =
      (norm z : ℤ) ^ 2 + (g : ℤ) ^ 2 * (if Even d then 2 else -1) := by
  intro g d; let w : G := ⟨z.re / g, z.im / g⟩;
  have A := Int.ediv_mul_cancel (Int.gcd_dvd_left z.re z.im);
  have B := Int.ediv_mul_cancel (Int.gcd_dvd_right z.re z.im)
  have P : 0 < g := by
    by_contra! H; have E : g = 0 := by omega
    change z.re / g * g = z.re at A; change z.im / g * g = z.im at B; rw [E] at A B;
    simp at A B; exact Z (Zsqrtd.ext A.symm B.symm)
  have E : z = (g : G) * w := by
    apply Zsqrtd.ext
    · simpa only [Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, mul_zero, zero_mul,
        add_zero, w, g, mul_comm] using A.symm
    · simpa only [Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, mul_zero, zero_mul,
        add_zero, w, g, mul_comm] using B.symm
  have gc : w.re.gcd w.im = 1 := by
    have V := congrArg (fun z : G ↦ z.re.gcd z.im) E;
    change g = _ at V; simp [Zsqrtd.re_mul, Zsqrtd.im_mul, Int.gcd_mul_left] at V;
    exact Nat.eq_of_mul_eq_mul_left P (by simpa using V.symm)
  have W : w ≠ 0 := by rintro h; rw [h, mul_zero] at E; contradiction
  have D : d = g * norm w := by
    change norm z / g = _; apply Nat.div_eq_of_eq_mul_left P;
    rw [E]; apply Nat.cast_injective (R := ℤ); simp only [Nat.cast_mul]; rw [normZ, normZ];
    simp [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
  rw [D, E]; exact totalFormulaAux w g gc P W

private lemma congr (z : G) {x y : G} : mk z x = mk z y ↔ z ∣ x - y :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

private lemma unit (z x : G) : IsUnit (mk z x) ↔ IsCoprime z x := by
  constructor
  · intro H; obtain ⟨v, V⟩ := isUnit_iff_dvd_one.mp H;
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective v
    have T : mk z 1 = mk z (x * y) := by rw [map_one, map_mul]; exact V
    obtain ⟨c, C⟩ := congr z |>.mp T; exact ⟨c, y, by linear_combination -C⟩
  · rintro ⟨a, b, H⟩; apply isUnit_iff_dvd_one.mpr; use mk z b;
    rw [← map_mul, ← map_one (mk z)]; apply (congr z).mpr; use a; linear_combination -H

private def scale (c t : G) : Q t →+ Q (c * t) := by
  let f : G →+ Q (c * t) :=
    { toFun := fun x ↦ mk (c * t) (c * x), map_zero' := by simp,
      map_add' := by intro x y; simp [mul_add] }
  apply QuotientAddGroup.lift _ f; intro x H;
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp H; change mk _ _ = 0;
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; use a; ring

private lemma scaleMk (c t x : G) : scale c t (mk t x) = mk (c * t) (c * x) :=
  rfl

private lemma scaleInj (c t : G) (C : c ≠ 0) : Function.Injective (scale c t) := by
  intro x y E; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x;
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y;
  rw [scaleMk, scaleMk, congr, ← mul_sub, mul_dvd_mul_iff_left C] at E; exact (congr t).mpr E

private lemma normScale (c t : G) (q : Q t) :
    small (c * t) (scale c t q) = norm c * small t q := by
  obtain ⟨w, W, N⟩ := attains t q; obtain ⟨v, V, B⟩ := attains (c * t) (scale c t q);
  have E := V.trans (congrArg (scale c t) W).symm; rw [scaleMk, congr] at E
  obtain ⟨a, A⟩ := E; let b := w + t * a;
  have eq : v = c * b := by dsimp [b]; linear_combination A
  have R : mk t b = q := by rw [← W, congr]; use a; dsimp [b]; ring
  have U := leNorm (c * t) (c * w); rw [← scaleMk, W] at U; have L := leNorm t b; rw [R] at L;
  apply le_antisymm (by simpa [norm, Zsqrtd.norm_mul, Int.natAbs_mul, N] using U) ?_;
  rw [← B, eq]; change norm c * small t q ≤ (c * b).norm.natAbs;
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]; exact Nat.mul_le_mul_left _ L

private def mults (z c : G) (q : Q z) :=
  ∃ x : G, mk z x = q ∧ c ∣ x

private lemma multMk {z c : G} (C : c ∣ z) (x : G) : mults z c (mk z x) ↔ c ∣ x := by
  constructor
  · rintro ⟨y, Y, V⟩; have D := C.trans ((congr z).mp Y); convert dvd_sub V D using 1; ring
  · intro D; exact ⟨x, rfl, D⟩

private lemma fullRange (c t : G) (q : Q (c * t)) :
    mults (c * t) c q ↔ q ∈ Set.range (scale c t) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q; rw [multMk (dvd_mul_right ..)];
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨mk t y, rfl⟩
  · rintro ⟨w, W⟩; obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w;
    rw [scaleMk, congr] at W; have H := (dvd_mul_right c t).trans W;
    convert dvd_sub (dvd_mul_right c y) H using 1; ring

private lemma sumScale (c t : G) (C : c ≠ 0) (T : t ≠ 0) (H : Q t → Prop) :
    (∑ᶠ y : { q : Q (c * t) // ∃ x : Q t, H x ∧ scale c t x = q },
        (small (c * t) y.val : ℤ)) =
      (norm c : ℤ) * (∑ᶠ x : { q : Q t // H q }, (small t x.val : ℤ)) := by
  classical
  let _ := finQ t T; let _ := finQ (c * t) (mul_ne_zero C T);
  let _ := Fintype.ofFinite { q : Q t // H q };
  let _ := Fintype.ofFinite { q : Q (c * t) // ∃ x : Q t, H x ∧ scale c t x = q }
  let f (x : { q : Q t // H q }) : { q : Q (c * t) // ∃ x : Q t, H x ∧ scale c t x = q } :=
    ⟨scale c t x, x.val, x.prop, rfl⟩
  have F : Function.Bijective f :=
    ⟨fun a b E ↦ Subtype.ext (scaleInj c t C (congrArg Subtype.val E)), fun ⟨y, x, h, E⟩ ↦
      ⟨⟨x, h⟩, Subtype.ext E⟩⟩
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, mul_sum]; symm;
  apply Fintype.sum_equiv (Equiv.ofBijective f F); intro x;
  change _ = (small (c * t) (scale c t x) : ℤ); rw [normScale c t, Nat.cast_mul]

private noncomputable local instance gaussNormMonoid : NormalizationMonoid G :=
  Classical.choice inferInstance

private local instance gaussGcdMonoid : GCDMonoid G :=
  EuclideanDomain.gcdMonoid _

private noncomputable abbrev ps (z : G) :=
  (UniqueFactorizationMonoid.normalizedFactors z).toFinset

private lemma pieces {z : G} (Z : z ≠ 0) {S : Finset G} (H : S ⊆ ps z) :
    (∀ p ∈ S, Prime p) ∧ (↑S : Set G).Pairwise (Function.onFun IsCoprime id) := by
  classical
  have P {p} (h : p ∈ S) :=
    (UniqueFactorizationMonoid.mem_normalizedFactors_iff' Z).mp
      (Multiset.mem_toFinset.mp (H h));
  refine ⟨fun p h ↦ (P h).1.prime, ?_⟩
  intro a A b B N; apply IsRelPrime.isCoprime;
  apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (P A).1.ne_zero).mpr;
  intro c D E C; have V := C.irreducible.associated_of_dvd (P A).1 D;
  have W := C.irreducible.associated_of_dvd (P B).1 E; apply N; rw [← (P A).2.1, ← (P B).2.1];
  exact normalize_eq_normalize (V.symm.trans W).dvd (V.symm.trans W).symm.dvd

private lemma select {z : G} (Z : z ≠ 0) (x : G) : IsUnit (mk z x) ↔ ∀ p ∈ ps z, ¬p ∣ x := by
  classical
  rw [unit]; constructor
  · intro H p P D;
    exact
      (pieces Z (Finset.Subset.refl (ps z))).1 p P |>.not_isUnit
        (H.isUnit_of_dvd'
          (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
            (Multiset.mem_toFinset.mp P))
          D)
  · intro H; apply IsRelPrime.isCoprime;
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors Z).mpr; intro p P D PP;
    have T := normalize_associated p; apply H (normalize p) _ (T.dvd.trans D);
    apply Multiset.mem_toFinset.mpr;
    exact
      (UniqueFactorizationMonoid.mem_normalizedFactors_iff' Z).mpr
        ⟨T.symm.irreducible PP.irreducible, normalize_idem _, T.dvd.trans P⟩

private noncomputable abbrev totalN (z : G) :=
  ∑ᶠ q : Q z, (small z q : ℤ)

private noncomputable abbrev unitN (z : G) :=
  ∑ᶠ q : { q : Q z // IsUnit q }, (small z q.val : ℤ)

private lemma subsum {X : Type*} [Finite X] (P : X → Prop) (w : X → ℤ) [DecidablePred P] :
    (∑ᶠ x : { x // P x }, w x.val) = ∑ᶠ x, if P x then w x else 0 := by
  classical let _ := Fintype.ofFinite X;
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← sum_filter];
  exact (Finset.sum_subtype _ (by simp) _).symm

private lemma allScale (c t : G) (C : c ≠ 0) (T : t ≠ 0) :
    (∑ᶠ q : { q : Q (c * t) // mults (c * t) c q }, (small (c * t) q.val : ℤ)) =
      (norm c : ℤ) * totalN t := by
  classical
  let _ := finQ t T; let _ := finQ (c * t) (mul_ne_zero C T);
  have H := sumScale c t C T (fun _ ↦ True);
  rw [subsum (fun _ : Q t ↦ True) (fun x ↦ (small t x : ℤ))] at H; simp only [ite_true] at H;
  convert H using 1;
  have pred (q : Q (c * t)) : mults (c * t) c q ↔ ∃ x, True ∧ scale c t x = q := by
    simp only [true_and]; exact fullRange c t q
  exact finsum_eq_of_bijective (Equiv.subtypeEquivRight pred) (Equiv.bijective _) (fun _ ↦ rfl)

private lemma inversion (z : G) (Z : z ≠ 0) :
    unitN z =
      ∑ s ∈ (ps z).powerset,
        (-1 : ℤ) ^ s.card * norm (∏ p ∈ s, p) * totalN (z / (∏ p ∈ s, p)) := by
  classical
  let _ := finQ z Z; let _ := Fintype.ofFinite (Q z); let W (q : Q z) : ℤ := small z q
  have product {s : Finset G} (S : s ⊆ ps z) {x : G} : (∏ p ∈ s, p) ∣ x ↔ ∀ p ∈ s, p ∣ x :=
    ⟨fun d p P ↦ (Finset.dvd_prod_of_mem id P).trans d, fun h ↦
      Finset.prod_dvd_of_coprime (pieces Z S).2 h⟩
  have prodz {s : Finset G} (S : s ⊆ ps z) : (∏ p ∈ s, p) ∣ z :=
    (product S).mpr
      (fun p h ↦
        UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
          (Multiset.mem_toFinset.mp (S h)))
  have indicator (q : Q z) :
    (if IsUnit q then (1 : ℤ) else 0) =
      ∑ s ∈ (ps z).powerset, if mults z (∏ p ∈ s, p) q then (-1 : ℤ) ^ s.card else 0 := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q; let F := (ps z).filter (· ∣ x);
    have C (s : Finset G) (S : s ⊆ ps z) : mults z (∏ p ∈ s, p) (mk z x) ↔ s ⊆ F := by
      rw [multMk (prodz S), product S];
      exact ⟨fun h p P ↦ mem_filter.mpr ⟨S P, h p P⟩, fun h p P ↦ (mem_filter.mp (h P)).2⟩
    have T : IsUnit (mk z x) ↔ F = ∅ := by
      rw [select Z x];
      simp [F, Finset.filter_eq_empty_iff]
    rw [← sum_filter];
    have F' : ((ps z).powerset.filter (fun s ↦ mults z (∏ p ∈ s, p) (mk z x))) = F.powerset := by
      ext s; rw [mem_filter, mem_powerset, mem_powerset]; constructor
      · rintro ⟨S, H⟩; exact (C s S).mp H
      · intro H; have S := H.trans (filter_subset ..); exact ⟨S, (C s S).mpr H⟩
    rw [F', sum_powerset_neg_one_pow_card]; simp only [T]
  rw [unitN, subsum IsUnit W, finsum_eq_sum_of_fintype];
  change (∑ q, if IsUnit q then W q else 0) = _
  have eq (q : Q z) :
    (if IsUnit q then W q else 0) = (if IsUnit q then (1 : ℤ) else 0) * W q := by
    split_ifs <;> simp
  simp_rw [eq, indicator, sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro s S;
  let c := ∏ p ∈ s, p; have D := prodz (mem_powerset.mp S);
  have C : c ≠ 0 := by intro H; change c ∣ z at D; rw [H, zero_dvd_iff] at D; contradiction
  let t := z / c; have E : c * t = z := EuclideanDomain.mul_div_cancel' C D;
  have T : t ≠ 0 := by intro H; rw [H, mul_zero] at E; exact Z E.symm
  have SS :
    (∑ᶠ q : { q : Q z // mults z c q }, (small z q.val : ℤ)) = (norm c : ℤ) * totalN t :=
    E ▸ allScale c t C T
  rw [subsum (mults z c) W, finsum_eq_sum_of_fintype] at SS;
  change _ = (-1 : ℤ) ^ s.card * norm c * totalN t; rw [mul_assoc, ← SS, mul_sum];
  apply sum_congr rfl; intro q _; change (if mults z c q then _ else _) * W q = _;
  split_ifs <;> simp [W]

private lemma twoPrimes (a b z r s t : G) (k : ℕ) (K : 0 < k) (A : Prime a) (B : Prime b)
    (AB : IsCoprime a b) (E : a ^ k * b = z) (R : a * r = z) (S : b * s = z)
    (T : (a * b) * t = z) :
    unitN z = totalN z - norm a * totalN r - norm b * totalN s + norm (a * b) * totalN t := by
  classical
  have Z : z ≠ 0 := E ▸ mul_ne_zero (pow_ne_zero k A.ne_zero) B.ne_zero
  let _ := finQ z Z; let _ := Fintype.ofFinite (Q z); let w (q : Q z) : ℤ := small z q
  let M (c : G) := ∑ᶠ q : { q : Q z // mults z c q }, w q.val
  have part (c d : G) (D : c * d = z) : M c = (norm c : ℤ) * totalN d := by
    have N : c * d ≠ 0 := D.symm ▸ Z
    change (∑ᶠ q : { q : Q z // mults z c q }, (small z q.val : ℤ)) = _
    exact D ▸ allScale c d (left_ne_zero_of_mul N) (right_ne_zero_of_mul N)
  have crit (p x : G) (P : Prime p) : IsCoprime p x ↔ ¬p ∣ x :=
    ⟨fun h ↦ P.irreducible.isRelPrime_iff_not_dvd.mp h.isRelPrime, fun h ↦
      (P.irreducible.isRelPrime_iff_not_dvd.mpr h).isCoprime⟩
  have h (q : Q z) :
    (IsUnit q ↔ ¬mults z a q ∧ ¬mults z b q) ∧
      (mults z (a * b) q ↔ mults z a q ∧ mults z b q) := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [multMk (show a ∣ z from ⟨r, R.symm⟩), multMk (show b ∣ z from ⟨s, S.symm⟩),
      multMk (show a * b ∣ z from ⟨t, T.symm⟩), unit, ← E, IsCoprime.mul_left_iff,
      IsCoprime.pow_left_iff K, crit a x A, crit b x B];
    exact
      ⟨Iff.rfl,
        ⟨fun H ↦ ⟨(dvd_mul_right ..).trans H, (dvd_mul_left ..).trans H⟩, fun H ↦
          AB.mul_dvd H.1 H.2⟩⟩
  rw [← part a r R, ← part b s S, ← part (a * b) t T];
  change (∑ᶠ q : { q : Q z // IsUnit q }, w q.val) = _
  rw [subsum IsUnit w];
  simp only [M, subsum _ w, totalN, finsum_eq_sum_of_fintype, ← sum_sub_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl; intro q _; obtain ⟨I, J⟩ := h q;
  by_cases H : mults z a q <;> by_cases F : mults z b q <;> simp [I, J, H, F, w]

private lemma exampleSums :
    totalN (⟨8, 1⟩ : G) = 704 ∧
      unitN (⟨8, 1⟩ : G) = 512 ∧ totalN (⟨2, -4⟩ : G) = 68 ∧ unitN (⟨2, -4⟩ : G) = 24 := by
  have value (z : G) (n : ℤ) (Z : z ≠ 0)
    (H :
      (norm z : ℤ) ^ 2 +
          (z.re.gcd z.im : ℤ) ^ 2 * (if Even (norm z / z.re.gcd z.im) then 2 else -1) =
        6 * n) :
    totalN z = n := by
    have E := (totalFormula z Z).trans H; change 6 * totalN z = 6 * n at E;
    omega
  have pr (z : G) (P : (norm z).Prime) : Prime z := Zsqrtd.prime_of_natAbs_norm_prime P
  have cp (a b : G) (P : Prime a) (N : ¬norm a ∣ norm b) : IsCoprime a b :=
    (P.irreducible.isRelPrime_iff_not_dvd.mpr
        (fun D ↦ N (Zsqrtd.natAbs_norm_dvd_of_dvd D))).isCoprime
  have U :=
    twoPrimes ⟨2, -1⟩ ⟨3, 2⟩ ⟨8, 1⟩ ⟨3, 2⟩ ⟨2, -1⟩ ⟨1, 0⟩ 1 (by decide) (pr _ (by decide))
      (pr _ (by decide)) (cp _ _ (pr _ (by decide)) (by decide)) (by decide) (by decide)
      (by decide) (by decide)
  have V :=
    twoPrimes ⟨1, 1⟩ ⟨-2, -1⟩ ⟨2, -4⟩ ⟨-1, -3⟩ ⟨0, 2⟩ ⟨1, 1⟩ 2 (by decide) (pr _ (by decide))
      (pr _ (by decide)) (cp _ _ (pr _ (by decide)) (by decide)) (by decide) (by decide)
      (by decide) (by decide)
  have A := value ⟨8, 1⟩ 704 (by decide) (by decide);
  have B := value ⟨2, -4⟩ 68 (by decide) (by decide)
  rw [A, value ⟨3, 2⟩ 28 (by decide) (by decide), value ⟨2, -1⟩ 4 (by decide) (by decide),
    value ⟨1, 0⟩ 0 (by decide) (by decide)] at U
  rw [B, value ⟨-1, -3⟩ 17 (by decide) (by decide), value ⟨0, 2⟩ 4 (by decide) (by decide),
    value ⟨1, 1⟩ 1 (by decide) (by decide)] at V
  exact ⟨A, U.trans (by decide), B, V.trans (by decide)⟩

end GaussianRemainderSum
open GaussianRemainderSum
/-- **Least Gaussian remainder norms on gcd strata.**

Sum the least norm of a representative over all residue classes modulo a nonzero Gaussian
integer $z=a+bi$, counting each class once even in a tie. Put $N=a^2+b^2$, $g=\gcd(a,b)$
and $d=N/g$. Six times the sum is $N^2+2g^2$ for even $d$ and $N^2-g^2$ for odd $d$.
For unit classes, apply Möbius inversion over the distinct prime divisors: a squarefree
product $c$ contributes its sign times its norm times the full sum for $z/c$. More generally
the sum for gcd associate to $c$ is $N(c)$ times the unit sum for $z/c$.

Source: Keith Conrad, [*The Gaussian Integers*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Zinotes.pdf#page=4),
Theorem 3.1 and Example 3.2, pp. 4–5 (nearest remainders). The sums are derived here. -/
public theorem gaussian_least_remainder_stratum_sums (z : GaussianInt) (Z : z ≠ 0) :
    let small (w : GaussianInt) (q : GaussianInt ⧸ Ideal.span { w }) :=
      sInf {n : ℕ | ∃ v : GaussianInt, Ideal.Quotient.mk _ v = q ∧ v.norm.natAbs = n}
    let total (w : GaussianInt) := ∑ᶠ q, (small w q : ℤ)
    let units (w : GaussianInt) :=
      ∑ᶠ q : { q : GaussianInt ⧸ Ideal.span { w } // IsUnit q }, (small w q.val : ℤ)
    let g := z.re.gcd z.im;
    let N := z.norm.natAbs
    (6 * total z = (N : ℤ) ^ 2 + (g : ℤ) ^ 2 * (if Even (N / g) then 2 else -1)) ∧
      (∃ P : Finset GaussianInt,
          (∀ p ∈ P, Prime p ∧ p ∣ z) ∧
            (∀ p, Prime p → p ∣ z → ∃! q : { q // q ∈ P }, Associated p q.val) ∧
              units z =
                ∑ S ∈ P.powerset,
                  (-1 : ℤ) ^ S.card * ((∏ p ∈ S, p).norm.natAbs : ℤ) *
                    total (z / (∏ p ∈ S, p))) ∧
        ∀ c t : GaussianInt,
          c * t = z →
            (∑ᶠ q :
                { q : GaussianInt ⧸ Ideal.span {c * t} //
                  ∃ x : GaussianInt,
                    Ideal.Quotient.mk _ x = q ∧ c ∣ x ∧ IsCoprime (x / c) t },
                (small (c * t) q.val : ℤ)) =
              c.norm.natAbs * units t := by
  classical
  let _ : NormalizationMonoid G := gaussNormMonoid
  refine ⟨totalFormula z Z, ⟨ps z, ?_, ?_, inversion z Z⟩, ?_⟩
  · intro p H;
    have T :=
      (UniqueFactorizationMonoid.mem_normalizedFactors_iff' Z).mp
        (Multiset.mem_toFinset.mp H);
    exact ⟨T.1.prime, T.2.2⟩
  · intro p P D; have N := normalize_associated p;
    have V : normalize p ∈ ps z :=
      Multiset.mem_toFinset.mpr
        ((UniqueFactorizationMonoid.mem_normalizedFactors_iff' Z).mpr
          ⟨N.symm.irreducible P.irreducible, normalize_idem _, N.dvd.trans D⟩)
    refine ⟨⟨_, V⟩, N.symm, ?_⟩; rintro ⟨q, Q⟩ H; apply Subtype.ext;
    have F :=
      (UniqueFactorizationMonoid.mem_normalizedFactors_iff' Z).mp
        (Multiset.mem_toFinset.mp Q);
    change q = normalize p; rw [← F.2.1]; exact normalize_eq_normalize H.symm.dvd H.dvd
  · intro c t E; have C : c ≠ 0 := left_ne_zero_of_mul (show c * t ≠ 0 from E.symm ▸ Z);
    have T : t ≠ 0 := right_ne_zero_of_mul (show c * t ≠ 0 from E.symm ▸ Z)
    have W (q : Q (c * t)) :
      (∃ x : G, mk (c * t) x = q ∧ c ∣ x ∧ IsCoprime (x / c) t) ↔
        ∃ x : Q t, IsUnit x ∧ scale c t x = q := by
      constructor
      · rintro ⟨x, X, D, H⟩; use mk t (x / c);
        exact ⟨(unit ..).mpr H.symm, by rw [scaleMk, EuclideanDomain.mul_div_cancel' C D, X]⟩
      · rintro ⟨x, H, X⟩; obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x; use c * w;
        refine ⟨X, dvd_mul_right .., ?_⟩;
        rw [mul_comm c w, EuclideanDomain.mul_div_assoc _ (dvd_refl c)];
        simpa [C] using ((unit ..).mp H).symm
    have Q := sumScale c t C T IsUnit; convert Q using 1;
    exact finsum_eq_of_bijective (Equiv.subtypeEquivRight W) (Equiv.bijective _) (fun _ ↦ rfl)

/-- **Two examples of minimum-norm sums in Gaussian residue rings.**

Modulo $8+i$ the least representative norms sum to $704$ over all classes and $512$ over
units. Modulo $2-4i$ those two sums are $68$ and $24$, respectively.

Source: Keith Conrad, [*The Gaussian Integers*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Zinotes.pdf#page=4),
Theorem 3.1 and Example 3.2, pp. 4–5. Both sum evaluations are derived here. -/
public theorem gaussian_least_remainder_examples :
    let m (w : GaussianInt) (q : GaussianInt ⧸ Ideal.span { w }) :=
      sInf {n : ℕ | ∃ x : GaussianInt, Ideal.Quotient.mk _ x = q ∧ x.norm.natAbs = n}
    let t (w : GaussianInt) := ∑ᶠ q, (m w q : ℤ)
    let u (w : GaussianInt) :=
      ∑ᶠ q : { q : GaussianInt ⧸ Ideal.span { w } // IsUnit q }, (m w q.val : ℤ)
    t ⟨8, 1⟩ = 704 ∧ u ⟨8, 1⟩ = 512 ∧ t ⟨2, -4⟩ = 68 ∧ u ⟨2, -4⟩ = 24 :=
  exampleSums

end MetaMathlibExt
