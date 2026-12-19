/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-! # Powers of an index-six ideal in the square-root-ten order -/

namespace MetaMathlibExt
private abbrev S :=
  Zsqrtd 10

private abbrev α : S :=
  ⟨2, -1⟩

private abbrev β : S :=
  ⟨7, -2⟩

private abbrev I :=
  Ideal.span ({⟨2, 5⟩, ⟨4, 7⟩} : Set S)

private lemma principal : I = Ideal.span { α } := by
  apply le_antisymm
  · apply Ideal.span_le.mpr; rintro x (rfl | h)
    · exact Ideal.mem_span_singleton.mpr ⟨⟨-9, -2⟩, rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp h;
      exact Ideal.mem_span_singleton.mpr ⟨⟨-13, -3⟩, rfl⟩
  · apply Ideal.span_le.mpr; intro y hy; obtain rfl := Set.mem_singleton_iff.mp hy
    have x : (⟨2, 5⟩ : S) ∈ I := Ideal.subset_span (by simp)
    have y : (⟨4, 7⟩ : S) ∈ I := Ideal.subset_span (by simp)
    exact I.add_mem (I.mul_mem_left (-3 : S) x) (I.mul_mem_left (2 : S) y)

private def prim (s : ℕ) (o : Bool) :=
  β ^ s * (if o then α else 1)

private lemma homRed (q : ℕ) (z : ZMod q) (H : z * z = 10) (a : S) :
    Zsqrtd.lift (d := 10) ⟨z, by simpa using H⟩ a = (a.re : ZMod q) + z * a.im := by
  change (a.re : ZMod q) + (a.im : ZMod q) * z = _; ring

private lemma normPrim (s : ℕ) (o : Bool) :
    (prim s o).norm = (9 : ℤ) ^ s * (if o then -6 else 1) := by
  have N : ∀ j, (β ^ j).norm = (9 : ℤ) ^ j := by
    intro j;
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]; rfl
  rw [prim, Zsqrtd.norm_mul, N]; cases o <;> rfl

private lemma primitive (s : ℕ) (o : Bool) : (prim s o).re.gcd (prim s o).im = 1 := by
  let x := prim s o; let g := x.re.gcd x.im; by_contra! nz; change g ≠ 1 at nz
  obtain ⟨p, P, D⟩ := Nat.exists_prime_and_dvd nz;
  have rx : (p : ℤ) ∣ x.re := (Int.natCast_dvd_natCast.mpr D).trans (Int.gcd_dvd_left ..)
  have ix : (p : ℤ) ∣ x.im := (Int.natCast_dvd_natCast.mpr D).trans (Int.gcd_dvd_right ..)
  have norm : (p : ℤ) ∣ x.norm := by
    change _ ∣ x.re * x.re - 10 * x.im * x.im;
    exact Int.dvd_sub (dvd_mul_of_dvd_left rx _) (dvd_mul_of_dvd_right ix _)
  have q3 (x : S) :
    (x.re : ZMod 3) + (x.im : ZMod 3) = Zsqrtd.lift (d := 10) ⟨(1 : ZMod 3), by decide⟩ x :=
    by simp
  have z3 : (x.re : ZMod 3) + (x.im : ZMod 3) ≠ 0 := by
    rw [q3]; dsimp only [x, prim];
    rw [map_mul, map_pow];
    cases o <;> simp only [Bool.false_eq_true, ite_false, ite_true, map_one] <;>
      apply mul_ne_zero (pow_ne_zero s (by decide)) (by decide)
  have z2 : ¬((2 : ℤ) ∣ x.re ∧ (2 : ℤ) ∣ x.im) := by
    have b : (((β ^ s).re : ℤ) : ZMod 2) = 1 := by
      have eq := homRed 2 0 (by decide) (β ^ s);
      simp only [zero_mul, add_zero, map_pow] at eq;
      rw [← eq, show Zsqrtd.lift (d := 10) ⟨(0 : ZMod 2), by decide⟩ β = 1 by decide, one_pow]
    rintro ⟨r, i⟩; cases o
    · have h := (ZMod.intCast_zmod_eq_zero_iff_dvd x.re 2).mpr r;
      change (((prim s false).re : ℤ) : ZMod 2) = 0 at h; simp [prim, b] at h
    · have h := (ZMod.intCast_zmod_eq_zero_iff_dvd x.im 2).mpr i;
      change (((prim s true).im : ℤ) : ZMod 2) = 0 at h;
      simp only [prim, ite_true, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul] at h;
      change (↑(β ^ s).re : ZMod 2) * (-1) + (↑(β ^ s).im : ZMod 2) * 2 = 0 at h;
      rw [b, show (2 : ZMod 2) = 0 by decide] at h; norm_num at h
  have qr : p = 2 ∨ p = 3 := by
    have E := Int.natCast_dvd.mp norm; dsimp only [x] at E;
    rw [normPrim, Int.natAbs_mul, Int.natAbs_pow] at E
    have v := P.dvd_mul.mp E; rcases v with v | v
    · have d := P.dvd_of_dvd_pow v; change p ∣ 3 * 3 at d;
      rcases P.dvd_mul.mp d with h | h <;>
        exact Or.inr ((Nat.dvd_prime (by decide)).mp h |>.resolve_left P.ne_one)
    · cases o
      · exact False.elim (P.not_dvd_one v)
      · change p ∣ 2 * 3 at v; rcases P.dvd_mul.mp v with h | h
        · exact Or.inl (((Nat.dvd_prime (by decide)).mp h).resolve_left P.ne_one)
        · exact Or.inr (((Nat.dvd_prime (by decide)).mp h).resolve_left P.ne_one)
  rcases qr with rfl | rfl
  · exact z2 ⟨rx, ix⟩
  · apply z3
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr rx,
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr ix, add_zero]

private lemma diagonal (x : S) (G : x.re.gcd x.im = 1) (d m : ℕ)
    (hn : (d : ℤ) * x.norm = m ∨ (d : ℤ) * x.norm = -m) :
    Nonempty ((S ⧸ Ideal.span {((d : ℤ) : S) * x}) ≃+ ZMod d × ZMod m) := by
  let u := x.re; let v := x.im; let r := u.gcdA v; let s := u.gcdB v
  have bez : r * u + s * v = 1 := by
    have B := Int.gcd_eq_gcd_ab x.re x.im; rw [G] at B;
    dsimp [r, s, u, v]; linear_combination -B
  let f : S →+ ZMod d × ZMod m :=
    AddMonoidHom.mk'
      (fun y ↦ (((r * y.re + s * y.im : ℤ) : ZMod d), ((-v * y.re + u * y.im : ℤ) : ZMod m)))
      (by intro a b; ext <;> simp [Zsqrtd.re_add, Zsqrtd.im_add] <;> ring)
  have onto : Function.Surjective f := by
    rintro ⟨a, b⟩; obtain ⟨aa, rfl⟩ := ZMod.intCast_surjective a;
    obtain ⟨bb, rfl⟩ := ZMod.intCast_surjective b
    use ⟨u * aa - s * bb, v * aa + r * bb⟩; apply Prod.ext <;> apply congrArg Int.cast
    · change r * (u * aa - s * bb) + s * (v * aa + r * bb) = aa; linear_combination aa * bez
    · change -v * (u * aa - s * bb) + u * (v * aa + r * bb) = bb; linear_combination bb * bez
  have eq : f.ker = (Ideal.span {((d : ℤ) : S) * x}).toAddSubgroup := by
    ext y;
    change
      (((r * y.re + s * y.im : ℤ) : ZMod d), ((-v * y.re + u * y.im : ℤ) : ZMod m)) = (0, 0) ↔
        y ∈ Ideal.span {_};
    rw [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Ideal.mem_span_singleton];
    have nn : x.norm = u * u - 10 * v * v := rfl
    constructor
    · rintro ⟨⟨a, A⟩, ⟨b, B⟩⟩;
      have V : ∃ c : ℤ, -v * y.re + u * y.im = d * x.norm * c := by
        rcases hn with h | h;
        · exact ⟨b, by rw [h, B]⟩
        · exact ⟨-b, by rw [h, B]; ring⟩
      obtain ⟨c, C⟩ := V; use ⟨a - (10 * r * v + s * u) * c, c⟩; rw [nn] at C;
      apply Zsqrtd.ext
      · change
          y.re =
            (d * u + 10 * 0 * v) * (a - (10 * r * v + s * u) * c) + 10 * (d * v + 0 * u) * c;
        linear_combination u * A - s * C - y.re * bez + (d : ℤ) * 10 * v * c * bez
      · change
          y.im = (d * u + 10 * 0 * v) * c + (d * v + 0 * u) * (a - (10 * r * v + s * u) * c);
        linear_combination v * A + r * C - y.im * bez + (d : ℤ) * u * c * bez
    · rintro ⟨w, rfl⟩; constructor
      · use r * (u * w.re + 10 * v * w.im) + s * (u * w.im + v * w.re);
        change
          r * ((d * u + 10 * 0 * v) * w.re + 10 * (d * v + 0 * u) * w.im) +
              s * ((d * u + 10 * 0 * v) * w.im + (d * v + 0 * u) * w.re) =
            _;
        ring
      · have W :
          -v * ((d * u + 10 * 0 * v) * w.re + 10 * (d * v + 0 * u) * w.im) +
              u * ((d * u + 10 * 0 * v) * w.im + (d * v + 0 * u) * w.re) =
            d * x.norm * w.im :=
          by rw [nn]; ring
        change
          (m : ℤ) ∣
            -v * ((d * u + 10 * 0 * v) * w.re + 10 * (d * v + 0 * u) * w.im) +
              u * ((d * u + 10 * 0 * v) * w.im + (d * v + 0 * u) * w.re);
        rw [W]; rcases hn with h | h
        · use w.im; rw [h]
        · use -w.im; rw [h]; ring
  exact
    ⟨(QuotientAddGroup.quotientAddEquivOfEq eq.symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective f onto)⟩

private lemma alphaEven (s : ℕ) : α ^ (2 * s) = ((2 ^ s : ℤ) : S) * β ^ s := by
  rw [pow_mul, show α ^ 2 = (2 : S) * β from rfl, mul_pow]; push_cast; rfl

private lemma basisI (x : S) : x ∈ I ↔ ∃ m n : ℤ, x = (m : S) * ⟨2, 5⟩ + (n : S) * ⟨4, 7⟩ := by
  rw [principal, Ideal.mem_span_singleton]; constructor
  · rintro ⟨y, rfl⟩; use -3 * y.re + 13 * y.im, 2 * y.re - 9 * y.im;
    apply Zsqrtd.ext <;>
        simp [Zsqrtd.re_mul, Zsqrtd.im_mul, α] <;>
      ring
  · rintro ⟨m, n, rfl⟩; use (m : S) * ⟨-9, -2⟩ + (n : S) * ⟨-13, -3⟩;
    apply Zsqrtd.ext <;>
        simp [Zsqrtd.re_mul, Zsqrtd.im_mul, α] <;>
      ring

/-- **Smith invariants of the powers of an index-six ideal.**
In the ring $ℤ[√{10}]$, the ideal generated by $2+5√{10}$ and $4+7√{10}$ also has those
additive generators. It is the principal ideal of $2-√{10}$. The additive quotient by its
$k$th power has invariant factors $2^{⌊k/2⌋}$ and $2^{⌈k/2⌉}3^k$. In particular, raising
the index six to the power $k$ gives the order but not the two invariant factors.

Source: K. Conrad, [*Modules over a PID*](https://kconrad.math.uconn.edu/blurbs/linmultialg/modulesoverPID.pdf),
Example 5.21, p. 20, for the additive basis and index. The principal generator and the
Smith invariants for all powers are derived here. -/
public theorem smith_invariants_of_the_powers_of_conrads_index_six_ideal :
    let I := Ideal.span ({⟨2, 5⟩, ⟨4, 7⟩} : Set (Zsqrtd 10))
    I = Ideal.span {⟨2, -1⟩} ∧
      (∀ x ∈ I, ∃ m n : ℤ, x = (m : Zsqrtd 10) * ⟨2, 5⟩ + (n : Zsqrtd 10) * ⟨4, 7⟩) ∧
        ∀ k : ℕ,
          Nonempty
            (((Zsqrtd 10) ⧸ I ^ k) ≃+
              ZMod (2 ^ (k / 2)) × ZMod (2 ^ ((k + 1) / 2) * 3 ^ k)) := by
  intro J; refine ⟨principal, fun x h ↦ (basisI x).mp h, ?_⟩; intro k;
  change Nonempty ((S ⧸ I ^ k) ≃+ _); rw [principal, Ideal.span_singleton_pow]
  obtain ⟨s, rfl | rfl⟩ : ∃ s, k = 2 * s ∨ k = 2 * s + 1 := ⟨k / 2, by omega⟩
  · rw [alphaEven, show 2 * s / 2 = s by omega, show (2 * s + 1) / 2 = s by omega]
    have h :=
      diagonal (prim s false) (primitive s false) (2 ^ s) (2 ^ s * 3 ^ (2 * s))
        (Or.inl
          (by
            rw [normPrim]; simp only [Bool.false_eq_true, ite_false, mul_one]; push_cast;
            rw [pow_mul]; norm_num))
    have E : prim s false = β ^ s := by change β ^ s * 1 = β ^ s; exact mul_one _
    rw [E] at h;
    have castEq : (((2 ^ s : ℕ) : ℤ) : S) = ((2 ^ s : ℤ) : S) := by
      congr 1
    rw [castEq] at h; exact h
  · rw [show α ^ (2 * s + 1) = ((2 ^ s : ℕ) : S) * prim s true by
        rw [pow_succ, alphaEven];
        simp [prim, mul_assoc], show (2 * s + 1) / 2 = s by omega,
      show (2 * s + 1 + 1) / 2 = s + 1 by omega]
    exact
      diagonal _ (primitive s true) _ _
        (Or.inr
          (by
            rw [normPrim]; simp only [ite_true]; push_cast;
            rw [pow_succ (2 : ℤ), pow_succ (3 : ℤ), pow_mul]; norm_num1; ring))

end MetaMathlibExt
