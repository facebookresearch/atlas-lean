/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBound
import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-!
# The complex divisor and residues of an elliptic local zeta function

## References

* J. S. Milne, *Elliptic Curves*, second edition, IV, Exercise 9.12.
-/
open Complex Filter Set Topology
namespace WeierstrassCurve
private noncomputable abbrev l (p : ℕ) : ℂ :=
  Real.log p

private noncomputable abbrev t (p : ℕ) (s : ℂ) :=
  Complex.exp (-s * l p)

private noncomputable abbrev num (p : ℕ) (a : ℤ) (s : ℂ) :=
  1 - a * t p s + p * (t p s) ^ 2

private noncomputable abbrev den (p : ℕ) (s : ℂ) :=
  (1 - t p s) * (1 - p * t p s)

private noncomputable abbrev Z (p : ℕ) (a : ℤ) (s : ℂ) :=
  num p a s / den p s

private noncomputable abbrev period (p : ℕ) :=
  2 * (Real.pi : ℂ) * I / l p

private lemma logNZ {p : ℕ} (hp : p.Prime) : l p ≠ 0 := by
  dsimp [l]
  exact_mod_cast (Real.log_pos (show (1 : ℝ) < p by exact_mod_cast hp.one_lt)).ne'

private lemma stepOne {p : ℕ} (hp : p.Prime) : t p 1 = (p : ℂ)⁻¹ := by
  rw [t, neg_one_mul, Complex.exp_neg]; congr 1
  change Complex.exp (Real.log (p : ℝ)) = (p : ℂ)
  rw [← ofReal_exp, Real.exp_log (by exact_mod_cast hp.pos : (0 : ℝ) < p)]; rfl

private lemma reflect {p : ℕ} (hp : p.Prime) (s : ℂ) : t p (1 - s) = (p * t p s)⁻¹ := by
  have e : -(1 - s) * l p = -1 * l p + -(-s * l p) := by ring
  rw [t, e, Complex.exp_add, Complex.exp_neg]; change t p 1 * (t p s)⁻¹ = _
  rw [stepOne hp, mul_inv_rev, mul_comm]

private lemma functional {p : ℕ} (hp : p.Prime) (a : ℤ) (s : ℂ) :
    Z p a (1 - s) = Z p a s := by
  dsimp only [Z, num, den]; rw [reflect hp]
  have pn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have tn : t p s ≠ 0 := Complex.exp_ne_zero _; let z := t p s; have zn : z ≠ 0 := tn
  have n :
    1 - a * (p * z)⁻¹ + p * ((p * z)⁻¹) ^ 2 = (1 - a * z + p * z ^ 2) / (p * z ^ 2) := by
    field_simp [zn, pn]; ring
  have d :
    (1 - (p * z)⁻¹) * (1 - p * (p * z)⁻¹) = ((1 - z) * (1 - p * z)) / (p * z ^ 2) := by
    field_simp [zn, pn]; ring
  change
    (1 - a * (p * z)⁻¹ + p * ((p * z)⁻¹) ^ 2) / ((1 - (p * z)⁻¹) * (1 - p * (p * z)⁻¹)) =
      _
  rw [n, d, div_div_div_cancel_right₀ (mul_ne_zero pn (pow_ne_zero _ tn))]

private lemma locations {p : ℕ} (hp : p.Prime) (s b : ℂ) :
    t p s = t p b ↔ ∃ k : ℤ, s = b + k * period p := by
  let L := l p; have nn : L ≠ 0 := logNZ hp; let T := 2 * (Real.pi : ℂ) * I
  change Complex.exp (-s * L) = Complex.exp (-b * L) ↔ ∃ k : ℤ, s = b + k * (T / L)
  rw [Complex.exp_eq_exp_iff_exists_int]; constructor
  · rintro ⟨k, h⟩; refine ⟨-k, ?_⟩; change -s * L = -b * L + k * T at h; push_cast
    field_simp [nn]; linear_combination -h
  · rintro ⟨k, h⟩; refine ⟨-k, ?_⟩; change -s * L = -b * L + ((-k : ℤ) : ℂ) * T
    field_simp [nn] at h; push_cast; linear_combination -h

private lemma analyticT (p : ℕ) (s : ℂ) : AnalyticAt ℂ (t p) s :=
  (analyticAt_id.neg.mul analyticAt_const).cexp

private lemma derT (p : ℕ) (s : ℂ) : HasDerivAt (t p) (-l p * t p s) s := by
  convert (((hasDerivAt_id s).neg.mul_const (l p)).cexp) using 1 <;> dsimp [t]; ring

private lemma simple {f : ℂ → ℂ} {s d : ℂ} (m : AnalyticAt ℂ f s) (h : HasDerivAt f d s)
    (fv : f s = 0) (nd : d ≠ 0) : meromorphicOrderAt f s = 1 := by
  rw [m.meromorphicOrderAt_eq,
    m.analyticOrderAt_eq_one_of_zero_deriv_ne_zero fv (h.deriv.trans_ne nd)]
  rfl

private lemma ordinary {f : ℂ → ℂ} {s : ℂ} (h : AnalyticAt ℂ f s) (nz : f s ≠ 0) :
    meromorphicOrderAt f s = 0 :=
  (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero h.meromorphicAt).mp
    ⟨_, nz, h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

private lemma residue {n d : ℂ → ℂ} {s v : ℂ} (hn : ContinuousAt n s)
    (hd : HasDerivAt d v s) (dz : d s = 0) (nz : v ≠ 0) :
    Tendsto (fun z => (z - s) * (n z / d z)) (𝓝[≠] s) (𝓝 (n s / v)) := by
  have t :=
    hd.tendsto_slope.congr'
      (Eventually.of_forall
        (fun z =>
          show slope d s z = d z / (z - s) by rw [slope_def_field, dz, sub_zero]))
  apply (hn.tendsto.mono_left nhdsWithin_le_nhds |>.div t nz).congr'
  filter_upwards [self_mem_nhdsWithin (a := s) (s := { s }ᶜ)] with z hz
  change n z / (d z / (z - s)) = (z - s) * (n z / d z); rw [div_div_eq_mul_div]; ring

private lemma strictHasse {p : ℕ} (hp : p.Prime) {a : ℤ} (h : a ^ 2 ≤ 4 * (p : ℤ)) :
    a ^ 2 < 4 * (p : ℤ) := by
  apply lt_of_le_of_ne h; intro e
  have even : Even a := by
    rw [← Int.even_pow' (by decide : 2 ≠ 0), e]
    exact ⟨2 * p, by ring⟩
  obtain ⟨b, hb⟩ := even
  have eq : (p : ℤ) = b * b := by
    rw [hb] at e
    linarith only [show 4 * (p : ℤ) = 4 * (b * b) by linear_combination -e]
  have sq : IsSquare p := Int.isSquare_natCast_iff.mp ⟨b, eq⟩; obtain ⟨k, hk⟩ := sq
  have dv : k ∣ p := hk ▸ dvd_mul_right _ _
  rcases (Nat.dvd_prime hp).mp dv with rfl | rfl
  · exact hp.ne_one (by simpa using hk)
  · nlinarith [hp.two_le]

private noncomputable abbrev root (p : ℕ) (a : ℤ) : ℂ :=
  ((a : ℂ) + I * (Real.sqrt (4 * (p : ℝ) - a ^ 2) : ℂ)) / (2 * p)

private lemma roots {p : ℕ} (hp : p.Prime) (a : ℤ) (h : a ^ 2 < 4 * (p : ℤ)) :
    let r := root p a
    r ≠ star r ∧
      r * star r = (p : ℂ)⁻¹ ∧
        ∀ z : ℂ, 1 - a * z + p * z ^ 2 = p * (z - r) * (z - star r) := by
  intro r; have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have pn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have pos : 0 < 4 * (p : ℝ) - a ^ 2 := by exact_mod_cast sub_pos.mpr h
  have sq := Real.sq_sqrt pos.le; let d := Real.sqrt (4 * (p : ℝ) - a ^ 2)
  have eq : (d : ℂ) ^ 2 = 4 * p - (a : ℂ) ^ 2 := by dsimp [d]; exact_mod_cast sq
  have starR : star r = ((a : ℂ) - I * (d : ℂ)) / (2 * p) := by
    dsimp [r, root, d]
    simp [sub_eq_add_neg, map_ofNat]
  have diff : r ≠ star r := by
    intro e; rw [starR] at e; change ((a : ℂ) + I * d) / (2 * p) = _ at e
    field_simp at e
    have nz : (d : ℂ) ≠ 0 := by dsimp [d]; exact_mod_cast (Real.sqrt_pos.mpr pos).ne'
    exact (mul_ne_zero I_ne_zero nz) (by linear_combination e / 2)
  have prod : r * star r = (p : ℂ)⁻¹ := by
    rw [starR]; dsimp only [r, root]
    change ((a : ℂ) + I * d) / (2 * p) * (((a : ℂ) - I * d) / (2 * p)) = _; field_simp
    linear_combination (norm := ring_nf) -d ^ 2 * I_sq + eq
  refine ⟨diff, prod, ?_⟩; intro z
  have sm : r + star r = (a : ℂ) / p := by
    rw [starR]; dsimp only [r, root]
    change ((a : ℂ) + I * d) / (2 * p) + (((a : ℂ) - I * d) / (2 * p)) = _; field_simp
    ring
  have prod' : (r * star r) * (p : ℂ) = 1 := by rw [prod, inv_mul_cancel₀ pn]
  have sm' := (eq_div_iff pn).mp sm; linear_combination -prod' + z * sm'

private lemma analyze {p : ℕ} (hp : p.Prime) (a : ℤ) (strict : a ^ 2 < 4 * (p : ℤ))
    (N : ℕ) (np : 0 < N) (tr : a = (p : ℤ) + 1 - N) (s : ℂ) :
    let r := root p a
    let ord := meromorphicOrderAt (Z p a) s
    let c := (N : ℂ) / (((p : ℂ) - 1) * l p)
    ord =
        (if t p s = 1 ∨ t p s = (p : ℂ)⁻¹ then -1
        else if t p s = r ∨ t p s = star r then 1 else 0) ∧
      (t p s = r ∨ t p s = star r → s.re = 1 / 2) ∧
        (t p s = 1 → Tendsto (fun z => (z - s) * Z p a z) (𝓝[≠] s) (𝓝 (-c))) ∧
          (t p s = (p : ℂ)⁻¹ → Tendsto (fun z => (z - s) * Z p a z) (𝓝[≠] s) (𝓝 c)) := by
  classical
  intro r ord c; obtain ⟨neq, prod, fac⟩ := roots hp a strict
  have pn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have p1 : (p : ℂ) ≠ 1 := by exact_mod_cast hp.ne_one
  have ln := logNZ hp; have n0 : (N : ℂ) ≠ 0 := by exact_mod_cast np.ne'
  have ac : (a : ℂ) = p + 1 - N := by exact_mod_cast tr
  have rt := analyticT p s; have dt := derT p s
  let n := num p a; let d := den p; let T := t p s; let L := l p
  have tn : T ≠ 0 := Complex.exp_ne_zero _
  have an : AnalyticAt ℂ n s :=
    (analyticAt_const.sub (analyticAt_const.mul rt)).add (analyticAt_const.mul (rt.pow 2))
  have ad : AnalyticAt ℂ d s :=
    (analyticAt_const.sub rt).mul (analyticAt_const.sub (analyticAt_const.mul rt))
  have derivD : HasDerivAt d ((L * T) * (1 - p * T) + (1 - T) * (p * (L * T))) s := by
    convert ((dt.const_sub 1).mul ((dt.const_mul (p : ℂ)).const_sub 1)) using 1
    dsimp [L, T, t]; ring
  have derivN : HasDerivAt n ((-L * T) * (2 * p * T - a)) s := by
    convert
      (((dt.const_mul (a : ℂ)).const_sub 1).add ((dt.fun_pow 2).const_mul (p : ℂ))) using
      1
    dsimp [L, T, t]; ring
  have ov : ord = meromorphicOrderAt n s - meromorphicOrderAt d s :=
    meromorphicOrderAt_div an.meromorphicAt ad.meromorphicAt
  have zeroN : n s = 0 ↔ T = r ∨ T = star r := by
    rw [show n s = p * (T - r) * (T - star r) from fac T, mul_eq_zero, mul_eq_zero,
      sub_eq_zero, sub_eq_zero]
    simp [pn]
  have zeroD : d s = 0 ↔ T = 1 ∨ T = (p : ℂ)⁻¹ := by
    change (1 - T) * (1 - p * T) = 0 ↔ _; rw [mul_eq_zero]; constructor
    · rintro (h | h)
      · left; linear_combination -h
      · right; field_simp; linear_combination -h
    · rintro (h | h) <;> rw [h] <;> simp [pn]
  have rtprod : (‖r‖ : ℝ) ^ 2 = (p : ℝ)⁻¹ := by
    have e := congrArg Complex.re prod
    change (r * star r).re = ((p : ℂ)⁻¹).re at e; rw [Complex.sq_norm]
    simpa [Complex.mul_conj, ← Complex.ofReal_natCast, ← Complex.ofReal_inv] using e
  have realPart : T = r ∨ T = star r → s.re = 1 / 2 := by
    intro h
    have e : ‖T‖ ^ 2 = (p : ℝ)⁻¹ := by
      rcases h with h | h <;> rw [h] <;> simpa using rtprod
    have ppos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have ex : ‖T‖ = Real.exp (-s.re * Real.log p) := by
      change ‖Complex.exp (-s * ((Real.log (p : ℝ) : ℝ) : ℂ))‖ = _
      rw [Complex.norm_exp, Complex.mul_re]
      simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, neg_mul]
    have einv : (p : ℝ)⁻¹ = Real.exp (-Real.log p) := by
      rw [Real.exp_neg, Real.exp_log ppos]
    rw [ex, ← Real.exp_nat_mul, einv] at e; have e' := Real.exp_injective e
    have nz : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    apply mul_right_cancel₀ nz; norm_num at e'; linear_combination e' / 2
  let v := L * T * (1 - p * T) + (1 - T) * (p * (L * T)); have vl : L ≠ 0 := ln
  have n1 (h : T = 1) : n s = (N : ℂ) := by
    change 1 - a * T + p * T ^ 2 = _; rw [h, ac]
    ring
  have n2 (h : T = (p : ℂ)⁻¹) : n s = (N : ℂ) / p := by
    change 1 - a * T + p * T ^ 2 = _
    rw [h, ac]; field_simp; ring
  have v1 (h : T = 1) : v = -((p - 1) * L) := by dsimp only [v]; rw [h]; ring
  have v2 (h : T = (p : ℂ)⁻¹) : v = ((p - 1) * L) / p := by
    dsimp only [v]; rw [h]
    field_simp; ring
  have nn : (p - 1) * L ≠ 0 := mul_ne_zero (sub_ne_zero.mpr p1) vl
  refine ⟨?_, realPart, ?_, ?_⟩
  · by_cases hd : T = 1 ∨ T = (p : ℂ)⁻¹
    · rw [ite_eq_left hd, ov]
      have nzN : n s ≠ 0 :=
        hd.elim (fun h => (n1 h).trans_ne n0)
          (fun h => (n2 h).trans_ne (div_ne_zero n0 pn))
      have dd : v ≠ 0 :=
        hd.elim (fun h => (v1 h).trans_ne (neg_ne_zero.mpr nn))
          (fun h => (v2 h).trans_ne (div_ne_zero nn pn))
      rw [ordinary an nzN, simple ad derivD (zeroD.mpr hd) dd]; rfl
    · rw [ite_eq_right hd, ov, ordinary ad (fun e => hd (zeroD.mp e))]
      by_cases hz : T = r ∨ T = star r
      · rw [ite_eq_left hz]
        have dz : 2 * p * T - a ≠ 0 := by
          intro de; have eq := zeroN.mpr hz; change 1 - a * T + p * T ^ 2 = 0 at eq
          have falseEq : (a : ℂ) ^ 2 = 4 * p := by
            linear_combination (norm := ring_nf) (2 * (p : ℂ) * T - a) * de - 4 * p * eq
          exact strict.ne (by exact_mod_cast falseEq)
        rw [simple an derivN (zeroN.mpr hz)
            (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ln) tn) dz)]
        rfl
      · rw [ite_eq_right hz, ordinary an (fun e => hz (zeroN.mp e))]; rfl
  · intro h; change T = 1 at h
    have res :=
      residue an.continuousAt derivD (zeroD.mpr (Or.inl h))
        ((v1 h).trans_ne (neg_ne_zero.mpr nn))
    change Tendsto _ _ (𝓝 (n s / v)) at res; rw [n1 h, v1 h, div_neg] at res; exact res
  · intro h; change T = (p : ℂ)⁻¹ at h
    have res :=
      residue an.continuousAt derivD (zeroD.mpr (Or.inr h))
        ((v2 h).trans_ne (div_ne_zero nn pn))
    change Tendsto _ _ (𝓝 (n s / v)) at res
    rw [n2 h, v2 h, div_div_div_cancel_right₀ pn] at res; exact res

open Classical in
/-- **The poles, residues and functional equation of the local elliptic zeta function.**
Write $N$ for the number of rational points over the prime field, including infinity. Taking as
known that $Z(s)=\dfrac{1-a\,p^{-s}+p^{1-2s}}{(1-p^{-s})(1-p^{1-s})}$ with $a=p+1-N$, it is
unchanged by replacing $s$ by $1-s$. Its simple poles are the translates of zero and one by integral
multiples of $2\pi i/\log p$. Their residues are respectively minus and plus $N/((p-1)\log p)$. The
zeros of the numerator give simple zeros, all on the line of real part one half.

Source: posed as an exercise in J. S. Milne, [*Elliptic
Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second edition, IV, Exercise 9.12, p.
157, with Theorem 9.10 and Remark 9.11 on pp. 156–157. The full periodic divisor and the
residues are derived here.
-/
public theorem elliptic_local_zeta_vertical_divisor_and_residues (p : ℕ)
    [hp : Fact p.Prime] (E : WeierstrassCurve (ZMod p)) [E.IsElliptic] :
    let N := Nat.card E.toAffine.Point
    let a : ℤ := (p : ℤ) + 1 - N
    let L : ℂ := Real.log p
    let T (s : ℂ) := Complex.exp (-s * L)
    let F (s : ℂ) := (1 - a * T s + p * (T s) ^ 2) / ((1 - T s) * (1 - p * T s))
    let r : ℂ := ((a : ℂ) + I * (Real.sqrt (4 * (p : ℝ) - a ^ 2) : ℂ)) / (2 * p)
    let P := 2 * (Real.pi : ℂ) * I / L
    let R := (N : ℂ) / (((p : ℂ) - 1) * L)
    MeromorphicOn F univ ∧
      r ≠ star r ∧
        R ≠ 0 ∧
          (∀ z : ℂ, 1 - a * z + p * z ^ 2 = p * (z - r) * (z - star r)) ∧
            ∀ s : ℂ,
              F (1 - s) = F s ∧
                F (s + P) = F s ∧
                  meromorphicOrderAt F s =
                      (if (∃ k : ℤ, s = k * P) ∨ (∃ k : ℤ, s = 1 + k * P) then -1
                      else if T s = r ∨ T s = star r then 1 else 0) ∧
                    (T s = r ∨ T s = star r → s.re = 1 / 2) ∧
                      ((∃ k : ℤ, s = k * P) →
                          Tendsto (fun z => (z - s) * F z) (𝓝[≠] s) (𝓝 (-R))) ∧
                        ((∃ k : ℤ, s = 1 + k * P) →
                          Tendsto (fun z => (z - s) * F z) (𝓝[≠] s) (𝓝 R)) := by
  classical
  intro N a L T F r P R
  have h := MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted.hasse_bound E
  rw [Nat.card_zmod] at h; have strict := strictHasse hp.out h
  have np : 0 < N := Nat.card_pos; obtain ⟨ne, _, fac⟩ := roots hp.out a strict
  refine
    ⟨?_, ne,
      div_ne_zero (by exact_mod_cast np.ne')
        (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hp.out.ne_one)) (logNZ hp.out)),
      fac, ?_⟩
  · intro s _
    exact
      ((analyticAt_const.sub (analyticAt_const.mul (analyticT p s))).add
            (analyticAt_const.mul ((analyticT p s).pow 2))).meromorphicAt.div
        (((analyticAt_const.sub (analyticT p s)).mul
            (analyticAt_const.sub (analyticAt_const.mul (analyticT p s)))).meromorphicAt)
  · intro s
    have first : t p s = 1 ↔ ∃ k : ℤ, s = k * P := by simpa [t] using locations hp.out s 0
    have second : t p s = (p : ℂ)⁻¹ ↔ ∃ k : ℤ, s = 1 + k * P := by
      rw [← stepOne hp.out]
      exact locations hp.out s 1
    have eq : t p (s + P) = t p s :=
      (locations hp.out ..).mpr ⟨1, by simp [P, period, L]⟩
    have per : F (s + P) = F s := by
      change Z p a (s + P) = Z p a s
      dsimp only [Z, num, den]; rw [eq]
    have zz := analyze hp.out a strict N np rfl s
    refine
      ⟨functional hp.out a s, per, ?_, zz.2.1, fun h => zz.2.2.1 (first.mpr h), fun h =>
        zz.2.2.2 (second.mpr h)⟩
    simpa only [← first, ← second] using zz.1


end WeierstrassCurve
