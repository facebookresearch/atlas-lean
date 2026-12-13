/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.DickmanDeBruijn
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Nine rational enclosures on the second Dickman interval -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def digits : Fin 9 → ℕ :=
  ![30685, 24983, 20244, 16303, 13031, 10327, 8107, 6303, 4860]

private theorem firstStrip {ρ : ℝ → ℝ} (h : Real.IsDickmanDeBruijn ρ) {u : ℝ} (hu : 1 ≤ u)
    (hv : u ≤ 2) : ρ u = 1 - Real.log u := by
  have one : ρ 1 = 1 := h.eq_one_of_nonneg_of_le_one (by norm_num) le_rfl
  rcases eq_or_lt_of_le hu with e | e
  · rw [← e, one, Real.log_one, sub_zero]
  · let g := fun x ↦ ρ x + Real.log x
    have co : ContinuousOn g (Set.Icc 1 u) :=
      (h.continuousOn_Ici.mono
            (fun x hx ↦ by exact le_trans (by norm_num : (0 : ℝ) ≤ 1) hx.1)).add
        (Real.continuousOn_log.mono (fun x hx ↦ by change x ≠ 0; linarith [hx.1]))
    have der (x : ℝ) (hx : x ∈ Set.Ioo 1 u) : HasDerivAt g 0 x := by
      have ne : x ≠ 0 := by linarith [hx.1]
      have z := h.delay_eq hx.1;
      rw [h.eq_one_of_nonneg_of_le_one (by linarith [hx.1]) (by linarith [hx.2])] at z
      apply
        ((h.differentiableAt_of_one_lt hx.1).hasDerivAt.add
            (Real.hasDerivAt_log ne)).congr_deriv;
      field_simp; linear_combination z
    obtain ⟨c, hc, hz⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) e co der
    have t := (eq_div_iff (sub_ne_zero.mpr e.ne')).mp hz; unfold g at t;
    rw [one, Real.log_one] at t; linarith

private def cs : List ℚ :=
  [613705639 / 6000000000, 3613705639 / 18000000000, 5863705639 / 54000000000,
    8113705639 / 162000000000, 10644955639 / 486000000000, 13682455639 / 1458000000000,
    17479330639 / 4374000000000, 156527189473 / 91854000000000,
    402755550821 / 551124000000000, 522357113321 / 1653372000000000,
    85477402837 / 620014500000000, 9943943090281 / 163683828000000000,
    106192792769123 / 3928411872000000000, 1860048770842349 / 153208063008000000000,
    722280833800939 / 131321196864000000000, 494727246392657 / 196981795296000000000,
    43685358423426923 / 37820504696832000000000,
    1031198644901382691 / 1928845739538432000000000,
    1439974343147476441 / 5786537218615296000000000,
    38396456372446583629 / 329832621461071872000000000,
    216496405449860162641 / 3957991457532862464000000000,
    2144580637749759419737 / 83117820608190111744000000000,
    6090691519810723917599 / 498706923649140670464000000000,
    99768201508958208841451 / 17205388865895353131008000000000,
    4559943903718867337223307 / 1651717331125953900576768000000000,
    6528944399541242039410807 / 4955151993377861701730304000000000,
    2342212240205878311122233 / 3716363995033396276297728000000000]

private def prim : List ℚ :=
  [0 / 1, 613705639 / 6000000000, 3613705639 / 36000000000, 5863705639 / 162000000000,
    8113705639 / 648000000000, 10644955639 / 2430000000000, 13682455639 / 8748000000000,
    17479330639 / 30618000000000, 156527189473 / 734832000000000,
    402755550821 / 4960116000000000, 522357113321 / 16533720000000000,
    85477402837 / 6820159500000000, 9943943090281 / 1964205936000000000,
    106192792769123 / 51069354336000000000, 1860048770842349 / 2144912882112000000000,
    722280833800939 / 1969817952960000000000, 494727246392657 / 3151708724736000000000,
    43685358423426923 / 642948579846144000000000,
    1031198644901382691 / 34719223311691776000000000,
    1439974343147476441 / 109944207153690624000000000,
    38396456372446583629 / 6596652429221437440000000000,
    30928057921408594663 / 11873974372598587392000000000,
    2144580637749759419737 / 1828592053380182458368000000000,
    6090691519810723917599 / 11470259243930235420672000000000,
    99768201508958208841451 / 412929332781488475144192000000000,
    4559943903718867337223307 / 41292933278148847514419200000000000,
    6528944399541242039410807 / 128833951827824404244987904000000000,
    2342212240205878311122233 / 100341827865901699460038656000000000]

private noncomputable def ell : ℝ :=
  6931471805 / 10 ^ 10

private noncomputable def ck : ℝ :=
  13470933327120127207379557 / 275286221854325650096128000000000

private noncomputable def dk : ℝ :=
  2342212240205878311122233 / 137643110927162825048064000000000

private noncomputable def jet (l : List ℚ) (x : ℝ) : ℝ × ℝ :=
  l.foldr (fun c h ↦ ((c : ℝ) + x * h.1, h.1 + x * h.2)) (0, 0)

private theorem deriveJet (l : List ℚ) (x : ℝ) :
    HasDerivAt (fun z ↦ (jet l z).1) (jet l x).2 x := by
  induction l with
  | nil => exact hasDerivAt_const _ _
  | cons c l ih =>
    change HasDerivAt (fun z ↦ (c : ℝ) + z * (jet l z).1) ((jet l x).1 + x * (jet l x).2) x;
    simpa only [one_mul, id_eq, Pi.mul_apply] using
      (((hasDerivAt_id x).mul ih).const_add (c : ℝ))

private def evalQ (l : List ℚ) (x : ℚ) :=
  l.foldr (fun c v ↦ c + x * v) 0

private theorem castEval (l : List ℚ) (x : ℚ) : (jet l (x : ℝ)).1 = (evalQ l x : ℚ) := by
  induction l with
  | nil => norm_num [jet, evalQ]
  | cons c l ih =>
    change (c : ℝ) + x * (jet l x).1 = ((c + x * evalQ l x : ℚ) : ℝ); rw [ih]
    push_cast; rfl

private theorem dPrim (x : ℝ) : (jet prim x).2 = (jet cs x).1 := by
  norm_num [prim, cs, jet]
  ring

private theorem resid (x : ℝ) :
    1 + (2 - x) * (jet cs x).1 - (2 - x) * (3 - x) * (jet cs x).2 = (ck - dk * x) * x ^ 26 :=
  by norm_num [cs, jet, ck, dk]; ring

private theorem smallK : 0 ≤ dk ∧ dk ≤ ck ∧ ck ≤ 1 / 10 ^ 7 := by norm_num [ck, dk]

private theorem atZero : 3 * (jet cs 0).1 = 1 - ell := by norm_num [cs, jet, ell]

private theorem move {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (_hm : 0 ≤ M)
    (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, ∃ v, HasDerivAt f v x ∧ |v| ≤ M) : |f b - f a| ≤ M * (b - a) := by
  rcases hab.eq_or_lt with h | h
  · simp [h]
  · obtain ⟨x, hx, e⟩ :=
      exists_deriv_eq_slope f h hc
        (fun z hz ↦ (hd z hz).choose_spec.1.differentiableAt.differentiableWithinAt);
    obtain ⟨v, hv, bound⟩ := hd x hx;
    rw [← hv.deriv, e, abs_div, abs_of_pos (sub_pos.mpr h)] at bound;
    exact (div_le_iff₀ (sub_pos.mpr h)).mp bound

private noncomputable def err (z : ℝ) :=
  1 - Real.log (2 - z) - (3 - z) * (jet cs z).1

private theorem errDer {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt err (((ck - dk * z) * z ^ 26) / (2 - z)) z := by
  have ne : 2 - z ≠ 0 := by linarith [hz.2]
  have h :=
    (((Real.hasDerivAt_log ne).comp z ((hasDerivAt_id z).const_sub 2)).const_sub 1).sub
      (((hasDerivAt_id z).const_sub 3).mul (deriveJet cs z))
  apply h.congr_deriv;
  change -((2 - z)⁻¹ * -1) - (-1 * (jet cs z).1 + (3 - z) * (jet cs z).2) = _; field_simp;
  linear_combination resid z

private theorem errBound {z : ℝ} (hz : z ∈ Set.Icc 0 1) : |err z| ≤ 2 / 10 ^ 7 := by
  have step (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(ck - dk * x) * x ^ 26 / (2 - x)| ≤ 1 / 10 ^ 7 := by
    obtain ⟨a, b, c⟩ := smallK;
    have h0 : 0 ≤ ck - dk * x := by nlinarith [mul_nonneg a (sub_nonneg.mpr hx.2)]
    have u : ck - dk * x ≤ ck := by nlinarith [mul_nonneg a hx.1]
    have v := mul_le_mul u (pow_le_one₀ hx.1 hx.2 (n := 26)) (pow_nonneg hx.1 _) (a.trans b);
    rw [abs_of_nonneg (div_nonneg (mul_nonneg h0 (pow_nonneg hx.1 _)) (by linarith [hx.2]))];
    apply (div_le_iff₀ (by linarith [hx.2])).mpr; linarith [hx.2]
  have into (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) z) : x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hx.1, hx.2.trans hz.2⟩
  have d :=
    move (f := err) hz.1 (by norm_num : 0 ≤ (1 : ℝ) / 10 ^ 7)
      (fun x hx ↦ (errDer (into x hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ ⟨_, errDer (into x ⟨hx.1.le, hx.2.le⟩), step _ (into x ⟨hx.1.le, hx.2.le⟩)⟩)
  have e : |err 0| ≤ 1 / 10 ^ 9 := by
    unfold err; simp only [sub_zero]; rw [atZero, abs_le]
    unfold ell; constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  have h := abs_add_le (err z - err 0) (err 0); rw [sub_add_cancel] at h; linarith [hz.2]

private theorem tay {ρ : ℝ → ℝ} (h : Real.IsDickmanDeBruijn ρ) {u : ℝ}
    (hu : u ∈ Set.Icc 2 3) :
    |ρ u - (1 - ell - (jet prim 1).1 + (jet prim (3 - u)).1)| ≤ 1 / 5000000 := by
  let f := fun t ↦ ρ t - (jet prim (3 - t)).1
  have hh (x : ℝ) (hx : x ∈ Set.Icc (2 : ℝ) 3) :
    HasDerivAt f (deriv ρ x + (jet cs (3 - x)).1) x := by
    have dx :=
      ((h.differentiableAt_of_one_lt (by linarith [hx.1] : 1 < x)).hasDerivAt).sub
        ((deriveJet prim (3 - x)).comp x ((hasDerivAt_id x).const_sub 3));
    apply dx.congr_deriv; rw [dPrim]; ring
  have bd (x : ℝ) (hx : x ∈ Set.Icc (2 : ℝ) 3) :
    |deriv ρ x + (jet cs (3 - x)).1| ≤ 1 / 10 ^ 7 := by
    have a := h.delay_eq (by
    linarith [hx.1] : 1 < x)
    rw [firstStrip h (by linarith [hx.1]) (by linarith [hx.2])] at a
    have e :=
      errBound (show 3 - x ∈ Set.Icc 0 1 from ⟨by linarith [hx.2], by linarith [hx.1]⟩);
    unfold err at e; rw [show 2 - (3 - x) = x - 1 by ring, show 3 - (3 - x) = x by ring] at e
    have eq :
      deriv ρ x + (jet cs (3 - x)).1 = -(1 - Real.log (x - 1) - x * (jet cs (3 - x)).1) / x :=
      by apply (eq_div_iff (by linarith [hx.1])).mpr; linear_combination a
    rw [eq, abs_div, abs_neg, abs_of_pos (by linarith [hx.1] : 0 < x)];
    apply (div_le_iff₀ (by linarith [hx.1])).mpr; linarith [hx.1]
  have into (x : ℝ) (hx : x ∈ Set.Icc (2 : ℝ) u) : x ∈ Set.Icc (2 : ℝ) 3 :=
    ⟨hx.1, hx.2.trans hu.2⟩
  have d :=
    move (f := f) hu.1 (by norm_num : 0 ≤ (1 : ℝ) / 10 ^ 7)
      (fun x hx ↦ (hh x (into x hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ ⟨_, hh x (into x ⟨hx.1.le, hx.2.le⟩), bd _ (into x ⟨hx.1.le, hx.2.le⟩)⟩)
  unfold f at d;
  rw [firstStrip h (by norm_num : (1 : ℝ) ≤ 2) le_rfl, show (3 : ℝ) - 2 = 1 by norm_num,
    abs_le] at d;
  rw [abs_le]; unfold ell;
  constructor <;> linarith [d.1, d.2, hu.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

private def approx (i : Fin 9) : ℚ :=
  1 - 6931471805 / 10 ^ 10 - evalQ prim 1 + evalQ prim (1 - (i.val : ℚ) / 8)

private theorem computed :
    ∀ i : Fin 9,
      (digits i : ℚ) / 10 ^ 5 < approx i - 1 / 5000000 ∧
        approx i + 1 / 5000000 < ((digits i : ℚ) + 1) / 10 ^ 5 :=
  by decide +kernel

private theorem certified (ρ : ℝ → ℝ) (h : Real.IsDickmanDeBruijn ρ) (i : Fin 9) :
    (digits i : ℝ) < 10 ^ 5 * ρ (2 + (i.val : ℝ) / 8) ∧
      10 ^ 5 * ρ (2 + (i.val : ℝ) / 8) < (digits i : ℝ) + 1 := by
  have b : i.val ≤ 8 := by omega
  have bb : (i.val : ℝ) ≤ 8 := by exact_mod_cast b
  have l :=
    tay h (u := 2 + (i.val : ℝ) / 8)
      (by
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val])
  rw [show 3 - (2 + (i.val : ℝ) / 8) = ((1 - (i.val : ℚ) / 8 : ℚ) : ℝ) by push_cast; ring,
    show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num, castEval, castEval] at l
  have a := (Rat.cast_lt (K := ℝ)).mpr (computed i).1
  have c := (Rat.cast_lt (K := ℝ)).mpr (computed i).2
  unfold approx at a c; push_cast at a c; rw [abs_le] at l; unfold ell at l;
  constructor <;> linarith [l.1, l.2]

/-- **Nine rational enclosures on the second Dickman interval**

Suppose $\rho=1$ on $[0,1]$, $\rho$ is continuous on $[0,\infty)$ and its defining
Dickman delay equation $u\rho'(u)=-\rho(u-1)$ holds for $u>1$. For $j=0,\ldots,8$,
$a_j<10^5\rho(2+j/8)<a_j+1$, with
$(a_0,\ldots,a_8)=(30685,24983,20244,16303,13031,10327,8107,6303,4860)$.
In particular $0.04860<\rho(3)<0.04861$. On $[1,2]$ the equation gives $1-\log u$.
On $[2,3]$ a rational polynomial approximates $(1-\log(u-1))/u$. Bounding its
differential residual and then its integrated error proves the strict enclosures.

Source: Andrew Granville, [Smooth numbers: computational number theory and beyond](https://dms.umontreal.ca/~andrew/PDF/msrire.pdf#page=21),
MSRI Publications 44 (2008), §3.7, (3.14), p. 287, and Table 1, p. 288.
The rational enclosures are derived from the equation. -/
public theorem nine_rational_enclosures_on_the_second_dickman_interval :
    let digits : Fin 9 → ℕ := ![30685, 24983, 20244, 16303, 13031, 10327, 8107, 6303, 4860]
    ∀ ρ : ℝ → ℝ,
      Real.IsDickmanDeBruijn ρ →
        ∀ i : Fin 9,
          (digits i : ℝ) < 10 ^ 5 * ρ (2 + (i.val : ℝ) / 8) ∧
            10 ^ 5 * ρ (2 + (i.val : ℝ) / 8) < (digits i : ℝ) + 1 := by
  intro digits
  exact certified

end MetaMathlibExt
