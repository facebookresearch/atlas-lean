/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Spectrum of the reduced adaptive star oscillator

The peripheral phases are measured relative to the central oscillator on real local lifts.
For identical peripheral frequencies, each choice of in-phase winners and antiphase losers
is an equilibrium at the common frequency `ω`, with strength `c+γ` on winners and `c` on
losers, when `f,g` vanish at `0,π` and `h(0)=1`, `h(π)=0`. The local spectrum uses the
endpoint derivatives `f′(π) = h′(0) = h′(π) = 0`, `p = f′(0)`, `q₀ = g′(0)`, `qπ = g′(π)`.
For `n ≥ 2`, positive frequency and amplitude adaptation rates, `A = (c + γ)p > 0`,
and `q₀ > 0 > qπ`, a single winner is strictly Hurwitz exactly when `-A/(n q₀) < b < 0`.
This is a linear spectral criterion; it does not decide nonlinear stability at equality.

Source: O. Burylko, Y. Kazanovich and R. Borisyuk, *Winner-take-all in a phase oscillator
system with adaptation* (2018), equations (1)–(7), (11)–(19) and (25)–(28),
<https://doi.org/10.1038/s41598-017-18666-3>.
-/

namespace Domains.Biology.Neuroscience.AdaptiveStarSpectrum

open Matrix Polynomial
open scoped BigOperators

/-- Coordinates: the `n` phase differences, the central frequency, then the `n` amplitudes. -/
public abbrev Coord (n : ℕ) := (Fin n ⊕ Unit) ⊕ Fin n

private abbrev ph {n : ℕ} (i : Fin n) : Coord n := .inl (.inl i)
private abbrev freq {n : ℕ} : Coord n := .inl (.inr ())
private abbrev amp {n : ℕ} (i : Fin n) : Coord n := .inr i

/-- Mean input to the central oscillator, from peripheral amplitudes and relative phases.
Time and rates use the units of Burylko et al., equation (1); `n = 0` gives zero by convention. -/
@[expose] public noncomputable def drive {n : ℕ} (f : ℝ → ℝ) (x : Coord n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j, x (.inr j) * f (x (.inl (.inl j)))

/-- The reduced vector field for identical peripheral frequency `ω`, signed return coupling `b`,
adaptation rates `α, β`, baseline `c`, and amplitude modulation `γ` (Burylko et al., (16)).
Phases are real local lifts of peripheral minus central phase. -/
@[expose] public noncomputable def field {n : ℕ} (ω b α β c γ : ℝ) (f g h : ℝ → ℝ)
    (x : Coord n → ℝ) : Coord n → ℝ :=
  Sum.elim (Sum.elim (fun i => ω - x (.inl (.inr ())) - b * g (x (.inl (.inl i))) - drive f x)
    (fun _ => α * drive f x)) (fun i => β * (-x (.inr i) + c + γ * h (x (.inl (.inl i)))))

/-- Relative phases and strengths at a designated winner set `s`: `(0,c+γ)` on `s`,
`(π,c)` off `s`, and central frequency equal to the common peripheral frequency `ω`. -/
@[expose] public noncomputable def point {n : ℕ} (s : Finset (Fin n)) (ω c γ : ℝ) : Coord n → ℝ :=
  Sum.elim (Sum.elim (fun i => if i ∈ s then 0 else Real.pi) (fun _ => ω))
    (fun i => if i ∈ s then c + γ else c)

/-- Subtracting the central phase velocity (adaptive natural frequency plus mean input) from
peripheral phase velocity gives the phase row of the reduced field, when all peripheral
natural frequencies equal `ω` and `g` is odd. Coordinates use peripheral minus central phase. -/
public theorem phaseRate_sub {n : ℕ} (ω b α β c γ : ℝ) (f g h : ℝ → ℝ)
    (hg : ∀ t, g (-t) = -g t) (x : Coord n → ℝ) (i : Fin n) :
    ω + b * g (-x (.inl (.inl i))) - (x (.inl (.inr ())) + drive f x) =
      field ω b α β c γ f g h x (.inl (.inl i)) := by
  rw [hg]
  change _ = ω - x freq - b * g (x (ph i)) - drive f x
  ring

/-- For any winner set in the identical-frequency reduced field, `point` is an equilibrium
if `f,g` vanish at `0,π` and `h` takes the values `1,0` there. No sign condition on the
coupling or adaptation parameters is needed for stationarity (equation (17)). -/
public theorem field_point {n : ℕ} (s : Finset (Fin n)) (ω b α β c γ : ℝ) (f g h : ℝ → ℝ)
    (hf₀ : f 0 = 0) (hfπ : f Real.pi = 0) (hg₀ : g 0 = 0) (hgπ : g Real.pi = 0)
    (hh₀ : h 0 = 1) (hhπ : h Real.pi = 0) : field ω b α β c γ f g h (point s ω c γ) = 0 := by
  have hz : drive f (point s ω c γ) = 0 := by
    simp [drive, point, apply_ite f, hf₀, hfπ]
  funext j
  rcases j with (i | ⟨⟩) | i
  · simp only [field, Sum.elim_inl, hz]
    simp [point, apply_ite g, hg₀, hgπ]
  · simp [field, hz]
  · by_cases hi : i ∈ s <;> simp [field, point, hi, hh₀, hhπ]

/-- Endpoint data for differentiating the reduced field on a real lift. The feedback cue `f`
vanishes at both endpoints, with slopes `p,0`; the return coupling `g` has slopes `q₀,qπ`;
the amplitude response `h` is flat at both endpoints. No global smoothness is required. -/
public structure EndpointSlopes (f g h : ℝ → ℝ) (p q₀ qπ : ℝ) : Prop where
  f_zero : f 0 = 0
  f_pi : f Real.pi = 0
  df_zero : HasDerivAt f p 0
  df_pi : HasDerivAt f 0 Real.pi
  dg_zero : HasDerivAt g q₀ 0
  dg_pi : HasDerivAt g qπ Real.pi
  dh_zero : HasDerivAt h 0 0
  dh_pi : HasDerivAt h 0 Real.pi

/-- Phase–frequency matrix for winner set `s`, return coupling `b`, adaptation rate `α`,
return slopes `q₀,qπ`, and winner input slope `A` before division by `n`. The diagonal plus
rank-one form retains the common drive on the loser rows; the frequency diagonal cancels. -/
@[expose] public noncomputable def phaseBlock {n : ℕ} (s : Finset (Fin n)) (b α A q₀ qπ : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  diagonal (Sum.elim (fun i => -(b * (if i ∈ s then q₀ else qπ))) (fun _ => -α)) +
    vecMulVec (Sum.elim (fun _ => -1) (fun _ => α))
      (Sum.elim (fun j => if j ∈ s then A / n else 0) (fun _ => 1))

/-- Block matrix with phase–frequency block `phaseBlock` and amplitude block `-βI`. It is the
reduced derivative at the `0,π` pattern if `f` vanishes there, `f′(π)=h′(0)=h′(π)=0`,
`A=(c+γ)f′(0)`, and `g′(0)=q₀`, `g′(π)=qπ`; the parameters themselves are unrestricted. -/
@[expose] public noncomputable def jacobian {n : ℕ} (s : Finset (Fin n)) (b α β A q₀ qπ : ℝ) :
    Matrix (Coord n) (Coord n) ℝ :=
  fromBlocks (phaseBlock s b α A q₀ qπ) 0 0 (diagonal fun _ => -β)

private abbrev proj {n : ℕ} (i : Coord n) : (Coord n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private noncomputable def driveLin {n : ℕ} (s : Finset (Fin n)) (A : ℝ) :
    (Coord n → ℝ) →L[ℝ] ℝ := (A / n) • ∑ j ∈ s, proj (ph j)

private lemma driveLin_apply {n : ℕ} (s : Finset (Fin n)) (A : ℝ) (v : Coord n → ℝ) :
    driveLin s A v = (A / n) * ∑ j ∈ s, v (ph j) := by
  simp [driveLin, proj]

private lemma hasFDerivAt_drive {n : ℕ} (s : Finset (Fin n)) (ω c γ : ℝ)
    {f g h : ℝ → ℝ} {p q₀ qπ : ℝ} (jets : EndpointSlopes f g h p q₀ qπ) :
    HasFDerivAt (drive f) (driveLin s ((c + γ) * p)) (point s ω c γ) := by
  let x := point s ω c γ
  have term (i : Fin n) : HasFDerivAt (fun y : Coord n → ℝ => y (amp i) * f (y (ph i)))
      (if i ∈ s then ((c + γ) * p) • proj (ph i) else 0) x := by
    have hf : HasDerivAt f (if i ∈ s then p else 0) (x (ph i)) := by
      by_cases hi : i ∈ s
      · simpa [x, point, hi] using jets.df_zero
      · simpa [x, point, hi] using jets.df_pi
    have H := (hasFDerivAt_apply (𝕜 := ℝ) (amp i) x).fun_mul
      (hf.comp_hasFDerivAt x (hasFDerivAt_apply (ph i) x))
    by_cases hi : i ∈ s <;>
      simpa [x, point, hi, jets.f_zero, jets.f_pi, smul_smul, proj, Function.comp_def] using H
  have H := (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => term i)).const_mul (n : ℝ)⁻¹
  change HasFDerivAt (fun y => (n : ℝ)⁻¹ * ∑ j, y (amp j) * f (y (ph j))) _ x
  convert H using 1
  ext v
  simp [driveLin_apply, proj, ← Finset.mul_sum, div_eq_inv_mul]
  ring

private lemma jacobian_mulVec {n : ℕ} (s : Finset (Fin n)) (b α β A q₀ qπ : ℝ)
    (v : Coord n → ℝ) : jacobian s b α β A q₀ qπ *ᵥ v =
      Sum.elim (Sum.elim (fun i => -v freq - b * (if i ∈ s then q₀ else qπ) * v (ph i) -
        driveLin s A v) (fun _ => α * driveLin s A v)) (fun i => -β * v (amp i)) := by
  have dot : (Sum.elim (fun j => if j ∈ s then A / n else 0) (fun _ : Unit => (1 : ℝ))) ⬝ᵥ
      (v ∘ Sum.inl) = driveLin s A v + v freq := by
    simp [dotProduct, Fintype.sum_sum_type, driveLin_apply, ite_mul, ← Finset.mul_sum, ph, freq]
  funext j
  rcases j with (i | ⟨⟩) | i <;>
    simp [jacobian, phaseBlock, fromBlocks_mulVec, add_mulVec, vecMulVec_mulVec, dot,
      mulVec_diagonal, Function.comp_apply] <;> ring

/-- Fréchet derivative of the identical-frequency field at the phase/amplitude pattern
`(0,c+γ)` on `s`, `(π,c)` elsewhere, with central frequency `ω`. Assume `f(0)=f(π)=0`,
`f′(0)=p`, `f′(π)=0`, `g′(0)=q₀`, `g′(π)=qπ`, and `h′(0)=h′(π)=0`. No sign or
nonzero-coupling condition is needed for the derivative formula. -/
public theorem hasFDerivAt_point {n : ℕ} (s : Finset (Fin n)) (ω b α β c γ : ℝ)
    {f g h : ℝ → ℝ} {p q₀ qπ : ℝ} (jets : EndpointSlopes f g h p q₀ qπ) :
    HasFDerivAt (field ω b α β c γ f g h)
      (jacobian s b α β ((c + γ) * p) q₀ qπ).toLin'.toContinuousLinearMap (point s ω c γ) := by
  let x := point s ω c γ
  have d := hasFDerivAt_drive s ω c γ jets
  apply hasFDerivAt_pi'.2
  intro j
  rcases j with (i | u) | i
  · have dg : HasDerivAt g (if i ∈ s then q₀ else qπ) (x (ph i)) := by
      by_cases hi : i ∈ s
      · simpa [x, point, hi] using jets.dg_zero
      · simpa [x, point, hi] using jets.dg_pi
    have G := (dg.comp_hasFDerivAt (f := fun y : Coord n → ℝ => y (ph i)) x
      (hasFDerivAt_apply (𝕜 := ℝ) (ph i) x)).const_mul b
    have H := (((hasFDerivAt_const ω x).sub (hasFDerivAt_apply (𝕜 := ℝ) freq x)).sub G).sub d
    convert H using 1 <;> try rfl
    ext v
    change (jacobian s b α β ((c + γ) * p) q₀ qπ *ᵥ v) (ph i) = _
    by_cases hi : i ∈ s <;> simp [jacobian_mulVec, hi, mul_assoc]
  · cases u
    convert d.const_mul α using 1 <;> try rfl
    ext v
    change (jacobian s b α β ((c + γ) * p) q₀ qπ *ᵥ v) freq = _
    simp [jacobian_mulVec]
  · have dh : HasDerivAt h 0 (x (ph i)) := by
      by_cases hi : i ∈ s
      · simpa [x, point, hi] using jets.dh_zero
      · simpa [x, point, hi] using jets.dh_pi
    have K := (dh.comp_hasFDerivAt (f := fun y : Coord n → ℝ => y (ph i)) x
      (hasFDerivAt_apply (𝕜 := ℝ) (ph i) x)).const_mul γ
    have H := (((hasFDerivAt_apply (𝕜 := ℝ) (amp i) x).neg.add_const c).add K).const_mul β
    convert H using 1 <;> try rfl
    ext v
    change (jacobian s b α β ((c + γ) * p) q₀ qπ *ᵥ v) (amp i) = _
    simp [jacobian_mulVec]

private lemma rankOne_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι] (d u v : ι → ℝ) :
    (diagonal d + vecMulVec u v).charpoly = (∏ i, (X - C (d i))) -
      ∑ i, C (v i * u i) * ∏ j ∈ Finset.univ.erase i, (X - C (d j)) := by
  let e (i : ι) : ℝ[X] := X - C (d i)
  have hm : (diagonal d + vecMulVec u v).charmatrix =
      diagonal e + vecMulVec (fun i => -C (u i)) (fun j => C (v j)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [charmatrix_apply_eq, vecMulVec_apply, e]
      ring
    · simp [charmatrix_apply_ne _ _ _ hij, diagonal_apply_ne _ hij, vecMulVec_apply]
  rw [charpoly, hm, det_add_vecMulVec, det_diagonal, adjugate_diagonal]
  simp only [dotProduct, mulVec_diagonal, map_mul]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  dsimp [e]
  ring

private abbrev splitDiag {n : ℕ} (s : Finset (Fin n)) (w l : ℝ[X]) (i : Fin n) :=
  if i ∈ s then w else l

private lemma split_product {n : ℕ} (s : Finset (Fin n)) (w l : ℝ[X]) :
    (∏ i, splitDiag s w l i) = w ^ s.card * l ^ (n - s.card) := by
  rw [show (∏ i, splitDiag s w l i) = _ from Finset.prod_ite (p := fun i => i ∈ s) _ _]
  simp [← Finset.compl_eq_univ_sdiff, ← Finset.sdiff_eq_filter, Finset.card_compl]

private lemma phase_charpoly {n : ℕ} (s : Finset (Fin n)) (b α A q₀ qπ : ℝ) :
    (phaseBlock s b α A q₀ qπ).charpoly =
      X * ((X + C (b*q₀)) ^ s.card * (X + C (b*qπ)) ^ (n - s.card)) +
      C ((s.card : ℝ) * (A / n)) * (X + C α) *
        ((X + C (b*q₀)) ^ (s.card - 1) * (X + C (b*qπ)) ^ (n - s.card)) := by
  let w : ℝ[X] := X + C (b*q₀)
  let l : ℝ[X] := X + C (b*qπ)
  let e : Fin n ⊕ Unit → ℝ[X] := Sum.elim (splitDiag s w l) (fun _ => X + C α)
  let P := w ^ s.card * l ^ (n - s.card)
  let Q := w ^ (s.card - 1) * l ^ (n - s.card)
  have diag (i : Fin n ⊕ Unit) : X - C (Sum.elim
      (fun j => -(b * (if j ∈ s then q₀ else qπ))) (fun _ : Unit => -α) i) = e i := by
    rcases i with i | u
    · by_cases hi : i ∈ s <;> simp [e, w, l, splitDiag, hi]
    · simp [e]
  have whole : (∏ j, e j) = P * (X + C α) := by
    simp [Fintype.prod_sum_type, e, split_product, P]
  have omitFreq : (∏ j ∈ Finset.univ.erase (Sum.inr ()), e j) = P := by
    apply mul_right_cancel₀ (monic_X_add_C α).ne_zero
    exact (Finset.prod_erase_mul _ e (Finset.mem_univ _)).trans whole
  have omitWin (i : Fin n) (hi : i ∈ s) : (∏ j ∈ Finset.univ.erase (Sum.inl i), e j) =
      Q * (X + C α) := by
    apply mul_right_cancel₀ (monic_X_add_C (b*q₀)).ne_zero
    change _ * w = _
    have hei : e (.inl i) = w := by simp [e, splitDiag, hi]
    rw [← hei, Finset.prod_erase_mul _ _ (Finset.mem_univ _), whole]
    have hk : s.card - 1 + 1 = s.card := Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi⟩)
    have hw : w ^ s.card = w ^ (s.card - 1) * w := by rw [← pow_succ, hk]
    change (w ^ s.card * _) * _ = (_ * _) * _ * w
    rw [hw]
    ring
  rw [phaseBlock, rankOne_charpoly]
  simp_rw [diag]
  rw [whole, Fintype.sum_sum_type]
  have term (i : Fin n) : C ((if i ∈ s then A / n else 0) * (-1)) *
      (∏ j ∈ Finset.univ.erase (Sum.inl i), e j) =
      if i ∈ s then -(C (A / n) * (Q * (X + C α))) else 0 := by
    by_cases hi : i ∈ s <;> simp [hi, omitWin i]
  simp only [Sum.elim_inl, Sum.elim_inr, term, Fintype.sum_ite_mem, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, omitFreq, one_mul, Fintype.card_unit, Nat.cast_one]
  change _ = X * P + C ((s.card : ℝ) * (A / n)) * (X + C α) * Q
  rw [map_mul, map_natCast]
  ring

/-- With at least one of the `n` peripherals in phase, the reduced Jacobian has amplitude,
winner-difference, loser and mean–frequency factors, with multiplicities `n`, `|s|-1`,
`n-|s|` and degree two respectively. Here `A=(c+γ)f′(0)`, `q₀=g′(0)` and `qπ=g′(π)`
when the matrix is taken from `hasFDerivAt_point`; the identity itself needs no signs. -/
public theorem charpoly_winners {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty)
    (b α β A q₀ qπ : ℝ) :
    (jacobian s b α β A q₀ qπ).charpoly =
      (X + C β)^n * (X + C (b*q₀))^(s.card - 1) * (X + C (b*qπ))^(n - s.card) *
      (X^2 + C (b*q₀ + s.card * (A/n)) * X + C (α * (s.card * (A/n)))) := by
  have hw : (X + C (b*q₀)) ^ s.card = (X + C (b*q₀)) ^ (s.card - 1) * (X + C (b*q₀)) := by
    rw [← pow_succ, Nat.sub_add_cancel (Finset.card_pos.mpr hs)]
  rw [jacobian, charpoly_fromBlocks_zero₁₂, charpoly_diagonal, phase_charpoly, hw]
  simp only [map_neg, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    map_add, map_mul]
  ring

/-- For zero winners among `n` peripherals, the reduced Jacobian has one frequency factor `X`,
`n` factors `X+bqπ` and `n` amplitude factors `X+β`. In particular, if `β>0` and `bqπ>0`
there is one simple zero and the `2n` remaining eigenvalues, counted with multiplicity,
are negative. No conclusion on the nonlinear zero mode follows. -/
public theorem charpoly_noWinners (n : ℕ) (b α β A q₀ qπ : ℝ) :
    (jacobian (∅ : Finset (Fin n)) b α β A q₀ qπ).charpoly =
      (X + C β)^n * (X + C (b*qπ))^n * X := by
  have hb : phaseBlock (∅ : Finset (Fin n)) b α A q₀ qπ =
      fromBlocks (diagonal (fun _ : Fin n => -(b * qπ))) (of fun _ (_ : Unit) => (-1 : ℝ))
        0 (0 : Matrix Unit Unit ℝ) := by
    ext i j
    rcases i with i | u <;> rcases j with j | v <;>
      simp [phaseBlock, vecMulVec_apply, diagonal_apply, fromBlocks, of_apply]
  rw [jacobian, charpoly_fromBlocks_zero₁₂, hb, charpoly_fromBlocks_zero₂₁,
    charpoly_diagonal, charpoly_zero, charpoly_diagonal]
  simp
  ring

/-- For any nonempty winner set and any real parameters, a complex number is in the
spectrum of the real reduced Jacobian exactly when it is an amplitude, transverse winner,
loser, or mean–frequency root. A linear factor with exponent zero contributes no root. -/
public theorem mem_spectrum_winners {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty)
    (b α β A q₀ qπ : ℝ) (z : ℂ) :
    z ∈ spectrum ℂ ((jacobian s b α β A q₀ qπ).map (algebraMap ℝ ℂ)) ↔
      z = -(β : ℂ) ∨ (1 < s.card ∧ z = -((b*q₀ : ℝ) : ℂ)) ∨
      (s.card < n ∧ z = -((b*qπ : ℝ) : ℂ)) ∨
      z^2 + ((b*q₀ + s.card * (A/n) : ℝ) : ℂ) * z + ((α * (s.card * (A/n)) : ℝ) : ℂ) = 0 := by
  have hn : n ≠ 0 := by
    have := Finset.card_pos.mpr hs
    have := Finset.card_le_univ s
    simp only [Fintype.card_fin] at this
    omega
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map, charpoly_winners s hs]
  have pw (a : ℂ) (m : ℕ) : a ^ m = 0 ↔ m ≠ 0 ∧ a = 0 := by
    cases m <;> simp
  have h₁ : s.card - 1 ≠ 0 ↔ 1 < s.card := by omega
  have h₂ : n - s.card ≠ 0 ↔ s.card < n := by omega
  simp only [Polynomial.IsRoot, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    map_X, map_C, eval_mul, eval_pow, eval_add, eval_X, eval_C, mul_eq_zero, pw,
    h₁, h₂, add_eq_zero_iff_eq_neg, or_assoc]
  rw [and_iff_right hn]
  rfl

private lemma quadratic_left {t d : ℝ} (hd : 0 < d) :
    (∀ z : ℂ, z^2 + (t : ℂ)*z + (d : ℂ) = 0 → z.re < 0) ↔ 0 < t := by
  have hc := MetaMathlibExt.routhHurwitzCubic_iff d (t+d) (t+1)
  have fac (z : ℂ) : z^3 + ((t+1 : ℝ) : ℂ)*z^2 + ((t+d : ℝ) : ℂ)*z + (d : ℂ) =
      (z+1) * (z^2 + (t : ℂ)*z + (d : ℂ)) := by push_cast; ring
  constructor
  · intro h
    obtain ⟨h₁, _, h₂⟩ := hc.mp fun z hz => by
      rw [fac, mul_eq_zero] at hz
      rcases hz with hz | hz
      · simp [eq_neg_of_add_eq_zero_left hz]
      · exact h z hz
    have hpos : 0 < t * (t + 1 + d) := by nlinarith
    exact pos_of_mul_pos_left hpos (by linarith)
  · intro ht z hz
    apply hc.mpr ⟨by linarith, hd, ?_⟩ z
    · rw [fac, hz, mul_zero]
    · nlinarith [mul_pos ht (show 0 < t+1+d by linarith)]

private lemma hurwitz_iff {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty)
    {b α β A q₀ qπ : ℝ} (ha : 0 < α) (hβ : 0 < β) (hA : 0 < A) :
    (jacobian s b α β A q₀ qπ).IsHurwitz ↔ (1 < s.card → 0 < b*q₀) ∧
      (s.card < n → 0 < b*qπ) ∧ 0 < b*q₀ + s.card * (A/n) := by
  have hk := Finset.card_pos.mpr hs
  have hn : 0 < n := by simpa using hk.trans_le (Finset.card_le_univ s)
  have hd : 0 < α * (s.card * (A/n)) := by positivity
  change (∀ z : ℂ, z ∈ spectrum ℂ ((jacobian s b α β A q₀ qπ).map (algebraMap ℝ ℂ)) →
    z.re < 0) ↔ _
  simp only [mem_spectrum_winners s hs, or_imp, forall_and,
    forall_eq, and_imp, Complex.neg_re, Complex.ofReal_re, neg_lt_zero]
  constructor
  · rintro ⟨_, h₀, hπ, hq⟩
    exact ⟨fun hc => by simpa using h₀ _ hc rfl, fun hc => by simpa using hπ _ hc rfl,
      (quadratic_left hd).mp hq⟩
  · rintro ⟨h₀, hπ, ht⟩
    refine ⟨hβ, ?_, ?_, (quadratic_left hd).mpr ht⟩
    · rintro z hc rfl
      simpa using h₀ hc
    · rintro z hc rfl
      simpa using hπ hc

/-- In the identical-frequency star with `n≥2`, positive `α,β,A=(c+γ)f′(0)` and endpoint
slopes `q₀=g′(0)>0>qπ=g′(π)`, the reduced Jacobian at any singleton winner is strictly
Hurwitz exactly for the open coupling interval `-A/(n q₀) < b < 0` (equation (19)). -/
public theorem singleton_isHurwitz_iff {n : ℕ} (hn : 2 ≤ n) (i : Fin n) {b α β A q₀ qπ : ℝ}
    (ha : 0 < α) (hβ : 0 < β) (hA : 0 < A) (h₀ : 0 < q₀) (hπ : qπ < 0) :
    (jacobian {i} b α β A q₀ qπ).IsHurwitz ↔ -A / (n*q₀) < b ∧ b < 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [hurwitz_iff {i} (Finset.singleton_nonempty i) ha hβ hA]
  simp only [Finset.card_singleton, lt_self_iff_false, false_implies, true_and,
    Nat.cast_one, one_mul, Nat.lt_of_succ_le hn, true_implies]
  rw [← div_div, div_lt_iff₀ h₀, neg_div]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, neg_of_mul_pos_left h₁ hπ.le⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨mul_pos_of_neg_of_neg h₂ hπ, by linarith⟩

/-- For `n≥2` fully synchronized identical peripherals, positive rates `α,β`, positive
winner slope `A=(c+γ)f′(0)`, and `q₀=g′(0)>0`, the reduced Jacobian is strictly Hurwitz
exactly for `b>0`. The antiphase slope does not enter (equation (28)). -/
public theorem full_isHurwitz_iff {n : ℕ} (hn : 2 ≤ n) {b α β A q₀ qπ : ℝ}
    (ha : 0 < α) (hβ : 0 < β) (hA : 0 < A) (h₀ : 0 < q₀) :
    (jacobian (Finset.univ : Finset (Fin n)) b α β A q₀ qπ).IsHurwitz ↔ 0 < b := by
  have hn' : 0 < n := by omega
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn'⟩, Finset.mem_univ _⟩
  rw [hurwitz_iff _ hs ha hβ hA]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.lt_of_succ_le hn, true_implies,
    lt_self_iff_false, false_implies, true_and]
  constructor
  · exact fun h => pos_of_mul_pos_left h.1 h₀.le
  · intro hb
    exact ⟨mul_pos hb h₀, by positivity⟩

/-- For a winner set of size at least two with at least one loser, nonzero coupling and
opposite endpoint slopes `q₀>0>qπ`, the reduced Jacobian has both a positive and a negative
real eigenvalue in its complex spectrum. No sign hypothesis on the adaptation rates is
needed for these transverse modes. This is the spectral saddle statement, not hyperbolicity. -/
public theorem mixed_spectral_signs {n : ℕ} (s : Finset (Fin n)) (hw : 1 < s.card)
    (hl : s.card < n) {b α β A q₀ qπ : ℝ} (hb : b ≠ 0) (h₀ : 0 < q₀) (hπ : qπ < 0) :
    ∃ x y : ℝ, x < 0 ∧ 0 < y ∧
      (x : ℂ) ∈ spectrum ℂ ((jacobian s b α β A q₀ qπ).map (algebraMap ℝ ℂ)) ∧
      (y : ℂ) ∈ spectrum ℂ ((jacobian s b α β A q₀ qπ).map (algebraMap ℝ ℂ)) := by
  have mem := mem_spectrum_winners s (Finset.card_pos.mp (by omega)) b α β A q₀ qπ
  have hW := (mem (-((b*q₀ : ℝ) : ℂ))).2 (Or.inr (Or.inl ⟨hw, rfl⟩))
  have hL := (mem (-((b*qπ : ℝ) : ℂ))).2 (Or.inr (Or.inr (Or.inl ⟨hl, rfl⟩)))
  rcases lt_or_gt_of_ne hb with h | h
  · exact ⟨-(b*qπ), -(b*q₀), neg_lt_zero.mpr (mul_pos_of_neg_of_neg h hπ),
      neg_pos.mpr (mul_neg_of_neg_of_pos h h₀), by simpa using hL, by simpa using hW⟩
  · exact ⟨-(b*q₀), -(b*qπ), neg_lt_zero.mpr (mul_pos h h₀),
      neg_pos.mpr (mul_neg_of_pos_of_neg h hπ), by simpa using hW, by simpa using hL⟩

/-- At zero return coupling, if at least one winner is present, and `α,β,A=(c+γ)f′(0)`
are positive, every spectral value of the reduced Jacobian is zero or has negative real part.
In particular mixed states do not always have eigenvalues of opposite real signs. -/
public theorem zeroCoupling_spectrum {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty)
    {α β A q₀ qπ : ℝ} (ha : 0 < α) (hβ : 0 < β) (hA : 0 < A) {z : ℂ}
    (hz : z ∈ spectrum ℂ ((jacobian s 0 α β A q₀ qπ).map (algebraMap ℝ ℂ))) :
    z = 0 ∨ z.re < 0 := by
  have hk := Finset.card_pos.mpr hs
  have hn : 0 < n := by simpa using hk.trans_le (Finset.card_le_univ s)
  have ht : 0 < (s.card : ℝ) * (A/n) := by positivity
  rw [mem_spectrum_winners s hs] at hz
  simp only [zero_mul, Complex.ofReal_zero, neg_zero, zero_add] at hz
  rcases hz with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | h
  · exact Or.inr (by simpa using hβ)
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ((quadratic_left (mul_pos ha ht)).mpr ht z h)

/-- For a nonempty cluster of identical-frequency peripherals with positive `α` and
`A=(c+γ)f′(0)`, vanishing `bq₀+|s|A/n` puts the two distinct nonzero purely imaginary
numbers `±i√(α|s|A/n)` in the spectrum of the reduced Jacobian. This is a statement about
the linearization only; it does not assert a bifurcation or a periodic solution. -/
public theorem imaginary_pair {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty)
    {b α β A q₀ qπ : ℝ} (ha : 0 < α) (hA : 0 < A) (ht : b * q₀ + s.card * (A / n) = 0) :
    ∃ r : ℝ, 0 < r ∧ r^2 = α*(s.card*(A/n)) ∧
      (r : ℂ)*Complex.I ∈ spectrum ℂ ((jacobian s b α β A q₀ qπ).map (algebraMap ℝ ℂ)) ∧
      -((r : ℂ)*Complex.I) ∈ spectrum ℂ ((jacobian s b α β A q₀ qπ).map (algebraMap ℝ ℂ)) := by
  have hk := Finset.card_pos.mpr hs
  have hn : 0 < n := by simpa using hk.trans_le (Finset.card_le_univ s)
  let d := α*(s.card*(A/n))
  have hd : 0 < d := by dsimp [d]; positivity
  have hroot := Real.sq_sqrt hd.le
  have hc : (Real.sqrt d : ℂ)^2 = (d : ℂ) := by exact_mod_cast hroot
  refine ⟨Real.sqrt d, Real.sqrt_pos.mpr hd, hroot, ?_, ?_⟩ <;>
    apply (mem_spectrum_winners s hs ..).mpr <;>
    right <;> right <;> right <;>
    simp [ht, mul_pow, Complex.I_sq, hc, d]

/-- Take the standard-coordinate matrix of the Fréchet derivative of the identical-frequency
field at the singleton pattern itself. Suppose `n ≥ 2`, `f(0)=f(π)=0`, the slopes of `f,g,h`
at `0,π` are `(p,0)`, `(q₀,qπ)`, `(0,0)`, respectively, `α,β,(c+γ)p,q₀>0` and `qπ<0`.
Then this matrix is strictly Hurwitz exactly for `-(c+γ)p/(n q₀) < b < 0`. Endpoint values
of `g,h` are not needed for the derivative; `field_point` gives stationarity separately. -/
public theorem singleton_fderiv_isHurwitz_iff {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (ω b α β c γ : ℝ) {f g h : ℝ → ℝ} {p q₀ qπ : ℝ} (jets : EndpointSlopes f g h p q₀ qπ)
    (ha : 0 < α) (hβ : 0 < β) (hA : 0 < (c + γ) * p) (h₀ : 0 < q₀) (hπ : qπ < 0) :
    (fderiv ℝ (field ω b α β c γ f g h) (point {i} ω c γ)).toLinearMap.toMatrix'.IsHurwitz ↔
      -((c + γ) * p) / (n * q₀) < b ∧ b < 0 := by
  rw [(hasFDerivAt_point {i} ω b α β c γ jets).fderiv]
  simpa using singleton_isHurwitz_iff (b := b) hn i ha hβ hA h₀ hπ

end Domains.Biology.Neuroscience.AdaptiveStarSpectrum
