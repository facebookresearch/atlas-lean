/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Martingale.Basic
public import MathlibExt.Analysis.BeurlingAhlfors

@[expose] public section

namespace MathlibExt.Probability.Martingale.BurkholderBellman

open MeasureTheory ProbabilityTheory
open MathlibExt.Analysis.BeurlingAhlfors (pstar pstar_two two_le_pstar one_le_pstar_sub_one)

/-!
# Burkholder's martingale transform inequality via Bellman functions

A discrete-time Bellman-function framework for martingale transforms.

* `IsContractiveTransform ℱ f g ε`: `g` is a transform of `f` by a predictable multiplier
  `ε` with `|ε| ≤ 1`, i.e. `g (n+1) - g n = ε n * (f (n+1) - f n)` with `ε n` measurable for
  `ℱ n`, and `|g 0| ≤ |f 0|`.
* `BellmanCertificate V`: a majorant `U ≥ V` that is nonpositive on `|y| ≤ |x|` and has the
  zigzag supergradient property `U (x + h) (y + e h) ≤ U x y + D x y e * h` for `|e| ≤ 1`.
* `integral_le_zero_of_certificate`: the abstract telescoping lemma. For a martingale `f`
  and a contractive transform `g`, `∫ U (f N) (g N) ≤ 0`, hence `∫ V (f N) (g N) ≤ 0`.
* `BellmanGrowth`: polynomial growth bounds that discharge all integrability side
  conditions when every `f n` is in `L^p`.
* `integral_rpow_le_of_certificate`: the reusable interface. A certificate for
  `V x y = |y|^p - C^p |x|^p` with `p`-growth gives `𝔼|g_N|^p ≤ C^p 𝔼|f_N|^p`.
* `integral_sq_le`: the `p = 2` instance (`U = V = y² - x²`), unconditional.
* `burkholderU`, `burkholderD`: Burkholder's exact function
  `u_p(x, y) = α_p (|y| - (p* - 1)|x|)(|x| + |y|)^{p-1}` and its directional supergradient.

Source: D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale
transforms*, Ann. Probab. 12 (1984), 647–702; the sharp constant `p* - 1`.
-/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-! ## Contractive martingale transforms -/

/-- **Contractive martingale transform.** `g` is the transform of `f` by a predictable
multiplier `ε` bounded by one: `g_{n+1} - g_n = ε_n (f_{n+1} - f_n)` where `ε_n` is
`ℱ_n`-measurable and `|ε_n| ≤ 1`; the starting values satisfy `|g_0| ≤ |f_0|` with `g_0`
measurable for `ℱ_0`. -/
structure IsContractiveTransform (ℱ : Filtration ℕ m0) (f g ε : ℕ → Ω → ℝ) : Prop where
  init : ∀ ω, |g 0 ω| ≤ |f 0 ω|
  step : ∀ n ω, g (n + 1) ω - g n ω = ε n ω * (f (n + 1) ω - f n ω)
  bound : ∀ n ω, |ε n ω| ≤ 1
  predictable : ∀ n, StronglyMeasurable[ℱ n] (ε n)
  measurable_zero : StronglyMeasurable[ℱ 0] (g 0)

namespace IsContractiveTransform

variable {f g ε : ℕ → Ω → ℝ}

theorem succ_eq (hT : IsContractiveTransform ℱ f g ε) (n : ℕ) :
    g (n + 1) = fun ω => g n ω + ε n ω * (f (n + 1) ω - f n ω) := by
  funext ω
  linarith [hT.step n ω]

/-- The transform of an adapted process is adapted. -/
theorem adapted (hT : IsContractiveTransform ℱ f g ε) (hf : StronglyAdapted ℱ f) :
    StronglyAdapted ℱ g := by
  intro n
  induction n with
  | zero => exact hT.measurable_zero
  | succ n ih =>
    rw [hT.succ_eq n]
    exact (ih.mono (ℱ.mono (Nat.le_succ n))).add
      (((hT.predictable n).mono (ℱ.mono (Nat.le_succ n))).mul
        ((hf (n + 1)).sub ((hf n).mono (ℱ.mono (Nat.le_succ n)))))

end IsContractiveTransform

/-! ## The martingale orthogonality step -/

/-- A predictable coefficient times a martingale increment has zero mean. -/
theorem integral_mul_increment_eq_zero [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hf : Martingale f ℱ μ) {n : ℕ} {c : Ω → ℝ} (hc : StronglyMeasurable[ℱ n] c)
    (hcd : Integrable (fun ω => c ω * (f (n + 1) ω - f n ω)) μ) :
    ∫ ω, c ω * (f (n + 1) ω - f n ω) ∂μ = 0 := by
  have hd : Integrable (f (n + 1) - f n) μ := (hf.integrable _).sub (hf.integrable _)
  have hcd' : Integrable (c * (f (n + 1) - f n)) μ := hcd
  have h1 := condExp_mul_of_stronglyMeasurable_left hc hcd' hd
  have h2 : μ[f (n + 1) - f n | ℱ n] =ᵐ[μ] 0 := by
    have hs := condExp_sub (hf.integrable (n + 1)) (hf.integrable n) (ℱ n) (μ := μ)
    have ha := hf.condExp_ae_eq (Nat.le_succ n)
    have hb : μ[f n | ℱ n] = f n :=
      condExp_of_stronglyMeasurable (ℱ.le n) (hf.stronglyAdapted n) (hf.integrable n)
    filter_upwards [hs, ha] with ω hs ha
    rw [hs, Pi.sub_apply, ha, hb, Pi.zero_apply, sub_self]
  calc ∫ ω, c ω * (f (n + 1) ω - f n ω) ∂μ = ∫ ω, (c * (f (n + 1) - f n)) ω ∂μ := rfl
    _ = ∫ ω, (μ[c * (f (n + 1) - f n) | ℱ n]) ω ∂μ := (integral_condExp (ℱ.le n)).symm
    _ = ∫ ω, (c * μ[f (n + 1) - f n | ℱ n]) ω ∂μ := integral_congr_ae h1
    _ = 0 := by
      rw [integral_eq_zero_of_ae]
      filter_upwards [h2] with _ h2
      simp [h2]

/-! ## Bellman certificates and the abstract telescoping lemma -/

/-- **Bellman certificate** for a target function `V`. `U` majorizes `V`, is nonpositive on
the starting region `|y| ≤ |x|`, and along every direction `(1, e)` with `|e| ≤ 1` lies
below its tangent line with slope `D x y e` (the zigzag supergradient property). -/
structure BellmanCertificate (V : ℝ → ℝ → ℝ) where
  /-- The Bellman majorant. -/
  U : ℝ → ℝ → ℝ
  /-- The directional supergradient along `(1, e)`. -/
  D : ℝ → ℝ → ℝ → ℝ
  measurable_U : Measurable (fun q : ℝ × ℝ => U q.1 q.2)
  measurable_D : Measurable (fun q : ℝ × ℝ × ℝ => D q.1 q.2.1 q.2.2)
  majorize : ∀ x y, V x y ≤ U x y
  init : ∀ x y, |y| ≤ |x| → U x y ≤ 0
  zigzag : ∀ x y e h, |e| ≤ 1 → U (x + h) (y + e * h) ≤ U x y + D x y e * h

namespace BellmanCertificate

variable {V : ℝ → ℝ → ℝ} (B : BellmanCertificate V)

/-- One Bellman step: the expected value of `U` does not increase along the transform. -/
theorem integral_step_le [IsFiniteMeasure μ] {f g ε : ℕ → Ω → ℝ} (hf : Martingale f ℱ μ)
    (hT : IsContractiveTransform ℱ f g ε) (n : ℕ)
    (hU : ∀ n, Integrable (fun ω => B.U (f n ω) (g n ω)) μ)
    (hD : ∀ n, Integrable
      (fun ω => B.D (f n ω) (g n ω) (ε n ω) * (f (n + 1) ω - f n ω)) μ) :
    ∫ ω, B.U (f (n + 1) ω) (g (n + 1) ω) ∂μ ≤ ∫ ω, B.U (f n ω) (g n ω) ∂μ := by
  have hg := hT.adapted hf.stronglyAdapted
  have hc : StronglyMeasurable[ℱ n] (fun ω => B.D (f n ω) (g n ω) (ε n ω)) := by
    refine Measurable.stronglyMeasurable ?_
    exact B.measurable_D.comp ((hf.stronglyAdapted n).measurable.prodMk
      ((hg n).measurable.prodMk (hT.predictable n).measurable))
  have h0 := integral_mul_increment_eq_zero hf hc (hD n)
  have hpt : ∀ ω, B.U (f (n + 1) ω) (g (n + 1) ω) ≤
      B.U (f n ω) (g n ω) + B.D (f n ω) (g n ω) (ε n ω) * (f (n + 1) ω - f n ω) := by
    intro ω
    have := B.zigzag (f n ω) (g n ω) (ε n ω) (f (n + 1) ω - f n ω) (hT.bound n ω)
    have e1 : f n ω + (f (n + 1) ω - f n ω) = f (n + 1) ω := by ring
    have e2 : g n ω + ε n ω * (f (n + 1) ω - f n ω) = g (n + 1) ω := by
      linarith [hT.step n ω]
    rwa [e1, e2] at this
  calc ∫ ω, B.U (f (n + 1) ω) (g (n + 1) ω) ∂μ
      ≤ ∫ ω, (B.U (f n ω) (g n ω) +
          B.D (f n ω) (g n ω) (ε n ω) * (f (n + 1) ω - f n ω)) ∂μ :=
        integral_mono (hU (n + 1)) ((hU n).add (hD n)) hpt
    _ = ∫ ω, B.U (f n ω) (g n ω) ∂μ := by rw [integral_add (hU n) (hD n), h0, add_zero]

/-- **Abstract Bellman telescoping lemma.** For a martingale `f`, a contractive transform `g`
and a Bellman certificate whose integrability side conditions hold, `∫ U(f_N, g_N) ≤ 0`. -/
theorem integral_U_le_zero [IsFiniteMeasure μ] {f g ε : ℕ → Ω → ℝ} (hf : Martingale f ℱ μ)
    (hT : IsContractiveTransform ℱ f g ε)
    (hU : ∀ n, Integrable (fun ω => B.U (f n ω) (g n ω)) μ)
    (hD : ∀ n, Integrable
      (fun ω => B.D (f n ω) (g n ω) (ε n ω) * (f (n + 1) ω - f n ω)) μ) (N : ℕ) :
    ∫ ω, B.U (f N ω) (g N ω) ∂μ ≤ 0 := by
  induction N with
  | zero => exact integral_nonpos fun ω => B.init _ _ (hT.init ω)
  | succ n ih => exact (B.integral_step_le hf hT n hU hD).trans ih

/-- The target inequality `∫ V(f_N, g_N) ≤ 0` from a certificate. -/
theorem integral_le_zero_of_certificate [IsFiniteMeasure μ] {f g ε : ℕ → Ω → ℝ}
    (hf : Martingale f ℱ μ) (hT : IsContractiveTransform ℱ f g ε)
    (hU : ∀ n, Integrable (fun ω => B.U (f n ω) (g n ω)) μ)
    (hD : ∀ n, Integrable
      (fun ω => B.D (f n ω) (g n ω) (ε n ω) * (f (n + 1) ω - f n ω)) μ) (N : ℕ)
    (hV : Integrable (fun ω => V (f N ω) (g N ω)) μ) :
    ∫ ω, V (f N ω) (g N ω) ∂μ ≤ 0 :=
  (integral_mono hV (hU N) fun _ => B.majorize _ _).trans (B.integral_U_le_zero hf hT hU hD N)

end BellmanCertificate

/-! ## Growth bounds discharge integrability -/

/-- **Growth bounds of order `p`** for a Bellman certificate:
`|U x y| ≤ K (|x| + |y|)^p` and `|D x y e| ≤ K (|x| + |y|)^{p-1}` for `|e| ≤ 1`. -/
structure BellmanGrowth {V : ℝ → ℝ → ℝ} (B : BellmanCertificate V) (p K : ℝ) : Prop where
  growth_U : ∀ x y, |B.U x y| ≤ K * (|x| + |y|) ^ p
  growth_D : ∀ x y e, |e| ≤ 1 → |B.D x y e| ≤ K * (|x| + |y|) ^ (p - 1)

/-- Young-type bound `a^{p-1} b ≤ a^p + b^p` for `a, b ≥ 0` and `p ≥ 1`. -/
theorem rpow_sub_one_mul_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    a ^ (p - 1) * b ≤ a ^ p + b ^ p := by
  have key : ∀ c : ℝ, 0 ≤ c → c ^ (p - 1) * c = c ^ p := by
    intro c hc
    have := Real.rpow_add' hc (y := p - 1) (z := 1) (by linarith)
    rw [Real.rpow_one, sub_add_cancel] at this
    exact this.symm
  have hap := Real.rpow_nonneg ha p
  have hbp := Real.rpow_nonneg hb p
  rcases le_total b a with h | h
  · calc a ^ (p - 1) * b ≤ a ^ (p - 1) * a :=
          mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ha _)
      _ = a ^ p := key a ha
      _ ≤ a ^ p + b ^ p := le_add_of_nonneg_right hbp
  · calc a ^ (p - 1) * b ≤ b ^ (p - 1) * b :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha h (by linarith)) hb
      _ = b ^ p := key b hb
      _ ≤ a ^ p + b ^ p := le_add_of_nonneg_left hap

section Lp

variable [IsFiniteMeasure μ] {f g ε : ℕ → Ω → ℝ} {p : ℝ}

omit [IsFiniteMeasure μ] in
theorem integrable_abs_rpow {u : Ω → ℝ} (hp : 1 < p) (hu : MemLp u (ENNReal.ofReal p) μ) :
    Integrable (fun ω => |u ω| ^ p) μ := by
  have := hu.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ p)] using this

omit [IsFiniteMeasure μ] in
/-- Every `g_n` of a contractive transform of an `L^p` martingale is in `L^p`. -/
theorem IsContractiveTransform.memLp (hT : IsContractiveTransform ℱ f g ε)
    (hf : Martingale f ℱ μ) (hfp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (n : ℕ) :
    MemLp (g n) (ENNReal.ofReal p) μ := by
  have hg := hT.adapted hf.stronglyAdapted
  induction n with
  | zero =>
    refine (hfp 0).of_le ((hg 0).mono (ℱ.le 0)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ω => by simpa using hT.init ω
  | succ n ih =>
    rw [hT.succ_eq n]
    have hd := (hfp (n + 1)).sub (hfp n)
    have hm : AEStronglyMeasurable (fun ω => ε n ω * (f (n + 1) ω - f n ω)) μ :=
      ((hT.predictable n).mono (ℱ.le n)).aestronglyMeasurable.mul hd.aestronglyMeasurable
    refine ih.add (hd.of_le hm (Filter.Eventually.of_forall fun ω => ?_))
    simp only [Real.norm_eq_abs, abs_mul, Pi.sub_apply]
    exact mul_le_of_le_one_left (abs_nonneg _) (hT.bound n ω)

variable {V : ℝ → ℝ → ℝ} (B : BellmanCertificate V) {K : ℝ}

omit [IsFiniteMeasure μ] in
theorem BellmanGrowth.integrable_U (hG : BellmanGrowth B p K) (hp : 1 < p)
    (hT : IsContractiveTransform ℱ f g ε) (hf : Martingale f ℱ μ)
    (hfp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (n : ℕ) :
    Integrable (fun ω => B.U (f n ω) (g n ω)) μ := by
  have hg := hT.adapted hf.stronglyAdapted
  have hs : MemLp (fun ω => |f n ω| + |g n ω|) (ENNReal.ofReal p) μ :=
    (hfp n).abs.add (hT.memLp hf hfp n).abs
  have hi := (integrable_abs_rpow hp hs).const_mul K
  refine hi.mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · exact (B.measurable_U.comp (((hf.stronglyAdapted n).mono (ℱ.le n)).measurable.prodMk
      ((hg n).mono (ℱ.le n)).measurable)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |f n ω| + |g n ω|)]
    exact hG.growth_U _ _

omit [IsFiniteMeasure μ] in
theorem BellmanGrowth.integrable_D (hG : BellmanGrowth B p K) (hp : 1 < p)
    (hT : IsContractiveTransform ℱ f g ε) (hf : Martingale f ℱ μ)
    (hfp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (n : ℕ) :
    Integrable (fun ω => B.D (f n ω) (g n ω) (ε n ω) * (f (n + 1) ω - f n ω)) μ := by
  have hg := hT.adapted hf.stronglyAdapted
  have hs : MemLp (fun ω => |f n ω| + |g n ω|) (ENNReal.ofReal p) μ :=
    (hfp n).abs.add (hT.memLp hf hfp n).abs
  have hd : MemLp (fun ω => f (n + 1) ω - f n ω) (ENNReal.ofReal p) μ :=
    (hfp (n + 1)).sub (hfp n)
  have hi := ((integrable_abs_rpow hp hs).add (integrable_abs_rpow hp hd)).const_mul |K|
  refine hi.mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · refine AEStronglyMeasurable.mul ?_ hd.aestronglyMeasurable
    exact (B.measurable_D.comp (((hf.stronglyAdapted n).mono (ℱ.le n)).measurable.prodMk
      (((hg n).mono (ℱ.le n)).measurable.prodMk
        ((hT.predictable n).mono (ℱ.le n)).measurable))).aestronglyMeasurable
  · have hs0 : 0 ≤ |f n ω| + |g n ω| := by positivity
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs0]
    set s := |f n ω| + |g n ω|
    set d := f (n + 1) ω - f n ω
    have h1 := hG.growth_D (f n ω) (g n ω) (ε n ω) (hT.bound n ω)
    have h2 := rpow_sub_one_mul_le hs0 (abs_nonneg d) hp.le
    calc |B.D (f n ω) (g n ω) (ε n ω)| * |d| ≤ (|K| * s ^ (p - 1)) * |d| := by
          refine mul_le_mul_of_nonneg_right (h1.trans ?_) (abs_nonneg d)
          exact mul_le_mul_of_nonneg_right (le_abs_self K) (Real.rpow_nonneg hs0 _)
      _ = |K| * (s ^ (p - 1) * |d|) := by ring
      _ ≤ |K| * (s ^ p + |d| ^ p) := mul_le_mul_of_nonneg_left h2 (abs_nonneg K)

/-- **Bellman certificate interface.** A certificate for `V x y = |y|^p - C^p |x|^p` with
growth of order `p` yields `𝔼|g_N|^p ≤ C^p 𝔼|f_N|^p` for every contractive transform `g` of
an `L^p` martingale `f`. -/
theorem integral_rpow_le_of_certificate {C : ℝ}
    (B : BellmanCertificate fun x y => |y| ^ p - C ^ p * |x| ^ p)
    (hG : BellmanGrowth B p K) (hp : 1 < p)
    (hT : IsContractiveTransform ℱ f g ε) (hf : Martingale f ℱ μ)
    (hfp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (N : ℕ) :
    ∫ ω, |g N ω| ^ p ∂μ ≤ C ^ p * ∫ ω, |f N ω| ^ p ∂μ := by
  have hgi := integrable_abs_rpow hp (hT.memLp hf hfp N)
  have hfi := integrable_abs_rpow hp (hfp N)
  have h := B.integral_le_zero_of_certificate hf hT (hG.integrable_U B hp hT hf hfp)
    (hG.integrable_D B hp hT hf hfp) N (hgi.sub (hfi.const_mul _))
  rw [integral_sub hgi (hfi.const_mul _), integral_const_mul] at h
  linarith

end Lp

/-! ## The case `p = 2` -/

/-- The quadratic Bellman certificate `U = V = y² - x²`, with slope `2 (y e - x)`. -/
noncomputable def sqCertificate :
    BellmanCertificate fun x y => |y| ^ (2 : ℝ) - (1 : ℝ) ^ (2 : ℝ) * |x| ^ (2 : ℝ) where
  U x y := y ^ 2 - x ^ 2
  D x y e := 2 * (y * e - x)
  measurable_U := by fun_prop
  measurable_D := by fun_prop
  majorize x y := by
    simp only [Real.rpow_two, sq_abs, one_pow, one_mul, le_refl]
  init x y h := sub_nonpos.mpr (sq_le_sq.mpr h)
  zigzag x y e h he := by
    have : e ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg e]
    nlinarith [sq_nonneg h, mul_nonneg (sub_nonneg.mpr this) (sq_nonneg h)]

theorem sqCertificate_growth : BellmanGrowth sqCertificate 2 2 where
  growth_U x y := by
    simp only [sqCertificate, Real.rpow_two]
    rw [abs_le]
    constructor <;> nlinarith [abs_nonneg x, abs_nonneg y, sq_abs x, sq_abs y]
  growth_D x y e he := by
    have h1 : |y * e - x| ≤ |x| + |y| := by
      have : |y * e| ≤ |y| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg y) he
      calc |y * e - x| ≤ |y * e| + |x| := abs_sub _ _
        _ ≤ |x| + |y| := by linarith
    change |2 * (y * e - x)| ≤ 2 * (|x| + |y|) ^ ((2 : ℝ) - 1)
    rw [abs_mul, abs_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    linarith

/-- **Burkholder's inequality at `p = 2`**, unconditional: `𝔼 g_N² ≤ 𝔼 f_N²` for every
contractive transform of a square-integrable martingale. -/
theorem integral_sq_le [IsFiniteMeasure μ] {f g ε : ℕ → Ω → ℝ}
    (hT : IsContractiveTransform ℱ f g ε) (hf : Martingale f ℱ μ)
    (hfp : ∀ n, MemLp (f n) 2 μ) (N : ℕ) :
    ∫ ω, g N ω ^ 2 ∂μ ≤ ∫ ω, f N ω ^ 2 ∂μ := by
  have hfp' : ∀ n, MemLp (f n) (ENNReal.ofReal 2) μ := by simpa using hfp
  have := integral_rpow_le_of_certificate sqCertificate sqCertificate_growth one_lt_two hT hf
    hfp' N
  simpa [Real.rpow_two, sq_abs] using this

/-! ## Burkholder's function -/

section Burkholder

/-- The sharp constant `β_p = p* - 1`. -/
noncomputable def burkholderβ (p : ℝ) : ℝ := pstar p - 1

/-- Burkholder's normalising constant `α_p = p (1 - 1/p*)^{p-1}`. -/
noncomputable def burkholderα (p : ℝ) : ℝ := p * (1 - 1 / pstar p) ^ (p - 1)

/-- **Burkholder's function** `u_p(x, y) = α_p (|y| - (p* - 1)|x|)(|x| + |y|)^{p-1}`. -/
noncomputable def burkholderU (p x y : ℝ) : ℝ :=
  burkholderα p * (|y| - burkholderβ p * |x|) * (|x| + |y|) ^ (p - 1)

/-- The directional supergradient `∂ₓu_p + e ∂ᵧu_p` of Burkholder's function, written with
`(|x| + |y|)^{p-1}` and a bounded ratio so that it is defined (as `0`) at the origin. On the
axes it uses `Real.sign 0 = 0`, i.e. the midpoint of the one-sided slopes. -/
noncomputable def burkholderD (p x y e : ℝ) : ℝ :=
  burkholderα p * (|x| + |y|) ^ (p - 1) *
    ((Real.sign x * (-(p * burkholderβ p) * |x| + (p - 1 - burkholderβ p) * |y|) +
      e * (Real.sign y * ((1 - (p - 1) * burkholderβ p) * |x| + p * |y|))) / (|x| + |y|))

/-- **Majorization** `|y|^p - (p* - 1)^p |x|^p ≤ u_p(x, y)` (Burkholder 1984). Named
proposition: its one-variable proof is not formalized here. -/
def BurkholderMajorizes (p : ℝ) : Prop :=
  ∀ x y : ℝ, |y| ^ p - burkholderβ p ^ p * |x| ^ p ≤ burkholderU p x y

/-- **Zigzag supergradient property** of `u_p` (Burkholder 1984): along every direction
`(1, e)` with `|e| ≤ 1`, `u_p` lies below its tangent line with slope `burkholderD`. Named
proposition: its piecewise-concavity proof is not formalized here. -/
def BurkholderZigzag (p : ℝ) : Prop :=
  ∀ x y e h : ℝ, |e| ≤ 1 →
    burkholderU p (x + h) (y + e * h) ≤ burkholderU p x y + burkholderD p x y e * h

theorem one_le_burkholderβ {p : ℝ} (hp : 1 < p) : 1 ≤ burkholderβ p :=
  one_le_pstar_sub_one hp

theorem burkholderα_nonneg {p : ℝ} (hp : 1 < p) : 0 ≤ burkholderα p := by
  have h2 := two_le_pstar hp
  have : 0 ≤ 1 - 1 / pstar p := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  exact mul_nonneg (by linarith) (Real.rpow_nonneg this _)

theorem measurable_sign : Measurable Real.sign := by
  have : Real.sign = fun r => if r < 0 then -1 else if 0 < r then 1 else 0 := rfl
  rw [this]
  exact Measurable.ite (measurableSet_Iio (a := (0 : ℝ))) measurable_const
    (Measurable.ite (measurableSet_Ioi (a := (0 : ℝ))) measurable_const measurable_const)

theorem sign_mul_abs' (r : ℝ) : Real.sign r * |r| = r := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp [h]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

theorem abs_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

/-- Burkholder's function is nonpositive on the starting region `|y| ≤ |x|`. -/
theorem burkholderU_nonpos {p x y : ℝ} (hp : 1 < p) (h : |y| ≤ |x|) : burkholderU p x y ≤ 0 := by
  have hβ := one_le_burkholderβ hp
  have h1 : |y| - burkholderβ p * |x| ≤ 0 := by nlinarith [abs_nonneg x]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (burkholderα_nonneg hp) h1) (Real.rpow_nonneg (by positivity) _)

/-- The growth constant used for Burkholder's certificate. -/
noncomputable def burkholderK (p : ℝ) : ℝ :=
  burkholderα p * (2 * p * burkholderβ p + 2 * p + burkholderβ p + 1)

theorem rpow_sub_one_mul_self {w p : ℝ} (hw : 0 ≤ w) (hp : 1 ≤ p) :
    w ^ (p - 1) * w = w ^ p := by
  have := Real.rpow_add' hw (y := p - 1) (z := 1) (by linarith)
  rw [Real.rpow_one, sub_add_cancel] at this
  exact this.symm

theorem abs_burkholderU_le {p : ℝ} (hp : 1 < p) (x y : ℝ) :
    |burkholderU p x y| ≤ burkholderK p * (|x| + |y|) ^ p := by
  have hβ := one_le_burkholderβ hp
  have hα := burkholderα_nonneg hp
  set w := |x| + |y| with hw
  have hw0 : 0 ≤ w := by positivity
  have hz : |(|y| - burkholderβ p * |x|)| ≤ burkholderβ p * w := by
    rw [abs_le]; constructor <;> nlinarith [abs_nonneg x, abs_nonneg y]
  have hwp := Real.rpow_nonneg hw0 (p - 1)
  calc |burkholderU p x y|
      = burkholderα p * |(|y| - burkholderβ p * |x|)| * w ^ (p - 1) := by
        rw [burkholderU, abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hwp]
    _ ≤ burkholderα p * (burkholderβ p * w) * w ^ (p - 1) := by gcongr
    _ = burkholderα p * burkholderβ p * (w ^ (p - 1) * w) := by ring
    _ = burkholderα p * burkholderβ p * w ^ p := by rw [rpow_sub_one_mul_self hw0 hp.le]
    _ ≤ burkholderK p * w ^ p := by
        gcongr
        rw [burkholderK]
        refine mul_le_mul_of_nonneg_left ?_ hα
        nlinarith

theorem abs_burkholderD_le {p : ℝ} (hp : 1 < p) (x y e : ℝ) (he : |e| ≤ 1) :
    |burkholderD p x y e| ≤ burkholderK p * (|x| + |y|) ^ (p - 1) := by
  have hβ := one_le_burkholderβ hp
  have hα := burkholderα_nonneg hp
  set w := |x| + |y| with hw
  have hw0 : 0 ≤ w := by positivity
  have hwp := Real.rpow_nonneg hw0 (p - 1)
  set N := Real.sign x * (-(p * burkholderβ p) * |x| + (p - 1 - burkholderβ p) * |y|) +
      e * (Real.sign y * ((1 - (p - 1) * burkholderβ p) * |x| + p * |y|)) with hN
  set c := 2 * p * burkholderβ p + 2 * p + burkholderβ p + 1
  have hN1 : |N| ≤ c * w := by
    have hsx := abs_sign_le_one x
    have hsy := abs_sign_le_one y
    have t1 : |Real.sign x * (-(p * burkholderβ p) * |x| + (p - 1 - burkholderβ p) * |y|)|
        ≤ (p * burkholderβ p) * |x| + (p + burkholderβ p) * |y| := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hsx).trans ?_
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_abs, abs_abs, abs_neg, abs_of_nonneg (by positivity)]
      gcongr
      rw [abs_le]; constructor <;> linarith
    have t2 : |e * (Real.sign y * ((1 - (p - 1) * burkholderβ p) * |x| + p * |y|))|
        ≤ (1 + p * burkholderβ p) * |x| + p * |y| := by
      rw [abs_mul, abs_mul]
      refine (mul_le_of_le_one_left (by positivity) he).trans ?_
      refine (mul_le_of_le_one_left (abs_nonneg _) hsy).trans ?_
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_abs, abs_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ p)]
      gcongr
      rw [abs_le]; constructor <;> nlinarith
    calc |N| ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add t1 t2
      _ ≤ c * w := by
        simp only [c, hw]
        have hpβ : 0 ≤ p * burkholderβ p := by positivity
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 * p + burkholderβ p) (abs_nonneg x),
          mul_nonneg (by linarith : (0:ℝ) ≤ 2 * (p * burkholderβ p) + 1) (abs_nonneg y)]
  have hq : |N / w| ≤ c := by
    rcases hw0.lt_or_eq with hpos | hzero
    · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; exact hN1
    · rw [← hzero, div_zero, abs_zero]; positivity
  calc |burkholderD p x y e| = burkholderα p * w ^ (p - 1) * |N / w| := by
        rw [burkholderD, abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hwp]
    _ ≤ burkholderα p * w ^ (p - 1) * c := by gcongr
    _ = burkholderK p * w ^ (p - 1) := by rw [burkholderK]; ring

/-- **Burkholder's Bellman certificate**, built from the two named properties. -/
noncomputable def burkholderCertificate {p : ℝ} (hp : 1 < p) (hM : BurkholderMajorizes p)
    (hZ : BurkholderZigzag p) :
    BellmanCertificate fun x y => |y| ^ p - burkholderβ p ^ p * |x| ^ p where
  U := burkholderU p
  D := burkholderD p
  measurable_U := by
    unfold burkholderU; fun_prop
  measurable_D := by
    unfold burkholderD
    have := measurable_sign
    fun_prop
  majorize := hM
  init _ _ h := burkholderU_nonpos hp h
  zigzag := hZ

theorem burkholderCertificate_growth {p : ℝ} (hp : 1 < p) (hM : BurkholderMajorizes p)
    (hZ : BurkholderZigzag p) :
    BellmanGrowth (burkholderCertificate hp hM hZ) p (burkholderK p) where
  growth_U := abs_burkholderU_le hp
  growth_D := abs_burkholderD_le hp

/-- **Burkholder's sharp martingale transform inequality** `‖g_N‖_p ≤ (p* - 1) ‖f_N‖_p`, in the
form `𝔼|g_N|^p ≤ (p* - 1)^p 𝔼|f_N|^p`, from the named properties `BurkholderMajorizes p` and
`BurkholderZigzag p` of Burkholder's function. -/
theorem integral_rpow_le_burkholder [IsFiniteMeasure μ] {p : ℝ} (hp : 1 < p)
    (hM : BurkholderMajorizes p) (hZ : BurkholderZigzag p) {f g ε : ℕ → Ω → ℝ}
    (hT : IsContractiveTransform ℱ f g ε) (hf : Martingale f ℱ μ)
    (hfp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (N : ℕ) :
    ∫ ω, |g N ω| ^ p ∂μ ≤ (pstar p - 1) ^ p * ∫ ω, |f N ω| ^ p ∂μ :=
  integral_rpow_le_of_certificate (burkholderCertificate hp hM hZ)
    (burkholderCertificate_growth hp hM hZ) hp hT hf hfp N

/-! ### Sanity: at `p = 2` both named properties hold -/

theorem burkholderα_two : burkholderα 2 = 1 := by
  simp [burkholderα, pstar_two]; norm_num

theorem burkholderβ_two : burkholderβ 2 = 1 := by
  simp [burkholderβ, pstar_two]; norm_num

theorem burkholderU_two (x y : ℝ) : burkholderU 2 x y = y ^ 2 - x ^ 2 := by
  rw [burkholderU, burkholderα_two, burkholderβ_two, show (2 : ℝ) - 1 = 1 by norm_num,
    Real.rpow_one]
  nlinarith [sq_abs x, sq_abs y]

theorem burkholderD_two (x y e : ℝ) : burkholderD 2 x y e = 2 * (y * e - x) := by
  rw [burkholderD, burkholderα_two, burkholderβ_two, show (2 : ℝ) - 1 = 1 by norm_num,
    Real.rpow_one]
  rcases (by positivity : (0 : ℝ) ≤ |x| + |y|).lt_or_eq with hpos | hzero
  · field_simp
    have hx := sign_mul_abs' x
    have hy := sign_mul_abs' y
    linear_combination (-2 : ℝ) * hx + 2 * e * hy
  · have hx : x = 0 := abs_eq_zero.mp (by linarith [abs_nonneg x, abs_nonneg y])
    have hy : y = 0 := abs_eq_zero.mp (by linarith [abs_nonneg x, abs_nonneg y])
    simp [hx, hy]

theorem burkholderMajorizes_two : BurkholderMajorizes 2 := by
  intro x y
  rw [burkholderU_two, burkholderβ_two, Real.one_rpow, one_mul, Real.rpow_two, Real.rpow_two,
    sq_abs, sq_abs]

theorem burkholderZigzag_two : BurkholderZigzag 2 := by
  intro x y e h he
  rw [burkholderU_two, burkholderU_two, burkholderD_two]
  exact sqCertificate.zigzag x y e h he

end Burkholder

end MathlibExt.Probability.Martingale.BurkholderBellman
