/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Fourier.FiniteAbelian.ConvolutionExponential
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Hadamard conjugation for group-based edge models

A rooted edge acts by adding its increment to precisely the descendant leaves. More generally we
use a homomorphism from edge increments to pattern increments for each edge. With the reference
leaf as origin these are the reduced pattern coordinates; a uniform root contributes a separate
character indicator in absolute coordinates. The phase bound for recovery is on the *combined*
pattern generator. Bounds on the individual summands do not imply this bound.
-/

@[expose] public section

namespace Phylogenetics.GroupBased

open MathlibExt.Analysis.Fourier.FiniteAbelianDFTWanted FiniteFourier

variable {E G X L : Type*} [Fintype E] [AddCommGroup G] [Fintype G]
  [AddCommGroup X] [Fintype X] [DecidableEq X]

/-- For a finite set `A` of descendant leaves, the pattern increment for a group element `g`
is `g` on `A` and zero elsewhere. Only decidable leaf equality and an additive group are needed.

Sources: Sumner, Jarvis and Holland, arXiv:1212.3888, §2.1, edge-indexed translation operators.
-/
def splitShift [DecidableEq L] (A : Finset L) : G →+ (L → G) where
  toFun g i := if i ∈ A then g else 0
  map_zero' := by ext; simp
  map_add' g h := by ext i; by_cases hi : i ∈ A <;> simp [hi]

/-- For finite edge and state sets, homomorphisms `sₑ : G → X` into a finite abelian pattern
group, and complex edge weights `wₑ`, the weight of pattern `x` is the sum of `∏ₑ wₑ(uₑ)` over
assignments with `∑ₑ sₑ(uₑ) = x`. For independent probability kernels this is their pattern law.

Sources: Sumner, Jarvis and Holland, arXiv:1212.3888, §2.1, independent edge substitutions.
-/
noncomputable def patternWeight (s : E → G →+ X) (w : E → G → ℂ) (x : X) : ℂ := by
  classical
  exact ∑ u : E → G, if (∑ e, s e (u e)) = x then ∏ e, w e (u e) else 0

private theorem dft_fiber {A : Type*} [Fintype A] (f : A → X) (w : A → ℂ) (χ : AddChar X ℂ) :
    dftFun (fun x => ∑ a, if f a = x then w a else 0) χ = ∑ a, χ (f a) * w a := by
  classical
  simp only [dftFun, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

omit [Fintype E] [Fintype X] [DecidableEq X] in
private theorem char_sum (χ : AddChar X ℂ) (v : E → X) (S : Finset E) :
    χ (∑ e ∈ S, v e) = ∏ e ∈ S, χ (v e) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [ha, χ.map_add_eq_mul, ih]

/-- For arbitrary complex weights on independent finite abelian edge states, the Fourier
coefficient of their pattern weight at `χ` factors as `∏ₑ ŵₑ(χ ∘ sₑ)`, where `sₑ` sends an
edge increment to its pattern increment. For a split shift, this restricts the leaf characters
to the descendant side of the split.

Sources: Sumner, Jarvis and Holland, arXiv:1212.3888, §§2, 7 (tensor character factorization).
-/
theorem dft_patternWeight (s : E → G →+ X) (w : E → G → ℂ) (χ : AddChar X ℂ) :
    dftFun (patternWeight s w) χ = ∏ e, dftFun (w e) (χ.compAddMonoidHom (s e)) := by
  classical
  unfold patternWeight
  rw [dft_fiber]
  simp only [dftFun, AddChar.compAddMonoidHom_apply, Fintype.prod_sum, char_sum,
    Finset.prod_mul_distrib]

/-- For independent edge weights on finite abelian groups, translate the pattern by `d r` for a
uniform independent root `r ∈ G`, with `d : G → X` additive. Its Fourier coefficient vanishes
unless `χ ∘ d` is trivial, in which case it is the product of the edge coefficients. For constant
root shifts on leaf patterns the restriction `χ ∘ d` is the product of the leaf characters.

Sources: Sumner, Jarvis and Holland, arXiv:1212.3888, Lemma 7.3 and §7.
-/
theorem dft_uniformRoot (s : E → G →+ X) (d : G →+ X) (w : E → G → ℂ) (χ : AddChar X ℂ)
    [Decidable (χ.compAddMonoidHom d = 0)] :
    dftFun (fun x => (Fintype.card G : ℂ)⁻¹ * ∑ r, patternWeight s w (x - d r)) χ =
      if χ.compAddMonoidHom d = 0 then ∏ e, dftFun (w e) (χ.compAddMonoidHom (s e)) else 0 := by
  classical
  let p := patternWeight s w
  have h (x : X) : χ x * ((Fintype.card G : ℂ)⁻¹ * ∑ r, p (x - d r)) =
      (Fintype.card G : ℂ)⁻¹ * ∑ r, χ x * p (x - d r) := by rw [← Finset.mul_sum]; ring
  change (∑ x, χ x * ((Fintype.card G : ℂ)⁻¹ * ∑ r, p (x - d r))) = _
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_comm]
  change (Fintype.card G : ℂ)⁻¹ * ∑ r, dftFun (fun x => p (x - d r)) χ = _
  simp_rw [dftFun_translate]
  rw [← Finset.sum_mul]
  change (Fintype.card G : ℂ)⁻¹ * ((∑ r, (χ.compAddMonoidHom d) r) * dftFun p χ) = _
  rw [AddChar.sum_eq_ite, dft_patternWeight]
  split_ifs <;> simp [Fintype.card_ne_zero]

/-- On a finite abelian pattern group, the aggregate generator is the sum of the signed edge
kernels pushed along their increment maps: `Q(x) = ∑_{e,g : sₑ(g)=x} qₑ(g)`. In a rate kernel
the zero entry is minus the total off-zero rate; no sign assumption is needed for the sum.

Sources: Sumner, Jarvis and Holland, arXiv:1212.3888, §2, equation (3).
-/
noncomputable def patternGenerator {R : Type*} [AddCommMonoid R] (s : E → G →+ X)
    (q : E → G → R) (x : X) : R :=
  ∑ a : E × G, if s a.1 a.2 = x then q a.1 a.2 else 0

private theorem pattern_forward [DecidableEq G] (s : E → G →+ X) (q : E → G → ℂ) :
    patternWeight s (fun e i => NormedSpace.exp (Matrix.circulant (q e)) i 0) =
      fun i => NormedSpace.exp (Matrix.circulant (patternGenerator s q)) i 0 := by
  classical
  let p := patternWeight s (fun e i => NormedSpace.exp (Matrix.circulant (q e)) i 0)
  let Q := patternGenerator s q
  have hf (χ : AddChar X ℂ) : dftFun p χ = Complex.exp (dftFun Q χ) := by
    have hg : dftFun Q χ = ∑ e, dftFun (q e) (χ.compAddMonoidHom (s e)) := by
      unfold Q patternGenerator
      rw [dft_fiber, Fintype.sum_prod_type]
      rfl
    rw [hg, Complex.exp_sum, dft_patternWeight]
    simp only [dft_exp_circulant_col, AddChar.map_zero_eq_one, mul_one]
  funext x
  calc p x = _ := dft_inversion p x
       _ = NormedSpace.exp (Matrix.circulant Q) x 0 := by
         simpa only [hf, dft_exp_circulant_col, AddChar.map_zero_eq_one, mul_one] using
           (dft_inversion (fun i => NormedSpace.exp (Matrix.circulant Q) i 0) x).symm

/-- For finite abelian state and pattern groups, let the weight of edge `e` be the first column
of `exp (circulant qₑ)` for a complex kernel `qₑ`. Let `Q` be the aggregate pattern generator
and `p` the pattern weight formed from the product of the edge weights. If `|Im (Q̂ χ)| < π` for
every pattern character, then `p = H⁻¹ exp(HQ)` and `Q = H⁻¹ Log(Hp)` with principal logarithms.
Here the bound is on each combined eigenvalue. When the edge weights are nonnegative and each
edge's weights sum to one, `p` is the law of the pattern under independent edge changes.

Sources: Sumner, Jarvis and Holland, arXiv:1212.3888, §§2, 4 (equation (5)), 7; the branch
restriction is imposed here.
-/
theorem pattern_conjugation_of_mem_strip [DecidableEq G] (s : E → G →+ X) (q : E → G → ℂ)
    (h : ∀ χ, |(dftFun (patternGenerator s q) χ).im| < Real.pi) (x : X) :
    let Q := patternGenerator s q
    let p := patternWeight s (fun e i => NormedSpace.exp (Matrix.circulant (q e)) i 0)
    p x = (Fintype.card X : ℂ)⁻¹ * ∑ χ : AddChar X ℂ, star (χ x) * Complex.exp (dftFun Q χ) ∧
    Q x = (Fintype.card X : ℂ)⁻¹ * ∑ χ : AddChar X ℂ, star (χ x) * Complex.log (dftFun p χ) := by
  dsimp only
  rw [pattern_forward]
  exact conjugation_of_mem_strip _ h x

/-- For real signed edge kernels on finite abelian groups with a pattern group of exponent
dividing two, let `Q` be the aggregate generator and `p` the pattern weight formed from the
matrix-exponential edge kernels. Every Fourier coefficient of `p` is positive real. The forward
and inverse formulas use the entrywise real exponential and logarithm, with no branch restriction.

Sources: Sumner, Jarvis and Holland, arXiv:1212.3888, §§3, 5; exponent-two form derived here.
-/
theorem pattern_hadamard_conjugation [DecidableEq G] (htwo : ∀ x : X, x + x = 0)
    (s : E → G →+ X) (q : E → G → ℝ) :
    let Q := fun x => Complex.ofReal (patternGenerator s q x)
    let p := patternWeight s (fun e i =>
      NormedSpace.exp (Matrix.circulant (fun g => (q e g : ℂ))) i 0)
    (∀ χ, dftFun p χ = (Real.exp (dftFun Q χ).re : ℂ)) ∧
    (∀ x, p x = (Fintype.card X : ℂ)⁻¹ * ∑ χ : AddChar X ℂ,
      star (χ x) * (Real.exp (dftFun Q χ).re : ℂ)) ∧
    ∀ x, Q x = (Fintype.card X : ℂ)⁻¹ * ∑ χ : AddChar X ℂ,
      star (χ x) * (Real.log (dftFun p χ).re : ℂ) := by
  dsimp only
  rw [pattern_forward]
  have hc : patternGenerator s (fun e g => (q e g : ℂ)) =
      fun x => Complex.ofReal (patternGenerator s q x) := by
    funext x
    simp [patternGenerator, apply_ite]
  rw [hc]
  exact hadamard_conjugation htwo (patternGenerator s q)

omit [Fintype X] in
/-- Once the aggregate generator is known, its entry at an increment attained by exactly one
edge and group element equals that edge kernel entry. This is a finite-sum identity for kernels
valued in any additive commutative monoid. Recovering the generator from observed pattern weights
is a separate step: the inverse here uses `|Im (Q̂ χ)| < π` for every combined eigenvalue, or the
real-kernel, exponent-two case in which the Fourier coefficients of the generator are real.

Sources: Sumner, Jarvis and Holland, arXiv:1212.3888, §§3, 7, placement of split parameters.
-/
theorem patternGenerator_at_unique {R : Type*} [AddCommMonoid R] (s : E → G →+ X)
    (q : E → G → R) (e : E) (g : G)
    (h : ∀ a : E × G, s a.1 a.2 = s e g → a = (e, g)) :
    patternGenerator s q (s e g) = q e g := by
  classical
  unfold patternGenerator
  rw [Finset.sum_eq_single (e, g)]
  · simp
  · intro a _ ha
    exact ite_eq_right (fun heq => ha (h a heq))
  · simp

/-- Suppose the descendant splits are distinct, edge `e` has a nonempty descendant set `A e`,
and the group increment `g` is nonzero. Once the aggregate generator `Q` is known, the edge rate
`qₑ(g)` is its entry at `splitShift (A e) g`; the rate itself may be zero. No compatibility of
the other splits is needed. To first recover `Q` from observed pattern weights, the inversion here
uses `|Im (Q̂ χ)| < π` for every combined eigenvalue, or real kernels on an exponent-two pattern
group.

Sources: Sumner, Jarvis and Holland, arXiv:1212.3888, §§3, 7, edge-length spectrum.
-/
theorem split_rate_recovery [Fintype L] [DecidableEq L] [DecidableEq G]
    {R : Type*} [AddCommMonoid R] (A : E ↪ Finset L) (q : E → G → R) (e : E)
    (hA : (A e).Nonempty) {g : G} (hg : g ≠ 0) :
    patternGenerator (fun f => splitShift (A f)) q (splitShift (A e) g) = q e g := by
  apply patternGenerator_at_unique
  rintro ⟨f, z⟩ heq
  have hv (i : L) : (if i ∈ A f then z else 0) = (if i ∈ A e then g else 0) := congrFun heq i
  obtain ⟨i, hi⟩ := hA
  have hz : z = g := by
    by_cases hf : i ∈ A f
    · simpa [hi, hf] using hv i
    · exact (hg (by simpa [hi, hf] using (hv i).symm)).elim
  subst z
  have haf : A f = A e := by
    ext j
    have hj := hv j
    by_cases hf : j ∈ A f <;> by_cases he : j ∈ A e <;> simp_all
  exact Prod.ext (A.injective haf) rfl

/-- For a finite leaf set and a tuple of group characters, the tensor character at a pattern `x`
is `∏ᵢ χᵢ(xᵢ)`. Its restriction to the group increment on a split `A` is the product of the
characters at the leaves of `A` (written additively in the character group).

Sources: Sumner, Jarvis and Holland, arXiv:1212.3888, §§2, 7, tensor character coordinates.
-/
def leafCharacter [Fintype L] (χ : L → AddChar G ℂ) : AddChar (L → G) ℂ where
  toFun x := ∏ i, χ i (x i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp [Pi.add_apply, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

omit [Fintype G] in
/-- For a finite leaf set, a tuple of characters, and any subset `A`, restricting the tensor
character along the split increment gives `∏ i ∈ A, χᵢ`, written as a sum of additive characters.

Sources: Sumner, Jarvis and Holland, arXiv:1212.3888, §§2, 7 (edge factor of a tensor mode).
-/
theorem leafCharacter_splitShift [Fintype L] [DecidableEq L] (χ : L → AddChar G ℂ) (A : Finset L) :
    (leafCharacter χ).compAddMonoidHom (splitShift A) = ∑ i ∈ A, χ i := by
  classical
  ext g
  simp [leafCharacter, splitShift, AddChar.sum_apply, apply_ite, Finset.prod_ite_mem]

/-- For the cyclic three-state edge, rates `a,b` at the two nonzero increments give the signed
kernel `q(0) = -(a+b)`, `q(1) = a`, `q(2) = b`. The generator is its circulant; it is a Markov
generator for nonnegative real rates. The algebraic definition applies to all real `a,b`.

Sources: Sumner, Jarvis and Holland, arXiv:1212.3888, §4, first displayed matrix.
-/
noncomputable def ternaryKernel (a b : ℝ) (x : ZMod 3) : ℂ :=
  if x = 0 then -((a : ℂ) + b) else if x = 1 then a else b

private theorem dft_ternaryKernel (a b : ℝ) (χ : AddChar (ZMod 3) ℂ) :
    dftFun (ternaryKernel a b) χ = -((a : ℂ) + b) + χ 1 * a + χ 1 ^ 2 * b := by
  have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have hχ : χ 2 = χ 1 * χ 1 := χ.map_add_eq_mul 1 1
  rw [dftFun, hu, Finset.sum_insert (by decide : (0 : ZMod 3) ∉ {(1 : ZMod 3), (2 : ZMod 3)}),
    Finset.sum_pair (by decide : (1 : ZMod 3) ≠ 2)]
  simp [ternaryKernel, hχ, pow_two, show (2 : ZMod 3) ≠ 0 by decide,
    show (2 : ZMod 3) ≠ 1 by decide, add_assoc]

/-- For `t = 2π/√3`, the three-state rate pairs `(3t,t)` and `(2t,2t)` are strictly positive
and have different signed kernels but identical matrix exponentials. At every character their
common transition eigenvalue is `1` if `χ(1) = 1` and the positive real `exp(-6t)` otherwise.
Thus even a positive real transition spectrum does not determine the unrestricted rate kernel.

Sources: Sumner, Jarvis and Holland, arXiv:1212.3888, §4, the three-state generator and equation
(5). The counterexample to unrestricted logarithmic recovery is derived here.
-/
theorem ternary_rate_collision :
    let t := 2 * Real.pi / Real.sqrt 3
    let q := ternaryKernel (3 * t) t
    let q' := ternaryKernel (2 * t) (2 * t)
    0 < t ∧ q ≠ q' ∧ NormedSpace.exp (Matrix.circulant q) = NormedSpace.exp (Matrix.circulant q') ∧
      ∀ χ : AddChar (ZMod 3) ℂ, Complex.exp (dftFun q χ) =
        if χ 1 = 1 then 1 else (Real.exp (-6 * t) : ℂ) := by
  classical
  let t := 2 * Real.pi / Real.sqrt 3
  let q := ternaryKernel (3 * t) t
  let q' := ternaryKernel (2 * t) (2 * t)
  have ht : 0 < t := by dsimp [t]; positivity
  have hn : q ≠ q' := by
    intro h
    have h1 := congrFun h (1 : ZMod 3)
    have hreal : 3 * t = 2 * t := by simpa [q, q', ternaryKernel] using congrArg Complex.re h1
    linarith
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have htπ : (t : ℂ) * (Real.sqrt 3 : ℂ) = 2 * (Real.pi : ℂ) := by
    exact_mod_cast div_mul_cancel₀ (2 * Real.pi) (by positivity : Real.sqrt 3 ≠ 0)
  have modes (χ : AddChar (ZMod 3) ℂ) :
      Complex.exp (dftFun q χ) = (if χ 1 = 1 then 1 else (Real.exp (-6 * t) : ℂ)) ∧
      Complex.exp (dftFun q' χ) = (if χ 1 = 1 then 1 else (Real.exp (-6 * t) : ℂ)) := by
    let c := χ 1
    have hc : c ^ 3 = 1 := by
      rw [← χ.map_nsmul_eq_pow, show (3 : ℕ) • (1 : ZMod 3) = 0 by decide, χ.map_zero_eq_one]
    simp only [q, q', dft_ternaryKernel, Complex.ofReal_mul, Complex.ofReal_ofNat]
    by_cases h : c = 1
    · change χ 1 = 1 at h
      simp [h]
    · have hlin : c ^ 2 + c + 1 = 0 := by
        have hf : (c - 1) * (c ^ 2 + c + 1) = 0 := by linear_combination hc
        exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr h)
      let s : ℂ := Real.sqrt 3
      have hsq : (c - c ^ 2) ^ 2 = -3 := by
        linear_combination (c ^ 2 - 3 * c + 3) * hlin
      have hf : (c - c ^ 2 - s * Complex.I) * (c - c ^ 2 + s * Complex.I) = 0 := by
        calc _ = (c - c ^ 2) ^ 2 - (s * Complex.I) ^ 2 := by ring
             _ = 0 := by rw [hsq, mul_pow, hs, Complex.I_sq]; norm_num
      have ha : -(3 * (t : ℂ) + t) + c * (3 * t) + c ^ 2 * t = -6 * t + t * (c - c ^ 2) := by
        linear_combination (2 * (t : ℂ)) * hlin
      have hb : -(2 * (t : ℂ) + 2 * t) + c * (2 * t) + c ^ 2 * (2 * t) = -6 * t := by
        linear_combination (2 * (t : ℂ)) * hlin
      have hperiod : Complex.exp ((t : ℂ) * (c - c ^ 2)) = 1 := by
        rcases mul_eq_zero.mp hf with hp | hm
        · rw [sub_eq_zero.mp hp, ← mul_assoc, htπ, Complex.exp_two_pi_mul_I]
        · have hm' : c - c ^ 2 = -(s * Complex.I) := eq_neg_of_add_eq_zero_left hm
          rw [hm', mul_neg, ← mul_assoc, htπ, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
      change χ 1 ≠ 1 at h
      rw [ite_eq_right h, ha, hb, Complex.exp_add, hperiod, mul_one, Complex.ofReal_exp]
      push_cast
      exact ⟨rfl, rfl⟩
  refine ⟨ht, hn, ?_, fun χ => (modes χ).1⟩
  ext i j
  let col := fun (k : ZMod 3 → ℂ) y => NormedSpace.exp (Matrix.circulant k) y j
  calc col q i = _ := dft_inversion (col q) i
       _ = col q' i := by
         have he (χ : AddChar (ZMod 3) ℂ) : dftFun (col q) χ = dftFun (col q') χ := by
           simp only [col, dft_exp_circulant_col, (modes χ).1, (modes χ).2]
         simpa only [he] using (dft_inversion (col q') i).symm

end Phylogenetics.GroupBased
