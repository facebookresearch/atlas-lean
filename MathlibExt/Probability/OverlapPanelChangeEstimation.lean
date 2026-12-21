/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Shared panels for a change in two finite means

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second moments, pp. 68–69.
Vadhan samples a single oracle average. Here a change in means is estimated and deliberate
coupling can help or hurt according to a signed covariance.
-/

@[expose] public section
namespace MathlibExt.Probability.OverlapPanelChangeEstimation
open Finset
variable {I : Type*} [Fintype I] [Nonempty I]

/-- **Uniform average on a nonempty finite population.** All sampling here is with
replacement. Thus different positions are independent, even when they happen to select the
same label. Only the two observations inside a designated shared position are coupled.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second moments, pp. 68–69.
Vadhan averages oracle responses under uniform input. Here the finite population labels can be
paired across two response tables. -/
noncomputable def mean (f : I → ℝ) := (∑ i,f i)/(Fintype.card I:ℝ)

/-- **Squared change error for a mixed panel design.** The list marks shared positions.
At a shared position use the image of the first draw under a fixed permutation to evaluate
the second score. Otherwise use an independent uniform label. Continue with fresh draws
at subsequent positions. `risk f g σ bs z` is the average, over these draws, of
$(z+\sum_k(f(i_k)-g(j_k)))^2$, the sum running over the positions of `bs`; the score
differences are not centred. The empty list gives $z^2$; if the population is empty, a
nonempty list gives $0$. Read as a sampling experiment with a nonempty population and
$n=$ `bs.length` $>0$, the mean squared error of the difference of sample means is `risk` at
offset $0$ for centred tables, or at offset $-n(\bar f-\bar g)$ for raw tables, divided by
$n^2$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second moments, pp. 68–69.
The source samples a single average. This two-table risk allows a prescribed amount of matched
sampling. -/
noncomputable def risk (f g : I → ℝ) (σ : Equiv.Perm I) : List Bool → ℝ → ℝ
  | [],z => z^2
  | b::bs,z => mean fun i ↦ mean fun j : I ↦ risk f g σ bs (z+f i-g (if b then σ i else j))

omit [Nonempty I] in
private theorem linear (f g : I → ℝ) (a b : ℝ) :
    mean (fun i ↦ a*f i+b*g i)=a*mean f+b*mean g := by
  dsimp [mean]; simp only [sum_add_distrib,← mul_sum]; ring

private theorem constant (z : ℝ) : mean (fun _ : I ↦ z)=z := by
  simp [mean,nsmul_eq_mul,(Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card I:ℝ) ≠ 0)]

/-- **Exact risk change per paired position.** Take two centred real score tables $f,g$
(mean zero) on a nonempty finite population, a fixed permutation $\sigma$ and a design `bs`
with $n$ positions, $k$ of them shared. Then `risk f g σ bs z` $=z^2+nV-2k\,c(\sigma)$ for every
real $z$, where $V$ is the sum of the mean squares of $f$ and $g$ and $c(\sigma)$ is the mean of
$f(i)g(\sigma(i))$. So each shared position saves twice the paired covariance relative to two
independent draws; this is a signed saving, and negative covariance raises the risk. When $f$
and $g$ are ordered together, matching equal labels minimizes the risk at offset $0$; if
$k>0$, $\sigma$ attains the same risk exactly when $f$ and $g\circ\sigma$ are ordered together.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second moments, pp. 68–69.
Vadhan expands a sampling variance in covariance terms. The partial-overlap experiment and
optimal coupling of two score tables are additional finite calculations. -/
theorem panels (f g : I → ℝ) (cf : mean f = 0) (cg : mean g = 0)
    (σ : Equiv.Perm I) (bs : List Bool) :
    let V := mean (fun i ↦ (f i)^2)+mean (fun i ↦ (g i)^2)
    let cov := fun (π : Equiv.Perm I) ↦ mean (fun i ↦ f i*g (π i))
    (∀ z,risk f g σ bs z=z^2+bs.length*V-2*(bs.count true)*cov σ) ∧
      (Monovary f g → risk f g (Equiv.refl I) bs 0 ≤ risk f g σ bs 0 ∧
        (0 < bs.count true →
          (risk f g (Equiv.refl I) bs 0=risk f g σ bs 0 ↔ Monovary f (g ∘ σ)))) := by
  classical
  intro V cov
  have add (a b : I → ℝ) : mean (fun i ↦ a i+b i)=mean a+mean b := by simpa using linear a b 1 1
  have scale (c : ℝ) (f : I → ℝ) : mean (fun i ↦ c*f i)=c*mean f := by simpa using linear f f c 0
  have perm (π : Equiv.Perm I) (g : I → ℝ) : mean (fun i ↦ g (π i))=mean g := by
    unfold mean; rw [Equiv.sum_comp]
  have form (π : Equiv.Perm I) (bs : List Bool) (z : ℝ) :
      risk f g π bs z=z^2+bs.length*V-2*(bs.count true)*cov π := by
    induction bs generalizing z with
    | nil => simp [risk]
    | cons b bs ih =>
      simp only [risk,ih]; cases b
      · have pt i j : (z+f i-g j)^2+bs.length*V-2*(bs.count true)*cov π=
            ((z+f i)^2+bs.length*V-2*(bs.count true)*cov π)+(-2*(z+f i))*g j+(g j)^2 := by ring
        have inner (i : I) : mean (fun j ↦ (z+f i-g j)^2+bs.length*V-2*(bs.count true)*cov π)=
            (z+f i)^2+bs.length*V-2*(bs.count true)*cov π+mean (fun j ↦ (g j)^2) := by
          simp_rw [pt]; rw [add,add,constant,scale,cg]; ring
        simp only [Bool.false_eq_true,ite_false]; simp_rw [inner]
        have tt i : (z+f i)^2+bs.length*V-2*(bs.count true)*cov π+mean (fun j ↦ (g j)^2)=
            ((z^2+bs.length*V-2*(bs.count true)*cov π)+mean (fun j ↦ (g j)^2))+
              (2*z)*f i+(f i)^2 := by ring
        simp_rw [tt]; rw [add,add,constant,scale,cf]; simp [V]; ring
      · simp only [ite_true]; simp_rw [constant]
        have pt i : (z+f i-g (π i))^2+bs.length*V-2*(bs.count true)*cov π=
            (z^2+bs.length*V-2*(bs.count true)*cov π)+(2*z)*f i+(-2*z)*g (π i)+
              (f i)^2+(g (π i))^2+(-2)*(f i*g (π i)) := by ring
        simp_rw [pt]; rw [add,add,add,add,add,constant,scale,scale,scale]
        rw [perm π g,perm π (fun j ↦ (g j)^2),cf,cg]; simp [V,cov]; ring
  refine ⟨form _ _,?_⟩; intro ordered
  have le : cov σ ≤ cov (Equiv.refl I) :=
    div_le_div_of_nonneg_right ordered.sum_mul_comp_perm_le_sum_mul (by positivity)
  have exactTie : cov σ=cov (Equiv.refl I) ↔ Monovary f (g ∘ σ) := by
    dsimp [cov,mean]; rw [div_left_inj₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    exact ordered.sum_mul_comp_perm_eq_sum_mul_iff
  rw [form,form]; constructor
  · have := mul_le_mul_of_nonneg_left le (show (0:ℝ) ≤ 2*(bs.count true) by positivity); linarith
  · intro positive; have pos : (0:ℝ) < 2*(bs.count true) := by positivity
    rw [← exactTie]; constructor
    · intro eq; apply (mul_right_inj' pos.ne').mp; linarith
    · intro eq; rw [eq]

end MathlibExt.Probability.OverlapPanelChangeEstimation
