/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# The fair-bit trading energy required for pathwise coverage

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, variance formula preceding Lemma 3.27, p. 68. Vadhan records the variance formula for a
real random variable. The global stake-energy frontier and the stability inequality are local.
-/

@[expose] public section

namespace MathlibExt.Probability.BitHedgeEnergyFrontier

/-- **Conditional fair-bit average of a terminal payment.**
A starting history stores recent bits first. Average the payments after all completions
by the prescribed number of independent fair bits, including the empty completion.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, variance formula preceding Lemma 3.27, p. 68. Vadhan relates a second moment to variance.
This finite-history averaging operation is defined here. -/
noncomputable def fair (f : List Bool → ℝ) : ℕ → List Bool → ℝ
  | 0,h => f h
  | n+1,h => (fair f n (false::h)+fair f n (true::h))/2

/-- **Pathwise coverage by predictable even-odds bit stakes.**
Histories store the most recent bit first. With $k+1$ bits left at history $h$ and cash $c$,
the stake is $s(k+1,h)$: a zero leads to history `false :: h` with cash $c-s(k+1,h)$, and a one
to `true :: h` with cash $c+s(k+1,h)$; the predicate holds when it holds at both. With no bits
left, `covers f s 0 h c` is $f(h)\le c$. There is no bound on an individual stake.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, variance formula preceding Lemma 3.27, p. 68. Vadhan considers fair random bits. This
cash-cover predicate is defined here. -/
def covers (f : List Bool → ℝ) (s : ℕ → List Bool → ℝ) : ℕ → List Bool → ℝ → Prop
  | 0,h,c => f h≤c
  | n+1,h,c => covers f s n (false::h) (c-s (n+1) h) ∧ covers f s n (true::h) (c+s (n+1) h)

/-- **Expected sum of squared stakes over the remaining fair-bit path.**
With $k+1$ bits left at history $h$ (most recent bit first), `energy s (k + 1) h` is
$s(k+1,h)^2$ plus the average of `energy s k (false :: h)` and `energy s k (true :: h)`. With no
bits left it is $0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, variance formula preceding Lemma 3.27, p. 68. Vadhan discusses second moments of real
random variables. The whole-path energy is defined here. -/
noncomputable def energy (s : ℕ → List Bool → ℝ) : ℕ → List Bool → ℝ
  | 0,_ => 0
  | n+1,h => s (n+1) h^2+(energy s n (false::h)+energy s n (true::h))/2

private theorem floorExists (f : List Bool → ℝ) (n h) (c : ℝ) (hc : fair f n h ≤ c) :
    ∃ t,fair (fun x ↦ max t (f x)) n h=c := by
  let P := fun t ↦ fair (fun x ↦ max t (f x)) n h
  have cont (m a) : Continuous (fun t : ℝ ↦ fair (fun x ↦ max t (f x)) m a) := by
    induction m generalizing a with
    | zero => exact continuous_id.max continuous_const
    | succ m ih => exact ((ih (false::a)).add (ih (true::a))).div_const 2
  have lower (m a) : ∃ l : ℝ,∀ t≤l,fair (fun x ↦ max t (f x)) m a=fair f m a := by
    induction m generalizing a with
    | zero => exact ⟨f a,fun _ e ↦ max_eq_right e⟩
    | succ m ih =>
      obtain ⟨l,L⟩ := ih (false::a); obtain ⟨r,R⟩ := ih (true::a)
      exact ⟨min l r,fun t e ↦ by simp only [fair,L t (le_min_iff.mp e).1,R t (le_min_iff.mp e).2]⟩
  have upper (m a) : c≤fair (fun x ↦ max c (f x)) m a := by
    induction m generalizing a with
    | zero => exact le_max_left ..
    | succ m ih => rw [fair]; linarith only [ih (false::a),ih (true::a)]
  obtain ⟨l,L⟩ := lower n h
  have lo : P (min c l)≤c := (L _ (min_le_right ..)).le.trans hc
  obtain ⟨t,_,eq⟩ := intermediate_value_Icc (min_le_left c l) (cont n h).continuousOn ⟨lo,upper n h⟩
  exact ⟨t,eq⟩

/-- **A payoff floor gives a cover with variance energy and controls stake errors.**
Let $n\in\mathbb N$, let $h$ be a bit history, let $f$ be a real payment on histories and let
$c$ be a real number with $\mathrm{fair}(f,n,h)\le c$. Then there are a real floor $t$ and
stakes $b$ such that, writing $Y=\max(t,f)$:
$\mathrm{fair}(Y,n,h)=c$; $b$ covers $f$ from $h$ with cash $c$ over $n$ bits;
$\mathrm{energy}(b,n,h)=\mathrm{fair}(Y^2,n,h)-c^2$, the variance of $Y$ under $n$ fair bits
since its mean is $c$; and for every stakes $s$ that cover $f$ from $h$ with cash $c$ over $n$
bits, $\mathrm{energy}(s-b,n,h)+\mathrm{energy}(b,n,h)\le\mathrm{energy}(s,n,h)$, where $s-b$
is the stakes $(k,x)\mapsto s(k,x)-b(k,x)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, variance formula preceding Lemma 3.27, p. 68. Vadhan gives the second-moment formula for
variance in introducing Chebyshev’s inequality. The floored cover, its energy and the
quantitative strategy comparison are proved here. -/
theorem frontier (f : List Bool → ℝ) (n : ℕ) (h : List Bool) (c : ℝ) (hc : fair f n h ≤ c) :
    ∃ (t : ℝ) (b : ℕ → List Bool → ℝ),
      fair (fun x ↦ max t (f x)) n h=c ∧ covers f b n h c ∧
      energy b n h=fair (fun x ↦ (max t (f x))^2) n h-c^2 ∧
      ∀ s,covers f s n h c → energy (fun k x ↦ s k x-b k x) n h+energy b n h≤energy s n h := by
  obtain ⟨t,root⟩ := floorExists f n h c hc
  let Y := fun x ↦ max t (f x)
  let V := fair Y
  let b := fun (k : ℕ) h ↦ (V (k-1) (true::h)-V (k-1) (false::h))/2
  have left (k x) : V (k+1) x-b (k+1) x=V k (false::x) := by dsimp [V,b,fair]; ring
  have right (k x) : V (k+1) x+b (k+1) x=V k (true::x) := by dsimp [V,b,fair]; ring
  have cov (k x) : covers f b k x (V k x) := by
    induction k generalizing x with
    | zero => exact le_max_right ..
    | succ k ih => rw [covers,left,right]; exact ⟨ih _,ih _⟩
  have cost (k x) : energy b k x=fair (fun x ↦ Y x^2) k x-(V k x)^2 := by
    induction k generalizing x with
    | zero => change 0=Y x^2-Y x^2; ring
    | succ k ih =>
      rw [energy,ih,ih,fair,←left k x,←right k x]; ring
  have stable (s : ℕ → List Bool → ℝ) (k x z) (ok : covers f s k x z) :
      energy (fun i j ↦ s i j-b i j) k x+energy b k x+(z-V k x)^2+2*t*(z-V k x)≤
        energy s k x+z^2-(V k x)^2 := by
    induction k generalizing x z with
    | zero =>
      change 0+0+(z-Y x)^2+2*t*(z-Y x)≤0+z^2-Y x^2
      change f x≤z at ok
      rcases le_total t (f x) with le|le
      · dsimp only [Y]
        rw [max_eq_right le]
        nlinarith only [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr ok)]
      · dsimp only [Y]; rw [max_eq_left le]; linarith
    | succ k ih =>
      obtain ⟨lo,hi⟩ := ok
      have L := ih _ _ lo; have R := ih _ _ hi
      rw [←left k x] at L; rw [←right k x] at R
      simp only [energy]; nlinarith only [L,R]
  refine ⟨t,b,root,root ▸ cov n h,?_,?_⟩
  · exact (cost n h).trans (by rw [show V n h=c from root])
  · intro s ok; simpa [show V n h=c from root] using stable s n h c ok

end MathlibExt.Probability.BitHedgeEnergyFrontier
