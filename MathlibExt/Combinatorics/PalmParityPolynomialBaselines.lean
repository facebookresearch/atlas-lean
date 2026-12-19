/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Load-weighted parity sweeps with drifting readouts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static address hashing, p. 67. Vadhan uses a table of hash addresses. The ordinary and
size-biased bucket exposure model and polynomial-drift ambiguity threshold are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PalmParityPolynomialBaselines

/-- **Coefficient readouts of an ordinary sweep and its load-weighted companion.**
Let $P$ be the ordinary response in the measured coordinate. Weighting each bucket
by its load acts as $(X-c)P'$ when the underlying parity coordinate is proportional
to $X-c$. The second register has a nonzero relative gain $g$. The two registers
have independent polynomial baselines with coefficient functions $e,f$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static address hashing, p. 67. Vadhan uses static hash buckets. The coefficient-level
ordinary and size-biased parity instruments with unknown baselines are defined here. -/
def readout (p e f : ℕ → ℝ) (c g : ℝ) (i : ℕ) :=
  (p i+e i,g*((i:ℝ)*p i-c*((i:ℝ)+1)*p (i+1))+f i)

/-- **Two clean top coefficients identify the exposure center and relative gain.**
Degree $d$ is the top of the reference word, both words vanish above it, and both
register baselines vanish above $r$. Suppose $r+2\le d$. Equal readouts then force
equal centers, gains, and all ordinary coefficients above $r$. Below the cutoff,
the precise remaining freedoms are opposite changes of the two baseline signals
as displayed. Conversely every such compensation is invisible. At degree $r+1$,
any alternative center fits, with the same signal and gain and a baseline still
supported through $r$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static address hashing, p. 67. Vadhan uses hashing for static storage. The unknown-center
threshold for a load-weighted companion with two drifting baselines is derived here. -/
theorem classify (r d : ℕ) (p q e E f F : ℕ → ℝ) (c C g G : ℝ) (gain : g ≠ 0)
    (room : r + 2 ≤ d) (live : p d ≠ 0) (top : ∀ i, d < i → p i = 0 ∧ q i = 0)
    (drift : ∀ i, r < i → e i = 0 ∧ E i = 0 ∧ f i = 0 ∧ F i = 0) :
    ((∀ i,readout p e f c g i=readout q E F C G i) ↔
      c=C ∧ g=G ∧ (∀ i,r < i → p i=q i) ∧ ∀ i,i ≤ r →
        E i-e i=p i-q i ∧ F i-f i=g*((i:ℝ)*(p i-q i)-c*((i:ℝ)+1)*(p (i+1)-q (i+1)))) ∧
      ∀ (z : ℕ → ℝ), (∀ i,r+1 < i → z i=0) → ∀ h : ℝ,∃ b : ℕ → ℝ,
        (∀ i,r < i → b i=0) ∧ ∀ i,readout z 0 0 c g i=readout z 0 b h g i := by
  constructor
  · constructor
    · intro obs
      have fst i := congrArg Prod.fst (obs i); have snd i := congrArg Prod.snd (obs i)
      dsimp only [readout] at fst snd
      have clean i (hi : r < i) : p i=q i := by
        obtain ⟨a,b,_,_⟩ := drift i hi; linarith only [fst i,a,b]
      have t := snd d; obtain ⟨z,Z⟩ := top (d+1) (by omega)
      obtain ⟨_,_,v,V⟩ := drift d (by omega)
      rw [z,Z,v,V,←clean d (by omega)] at t
      have non : (d:ℝ)*p d≠0 := mul_ne_zero (by exact_mod_cast (show d≠0 by omega)) live
      have gg : g=G := by apply mul_right_cancel₀ non; linear_combination t
      subst G; let i := d-1; have hi : r < i := by dsimp [i]; omega
      obtain ⟨_,_,v,V⟩ := drift i hi; have t := snd i; have suc : i+1=d := by dsimp [i]; omega
      rw [v,V,←clean i hi,suc,←clean d (by omega)] at t
      have non : g*((i:ℝ)+1)*p d≠0 := mul_ne_zero (mul_ne_zero gain (by positivity)) live
      have cc : c=C := by apply mul_right_cancel₀ non; linear_combination -t
      subst C; refine ⟨rfl,rfl,clean,?_⟩; intro j _; constructor
      · linarith only [fst j]
      · linear_combination -(snd j)
    · rintro ⟨rfl,rfl,high,low⟩ i; by_cases h : r < i
      · obtain ⟨a,b,u,v⟩ := drift i h; simp only [readout,a,b,u,v,high i h,high (i+1) (by omega)]
      · obtain ⟨l,u⟩ := low i (by omega); apply Prod.ext <;> dsimp only [readout]
        · linarith only [l]
        · linear_combination -u
  · intro z hz h; let b := fun i : ℕ ↦ g*(h-c)*((i:ℝ)+1)*z (i+1)
    refine ⟨b,?_,?_⟩
    · intro i hi; dsimp only [b]; rw [hz (i+1) (by omega),mul_zero]
    · intro i; apply Prod.ext <;> dsimp [readout,b]; ring

end MathlibExt.Combinatorics.PalmParityPolynomialBaselines
