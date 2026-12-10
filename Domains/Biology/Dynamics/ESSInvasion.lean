/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorStability
public import MathlibExt.GameTheory.LemkeHowson
public import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic.Linarith

/-!
# Evolutionarily stable strategies refine symmetric Nash equilibria

For a symmetric two-player game with payoff matrix `A` on a finite strategy set, write
`F(s | t) = s · A t`. A mixed strategy `s` resists invasion by every mixed strategy `t ≠ s` at
every small enough positive share `ε` exactly when `s` is an evolutionarily stable state of `A`.
Such an `s` is a symmetric Nash equilibrium, and every best response `t ≠ s` to `s` earns less
against itself than `s` earns against it.

## Main results

* `forall_invasion_iff_isESS`: the characterization and its consequences.

The other declarations are private helpers.

## Implementation notes

The invasion inequality for `t` and `ε` reads `(1 - ε) a + ε b > 0` with
`a = F(s | s) - F(t | s)` and `b = F(s | t) - F(t | t)`. It holds for all small enough `ε > 0`
exactly when `a > 0`, or `a = 0` and `b > 0`, which are the two conditions defining an
evolutionarily stable state. Mixed strategies are points of `StdSimplex ℝ ι`; the evolutionarily
stable states and symmetric Nash equilibria of `Domains.Biology.Dynamics.ReplicatorStability`
are stated for their weight vectors.

## References

* S. Suri, *Computational Evolutionary Game Theory*, in N. Nisan, T. Roughgarden, É. Tardos and
  V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press, 2007,
  Chapter 29 (not read).
-/

@[expose] public section

namespace MathlibExt.Biology.Dynamics.Replicator

open Matrix Convexity MathlibExt.GameTheory.LemkeHowsonWanted

variable {ι : Type*} [Fintype ι]

private theorem eventually_pos_iff (a b : ℝ) :
    (∃ εt : ℝ, 0 < εt ∧ ∀ ε ∈ Set.Ioo 0 εt, 0 < (1 - ε) * a + ε * b) ↔
      0 < a ∨ (a = 0 ∧ 0 < b) := by
  constructor
  · rintro ⟨εt, hεt, h⟩
    rcases lt_trichotomy a 0 with ha | ha | ha
    · exfalso
      set M := |b - a| + 1 with hM
      have hMpos : 0 < M := by positivity
      set ε := min (εt / 2) (-a / (2 * M)) with hε
      have hεpos : 0 < ε := lt_min (by linarith) (div_pos (by linarith) (by positivity))
      have hεlt : ε < εt := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hεM : ε * M ≤ -a / 2 := by
        have := min_le_right (εt / 2) (-a / (2 * M))
        calc ε * M ≤ -a / (2 * M) * M := by gcongr
          _ = -a / 2 := by field_simp
      have hb : ε * (b - a) ≤ ε * M := by
        have : b - a ≤ M := by
          have := le_abs_self (b - a)
          linarith
        exact mul_le_mul_of_nonneg_left this hεpos.le
      have := h ε ⟨hεpos, hεlt⟩
      nlinarith
    · right
      refine ⟨ha, ?_⟩
      have := h (εt / 2) ⟨by linarith, by linarith⟩
      rw [ha] at this
      nlinarith
    · exact Or.inl ha
  · rintro (ha | ⟨ha, hb⟩)
    · refine ⟨a / (|b - a| + 1), div_pos ha (by positivity), fun ε hε => ?_⟩
      have hε1 : ε * (|b - a| + 1) < a := by
        have := hε.2
        rwa [lt_div_iff₀ (by positivity)] at this
      have : -(ε * |b - a|) ≤ ε * (b - a) := by
        have := neg_abs_le (b - a)
        nlinarith [hε.1]
      nlinarith [hε.1]
    · refine ⟨1, one_pos, fun ε hε => ?_⟩
      rw [ha]
      nlinarith [hε.1]

private theorem mem_simplex (s : StdSimplex ℝ ι) :
    (∀ i, 0 ≤ s.weights i) ∧ ∑ i, s.weights i = 1 := by
  refine ⟨fun i => s.nonneg i, ?_⟩
  have := s.total
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this

omit [Fintype ι] in
private theorem weights_injective {s t : StdSimplex ℝ ι} (h : ⇑t.weights = ⇑s.weights) : t = s :=
  StdSimplex.ext (DFunLike.coe_injective h)

private theorem bilinPayoff_eq (A : Matrix ι ι ℝ) (x y : StdSimplex ℝ ι) :
    bilinPayoff A x y = ⇑x.weights ⬝ᵥ A *ᵥ ⇑y.weights := by
  simp only [bilinPayoff, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

private theorem bilinPayoff_transpose (A : Matrix ι ι ℝ) (x y : StdSimplex ℝ ι) :
    bilinPayoff Aᵀ x y = ⇑y.weights ⬝ᵥ A *ᵥ ⇑x.weights := by
  simp only [bilinPayoff, dotProduct, mulVec, Finset.mul_sum, transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Evolutionarily stable strategies refine symmetric Nash equilibria.** Let $A$ be the payoff
matrix of a symmetric two-player game on a finite strategy set, and write
$F(s \mid t) = s \cdot A t$ for the expected fitness of mixed strategy $s$ against $t$. A mixed
strategy $s$ satisfies, for every mixed strategy $t \ne s$ and every
$\varepsilon \in (0, \varepsilon_t)$ for some $\varepsilon_t > 0$, the invasion inequality
$$(1 - \varepsilon) F(s \mid s) + \varepsilon F(s \mid t) >
(1 - \varepsilon) F(t \mid s) + \varepsilon F(t \mid t),$$
if and only if $s$ is an evolutionarily stable state of $A$. For such an $s$, $(s, s)$ is a
symmetric Nash equilibrium, and every best response $t \ne s$ to $s$ satisfies
$F(t \mid t) < F(s \mid t)$.

Here $s$ is an evolutionarily stable state when every mixed strategy $t \ne s$ satisfies either
$F(t \mid s) < F(s \mid s)$, or $F(t \mid s) = F(s \mid s)$ and $F(t \mid t) < F(s \mid t)$.
That $(s, s)$ is a symmetric Nash equilibrium means that no mixed strategy $t$ earns more against
$s$ than $s$ does, $F(t \mid s) \le F(s \mid s)$; equivalently, $(s, s)$ is a Nash equilibrium of
the bimatrix game $(A, A^\top)$. A best response to $s$ is a mixed strategy $t$ with
$F(t' \mid s) \le F(t \mid s)$ for every mixed strategy $t'$.

Source: derived here, for the evolutionarily stable strategies of S. Suri, "Computational
Evolutionary Game Theory", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.),
*Algorithmic Game Theory*, Cambridge University Press, 2007, Chapter 29 (not read). -/
theorem forall_invasion_iff_isESS (A : Matrix ι ι ℝ) (s : StdSimplex ℝ ι) :
    ((∀ t : StdSimplex ℝ ι, t ≠ s → ∃ εt : ℝ, 0 < εt ∧ ∀ ε ∈ Set.Ioo 0 εt,
        (1 - ε) * (⇑t.weights ⬝ᵥ A *ᵥ ⇑s.weights) + ε * (⇑t.weights ⬝ᵥ A *ᵥ ⇑t.weights) <
          (1 - ε) * (⇑s.weights ⬝ᵥ A *ᵥ ⇑s.weights) +
            ε * (⇑s.weights ⬝ᵥ A *ᵥ ⇑t.weights)) ↔
      IsESS A ⇑s.weights) ∧
    (IsESS A ⇑s.weights →
      IsNash A ⇑s.weights ∧ IsBimatrixNash A Aᵀ s s ∧
        ∀ t : StdSimplex ℝ ι, t ≠ s →
          (∀ t' : StdSimplex ℝ ι,
            ⇑t'.weights ⬝ᵥ A *ᵥ ⇑s.weights ≤ ⇑t.weights ⬝ᵥ A *ᵥ ⇑s.weights) →
          ⇑t.weights ⬝ᵥ A *ᵥ ⇑t.weights < ⇑s.weights ⬝ᵥ A *ᵥ ⇑t.weights) := by
  -- the invasion inequality for `t` is positivity of `(1 - ε) a + ε b`
  have hinv : ∀ t : StdSimplex ℝ ι, (∃ εt : ℝ, 0 < εt ∧ ∀ ε ∈ Set.Ioo 0 εt,
      (1 - ε) * (⇑t.weights ⬝ᵥ A *ᵥ ⇑s.weights) + ε * (⇑t.weights ⬝ᵥ A *ᵥ ⇑t.weights) <
        (1 - ε) * (⇑s.weights ⬝ᵥ A *ᵥ ⇑s.weights) + ε * (⇑s.weights ⬝ᵥ A *ᵥ ⇑t.weights)) ↔
      (⇑t.weights ⬝ᵥ A *ᵥ ⇑s.weights < ⇑s.weights ⬝ᵥ A *ᵥ ⇑s.weights ∨
        (⇑t.weights ⬝ᵥ A *ᵥ ⇑s.weights = ⇑s.weights ⬝ᵥ A *ᵥ ⇑s.weights ∧
          ⇑t.weights ⬝ᵥ A *ᵥ ⇑t.weights < ⇑s.weights ⬝ᵥ A *ᵥ ⇑t.weights)) := by
    intro t
    have key := eventually_pos_iff (⇑s.weights ⬝ᵥ A *ᵥ ⇑s.weights - ⇑t.weights ⬝ᵥ A *ᵥ ⇑s.weights)
      (⇑s.weights ⬝ᵥ A *ᵥ ⇑t.weights - ⇑t.weights ⬝ᵥ A *ᵥ ⇑t.weights)
    constructor
    · rintro ⟨εt, hεt, h⟩
      rcases key.mp ⟨εt, hεt, fun ε hε => by nlinarith [h ε hε]⟩ with h1 | ⟨h1, h2⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, by linarith⟩
    · intro h
      obtain ⟨εt, hεt, h'⟩ := key.mpr (by
        rcases h with h1 | ⟨h1, h2⟩
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨by linarith, by linarith⟩)
      exact ⟨εt, hεt, fun ε hε => by nlinarith [h' ε hε]⟩
  refine ⟨⟨fun h => ⟨mem_simplex s, fun q hq hne => ?_⟩, fun h t hts => ?_⟩, fun h => ?_⟩
  · set t := StdSimplex.ofWeights q hq.1 hq.2 with ht
    have htw : ⇑t.weights = q := funext fun i => StdSimplex.ofWeights_weights q hq.1 hq.2 i
    have hts : t ≠ s := fun he => hne (by rw [← htw, he])
    have := (hinv t).mp (h t hts)
    rwa [htw] at this
  · have hne : ⇑t.weights ≠ ⇑s.weights := fun he => hts (weights_injective he)
    exact (hinv t).mpr (h.2 _ (mem_simplex t) hne)
  · have hN := h.isNash
    refine ⟨hN, ⟨fun x' => ?_, fun y' => ?_⟩, fun t hts hbr => ?_⟩
    · rw [bilinPayoff_eq, bilinPayoff_eq]
      exact hN.2 _ (mem_simplex x')
    · rw [bilinPayoff_transpose, bilinPayoff_transpose]
      exact hN.2 _ (mem_simplex y')
    · have hne : ⇑t.weights ≠ ⇑s.weights := fun he => hts (weights_injective he)
      have h1 := hN.2 _ (mem_simplex t)
      have h2 := hbr s
      rcases h.2 _ (mem_simplex t) hne with h3 | ⟨_, h3⟩
      · exact absurd h2 (not_le.mpr h3)
      · exact h3

end MathlibExt.Biology.Dynamics.Replicator
