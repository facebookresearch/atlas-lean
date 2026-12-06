/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.MultiplayerZeroDeterminantStrategy

@[expose] public section

namespace WantedExt.Biology.MultiplayerZeroDeterminantStrategyWanted

open Finset Filter Topology
open Domains.Biology.Ecology.IteratedMultiplayerDilemma
open Domains.Biology.Ecology.MultiplayerZeroDeterminantStrategy

/-- **Zero-determinant strategies in multiplayer social dilemmas.** For `n ≥ 2` players,
`IsSocialDilemma n a b` records monotonicity of the cooperation and defection payoffs,
`a j < b (j + 1)` for `j + 1 < n`, and `b 0 < a (n - 1)`.
`IsZeroDeterminant n a b p l s φ` requires `φ ≠ 0`, all entries `p S j ∈ [0, 1]` for
`j < n`, and the equations
`p true j = 1 + φ ((1 - s)(l - a j) - (n - j - 1)/(n - 1)(b (j + 1) - a j))` and
`p false j = φ ((1 - s)(l - b j) + j/(n - 1)(b j - a (j - 1)))`.
The unused boundary payoff values have zero coefficients; natural subtraction in `j - 1`
is truncated. `IsMemoryOne` leaves first-round cooperation unrestricted.

A player using such a strategy enforces the linear payoff relation against arbitrary
history-dependent behaviour strategies of the co-players. Long-run payoffs here mean
limits of the expected averages `meanPayoff`; their existence is explicitly assumed,
since arbitrary opponents need not have convergent payoffs. Without that assumption,
the finite-horizon residual is at most `1 / (|φ| N)` for `N > 0`. This bounds convergence
to the relation, rather than convergence of each payoff. The limiting relation contains
no `φ`. Its diagonal intersection is the baseline when `s ≠ 1`; at `s = 1` it is fair,
and the ZD definition is independent of the baseline. A common baseline and slope give
every player that baseline when `s ≠ 1` and `(n - 1) s ≠ -1`.

For public goods, `publicGoodsA n r c j = r c (j + 1)/n - c` and
`publicGoodsB n r c j = r c j/n`, with `c > 0` and `1 < r < n`. Proportional Tit-for-Tat
has `p S j = j/(n - 1)`, slope `1`, factor `1/c`, and any baseline, and enforces fairness.
Feasible extortionate ZD strategies have baseline `0` and `0 < s < 1` and give the focal
player at least the co-players' average payoff. Feasible generous ZD strategies have
baseline `r c - c` and `0 < s < 1` and give at most that average. ALLD and ALLC have slope
`((n - 1) r - n)/((n - 1) r)`, factor `(n - 1) r/(c n (r - 1))`, and baselines `0` and
`r c - c`, respectively.

Sources: C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, "Evolutionary performance of
zero-determinant strategies in multiplayer games", J. Theor. Biol. 374 (2015), 115–124,
Sections 2.1–2.2, Eqs. (1)–(4), Tables 1–2 and Appendix A.1–A.2,
https://doi.org/10.1016/j.jtbi.2015.03.032; and "Cooperation and control in multiplayer
social dilemmas", Proc. Natl. Acad. Sci. USA 111 (2014), 16425–16430, Results, Eqs. 1–7,
https://doi.org/10.1073/pnas.1407887111. -/
public theorem_wanted zeroDeterminant_payoff_relations (n : ℕ) (hn : 2 ≤ n) :
    (∀ (a b : ℕ → ℝ), IsSocialDilemma n a b →
      ∀ (p : Bool → ℕ → ℝ) (l s φ : ℝ), IsZeroDeterminant n a b p l s φ →
      ∀ (i : Fin n) (σ : Fin n → Strategy n), IsMemoryOne i p (σ i) →
        (∀ N : ℕ, 0 < N →
          |(∑ k ∈ univ.erase i, meanPayoff a b σ N k) / ((n : ℝ) - 1) -
            (s * meanPayoff a b σ N i + (1 - s) * l)| ≤ 1 / (|φ| * N)) ∧
        ∀ π : Fin n → ℝ, (∀ k, Tendsto (fun N => meanPayoff a b σ N k) atTop (𝓝 (π k))) →
          (∑ k ∈ univ.erase i, π k) / ((n : ℝ) - 1) = s * π i + (1 - s) * l) ∧
    (∀ (a b : ℕ → ℝ), IsSocialDilemma n a b →
      ∀ (p : Fin n → Bool → ℕ → ℝ) (l s : ℝ) (φ : Fin n → ℝ), s ≠ 1 →
      ((n : ℝ) - 1) * s ≠ -1 → (∀ k, IsZeroDeterminant n a b (p k) l s (φ k)) →
      ∀ σ : Fin n → Strategy n, (∀ k, IsMemoryOne k (p k) (σ k)) →
      ∀ π : Fin n → ℝ, (∀ k, Tendsto (fun N => meanPayoff a b σ N k) atTop (𝓝 (π k))) →
        ∀ k, π k = l) ∧
    (∀ l s x : ℝ, s ≠ 1 → (x = s * x + (1 - s) * l ↔ x = l)) ∧
    (∀ (a b : ℕ → ℝ) (p : Bool → ℕ → ℝ) (l l' φ : ℝ),
      IsZeroDeterminant n a b p l 1 φ ↔ IsZeroDeterminant n a b p l' 1 φ) ∧
    ∀ r c : ℝ, 0 < c → 1 < r → r < n →
      IsSocialDilemma n (publicGoodsA n r c) (publicGoodsB n r c) ∧
      (∀ l, IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c)
        (fun _ j => (j : ℝ) / ((n : ℝ) - 1)) l 1 (1 / c)) ∧
      (∀ (i : Fin n) (σ : Fin n → Strategy n),
        IsMemoryOne i (fun _ j => (j : ℝ) / ((n : ℝ) - 1)) (σ i) →
        ∀ π : Fin n → ℝ, (∀ k, Tendsto (fun N =>
          meanPayoff (publicGoodsA n r c) (publicGoodsB n r c) σ N k) atTop (𝓝 (π k))) →
          (∑ k ∈ univ.erase i, π k) / ((n : ℝ) - 1) = π i) ∧
      (∀ (p : Bool → ℕ → ℝ) (s φ : ℝ),
        IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p 0 s φ → 0 < s → s < 1 →
        ∀ (i : Fin n) (σ : Fin n → Strategy n), IsMemoryOne i p (σ i) →
        ∀ π : Fin n → ℝ, (∀ k, Tendsto (fun N =>
          meanPayoff (publicGoodsA n r c) (publicGoodsB n r c) σ N k) atTop (𝓝 (π k))) →
          (∑ k ∈ univ.erase i, π k) / ((n : ℝ) - 1) ≤ π i) ∧
      (∀ (p : Bool → ℕ → ℝ) (s φ : ℝ),
        IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p (r * c - c) s φ →
        0 < s → s < 1 →
        ∀ (i : Fin n) (σ : Fin n → Strategy n), IsMemoryOne i p (σ i) →
        ∀ π : Fin n → ℝ, (∀ k, Tendsto (fun N =>
          meanPayoff (publicGoodsA n r c) (publicGoodsB n r c) σ N k) atTop (𝓝 (π k))) →
          π i ≤ (∑ k ∈ univ.erase i, π k) / ((n : ℝ) - 1)) ∧
      IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) (fun _ _ => 0) 0
        ((((n : ℝ) - 1) * r - n) / (((n : ℝ) - 1) * r))
        (((n : ℝ) - 1) * r / (c * n * (r - 1))) ∧
      IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) (fun _ _ => 1) (r * c - c)
        ((((n : ℝ) - 1) * r - n) / (((n : ℝ) - 1) * r))
        (((n : ℝ) - 1) * r / (c * n * (r - 1)))

end WantedExt.Biology.MultiplayerZeroDeterminantStrategyWanted
