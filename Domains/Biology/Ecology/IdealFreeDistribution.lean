/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.AsymmetricESS
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The ideal free distribution is evolutionarily stable

A single species of total density `M` distributes over a finite set `ι` of patches with
proportions `p` (`IsMixed p`: every `pᵢ ≥ 0` and `∑ pᵢ = 1`), and an individual in patch `i`
earns the payoff `Vᵢ(pᵢ M)`, a function of the density `pᵢ M` of its patch. A distribution `p*`
is an ideal free distribution (IFD) if all occupied patches give the same payoff `V*` and no
unoccupied patch gives more at density `0`: `Vᵢ(pᵢ* M) = V*` when `pᵢ* > 0` and `Vᵢ(0) ≤ V*`
when `pᵢ* = 0` (Fretwell and Lucas 1969; Cressman and Křivan 2006).

Cressman and Křivan (2006, Appendix A) proved that an IFD `p*` is an evolutionarily stable
strategy in the nonlinear sense, `∑ᵢ pᵢ Vᵢ(pᵢ M) < ∑ᵢ pᵢ* Vᵢ(pᵢ M)` for every distribution
`p ≠ p*`, when every patch payoff is strictly decreasing in the patch density and has a zero, the
patch's carrying capacity. `ifd_isESS` proves this inequality for `M > 0` and patch payoffs
strictly decreasing on `[0, ∞)`, with no assumption on their zeros.

## Main definitions

* `IsIFD M V p*`: `p*` is an ideal free distribution for the total density `M` and the patch
  payoffs `V`.

## Main results

* `ifd_isESS`: for `M > 0` and every `Vᵢ` strictly decreasing on `[0, ∞)`, every IFD `p*`
  satisfies `∑ᵢ pᵢ Vᵢ(pᵢ M) < ∑ᵢ pᵢ* Vᵢ(pᵢ M)` for every distribution `p ≠ p*` over the patches.

## Implementation notes

The proof is that of Cressman and Křivan (2006, Appendix A), with their two cases, all patches
occupied and some patch unoccupied, handled together. For all real vectors `p` and `p*`,

`∑ᵢ pᵢ Vᵢ(pᵢ M) - ∑ᵢ pᵢ* Vᵢ(pᵢ M) = ∑ᵢ (pᵢ - pᵢ*) (Vᵢ(pᵢ M) - Vᵢ(pᵢ* M)) + ∑ᵢ (pᵢ - pᵢ*) Vᵢ(pᵢ* M)`.

When `M > 0`, every `pᵢ ≥ 0` and `pᵢ* ≥ 0`, and every `Vᵢ` is strictly decreasing on `[0, ∞)`,
each term of the first sum is `≤ 0`, and `< 0` where `pᵢ ≠ pᵢ*`. When `p` is a distribution and
`p*` an IFD with common payoff `V*`, each term of the second sum is at most `(pᵢ - pᵢ*) V*`: equal
to it on an occupied patch, and equal to `pᵢ Vᵢ(0) ≤ pᵢ V*` on an unoccupied one; so the second
sum is at most `(∑ᵢ pᵢ - ∑ᵢ pᵢ*) V* = 0`. Cressman and Křivan also number the patches by
decreasing `Vᵢ(0)`, so that the occupied ones come first, and assume that every `Vᵢ` has a zero;
the proof uses neither.

Distributions over the patches are the library's mixed strategies,
`MathlibExt.Biology.Dynamics.AsymmetricESS.IsMixed` (`Domains.Biology.Dynamics.AsymmetricESS`).

## References

* S. D. Fretwell and H. L. Lucas Jr., "On territorial behavior and other factors influencing
  habitat distribution in birds. I. Theoretical development", Acta Biotheor. 19 (1969) 16–36,
  doi:10.1007/BF01601953.
* R. Cressman and V. Křivan, "Migration dynamics for the ideal free distribution", Am. Nat. 168
  (2006) 384–397, doi:10.1086/506970, section "The IFD Is an ESS" and Appendix A.
-/

@[expose] public section

namespace Domains.Biology.Ecology.IdealFreeDistribution

open MathlibExt.Biology.Dynamics.AsymmetricESS (IsMixed)

/-- **Ideal free distribution.** `p*` is an ideal free distribution for total density `M` and
patch payoffs `V`: it is a distribution over the patches (`IsMixed p*`: every `pᵢ* ≥ 0` and
`∑ pᵢ* = 1`), and there is a payoff `V*` with `Vᵢ(pᵢ* M) = V*` for every occupied patch
(`pᵢ* > 0`) and `Vᵢ(0) ≤ V*` for every unoccupied patch (`pᵢ* = 0`).

Sources: Cressman and Křivan (2006), section "The IFD Is an ESS", after Fretwell and Lucas
(1969). -/
def IsIFD {ι : Type*} [Fintype ι] (M : ℝ) (V : ι → ℝ → ℝ) (ps : ι → ℝ) : Prop :=
  IsMixed ps ∧ ∃ Vs : ℝ, ∀ i, (0 < ps i → V i (ps i * M) = Vs) ∧ (ps i = 0 → V i 0 ≤ Vs)

/-- **The IFD is an ESS.** Let the total density be `M > 0` and let every patch payoff `Vᵢ` be
strictly decreasing on `[0, ∞)`. If `p*` is an ideal free distribution, then for every
distribution `p ≠ p*` over the patches (`IsMixed p`: every `pᵢ ≥ 0`, `∑ pᵢ = 1`),
`∑ᵢ pᵢ Vᵢ(pᵢ M) < ∑ᵢ pᵢ* Vᵢ(pᵢ M)`.

Sources: Cressman and Křivan (2006), Appendix A; Fretwell and Lucas (1969). -/
theorem ifd_isESS {ι : Type*} [Fintype ι] (M : ℝ) (hM : 0 < M) (V : ι → ℝ → ℝ)
    (hV : ∀ i, StrictAntiOn (V i) (Set.Ici 0)) (ps : ι → ℝ) (hps : IsIFD M V ps) (p : ι → ℝ)
    (hp : IsMixed p) (hne : p ≠ ps) :
    ∑ i, p i * V i (p i * M) < ∑ i, ps i * V i (p i * M) := by
  obtain ⟨⟨hps0, hps1⟩, Vs, hVs⟩ := hps
  obtain ⟨hp0, hp1⟩ := hp
  -- Since `M > 0`, `pᵢ, pᵢ* ≥ 0` and `Vᵢ` is strictly decreasing on `[0, ∞)`, the term
  -- `(pᵢ - pᵢ*) (Vᵢ(pᵢ M) - Vᵢ(pᵢ* M))` is negative wherever `pᵢ ≠ pᵢ*`.
  have hneg : ∀ i, p i ≠ ps i → (p i - ps i) * (V i (p i * M) - V i (ps i * M)) < 0 := by
    intro i hi
    have hpM : p i * M ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (mul_nonneg (hp0 i) hM.le)
    have hpsM : ps i * M ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (mul_nonneg (hps0 i) hM.le)
    rcases lt_or_gt_of_ne hi with hlt | hlt
    · exact mul_neg_of_neg_of_pos (sub_neg.2 hlt)
        (sub_pos.2 (hV i hpM hpsM (mul_lt_mul_of_pos_right hlt hM)))
    · exact mul_neg_of_pos_of_neg (sub_pos.2 hlt)
        (sub_neg.2 (hV i hpsM hpM (mul_lt_mul_of_pos_right hlt hM)))
  -- So the first sum is negative: its terms are `≤ 0`, and `p ≠ p*` gives a negative one.
  have hfirst : ∑ i, (p i - ps i) * (V i (p i * M) - V i (ps i * M)) < 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hle : ∀ i ∈ Finset.univ, (p i - ps i) * (V i (p i * M) - V i (ps i * M)) ≤ 0 := by
      intro i _
      by_cases hi : p i = ps i
      · simp [hi]
      · exact (hneg i hi).le
    simpa using Finset.sum_lt_sum hle ⟨j, Finset.mem_univ j, hneg j hj⟩
  -- The IFD conditions bound each term of the second sum by `(pᵢ - pᵢ*) V*`: with equality on
  -- an occupied patch, and through `pᵢ ≥ 0` and `Vᵢ(0) ≤ V*` on an unoccupied one. Since both
  -- `p` and `p*` sum to `1`, the bound sums to `0`.
  have hsecond : ∑ i, (p i - ps i) * V i (ps i * M) ≤ 0 := by
    calc ∑ i, (p i - ps i) * V i (ps i * M) ≤ ∑ i, (p i - ps i) * Vs := by
          refine Finset.sum_le_sum fun i _ => ?_
          rcases (hps0 i).lt_or_eq with hpos | hzero
          · rw [(hVs i).1 hpos]
          · rw [← hzero, zero_mul, sub_zero]
            exact mul_le_mul_of_nonneg_left ((hVs i).2 hzero.symm) (hp0 i)
      _ = 0 := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, hp1, hps1, sub_self, zero_mul]
  have hsplit : ∑ i, p i * V i (p i * M) - ∑ i, ps i * V i (p i * M) =
      ∑ i, (p i - ps i) * (V i (p i * M) - V i (ps i * M)) +
        ∑ i, (p i - ps i) * V i (ps i * M) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

end Domains.Biology.Ecology.IdealFreeDistribution
