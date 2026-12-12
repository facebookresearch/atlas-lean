/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.PanGenomeCurves
import Mathlib.Tactic.Ring

/-! # Effect of one recorded presence on rarefied pan and core counts

Fix a presence table on `N = Fintype.card G` rows and a finite catalog of families, with a
binary observation at every entry. A family `f₀` is initially recorded in `d` rows; changing
its entry in one of the other rows from absent to present, so `0 ≤ d < N`, while leaving
everything else unchanged, moves the expected observed pan-genome size over uniformly sampled
`k`-element row sets by `C(N - d - 1, k - 1) / C(N, k)` and the expected observed core-genome
size by `C(d, k - 1) / C(N, k)`, for `1 ≤ k ≤ N`
(`expect_pan_core_single_presence`).

The proof rewrites both expectations with `sizeCurves.expect_pan_core` (using `k ≤ N`), so
each is a sum over the families; every family but `f₀` keeps its frequency while `f₀` moves
from `d` to `d + 1`,
hence the difference of the sums collapses to the `f₀` term by `Finset.sum_eq_single`, and
Pascal's recurrence `Nat.choose_succ_succ`, applied to `C(N - d, k)` for the pan count and to
`C(d + 1, k)` for the core count, turns each difference into the stated ratio. The absent entry
forces `d < N`; `1 ≤ k` writes `k = (k - 1) + 1`. Binomial coefficients
vanish outside their range; these are sensitivity identities, not probabilities of recording
errors.

Sources: Colwell et al. (2012), sample-based rarefaction, Equation (17),
https://www.uvm.edu/~ngotelli/manuscriptpdfs/Colwell_et_al_2012_JPE.pdf;
Penn State STAT 414, Lesson 7, Definition 7.4 (hypergeometric endpoints),
https://online.stat.psu.edu/stat414/Lesson07;
Grassl and Levin, More Discrete Mathematics via Graph Theory, §2.2, "Proofs in
Combinatorics" (Pascal recurrence), https://discrete.openmathbooks.org/more/mdm/sec_basic-proofs.html.
-/

@[expose] public section

namespace Domains.Biology.RecordedPresenceEffect

open Domains.Biology.Omics.PanGenomeCurves Finset
open scoped BigOperators

/-- **Effect of one recorded presence on rarefied pan and core counts.**

Changing exactly one absent entry `(g₀, f₀)` to present increases the expected observed
pan-genome size by `C(N - d - 1, k - 1) / C(N, k)` and the expected observed core-genome size
by `C(d, k - 1) / C(N, k)`, where `N = Fintype.card G`, `d` is the old frequency of `f₀`, and
`1 ≤ k ≤ N`. Both expectations average over the same uniformly sampled `k`-element row sets.
The absent entry implies `N ≥ 1` and `d < N`; families absent from every row are allowed.

Binomial coefficients vanish outside their range. These are sensitivity identities, not
probabilities of recording errors.

Source: Colwell et al. (2012), Eq. (17), for the sample-based rarefaction term:
https://www.uvm.edu/~ngotelli/manuscriptpdfs/Colwell_et_al_2012_JPE.pdf.

Source: Penn State STAT 414, Lesson 7, Definition 7.4, for the hypergeometric endpoints:
https://online.stat.psu.edu/stat414/Lesson07.

Source: Grassl and Levin, More Discrete Mathematics via Graph Theory, §2.2, Activity 73, for
Pascal's recurrence: https://discrete.openmathbooks.org/more/mdm/sec_basic-proofs.html. The two
sensitivity identities are derived here. -/
public theorem expect_pan_core_single_presence {G F : Type*} [Fintype G] [Fintype F]
    (R R' : G → F → Prop) [DecidableRel R] [DecidableRel R'] (g₀ : G) (f₀ : F) (d k : ℕ)
    (hd : sizeCurves.frequency R f₀ = d) (habsent : ¬R g₀ f₀)
    (hchange : ∀ g f, R' g f ↔ R g f ∨ (g = g₀ ∧ f = f₀))
    (hk₁ : 1 ≤ k) (hkN : k ≤ Fintype.card G) :
    (𝔼 A ∈ powersetCard k (univ : Finset G), (sizeCurves.pan R' A : ℝ)) -
        (𝔼 A ∈ powersetCard k (univ : Finset G), (sizeCurves.pan R A : ℝ)) =
      ((Fintype.card G - d - 1).choose (k - 1) : ℝ) / (Fintype.card G).choose k ∧
    (𝔼 A ∈ powersetCard k (univ : Finset G), (sizeCurves.core R' A : ℝ)) -
        (𝔼 A ∈ powersetCard k (univ : Finset G), (sizeCurves.core R A : ℝ)) =
      (d.choose (k - 1) : ℝ) / (Fintype.card G).choose k := by
  classical
  have hiff : ∀ (g : G) (f : F), f ≠ f₀ → (R' g f ↔ R g f) := fun g f hf => by
    rw [hchange g f]
    simp [hf]
  have hfreq : ∀ f : F, f ≠ f₀ → sizeCurves.frequency R' f = sizeCurves.frequency R f := by
    intro f hf
    unfold sizeCurves.frequency
    congr 1
    ext g
    simp only [mem_filter, mem_univ, true_and]
    exact hiff g f hf
  have hmem : g₀ ∉ ({g | R g f₀} : Finset G) := by simpa using habsent
  have hdcard : #({g | R g f₀} : Finset G) = d := by
    have h := hd
    unfold sizeCurves.frequency at h
    exact h
  have hfreq0 : sizeCurves.frequency R' f₀ = d + 1 := by
    unfold sizeCurves.frequency
    rw [← hdcard, ← card_insert_of_notMem hmem]
    congr 1
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_insert, hchange g f₀, and_true]
    exact or_comm
  have hdn : d < Fintype.card G := by
    have hle := card_le_univ (insert g₀ ({g | R g f₀} : Finset G))
    rw [card_insert_of_notMem hmem] at hle
    omega
  have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk₁
  obtain ⟨hpan, hcore⟩ := sizeCurves.expect_pan_core R hkN
  obtain ⟨hpan', hcore'⟩ := sizeCurves.expect_pan_core R' hkN
  have hpan0 : ∀ f : F, f ∈ (univ : Finset F) → f ≠ f₀ →
      (1 - (((Fintype.card G - sizeCurves.frequency R' f).choose k : ℝ)) /
          ((Fintype.card G).choose k : ℝ)) -
        (1 - (((Fintype.card G - sizeCurves.frequency R f).choose k : ℝ)) /
          ((Fintype.card G).choose k : ℝ)) = 0 := by
    intro f _ hf
    rw [hfreq f hf, sub_self]
  have hcore0 : ∀ f : F, f ∈ (univ : Finset F) → f ≠ f₀ →
      (((sizeCurves.frequency R' f).choose k : ℝ) / ((Fintype.card G).choose k : ℝ)) -
        (((sizeCurves.frequency R f).choose k : ℝ) / ((Fintype.card G).choose k : ℝ)) = 0 := by
    intro f _ hf
    rw [hfreq f hf, sub_self]
  constructor
  · rw [hpan', hpan]
    have hsum : (∑ f, (1 - (((Fintype.card G - sizeCurves.frequency R' f).choose k : ℝ)) /
          ((Fintype.card G).choose k : ℝ))) -
        (∑ f, (1 - (((Fintype.card G - sizeCurves.frequency R f).choose k : ℝ)) /
          ((Fintype.card G).choose k : ℝ))) =
        (1 - (((Fintype.card G - sizeCurves.frequency R' f₀).choose k : ℝ)) /
          ((Fintype.card G).choose k : ℝ)) -
        (1 - (((Fintype.card G - sizeCurves.frequency R f₀).choose k : ℝ)) /
          ((Fintype.card G).choose k : ℝ)) := by
      rw [← sum_sub_distrib]
      exact sum_eq_single f₀ hpan0 (fun h => absurd (mem_univ f₀) h)
    rw [hsum, hfreq0, hd]
    have hsub : Fintype.card G - (d + 1) = Fintype.card G - d - 1 := by omega
    rw [hsub]
    have hnd : Fintype.card G - d - 1 + 1 = Fintype.card G - d :=
      Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card G - d)
    have hP := Nat.choose_succ_succ (Fintype.card G - d - 1) (k - 1)
    simp only [Nat.succ_eq_add_one] at hP
    rw [hk', hnd] at hP
    rw [hP, Nat.cast_add]
    ring
  · rw [hcore', hcore]
    have hsum : (∑ f, (((sizeCurves.frequency R' f).choose k : ℝ)) /
          ((Fintype.card G).choose k : ℝ)) -
        (∑ f, (((sizeCurves.frequency R f).choose k : ℝ)) / ((Fintype.card G).choose k : ℝ)) =
        (((sizeCurves.frequency R' f₀).choose k : ℝ) / ((Fintype.card G).choose k : ℝ)) -
        (((sizeCurves.frequency R f₀).choose k : ℝ) / ((Fintype.card G).choose k : ℝ)) := by
      rw [← sum_sub_distrib]
      exact sum_eq_single f₀ hcore0 (fun h => absurd (mem_univ f₀) h)
    rw [hsum, hfreq0, hd]
    have hP := Nat.choose_succ_succ d (k - 1)
    simp only [Nat.succ_eq_add_one] at hP
    rw [hk'] at hP
    rw [hP, Nat.cast_add]
    ring

end Domains.Biology.RecordedPresenceEffect
