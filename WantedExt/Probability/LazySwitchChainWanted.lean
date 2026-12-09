/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.MarkovChain.LazySwitchChain

public section

open scoped BigOperators ENNReal

namespace MathlibExt.Probability.LazySwitchChain

open Classical in
/-- The lazy switch chain on simple graphs on a fixed finite labelled vertex set with
prescribed degrees. A proposal consists of an unordered four-set and an ordered pair of
distinct perfect matchings. It replaces the first matching by the second when the first
is present and the second absent, and otherwise holds; every vertex degree is preserved.
There are six proposals per four-set. Each kernel entry is half the identity entry plus
the number of proposals producing the destination, including invalid proposals that hold,
divided by `12 * n.choose 4`. For at least four vertices this is half hold and half uniform
proposal, with nonnegative entries and row mass one. Below four vertices totalized division
leaves only half the identity, with existing rows of mass one half. The reference law is
uniform over labelled degree realizations; its construction and normalization require a
nonempty realization space, independently of the number of vertices.

Source: [Switch-chain definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SwitchChain.lean#L11-L94).
-/
theorem_wanted lazySwitchChain_spec (V : Type*) [Fintype V] (d : V → ℕ) :
    (∀ (p : Proposal V) (G : SimpleGraph V),
      p.apply G = if p.deleted ≤ G ∧ Disjoint p.inserted G then
        (G \ p.deleted) ⊔ p.inserted else G) ∧
    (∀ (p : Proposal V) (G : SimpleGraph V) (v : V),
      (p.apply G).degree v = G.degree v) ∧
    (∀ (s : FourSet V),
      Fintype.card {p : Matching s.val × Matching s.val // p.1 ≠ p.2} = 6) ∧
    Fintype.card (Proposal V) = 6 * (Fintype.card V).choose 4 ∧
    (∀ (G H : Realization d),
      kernel G H = (if G = H then (1 : ℝ) / 2 else 0) +
        ((Finset.univ.filter (fun p : Proposal V ↦ p.step G = H)).card : ℝ) /
          (12 * ((Fintype.card V).choose 4 : ℝ))) ∧
    (∀ (G H : Realization d), 0 ≤ kernel G H) ∧
    (4 ≤ Fintype.card V →
      Nonempty (Proposal V) ∧
      (∀ (G H : Realization d),
        kernel G H = (if G = H then (1 : ℝ) / 2 else 0) +
          1 / 2 * ((proposalCount G H : ℝ) / Fintype.card (Proposal V))) ∧
      (∀ (G : Realization d), (∑ H : Realization d, kernel G H) = 1)) ∧
    (Fintype.card V < 4 →
      (∀ (G H : Realization d),
        kernel G H = if G = H then (1 : ℝ) / 2 else 0) ∧
      (∀ (G : Realization d), (∑ H : Realization d, kernel G H) = 1 / 2)) ∧
    (∀ (hne : Nonempty (Realization d)),
      letI : Nonempty (Realization d) := hne
      (∀ (G : Realization d),
        uniformReference d G = (Fintype.card (Realization d) : ℝ≥0∞)⁻¹) ∧
      (∑' G : Realization d, uniformReference d G) = 1)

end MathlibExt.Probability.LazySwitchChain
