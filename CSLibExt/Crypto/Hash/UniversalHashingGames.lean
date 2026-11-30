/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.UniversalHashingGameSemantics

import CSLibExt.Crypto.Framework.Averaging
import CSLibExt.Crypto.RandomnessExtraction.LeftoverHash
import Mathlib.Data.Finset.Max

/-!
# Game characterizations of universal and difference-universal hashing

For a finite nonempty key type, any bound $\varepsilon\ge 0$ on the fraction of keys winning
on each fixed admissible output is also a bound against all randomized key-blind adversaries,
and conversely. This applies to collisions and to prescribed differences in an abelian group.
If there is no distinct message pair, both characterizations have vacuous pairwise and
adversary bounds for $\varepsilon\ge 0$.

If the message type is finite and has at least two elements, one can find an optimal deterministic
adversary by exhaustive search. For collisions, `winProb_collisionGame_map` gives the success
fraction for a fixed pair, and `universal_iff_collisionGame` transfers the largest such fraction
to a bound on every adversary. For differences, `winProb_differenceGame_map` gives zero success
for a fixed target no key realizes for its pair. Thus one can restrict the search to the realized
differences for each pair, even when the abelian output group is infinite.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
  Attack Game 7.1, Definition 7.2 and equation (7.1), pp. 253–254; Attack Game 7.3, Definition 7.5
  and Remark 7.3, pp. 268–269. A point mass is an admissible adversary here; unlike Exercise 7.3,
  the model does not forbid hardwired outputs. Finite enumeration is a way to find an optimum
  without such an output supplied in advance.
* J. Lawrence Carter and Mark N. Wegman, *Universal Classes of Hash Functions*,
  Journal of Computer and System Sciences 18(2), 143–154 (1979), p. 144,
  “Properties of Universal Classes” (the $1/m$ collision bound for a set of functions).
-/

public section

namespace Cslib.Crypto.UniversalHashing

open Cslib.Crypto.BoundedUniversalHashing (IsBoundedUniversal collisionProbability)
open Cslib.Crypto.Framework
  (winProb winProb_bind_le winProb_map_uniform winProb_nonneg winProb_pure)
open Cslib.Crypto.LeftoverHash (collisionProbability_eq_winProb)
open Cslib.Probability.PMF (uniformOfFintype)

local notation:max "DistinctPairs" M:arg => {p : M × M // Prod.fst p ≠ Prod.snd p}

variable {K M T : Type*} [Fintype K] [Nonempty K]

private theorem forall_winProb_bind_le_iff {A : Type*} (G : A → PMF Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ a, winProb (G a) ≤ ε) ↔ ∀ μ : PMF A, winProb (μ.bind G) ≤ ε := by
  refine ⟨fun h μ => ?_, fun h a => ?_⟩
  · simpa only [PMF.bind_const, winProb_pure, Bool.false_eq_true, ite_false, zero_add] using
      winProb_bind_le μ G (fun _ => PMF.pure false) hε (fun a _ => by simpa using h a)
  · simpa only [PMF.pure_bind] using h (PMF.pure a)

/-- **Collision-game characterization of bounded universality.** For a keyed family with a
finite nonempty key type and $\varepsilon\ge 0$, the pairwise collision bound
`IsBoundedUniversal H ε` holds iff the collision game wins with probability at most $\varepsilon$
for every key-independent law on ordered distinct message pairs. There is no efficiency or
finiteness assumption on the adversary's output type (Boneh and Shoup, Attack Game 7.1,
Definition 7.2 and equation (7.1), pp. 253–254). -/
theorem universal_iff_collisionGame (H : K → M → T) {ε : ℝ} (hε : 0 ≤ ε) :
    IsBoundedUniversal H ε ↔ ∀ μ : PMF (DistinctPairs M), winProb (collisionGame H μ) ≤ ε := by
  classical
  unfold collisionGame
  rw [← forall_winProb_bind_le_iff _ hε]
  simp only [← collisionProbability_eq_winProb]
  exact ⟨fun h p => h.2.2 p.1.1 p.1.2 p.2,
    fun h => ⟨inferInstance, hε, fun x y hxy => h ⟨(x, y), hxy⟩⟩⟩

open Classical in
/-- **Difference-game characterization of bounded difference universality.** With a finite
nonempty key type, abelian output group and $\varepsilon\ge 0$, for every ordered distinct pair
$(x,y)$ and target $\delta$ the fraction of keys satisfying $H_k(x)-H_k(y)=\delta$ is at most
$\varepsilon$ iff every key-independent law on such pairs and targets wins with probability
at most $\varepsilon$. There is no finiteness assumption on messages or targets (Boneh and
Shoup, Attack Game 7.3, Definition 7.5 and Remark 7.3, pp. 268–269, with the minuend listed
first). -/
theorem difference_universal_iff_differenceGame [AddCommGroup T] (H : K → M → T)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ (p : DistinctPairs M) (δ : T), ((Finset.univ.filter fun k =>
      H k p.1.1 - H k p.1.2 = δ).card : ℝ) / Fintype.card K ≤ ε) ↔
    ∀ μ : PMF (DistinctPairs M × T), winProb (differenceGame H μ) ≤ ε := by
  unfold differenceGame
  rw [← forall_winProb_bind_le_iff _ hε]
  simp only [winProb_map_uniform, decide_eq_true_eq, Prod.forall]

/-- **An optimal deterministic collision adversary.** With a finite nonempty key type and a
finite message type with at least two elements, an ordered pair of distinct messages maximizes
collision-game success over every key-independent output law. -/
theorem exists_maximizing_collision_pair [Finite M] [Nontrivial M] (H : K → M → T) :
    ∃ p : DistinctPairs M, ∀ μ : PMF (DistinctPairs M),
      winProb (collisionGame H μ) ≤ winProb (collisionGame H (PMF.pure p)) := by
  classical
  let := Fintype.ofFinite M
  have : Nonempty (DistinctPairs M) := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M
    exact ⟨⟨(x, y), hxy⟩⟩
  let score (p : DistinctPairs M) := (Finset.univ.filter fun k => H k p.1.1 = H k p.1.2).card
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
  refine ⟨p, (universal_iff_collisionGame H (winProb_nonneg _)).mp ?_⟩
  refine ⟨inferInstance, winProb_nonneg _, fun x y hxy => ?_⟩
  rw [collisionGame, PMF.pure_bind, ← collisionProbability_eq_winProb, collisionProbability,
    collisionProbability]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hp ⟨(x, y), hxy⟩ (Finset.mem_univ _)))
    (Nat.cast_nonneg _)

/-- **An optimal deterministic difference adversary.** With a finite nonempty key type, a finite
message type with at least two elements, and an abelian output group, a fixed distinct ordered
pair and a target realized on that pair by some key maximize difference-game success over all
key-independent output laws. -/
theorem exists_maximizing_difference_target [Finite M] [Nontrivial M] [AddCommGroup T]
    (H : K → M → T) :
    ∃ (p : DistinctPairs M) (δ : T), (∃ k, H k p.1.1 - H k p.1.2 = δ) ∧
      ∀ μ : PMF (DistinctPairs M × T),
        winProb (differenceGame H μ) ≤ winProb (differenceGame H (PMF.pure (p, δ))) := by
  classical
  let := Fintype.ofFinite M
  have : Nonempty (DistinctPairs M) := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M
    exact ⟨⟨(x, y), hxy⟩⟩
  let diff (p : DistinctPairs M) (k : K) := H k p.1.1 - H k p.1.2
  let candidates := (Finset.univ : Finset (DistinctPairs M × K)).image fun (p, k) => (p, diff p k)
  let score (out : DistinctPairs M × T) :=
    (Finset.univ.filter fun k => diff out.1 k = out.2).card
  obtain ⟨⟨p, δ⟩, hmem, hmax⟩ := Finset.exists_max_image candidates score
    (Finset.univ_nonempty.image _)
  have hmem_iff (q : DistinctPairs M) (θ : T) : (q, θ) ∈ candidates ↔ ∃ k, diff q k = θ := by
    simp only [candidates, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Prod.mk.injEq]
    exact ⟨fun ⟨r, k, hr, hθ⟩ => ⟨k, hr ▸ hθ⟩, fun ⟨k, hk⟩ => ⟨q, k, rfl, hk⟩⟩
  refine ⟨p, δ, (hmem_iff p δ).mp hmem,
    (difference_universal_iff_differenceGame H (winProb_nonneg _)).mp ?_⟩
  intro q θ
  by_cases hθ : ∃ k, diff q k = θ
  · rw [differenceGame, PMF.pure_bind, winProb_map_uniform]
    simp only [decide_eq_true_eq]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hmax (q, θ) ((hmem_iff q θ).mpr hθ)))
      (Nat.cast_nonneg _)
  · push Not at hθ
    have hzero : (Finset.univ.filter fun k => diff q k = θ).card = 0 := by simp [hθ]
    change (score (q, θ) : ℝ) / _ ≤ _
    simpa only [score, hzero, Nat.cast_zero, zero_div] using
      winProb_nonneg (differenceGame H (PMF.pure (p, δ)))

end Cslib.Crypto.UniversalHashing
