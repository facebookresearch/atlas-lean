/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Sequence.FixedComponent
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A binary fixed-length consensus-string instance for a finite graph

The hidden component is a vertex. It emits one at its own position, fair bits at neighbors,
and zero elsewhere. Giving each component mass proportional to its subcube size makes each
compatible vertex contribute the same amount. No search for a clique occurs in the constructor.
-/

@[expose] public section

namespace Cslib.MachineLearning.Sequence.CliqueWord

open Cslib.MachineLearning.Sequence.HiddenMarkov
open Cslib.MachineLearning.Sequence.HiddenMarkovLaw

/-- **Clique-word normalizer.** For a simple graph with decidable adjacency on `n+1` vertices,
`Z` is the sum over vertices of `2` to the degree of that vertex. It counts the binary words
the components can emit, counting each word once per compatible component.

Sources: Lyngsø and Pedersen, JCSS 65 (2002), 545–569, https://doi.org/10.1016/S0022-0000(02)00009-0
(clique to consensus string); the subcube-weighted fixed-length version is derived here. -/
def normalizer {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] : ℕ :=
  ∑ v, 2 ^ G.degree v

/-- **Positivity of the clique-word normalizer.** Every simple graph with decidable adjacency
on `n+1` vertices has strictly positive `Z`, since each of its vertices contributes at least one.

Sources: Lyngsø and Pedersen, https://doi.org/10.1016/S0022-0000(02)00009-0; derived here. -/
theorem normalizer_pos {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] :
    (0 : ℝ) < normalizer G := by
  have hp : 0 < ∑ v, (2 : ℕ) ^ G.degree v :=
    Finset.sum_pos (fun v _ => pow_pos (by decide : 0 < 2) (G.degree v)) Finset.univ_nonempty
  exact_mod_cast (show 0 < normalizer G from hp)

/-- **Mixing weight of a vertex.** In a simple graph on `n+1` vertices with decidable adjacency,
component `v` has weight `2^deg(v)/Z`, with `Z` the sum of these numerators.

Sources: Lyngsø and Pedersen, https://doi.org/10.1016/S0022-0000(02)00009-0; the
subcube-size weights for the fixed-length construction are derived here. -/
noncomputable def weight {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (v : Fin (n + 1)) : ℝ := 2 ^ G.degree v / normalizer G

/-- **Vertex-component emission law.** In a simple graph on `n+1` vertices with decidable
adjacency, vertex `v` emits a fair bit at each neighbor `j`; at a non-neighbor it emits the
indicator of `j=v` with certainty.

Sources: Lyngsø and Pedersen, https://doi.org/10.1016/S0022-0000(02)00009-0; the
fixed-length construction is derived here. -/
noncomputable def emission {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (v j : Fin (n + 1)) (b : Bool) : ℝ :=
  if G.Adj v j then 1 / 2 else if b = decide (j = v) then 1 else 0

/-- **Binary clique HMM.** For a simple graph with decidable adjacency on `n+1` vertices,
start at the first position with component `v` of weight `2^deg(v)/Z`. The component stays
fixed as the clock visits the vertices. Its bit at `v` is one, its neighbor bits are fair,
and all other bits are zero. Only the first `n+1` emissions are used.

Sources: Lyngsø and Pedersen, https://doi.org/10.1016/S0022-0000(02)00009-0, clique reduction;
Duitama et al., https://doi.org/10.1186/1471-2105-12-S1-S53, Theorem 1, fixed-length variant;
the subcube-weighted construction is derived here. -/
noncomputable def cliqueHMM {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] :
    HMM (Fin (n + 1) × Fin (n + 1)) Bool ℝ := fixedComponent (weight G) (emission G)

/-- **Compatible vertex components.** For a simple graph with decidable adjacency on `n+1`
vertices and an `n+1`-bit word, keep exactly those vertices `v` for which the bit at each
non-neighbor `j` is one if and only if `j=v`. This includes the constraint at `v` itself.

Sources: Lyngsø and Pedersen, https://doi.org/10.1016/S0022-0000(02)00009-0, clique reduction;
the fixed-length characterization is derived here. -/
def compatible {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (x : Fin (n + 1) → Bool) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun v => ∀ j, ¬G.Adj v j → x j = decide (j = v)

private lemma mem_compatible {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (x : Fin (n + 1) → Bool) (v : Fin (n + 1)) :
    v ∈ compatible G x ↔ ∀ j, ¬G.Adj v j → x j = decide (j = v) := by simp [compatible]

/-- **Normalization of the clique HMM.** For every simple graph with decidable adjacency on
`n+1` vertices, the initial weights sum to one and all transition and emission rows are
nonnegative and sum to one, including rows for isolated vertices.

Sources: Lyngsø and Pedersen, https://doi.org/10.1016/S0022-0000(02)00009-0; derived here for
the subcube-weighted fixed-length construction. -/
theorem normalized_cliqueHMM {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] :
    Normalized (cliqueHMM G) := by
  apply normalized_fixedComponent
  · intro v; unfold weight; positivity
  · simp only [weight, ← Finset.sum_div]
    have he : (∑ v, (2 : ℝ) ^ G.degree v) = normalizer G := by simp [normalizer]
    rw [he, div_self (normalizer_pos G).ne']
  · intro v j b; unfold emission; split_ifs <;> norm_num
  · intro v j; by_cases ha : G.Adj v j <;> by_cases hj : j = v <;> norm_num [emission, ha, hj]

private lemma component_word {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (x : Fin (n + 1) → Bool) (v : Fin (n + 1)) :
    ∏ j, emission G v j (x j) = if v ∈ compatible G x then (1 / 2 : ℝ) ^ G.degree v else 0 := by
  classical
  by_cases hv : v ∈ compatible G x
  · rw [ite_eq_left hv]
    calc
      _ = ∏ j, if j ∈ G.neighborFinset v then (1 / 2 : ℝ) else 1 := by
        apply Finset.prod_congr rfl
        intro j _
        by_cases ha : G.Adj v j
        · simp [emission, SimpleGraph.mem_neighborFinset, ha]
        · simp [emission, SimpleGraph.mem_neighborFinset, ha, (mem_compatible G x v).mp hv j ha]
      _ = _ := by rw [Fintype.prod_ite_mem, Finset.prod_const]; rfl
  · rw [ite_eq_right hv]
    obtain ⟨j, hj, hbit⟩ : ∃ j, ¬ G.Adj v j ∧ x j ≠ decide (j = v) := by
      simpa [mem_compatible, not_forall] using hv
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [emission, hj, hbit])

/-- **Probability of a clique word.** For any simple graph with decidable adjacency on `n+1`
vertices and any binary word of that length, its probability under the clique HMM is the
number of compatible vertex components divided by `Z = ∑ᵥ 2^deg(v)`.

Sources: Lyngsø and Pedersen, https://doi.org/10.1016/S0022-0000(02)00009-0; derived here for
the subcube-weighted fixed-length construction. -/
theorem likelihood_cliqueHMM {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (x : Fin (n + 1) → Bool) :
    likelihood (cliqueHMM G) (extend n x) n = (compatible G x).card / (normalizer G : ℝ) := by
  classical
  rw [cliqueHMM, likelihood_fixedComponent]
  simp_rw [component_word]
  have hs (v : Fin (n + 1)) : weight G v * (if v ∈ compatible G x then
      (1 / 2 : ℝ) ^ G.degree v else 0) =
      (if v ∈ compatible G x then 1 else 0) / (normalizer G : ℝ) := by
    by_cases hv : v ∈ compatible G x
    · rw [ite_eq_left hv, ite_eq_left hv, weight, div_pow, one_pow]; field_simp
    · simp [hv]
  simp_rw [hs]
  rw [← Finset.sum_div]
  simp

/-- **Recovering a clique from any word.** For every finite graph on `n+1` vertices with
decidable adjacency and every word, the compatible vertices are pairwise adjacent.

Sources: Lyngsø and Pedersen, https://doi.org/10.1016/S0022-0000(02)00009-0, clique reduction;
the fixed-length characterization is derived here. -/
theorem isClique_compatible {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (x : Fin (n + 1) → Bool) : G.IsClique (compatible G x : Set (Fin (n + 1))) := by
  intro u hu v hv huv
  by_contra hn
  have he := (mem_compatible G x u).mp hu v hn
  have hself := (mem_compatible G x v).mp hv v G.irrefl
  have htrue : x v = true := by simpa using hself
  have hfalse : x v = false := by simpa [Ne.symm huv] using he
  exact Bool.noConfusion (hfalse.symm.trans htrue)

/-- **A clique is recovered from its characteristic word.** For a simple graph on `n+1`
vertices with decidable adjacency and any clique `C`, including the empty clique, the
components compatible with the indicator bits of `C` are exactly `C`.

Sources: Lyngsø and Pedersen, https://doi.org/10.1016/S0022-0000(02)00009-0, clique reduction;
the fixed-length characterization is derived here. -/
theorem compatible_indicator {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (C : Finset (Fin (n + 1))) (hC : G.IsClique (C : Set (Fin (n + 1)))) :
    compatible G (fun j => decide (j ∈ C)) = C := by
  ext v
  rw [mem_compatible]
  constructor
  · intro h; simpa using h v G.irrefl
  · intro hv j hnon
    by_cases hj : j = v
    · simp [hj, hv]
    · have hnot : j ∉ C := fun h => hnon (hC hv h (Ne.symm hj))
      simp [hj, hnot]

/-- **Bit-size bound for the clique model.** For a graph on `n+1` vertices with decidable
adjacency, its common initial-weight denominator is at most `(n+1) 2^n`. Thus these rational
probabilities do not require exponentially many bits, even though the denominator can be
exponential as an integer.

Sources: Lyngsø and Pedersen, https://doi.org/10.1016/S0022-0000(02)00009-0; the bound for
the subcube-weighted fixed-length construction is derived here. -/
theorem normalizer_le {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] :
    normalizer G ≤ (n + 1) * 2 ^ n := by
  calc
    normalizer G ≤ ∑ _ : Fin (n + 1), 2 ^ n := by
      apply Finset.sum_le_sum
      intro v _
      have hv := G.degree_lt_card_verts v
      simp only [Fintype.card_fin] at hv
      exact Nat.pow_le_pow_right (by decide) (by omega : G.degree v ≤ n)
    _ = _ := by simp

end Cslib.MachineLearning.Sequence.CliqueWord
