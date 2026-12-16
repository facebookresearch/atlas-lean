/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field

/-!
# Profile and Potts models on finite sequences

Positive column frequencies that sum to one at each site give a normalized profile model.
For arbitrary fields and pairwise couplings, the partition function normalizes the Potts model.
It cancels in a single-coordinate log-probability difference, leaving only terms at that site.

## References

* [M. Figliuzzi, H. Jacquier, A. Schug, O. Tenaillon and M. Weigt, *Coevolutionary Landscape
  Inference and the Context-Dependence of Mutations in Beta-Lactamase TEM-1* (Results, Eqs. 2–4;
  Materials and Methods, Statistical Sequence Modeling, Eqs. 8–11)][figliuzzi2016coevolution].
-/

open scoped BigOperators

namespace WantedExt.Biology.ProteinFamilyPottsWanted

@[expose] public section

/-- The independent-site probability `∏ i, f_i(a_i)` of a sequence `a` with column
frequencies `f`. Figliuzzi et al. define `P_IND(a) = ∏ i, f_i(a_i)` for the regularized column
frequencies `f_i` of the alignment (Eq. 8). -/
noncomputable def profileProbability {L q : ℕ} (f : Fin L → Fin q → ℝ)
    (a : Fin L → Fin q) : ℝ :=
  ∏ i, f i (a i)

/-- The profile score `∑ i, log f_i(a_i)` of a sequence `a`: single-site fields equal to log
frequencies, with the logarithm's value at nonpositive entries a convention. Figliuzzi et al.
take `φ_i(a) = log f_i(a)` for the regularized column frequencies (Eq. 9). -/
noncomputable def profileScore {L q : ℕ} (f : Fin L → Fin q → ℝ)
    (a : Fin L → Fin q) : ℝ :=
  ∑ i, Real.log (f i (a i))

/-- Symmetric extension of the upper-triangular coupling table: the coupling of sites `i`, `j`
with residues `x`, `y` is `J_ij(x, y)` for `i < j`, `J_ji(y, x)` for `i > j`, and `0` for
`i = j`. -/
noncomputable def coupling {L q : ℕ} (J : Fin L → Fin L → Fin q → Fin q → ℝ)
    (i j : Fin L) (x y : Fin q) : ℝ :=
  if i < j then J i j x y else if j < i then J j i y x else 0

/-- The pairwise Potts score `∑ i, h_i(a_i) + ∑ i < j, J_ij(a_i, a_j)` of a sequence `a`,
counting each distinct pair of sites once. The source sums couplings over `1 ≤ i ≤ j ≤ L`
(Figliuzzi et al., Eqs. 3 and 11); here diagonal terms are absorbed into the fields. -/
noncomputable def pottsScore {L q : ℕ} (h : Fin L → Fin q → ℝ)
    (J : Fin L → Fin L → Fin q → Fin q → ℝ) (a : Fin L → Fin q) : ℝ :=
  (∑ i, h i (a i)) +
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), J i j (a i) (a j)

/-- The partition function `Z(h, J) = ∑ a, exp(pottsScore h J a)`, summed over every
sequence `a`. -/
noncomputable def partitionFunction {L q : ℕ} (h : Fin L → Fin q → ℝ)
    (J : Fin L → Fin L → Fin q → Fin q → ℝ) : ℝ :=
  ∑ a : Fin L → Fin q, Real.exp (pottsScore h J a)

/-- The Potts probability `exp(pottsScore h J a) / Z(h, J)` of a sequence `a`. -/
noncomputable def pottsProbability {L q : ℕ} (h : Fin L → Fin q → ℝ)
    (J : Fin L → Fin L → Fin q → Fin q → ℝ) (a : Fin L → Fin q) : ℝ :=
  Real.exp (pottsScore h J a) / partitionFunction h J

end

open Finset Function

-- Updating one coordinate cancels every other summand, even over a restricted set.
private theorem sum_update_sub {L q : ℕ} (s : Finset (Fin L)) (g : Fin L → Fin q → ℝ)
    (a : Fin L → Fin q) (i : Fin L) (b : Fin q) :
    (∑ k ∈ s, g k (update a i b k)) - (∑ k ∈ s, g k (a k)) =
      if i ∈ s then g i b - g i (a i) else 0 := by
  rw [← sum_sub_distrib, ← sum_ite_eq' s i (fun k => g k b - g k (a k))]
  apply sum_congr rfl
  intro k _
  by_cases hk : k = i
  · subst k
    simp
  · simp [hk]

-- Update the first and second arguments of the triangular pair sum separately.
private theorem pottsScore_update_sub {L q : ℕ} (h : Fin L → Fin q → ℝ)
    (J : Fin L → Fin L → Fin q → Fin q → ℝ) (a : Fin L → Fin q) (i : Fin L) (b : Fin q) :
    pottsScore h J (update a i b) - pottsScore h J a = h i b - h i (a i) +
      ∑ j ∈ univ.filter (fun j => j ≠ i),
        (coupling J i j b (a j) - coupling J i j (a i) (a j)) := by
  let a' := update a i b
  let R (u v : Fin L → Fin q) := ∑ k, ∑ j ∈ univ.filter (fun j => k < j), J k j (u k) (v j)
  have hrow : R a' a' - R a a' = ∑ j ∈ univ.filter (fun j => i < j),
      (J i j b (a' j) - J i j (a i) (a' j)) := by
    rw [sum_sub_distrib]
    simpa [R] using sum_update_sub univ
      (fun k x => ∑ j ∈ univ.filter (fun j => k < j), J k j x (a' j)) a i b
  have hcol : R a a' - R a a = ∑ k, if k < i then J k i (a k) b - J k i (a k) (a i) else 0 := by
    unfold R
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by
      simpa using sum_update_sub (univ.filter (fun j => k < j)) (fun j => J k j (a k)) a i b
  rw [pottsScore, pottsScore, add_sub_add_comm]
  congr 1
  · simpa using sum_update_sub univ h a i b
  · change R a' a' - R a a = _
    rw [← sub_add_sub_cancel (R a' a') (R a a') (R a a), hrow, hcol, sum_filter,
      ← sum_add_distrib, sum_filter]
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [coupling, a', hij, hij.ne', hij.not_gt]
    · simp
    · simp [coupling, hji, hji.ne, hji.not_gt]

/-- **Protein-family Potts model and context-dependent substitution effects.** For finite
sequences over a nonempty alphabet, positive normalized column frequencies define the profile
model. Its log probability is the sum of log frequencies. Arbitrary real single-site fields
and upper-triangular couplings define a normalized Potts model with positive partition function;
its log probability is its score minus the log partition function. Zero couplings with
log-frequency fields recover the profile probability and score.

Reversing a pair of sites swaps the residue arguments of its coupling. The log-probability
change for a single substitution equals the field change plus the coupling changes over all
other sites. Thus background residues enter through the coupling sum; this does not assert
that every background change alters the effect. The profile effect depends only on the old
and new residue at the substituted site, so it agrees between backgrounds sharing that residue.
Strict positivity of regularized frequencies permits real logarithms; their column sums are
one, and the alphabet of `q` symbols is nonempty. Only distinct-site interactions are counted.
As background, not part of the statement: the source sums couplings over `i ≤ j` (Eqs. 3 and
11) and its Eq. 4 over all `j`, and a diagonal interaction can be absorbed into a single-site
field. The source's alphabet has 20 amino acids and a gap, so `q = 21`.

Source: M. Figliuzzi, H. Jacquier, A. Schug, O. Tenaillon and M. Weigt,
"Coevolutionary landscape inference and the context-dependence of mutations in beta-lactamase
TEM-1", Molecular Biology and Evolution 33 (2016), 268–280, Eqs. 2–4 and 8–11,
https://doi.org/10.1093/molbev/msv211. -/
public theorem pottsModel_mutationEffects {L q : ℕ} [NeZero q]
    (f : Fin L → Fin q → ℝ) (hf : ∀ (i : Fin L) (x : Fin q), 0 < f i x)
    (hnorm : ∀ i : Fin L, ∑ x : Fin q, f i x = 1)
    (h : Fin L → Fin q → ℝ) (J : Fin L → Fin L → Fin q → Fin q → ℝ) :
    (∀ a : Fin L → Fin q,
      0 < profileProbability f a ∧
        Real.log (profileProbability f a) = profileScore f a) ∧
    (∑ a : Fin L → Fin q, profileProbability f a) = 1 ∧
    (∀ (i j : Fin L) (x y : Fin q), coupling J j i y x = coupling J i j x y) ∧
    0 < partitionFunction h J ∧
    (∀ a : Fin L → Fin q,
      0 < pottsProbability h J a ∧
        Real.log (pottsProbability h J a) =
          pottsScore h J a - Real.log (partitionFunction h J)) ∧
    (∑ a : Fin L → Fin q, pottsProbability h J a) = 1 ∧
    (∀ a : Fin L → Fin q,
      pottsProbability (fun i x => Real.log (f i x)) (fun _ _ _ _ => 0) a =
        profileProbability f a ∧
      pottsScore (fun i x => Real.log (f i x)) (fun _ _ _ _ => 0) a =
        profileScore f a) ∧
    (∀ (a : Fin L → Fin q) (i : Fin L) (b : Fin q),
      Real.log (pottsProbability h J (Function.update a i b)) -
          Real.log (pottsProbability h J a) =
        h i b - h i (a i) +
          ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
            (coupling J i j b (a j) - coupling J i j (a i) (a j))) ∧
    (∀ (a : Fin L → Fin q) (i : Fin L) (b : Fin q),
      Real.log (profileProbability f (Function.update a i b)) -
          Real.log (profileProbability f a) =
        Real.log (f i b) - Real.log (f i (a i))) ∧
    (∀ (a c : Fin L → Fin q) (i : Fin L) (b : Fin q), a i = c i →
      Real.log (profileProbability f (Function.update a i b)) -
          Real.log (profileProbability f a) =
        Real.log (profileProbability f (Function.update c i b)) -
          Real.log (profileProbability f c)) := by
  have profile (a : Fin L → Fin q) : 0 < profileProbability f a ∧
      Real.log (profileProbability f a) = profileScore f a :=
    ⟨Finset.prod_pos fun i _ => hf i (a i), Real.log_prod fun i _ => (hf i (a i)).ne'⟩
  have profile_sum : ∑ a, profileProbability f a = 1 := by
    simp only [profileProbability, ← Fintype.prod_sum, hnorm, prod_const_one]
  have hZ : 0 < partitionFunction h J := Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have potts (a : Fin L → Fin q) : 0 < pottsProbability h J a ∧
      Real.log (pottsProbability h J a) = pottsScore h J a - Real.log (partitionFunction h J) :=
    ⟨div_pos (Real.exp_pos _) hZ, by rw [pottsProbability, Real.log_div (Real.exp_pos _).ne' hZ.ne',
      Real.log_exp]⟩
  have profile_update (a : Fin L → Fin q) (i : Fin L) (b : Fin q) :
      Real.log (profileProbability f (update a i b)) - Real.log (profileProbability f a) =
        Real.log (f i b) - Real.log (f i (a i)) := by
    rw [(profile _).2, (profile a).2]
    simpa [profileScore] using sum_update_sub univ (fun k x => Real.log (f k x)) a i b
  refine ⟨profile, profile_sum, ?_, hZ, potts, ?_, ?_, ?_, profile_update, ?_⟩
  · intro i j x y
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [coupling, hij, hij.not_gt]
    · simp [coupling]
    · simp [coupling, hji, hji.not_gt]
  · unfold pottsProbability
    rw [← sum_div]
    exact div_self hZ.ne'
  · have score (a : Fin L → Fin q) :
        pottsScore (fun i x => Real.log (f i x)) (fun _ _ _ _ => 0) a = profileScore f a := by
      simp [pottsScore, profileScore]
    have weight (a : Fin L → Fin q) :
        Real.exp (pottsScore (fun i x => Real.log (f i x)) (fun _ _ _ _ => 0) a) =
          profileProbability f a := by
      rw [score, ← (profile a).2, Real.exp_log (profile a).1]
    intro a
    refine ⟨?_, score a⟩
    simp only [pottsProbability, partitionFunction, weight, profile_sum, div_one]
  · intro a i b
    rw [(potts _).2, (potts a).2, sub_sub_sub_cancel_right, pottsScore_update_sub]
  · intro a c i b hac
    rw [profile_update, profile_update, hac]

end WantedExt.Biology.ProteinFamilyPottsWanted
