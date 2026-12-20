/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
public import MathlibExt.InformationTheory.Shearer

open Finset
open scoped BigOperators
open MathlibExt.InformationTheory.Shearer
  (shearerMarginalEntropy shearerMarginalEntropy_empty
   shearerMarginalEntropy_mono shearerMarginalEntropy_submodular)

namespace InformationTheory

-- Diminishing returns for adding a whole block. No disjointness condition
-- is needed: monotonicity handles coordinates already present.
private lemma wringing_returns {E : Type*} [DecidableEq E]
    (H : Finset E → ℝ) (hmono : Monotone H)
    (hsub : ∀ a b, H (a ∪ b) + H (a ∩ b) ≤ H a + H b)
    {s t : Finset E} (hst : s ⊆ t) (d : Finset E) :
    H (t ∪ d) - H t ≤ H (s ∪ d) - H s := by
  have h := hsub t (s ∪ d)
  have he : t ∪ (s ∪ d) = t ∪ d := by
    ext x
    simp only [Finset.mem_union]
    have hx : x ∈ s → x ∈ t := fun h => hst h
    tauto
  have hi : s ⊆ t ∩ (s ∪ d) := by
    intro x hx
    exact Finset.mem_inter.mpr ⟨hst hx, Finset.mem_union_left _ hx⟩
  rw [he] at h
  linarith only [h, hmono hi]

/-- **Wringing dependence out of coordinate pairs.**
Take a probability law
on the tuples of length $m$ over a finite alphabet. Two lists of coordinate
indices, of the same length $n$ and possibly with repeated indices, specify
the left and right vectors. For every positive tolerance, some set of pair indices has
size times the tolerance at most the mutual information of the two vectors.
After revealing both entries at those indices, the conditional mutual
information of each individual pair is at most the tolerance. Entropies
and information are in nats.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
Part I, Exercise I.53, p. 187, asks for the index budget and the simultaneous
conditional-information bound. The finite-alphabet form with possibly
repeated indices is used here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem finite_information_wringing {m n : ℕ} {A : Type*}
    [Fintype A] [DecidableEq A] (μ : (Fin m → A) → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (h₁ : ∑ x, μ x = 1)
    (u v : Fin n → Fin m) (δ : ℝ) (hδ : 0 < δ) :
    let H := shearerMarginalEntropy μ
    let L := fun S : Finset (Fin n) => S.image u
    let R := fun S : Finset (Fin n) => S.image v
    ∃ S : Finset (Fin n),
      δ * (S.card : ℝ) ≤ H (L univ) + H (R univ) - H (L univ ∪ R univ) ∧
      ∀ i : Fin n, let C := L S ∪ R S
        H (C ∪ {u i}) + H (C ∪ {v i}) - H ((C ∪ {u i}) ∪ {v i}) - H C ≤ δ := by
  classical
  let H := shearerMarginalEntropy μ
  let L := fun S : Finset (Fin n) => S.image u
  let R := fun S : Finset (Fin n) => S.image v
  let C := fun S : Finset (Fin n) => L S ∪ R S
  let M := fun S : Finset (Fin n) => H (L S) + H (R S) - H (C S)
  let score := fun S : Finset (Fin n) => M S - δ * (S.card : ℝ)
  have hmono : Monotone H := fun _ _ h => shearerMarginalEntropy_mono μ hμ _ _ h
  have hsub : ∀ a b, H (a ∪ b) + H (a ∩ b) ≤ H a + H b :=
    shearerMarginalEntropy_submodular μ hμ h₁
  have hzero : H ∅ = 0 := shearerMarginalEntropy_empty μ h₁
  obtain ⟨S, _, hmax⟩ := Finset.exists_max_image
    (univ : Finset (Finset (Fin n))) score univ_nonempty
  refine ⟨S, ?_, ?_⟩
  · have he : score ∅ = 0 := by simp [score, M, C, L, R, hzero]
    have hbest := hmax ∅ (mem_univ _)
    rw [he] at hbest
    change 0 ≤ M S - δ*(S.card : ℝ) at hbest
    have him (f : Fin n → Fin m) : S.image f ⊆ univ.image f := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨j, mem_univ j, rfl⟩
    have hL : L S ⊆ L univ := him u
    have hR : R S ⊆ R univ := him v
    have hleft := wringing_returns H hmono hsub hL (R S)
    have hright := wringing_returns H hmono hsub hR (L univ)
    rw [Finset.union_comm (R univ) (L univ), Finset.union_comm (R S) (L univ)]
      at hright
    have hfull : M S ≤ M univ := by
      change H (L S) + H (R S) - H (L S ∪ R S) ≤
        H (L univ) + H (R univ) - H (L univ ∪ R univ)
      linarith only [hleft, hright]
    change δ*(S.card : ℝ) ≤ M univ
    linarith only [hbest, hfull]
  · intro i
    have hLi : L (insert i S) = L S ∪ {u i} := by
      ext x
      simp [L, Finset.image_insert]
    have hRi : R (insert i S) = R S ∪ {v i} := by
      ext x
      simp [R, Finset.image_insert]
    have hCi : C (insert i S) = (C S ∪ {u i}) ∪ {v i} := by
      change L (insert i S) ∪ R (insert i S) = ((L S ∪ R S) ∪ {u i}) ∪ {v i}
      rw [hLi, hRi]
      ac_rfl
    have hLC : L S ⊆ C S := Finset.subset_union_left
    have hRC : R S ⊆ C S := Finset.subset_union_right
    have hleft := wringing_returns H hmono hsub hLC {u i}
    have hright := wringing_returns H hmono hsub hRC {v i}
    have hgain :
        H (C S ∪ {u i}) + H (C S ∪ {v i}) -
            H ((C S ∪ {u i}) ∪ {v i}) - H (C S) ≤ M (insert i S) - M S := by
      dsimp only [M]
      rw [hLi, hRi, hCi]
      linarith only [hleft, hright]
    have hbest := hmax (insert i S) (mem_univ _)
    change M (insert i S) - δ*((insert i S).card : ℝ) ≤
      M S - δ*(S.card : ℝ) at hbest
    have hcard : (insert i S).card ≤ S.card + 1 := by
      by_cases hi : i ∈ S
      · simp [hi]
      · rw [Finset.card_insert_of_notMem hi]
    have hcast : ((insert i S).card : ℝ) ≤ (S.card : ℝ) + 1 := by
      exact_mod_cast hcard
    change H (C S ∪ {u i}) + H (C S ∪ {v i}) -
      H ((C S ∪ {u i}) ∪ {v i}) - H (C S) ≤ δ
    linarith only [hgain, hbest, mul_le_mul_of_nonneg_left hcast hδ.le]

end InformationTheory
