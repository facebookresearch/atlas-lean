/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessStep

/-!
# Shape of generalized Cohn matrices at the negative parameter

For a middle Farey fraction strictly between zero and one, the upper-left entry of the
middle Cohn matrix at parameter $\ell=-k$ is a characteristic number. Its upper-right entry
is the middle generalized Markov number $b$, and its trace fixes the lower-right entry as
$(3+3k)b-u-k$. A joint tree invariant tracks the Farey interval and the Cohn endpoint bounds.
Since a characteristic number is positive, the upper-left entry is positive (Lemma 4.4).

## References

* Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
  Are Prime Powers*, INTEGERS 26 (2026), Article A91, Lemmas 4.4 and 4.5.
-/

namespace MetaMathlibExt

private theorem characteristic_entry_of_endpoint_bounds (k a b c : ℕ)
    (P Q R : Matrix (Fin 2) (Fin 2) ℤ) (h : IsGenCohnTriple k P Q R a b c)
    (hp : -(k : ℤ) ≤ P 0 0) (hr : 2 * R 0 0 ≤ R 0 1) :
    0 < Q 0 0 ∧ 2 * Q 0 0 < Q 0 1 ∧ (b : ℤ) ∣ a * Q 0 0 - c := by
  obtain ⟨hP, hQ, hR, he, ha, hb, hc, ht⟩ := h
  have hap : (0 : ℤ) < a := by exact_mod_cast ht.1
  have hbp : (0 : ℤ) < b := by exact_mod_cast ht.2.1
  have hcp : (0 : ℤ) < c := by exact_mod_cast ht.2.2.1
  obtain ⟨na, hna, _, tP⟩ := hP.2
  obtain ⟨nb, hnb, _, tQ⟩ := hQ.2
  have ena : na = a := by exact_mod_cast hna.symm.trans ha
  have enb : nb = b := by exact_mod_cast hnb.symm.trans hb
  subst na
  subst nb
  rw [Matrix.trace_fin_two] at tP tQ
  have prod : P * R = Q + genCohnS k := by rw [he]; abel
  have left : P.adjugate * (Q + genCohnS k) = R := by
    rw [← prod, ← mul_assoc, Matrix.adjugate_mul, hP.det_eq_one, one_smul, one_mul]
  have right : (Q + genCohnS k) * R.adjugate = P := by
    rw [← prod, mul_assoc, Matrix.mul_adjugate, hR.det_eq_one, one_smul, mul_one]
  have el := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) left
  have er := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) right
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
    Matrix.add_apply, genCohnS_apply, ha, hb, hc] at el er
  norm_num at el er
  have residue : (a : ℤ) * Q 0 0 - c = b * (P 0 0 + k) := by
    linear_combination (a : ℤ) * tQ - (b : ℤ) * tP + el
  have hn : 0 ≤ (b : ℤ) * (P 0 0 + k) := mul_nonneg hbp.le (by linarith)
  have hpos : 0 < Q 0 0 := by nlinarith
  have hupper : 2 * Q 0 0 < Q 0 1 := by
    rw [hb]
    rw [hc] at hr
    have hnon := mul_nonpos_of_nonneg_of_nonpos hbp.le (by linarith : 2 * R 0 0 - c ≤ 0)
    by_contra hnlt
    have hnon' := mul_nonneg hcp.le (by linarith : 0 ≤ 2 * Q 0 0 - b)
    have hk := Int.natCast_nonneg k
    nlinarith
  exact ⟨hpos, hupper, ⟨P 0 0 + k, residue⟩⟩

private theorem farey_cohn_endpoint_invariant (k : ℕ) (w : List Bool) :
    w = [] ∨
      ((fareyTree w).1.2 ≤ (fareyTree w).1.1 ∧
        (fareyTree w).2.1.2 ≤ (fareyTree w).2.1.1 ∧
        (fareyTree w).2.2.2 ≤ (fareyTree w).2.2.1) ∨
      (-(k : ℤ) ≤ (genCohnTree k (-k) w).1 0 0 ∧
        2 * (genCohnTree k (-k) w).2.2 0 0 ≤
          (genCohnTree k (-k) w).2.2 0 1) := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton w d ih =>
    have step : genCohnTree k (-k) (w ++ [d]) =
        genCohnStep k d (genCohnTree k (-k) w) := by
      change wideGenCohnTree k (-k) ((false :: w) ++ [d]) = _
      exact wideGenCohnTree_append_singleton k (-k) (false :: w) d
    rcases ih with hw | hf | hm
    · subst w
      cases d with
      | false =>
        apply Or.inr ∘ Or.inr
        norm_num [genCohnTree, wideGenCohnTree, genCohnPath, genCohnStep, genCohnP1,
          genCohnQ1, genCohnR1, genCohnS, Matrix.mul_apply, Fin.sum_univ_two]
        omega
      | true =>
        apply Or.inr ∘ Or.inl
        decide
    · apply Or.inr ∘ Or.inl
      rw [fareyTree_append_singleton]
      rcases hf with ⟨ha, hb, hc⟩
      cases d <;> simp only [fareyTreeStep]
      · exact ⟨ha, Nat.add_le_add ha hb, hb⟩
      · exact ⟨hb, Nat.add_le_add hb hc, hc⟩
    · have hshape := characteristic_entry_of_endpoint_bounds k
        (genMarkovTree k w).1 (genMarkovTree k w).2.1 (genMarkovTree k w).2.2
        (genCohnTree k (-k) w).1 (genCohnTree k (-k) w).2.1
        (genCohnTree k (-k) w).2.2 (genCohnTree_isGenCohnTriple k (-k) w) hm.1 hm.2
      apply Or.inr ∘ Or.inr
      rw [step]
      cases d <;> simp only [genCohnStep]
      · exact ⟨hm.1, hshape.2.1.le⟩
      · exact ⟨by linarith [Int.natCast_nonneg k, hshape.1], hm.2⟩

/-- **Shape of the generalized Cohn matrices for $\ell = -k$.** Let $k$ be a natural number and
$w$ a path, and suppose that the middle fraction $n/d$ of the vertex of the Farey tree at $w$
satisfies $0 < n < d$. Let $(a, b, c)$ be the vertex of the $k$-generalized Markov tree
$\mathrm{MT}(k)$ at $w$, and let $C$ be the middle matrix of the vertex of the $k$-generalized
Cohn tree $\mathrm{GCT}(k, -k)$ at $w$. Then there is a natural number $u$ that is a
characteristic number of $(a, b, c)$ such that $C_{11} = u$, $C_{12} = b$ and
$C_{22} = (3 + 3k)b - u - k$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Lemma 4.5. -/
public theorem genCohnTree_neg_snd_eq (k : ℕ) (w : List Bool)
    (ht : 0 < (fareyTree w).2.1.1) (ht1 : (fareyTree w).2.1.1 < (fareyTree w).2.1.2) :
    ∃ u, IsGenMarkovCharNumber (genMarkovTree k w).1 (genMarkovTree k w).2.1
        (genMarkovTree k w).2.2 u ∧
      (genCohnTree k (-k) w).2.1 0 0 = u ∧
      (genCohnTree k (-k) w).2.1 0 1 = (genMarkovTree k w).2.1 ∧
      (genCohnTree k (-k) w).2.1 1 1 = (3 + 3 * k) * ((genMarkovTree k w).2.1 : ℤ) - u - k
    := by
  have hends := farey_cohn_endpoint_invariant k w
  rcases hends with hw | hf | hm
  · subst w
    simp only [fareyTree_nil] at ht1
    omega
  · omega
  · have hT := genCohnTree_isGenCohnTriple k (-k) w
    obtain ⟨hpos, hhalf, hdiv⟩ := characteristic_entry_of_endpoint_bounds k
      (genMarkovTree k w).1 (genMarkovTree k w).2.1 (genMarkovTree k w).2.2
      (genCohnTree k (-k) w).1 (genCohnTree k (-k) w).2.1
      (genCohnTree k (-k) w).2.2 hT hm.1 hm.2
    let u := ((genCohnTree k (-k) w).2.1 0 0).toNat
    have hu : (u : ℤ) = (genCohnTree k (-k) w).2.1 0 0 := Int.toNat_of_nonneg hpos.le
    have hb := hT.2.2.2.2.2.1
    obtain ⟨n, hn, _, htrace⟩ := hT.2.1.2
    have hn' : n = (genMarkovTree k w).2.1 := by exact_mod_cast hn.symm.trans hb
    subst n
    rw [Matrix.trace_fin_two, ← hu] at htrace
    refine ⟨u, ⟨?_, ?_, Or.inl ?_⟩, hu.symm, hb, ?_⟩
    · exact_mod_cast (hu ▸ hpos)
    · rw [hb, ← hu] at hhalf
      exact_mod_cast hhalf
    · simpa only [hu] using hdiv
    · linarith

/-- **Positive corner entry of the generalized Cohn tree for $\ell = -k$.** Let $k$ be a natural
number and $w$ a path, and suppose that the middle fraction $n/d$ of the vertex of the Farey
tree at $w$ satisfies $0 < n < d$. Then the $(1,1)$-entry of the middle matrix of the vertex of
the $k$-generalized Cohn tree $\mathrm{GCT}(k, -k)$ at $w$ is positive.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Lemma 4.4. -/
public theorem genCohnTree_neg_snd_entry_pos (k : ℕ) (w : List Bool)
    (ht : 0 < (fareyTree w).2.1.1) (ht1 : (fareyTree w).2.1.1 < (fareyTree w).2.1.2) :
    0 < (genCohnTree k (-k) w).2.1 0 0 := by
  obtain ⟨u, hu, h00, -, -⟩ := genCohnTree_neg_snd_eq k w ht ht1
  rw [h00]
  exact_mod_cast hu.1

end MetaMathlibExt
