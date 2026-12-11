/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.ConditionalMutualInformation
import MathlibExt.InformationTheory.GallagerExponent

namespace InformationTheory

open MeasureTheory Real
open MathlibExt.InformationTheory.GallagerExponent (sum_toReal_eq_one)

/-- **Exact redundancy of binary symbol lengths.** Let $Z=\sum_x 2^{-\ell(x)}$ be the Kraft
sum of finite binary lengths on a nonempty finite alphabet. The normalized weights define a
law $q(x)=2^{-\ell(x)}/Z$. The mean length under $p$ is the entropy of $p$ in bits plus
$D(p\Vert q)/\ln 2-\log_2 Z$. When the Kraft sum equals one, the excess length is precisely
the divergence in bits; zero source masses need no exception.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to
Learning*, author edition of August 16, 2024, §10.3, proof of Theorem 10.10, p. 209,
normalizes the weights of a code satisfying Kraft’s inequality and expresses bit redundancy by
divergence and the log normalizer. The identity for arbitrary finite lengths, with KL in nats
converted to bits, and its proof here are this formalization’s own.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem kraft_redundancy_identity {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : PMF A) (l : A → ℕ) :
    let Z := ∑ x, ((2:ℝ) ^ l x)⁻¹
    ∃ q : PMF A, (∀ x, (q x).toReal = ((2:ℝ) ^ l x)⁻¹ / Z) ∧
      (∑ x, (p x).toReal * l x) = shannonEntropy p +
        (klDiv p.toMeasure q.toMeasure).toReal / log 2 - logb 2 Z := by
  classical
  have : Nonempty A := p.support_nonempty.to_type
  let w := fun x => ((2:ℝ) ^ l x)⁻¹
  let Z := ∑ x, w x
  have hw (x : A) : 0 < w x := by dsimp [w]; positivity
  have hZ : 0 < Z := Finset.sum_pos (fun x _ => hw x) Finset.univ_nonempty
  let q := PMF.ofFintype (fun x => ENNReal.ofReal (w x / Z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => (div_pos (hw x) hZ).le), ← Finset.sum_div]
    change ENNReal.ofReal (Z / Z) = 1
    simp [hZ.ne'])
  have hq (x : A) : (q x).toReal = w x / Z := by simp [q, (div_pos (hw x) hZ).le]
  have hq0 (x : A) : q x ≠ 0 := fun h => (div_pos (hw x) hZ).ne' (by simpa [h] using (hq x).symm)
  have hlog (x : A) : log (q x).toReal = -(l x : ℝ) * log 2 - log Z := by
    rw [hq, log_div (hw x).ne' hZ.ne']; simp [w, log_pow]
  have term (x : A) : (p x).toReal * log ((p x).toReal / (q x).toReal) =
      (p x).toReal * log (p x).toReal + ((p x).toReal * l x) * log 2 + (p x).toReal * log Z := by
    by_cases h : (p x).toReal = 0
    · simp [h]
    · rw [log_div h (by rw [hq]; exact (div_pos (hw x) hZ).ne'), hlog]; ring
  refine ⟨q, hq, ?_⟩
  change (∑ x, (p x).toReal * l x) = shannonEntropy p +
    (klDiv p.toMeasure q.toMeasure).toReal / log 2 - logb 2 Z
  rw [toReal_klDiv_toMeasure (fun x hx => (hq0 x hx).elim)]
  simp_rw [term]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    sum_toReal_eq_one, one_mul, logb]
  have hH := shannonEntropy_mul_log_two p
  field_simp [(log_pos one_lt_two).ne']; linarith

end InformationTheory
