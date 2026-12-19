/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.KarpLubyDefs
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Conditioning the first-witness DNF estimator on its assignment

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34 and Algorithm 2.35, pp. 29–30. Vadhan uses the first satisfying clause and
proves a polynomial-time promise-class result. The reciprocal estimator and variance formulas are
proved here on the finite sample space; they do not establish a machine runtime.
-/

public section

namespace Cslib.Complexity.DnfMultiplicityEstimator

open Finset PMF
open MetaMathlibExt.Complexity.KeyTheorems.KarpLuby (dnfSat)
local notation "Formula" => List (List (ℕ × Bool))
local notation "Bits" n:max => Fin n → Bool

/-- **Evaluate a bounded assignment on natural variable names.** An $n$-bit input supplies the
values at indices below $n$; other indices default to false. For an $n$-variable formula using
only the declared indices the default is never read. This lets us use the existing DNF predicate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34, p. 29, uses finite assignments; this total extension is a representation
convention here. -/
def assignment {n : ℕ} (x : Bits n) (v : ℕ) := if h : v < n then x ⟨v,h⟩ else false

/-- **All satisfied term indices.** For each assignment retain every index whose literals
all match. Equal terms at different indices remain distinct. Contradictions have no witnesses,
and an empty conjunction accepts every assignment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Algorithm 2.35, pp. 29–30, samples indexed satisfied clauses; this finite set records the
complete incidence fibre. -/
def hits {n : ℕ} (φ : Formula) (x : Bits n) :=
  univ.filter fun i : Fin φ.length ↦ (φ.get i).all fun p ↦ assignment x p.1 == p.2

/-- **DNF models on the declared variables.** Retain assignments with nonempty tag fibre.
The cardinality of this finite set is the count estimated below, not the total number of tags.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34, p. 29, targets the satisfying-assignment count; here the model set is built
from the list-indexed incidences. -/
def models (n : ℕ) (φ : Formula) := univ.filter fun x : Bits n ↦ (hits φ x).Nonempty

/-- **Agreement with DNF satisfaction.** With assignments extended as specified, a finite
assignment is counted exactly when it satisfies the given list of terms in the library sense.
No uniqueness of literals or terms is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34, p. 29; this equivalence ties the concrete table to the existing
satisfaction predicate rather than assuming a count. -/
theorem mem_models {n : ℕ} (φ : Formula) (x : Bits n) :
    x ∈ models n φ ↔ dnfSat (assignment x) φ := by
  simp only [models,mem_filter,mem_univ,true_and,Finset.Nonempty,hits,List.all_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨i,hi⟩; exact ⟨φ.get i,φ.get_mem i,hi⟩
  · rintro ⟨u,hu,h⟩; obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu; exact ⟨i,h⟩

/-- **Tagged satisfying occurrence.** A sample consists of a satisfying assignment together
with one term index it satisfies. Uniform sampling from this type gives an assignment of
multiplicity $m_x$ probability $m_x/B$, where $B$ is the total number of tagged occurrences.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Algorithm 2.35, pp. 29–30, uses uniform tagged samples; here they are represented with
the assignment first. -/
abbrev Tag (n : ℕ) (φ : Formula) := (x : ↥(models n φ)) × ↥(hits φ x.val)

variable {n : ℕ} {φ : Formula}
private theorem nonempty_hits (x : ↥(models n φ)) : (hits φ x.val).Nonempty := (mem_filter.mp x.2).2
private def least (x : ↥(models n φ)) : ↥(hits φ x.val) :=
  ⟨_, min'_mem _ (nonempty_hits x)⟩

/-- **Two single-draw count estimators.** On the same uniform tag $(x,i)$, the first-witness
score is $B$ if $i$ is the least satisfied index, zero otherwise. The reciprocal score instead
returns $B/m_x$. The Boolean parameter chooses the reciprocal score when true.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Algorithm 2.35, p. 30, uses the first-witness indicator times $B$; replacing it by the
conditional mean $B/m_x$ is the refinement here. -/
noncomputable def score (reciprocal : Bool) (z : Tag n φ) : ℝ :=
  if reciprocal then Fintype.card (Tag n φ) / ((hits φ z.1.val).card : ℝ)
  else if z.2 = least z.1 then Fintype.card (Tag n φ) else 0

/-- **Independent-sample estimator.** Draw a uniform tuple of $t$ tagged occurrences and
return the arithmetic mean of the selected scores. With no tags, return zero without sampling;
this is exactly the count for an unsatisfiable formula. Moment and tail claims assume $t>0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Algorithm 2.35, p. 30, averages first witnesses; this finite PMF includes the reciprocal
alternative and makes no assertion of efficient sampling. -/
noncomputable def estimate (n : ℕ) (φ : Formula) (t : ℕ) (r : Bool) : PMF ℝ := by
  classical
  exact if h : Nonempty (Tag n φ) then
    (uniformFintype (Fin t → Tag n φ)).map (fun z ↦ (∑ i, score r (z i)) / t)
  else PMF.pure 0

/-- **Uniform expectation on a finite type.** Sum real values and divide by the number of
possible draws. All subsequent expectation identities use nonempty sample spaces.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Algorithm 2.35, p. 30, uses uniform sampling; here finite expectations also describe the
second moments. -/
noncomputable def mean {A : Type*} [Fintype A] (f : A → ℝ) := (∑ a, f a) / Fintype.card A

private theorem fibres (x : ↥(models n φ)) :
    (∑ i, score false (⟨x,i⟩ : Tag n φ)) = Fintype.card (Tag n φ) ∧
    (∑ i, score true (⟨x,i⟩ : Tag n φ)) = Fintype.card (Tag n φ) ∧
    (∑ i, score false (⟨x,i⟩ : Tag n φ)^2) = (Fintype.card (Tag n φ) : ℝ)^2 ∧
    (∑ i, score true (⟨x,i⟩ : Tag n φ)^2) =
      (Fintype.card (Tag n φ) : ℝ)^2 / (hits φ x.val).card := by
  have hm : (0 : ℝ) < (hits φ x.val).card := Nat.cast_pos.mpr (nonempty_hits x).card_pos
  simp only [score, Bool.false_eq_true, ↓reduceIte, sum_ite_eq', mem_univ, sum_const, card_univ,
    Fintype.card_coe, nsmul_eq_mul, ite_pow, zero_pow (by decide : 2 ≠ 0)]
  simp only [true_and]; constructor <;> field_simp

/-- **The reciprocal score conditions on the sampled assignment.** Once $x$ is fixed, its
$m_x>0$ tags are equiprobable and exactly one of them is first. Their mean first-witness score
is precisely the reciprocal score on every one of these tags.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Algorithm 2.35, pp. 29–30, selects the least satisfied index; the conditional-expectation
identity is proved here. -/
theorem conditional (x : ↥(models n φ)) (i : ↥(hits φ x.val)) :
    mean (fun j ↦ score false (⟨x,j⟩ : Tag n φ)) = score true (⟨x,i⟩ : Tag n φ) := by
  rw [mean,(fibres x).1]; simp [score]

/-- **Exact first and reciprocal moments.** Write $N$ for the satisfying-assignment count,
$B>0$ for the number of tags, and $m_x$ for each model's multiplicity. Both single-tag scores
have expectation $N$. Their second moments are $BN$ for the first tag and $B\sum_x1/m_x$
for the reciprocal score. Subtracting $N^2$ therefore gives their exact variances.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Algorithm 2.35, p. 30, scales the first-witness fraction; the reciprocal estimator and
exact second-moment formulas are proved here. -/
theorem moments [Nonempty (Tag n φ)] :
    let N : ℝ := (models n φ).card
    let B : ℝ := Fintype.card (Tag n φ)
    (∀ r : Bool, mean (score (n := n) (φ := φ) r) = N) ∧
    mean (fun z : Tag n φ ↦ score false z ^ 2) = B*N ∧
    mean (fun z : Tag n φ ↦ score true z ^ 2) =
      B * ∑ x : ↥(models n φ), ((hits φ x.val).card : ℝ)⁻¹ := by
  intro N B; have hb : 0 < B := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro r; cases r <;> simp only [mean,Fintype.sum_sigma, (fibres _).1,(fibres _).2.1,
      sum_const, card_univ,Fintype.card_coe,nsmul_eq_mul]; all_goals change N*B/B = N; field_simp
  · constructor
    · simp only [mean,Fintype.sum_sigma,(fibres _).2.2.1,sum_const,card_univ,Fintype.card_coe,
        nsmul_eq_mul]; change N * B^2 / B = _; field_simp
    · simp only [mean,Fintype.sum_sigma,(fibres _).2.2.2,div_eq_mul_inv, ← mul_sum]
      change B^2 * _ * B⁻¹ = B * _; field_simp

private theorem centered {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) {c : ℝ} (h : mean f = c) :
    mean (fun x ↦ (f x - c)^2) = mean (fun x ↦ f x ^ 2) - c^2 := by
  have hN : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  unfold mean at *; rw [div_eq_iff hN.ne'] at h ⊢
  simp_rw [show ∀ x, (f x - c)^2 = f x ^ 2 - (2*c)*f x + c^2 from fun _ ↦ by ring]
  rw [sum_add_distrib,sum_sub_distrib, ← mul_sum,h,sum_const,card_univ,nsmul_eq_mul]
  field_simp; ring

/-- **Exact criterion for variance improvement.** For a satisfiable DNF, the variance of the
reciprocal score on uniform tags is no larger than that of the first-witness score. Equality
holds exactly when every satisfying assignment satisfies a single indexed term. Thus any
positive overlap of term models, including a duplicated satisfiable term, gives strict improvement.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Algorithm 2.35, p. 30, uses first witnesses only; the exact finite variance comparison
and equality condition are additional conclusions here. -/
theorem variance_compare [Nonempty (Tag n φ)] :
    let N : ℝ := (models n φ).card
    let V (r : Bool) := mean (fun z : Tag n φ ↦ (score r z - N)^2)
    V true ≤ V false ∧ (V true = V false ↔ ∀ x : ↥(models n φ), (hits φ x.val).card = 1) := by
  intro N V; obtain ⟨hu, h1, h2⟩ := moments (n := n) (φ := φ)
  let B : ℝ := Fintype.card (Tag n φ)
  have hB : 0 < B := Nat.cast_pos.mpr Fintype.card_pos
  have ih (x : ↥(models n φ)) : ((hits φ x.val).card : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (nonempty_hits x).card_pos)
  have hN : (∑ _x : ↥(models n φ), (1 : ℝ)) = N := by simp [N]
  dsimp [V]; rw [centered _ (hu true), centered _ (hu false),h1,h2]
  constructor
  · exact sub_le_sub_right
      (mul_le_mul_of_nonneg_left ((sum_le_sum fun x _ ↦ ih x).trans_eq hN) hB.le) _
  · rw [sub_left_inj, mul_right_inj' hB.ne']
    change _ = N ↔ _; rw [← hN, sum_eq_sum_iff_of_le (fun x _ ↦ ih x)]
    simp

private theorem mean_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    mean (fun _ : A ↦ c) = c := by simp [mean,Fintype.card_ne_zero]
private theorem plus {A : Type*} [Fintype A] (f g : A → ℝ) :
    mean (fun a ↦ f a + g a) = mean f + mean g := by simp [mean,sum_add_distrib,add_div]
private theorem times {A : Type*} [Fintype A] (c : ℝ) (f : A → ℝ) :
    mean (fun a ↦ c * f a) = c * mean f := by simp [mean, ← mul_sum,mul_div_assoc]
private theorem split {A : Type*} [Fintype A] {t : ℕ} (f : (Fin (t + 1) → A) → ℝ) :
    mean f = mean (fun a ↦ mean (fun z : Fin t → A ↦ f (Fin.cons a z))) := by
  unfold mean; rw [← (Fin.consEquiv (fun _ : Fin (t + 1) ↦ A)).sum_comp, Fintype.sum_prod_type,
    ← Fintype.card_congr (Fin.consEquiv (fun _ : Fin (t + 1) ↦ A)), Fintype.card_prod,Nat.cast_mul]
  simp only [Fin.consEquiv_apply, ← sum_div]; ring

private theorem iid {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (hf : mean f = 0) (t : ℕ) :
    let S (z : Fin t → A) := ∑ j, f (z j)
    mean S = 0 ∧ mean (fun z ↦ S z ^ 2) = t * mean (fun x ↦ f x ^ 2) := by
  dsimp only; induction t with
  | zero => simp [mean]
  | succ t ih =>
    let S (z : Fin t → A) := ∑ j, f (z j)
    have h1 (a) : mean (fun z ↦ f a + S z) = f a := by rw [plus,mean_const,ih.1,add_zero]
    have h2 (a) : mean (fun z ↦ (f a + S z)^2) = f a ^ 2 + t * mean (fun x ↦ f x^2) := by
      simp_rw [show ∀ z, (f a + S z)^2 = f a ^ 2 + (2*f a)*S z + S z ^ 2 from fun _ ↦ by ring]
      rw [plus,plus,mean_const,times,ih.1,mul_zero,add_zero,ih.2]
    constructor
    · rw [split]; simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
      change (mean fun a ↦ mean fun z ↦ f a + S z) = 0; simpa only [h1] using hf
    · rw [split]; simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
      change (mean fun a ↦ mean fun z ↦ (f a + S z)^2) = _
      simp_rw [h2]; rw [plus,mean_const,Nat.cast_succ]; ring

/-- **Relative-error probability after independent reciprocal samples.** For a satisfiable DNF,
write $N$ for its model count, $B$ for its tag count, $m_x$ for the multiplicities, and $t>0$
for the sample size. At relative tolerance $e>0$, the failure probability is at most
$(B\sum_x1/m_x-N^2)/(t(eN)^2)$, in turn at most $(\ell-1)/(te^2)$ for $\ell$ term occurrences.
The sharper numerator is the actual single-draw variance, not an independent-tag assumption
within each fibre. Equality at the tolerance boundary is counted as failure.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34 and Algorithm 2.35, pp. 29–30, give prBPP membership by first-witness
sampling; this reciprocal-score Chebyshev estimate is proved here instead. -/
theorem relative_error [Nonempty (Tag n φ)] {e : ℝ} (he : 0 < e) {t : ℕ} (ht : 0 < t) :
    let N : ℝ := (models n φ).card
    let B : ℝ := Fintype.card (Tag n φ)
    let v := B * (∑ x : ↥(models n φ), ((hits φ x.val).card : ℝ)⁻¹) - N^2
    ((estimate n φ t true).toOuterMeasure {y | e*N ≤ |y-N|}).toReal ≤ v / (t*(e*N)^2) ∧
      v / (t*(e*N)^2) ≤ ((φ.length : ℝ)-1) / (t*e^2) := by
  classical
  intro N B v
  obtain ⟨hm,hfirst,hsecond⟩ := moments (n := n) (φ := φ)
  let f (z : Tag n φ) := score true z - N
  let S (z : Fin t → Tag n φ) := ∑ j, f (z j)
  have hN : 0 < N := Nat.cast_pos.mpr (card_pos.mpr ⟨(Classical.arbitrary (Tag n φ)).1.1,
    (Classical.arbitrary (Tag n φ)).1.2⟩)
  have hT : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hf : mean f = 0 := by
    simp only [f,sub_eq_add_neg,plus,mean_const,hm]; dsimp [N]; ring
  have hv : mean (fun z ↦ f z ^ 2) = v := by rw [centered _ (hm true), hsecond]
  have hs : mean (fun z ↦ S z ^ 2) = t*v := (iid f hf t).2.trans (by rw [hv])
  let T := {z : Fin t → Tag n φ | e*N ≤ |(∑ j, score true (z j))/t-N|}
  have hb (z : Fin t → Tag n φ) (hz : z ∈ T) : (t*(e*N))^2 ≤ S z ^ 2 := by
    change e*N ≤ |(∑ j, score true (z j))/t-N| at hz
    have hz' := mul_le_mul_of_nonneg_right hz hT.le
    rw [← abs_of_pos hT, ← abs_mul] at hz'
    have eq : ((∑ j, score true (z j))/t-N) * (t : ℝ) = S z := by
      dsimp [S,f]
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp
    rw [abs_of_pos hT,eq] at hz'; rw [← sq_abs (S z)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hprob : ((estimate n φ t true).toOuterMeasure {y | e*N ≤ |y-N|}).toReal =
      ((univ.filter (· ∈ T)).card : ℝ) / Fintype.card (Fin t → Tag n φ) := by
    rw [estimate,dite_eq_left (inferInstance : Nonempty (Tag n φ)),toOuterMeasure_map_apply,
      toOuterMeasure_uniformFintype_apply,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Fintype.card_subtype]
    congr 3
  constructor
  · rw [hprob]; apply (le_div_iff₀ (by positivity)).mpr
    have hM : (0 : ℝ) < Fintype.card (Fin t → Tag n φ) := Nat.cast_pos.mpr Fintype.card_pos
    have h := sum_le_sum (s := univ) fun z _ ↦ show (if z ∈ T then (t*(e*N))^2 else 0) ≤ S z^2 by
      split_ifs with hz
      · exact hb z hz
      · positivity
    rw [← sum_filter,sum_const,nsmul_eq_mul] at h
    unfold mean at hs; rw [div_eq_iff hM.ne'] at hs
    apply (le_of_mul_le_mul_left (a := (t : ℝ)) _ hT)
    rw [mul_comm (t : ℝ), mul_assoc, div_mul_eq_mul_div,div_le_iff₀ hM]
    nlinarith only [h,hs]
  · have hB : B ≤ (φ.length : ℝ) * N := by
      change (Fintype.card (Tag n φ) : ℝ) ≤ _; rw [Fintype.card_sigma]
      have H := sum_le_sum (s := univ) fun x _ ↦ (hits φ (x : ↥(models n φ)).val).card_le_univ
      dsimp only [N]; exact_mod_cast (by simpa [Nat.mul_comm] using H :
        ∑ x : ↥(models n φ), Fintype.card ↥(hits φ x.val) ≤ φ.length * (models n φ).card)
    have hcmp := (variance_compare (n := n) (φ := φ)).1
    change mean (fun z ↦ f z^2) ≤ mean (fun z : Tag n φ ↦ (score false z - N)^2) at hcmp
    rw [hv,centered _ (show mean (score (n := n) (φ := φ) false) = N from hm false),hfirst] at hcmp
    have hvar : v ≤ ((φ.length : ℝ)-1)*N^2 := by
      change v ≤ B*N-N^2 at hcmp; nlinarith only [hcmp,mul_le_mul_of_nonneg_right hB hN.le]
    have eq : ((φ.length : ℝ)-1)/(t*e^2) = (((φ.length : ℝ)-1)*N^2)/(t*(e*N)^2) := by field_simp
    rw [eq]; exact div_le_div_of_nonneg_right hvar (by positivity)

end Cslib.Complexity.DnfMultiplicityEstimator
