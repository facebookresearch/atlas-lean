/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Even moments of bounded samples with limited independence

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.8, p. 77. The exercise asks for an even-order tail bound in the bounded-variable
sampling discussion. The hypotheses, finite proof and constants established here are stated
explicitly rather than as a bound for arbitrary unbounded variables.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.Probability.LimitedIndependenceMoments

open Finset

variable {Ω A I : Type*}

/-- **Finite expectation.** Sum a real test against atom weights on a finite space. Probability
interpretations below require the weights to be nonnegative and sum to one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 3.8, p. 77, concerns moments of random samples. Here all expectations are weighted sums
on finite outcome spaces. -/
noncomputable def avg [Fintype Ω] (p : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑ o, p o * f o

/-- **Independence on small coordinate sets.** For every set of at most $k$ distinct indices,
the expectation of a product of one-coordinate real tests factors into the marginal means.
Tests may differ from coordinate to coordinate; no identical-distribution assumption is made.
On finite alphabets it suffices to check singleton indicators, as proved below.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 3.8, p. 77, assumes $k$-wise independence. Here it is expressed by factorization of
finite products of tests, including on sets smaller than $k$. -/
def KWise [Fintype Ω] (k : ℕ) (p : Ω → ℝ) (X : I → Ω → A) : Prop :=
  ∀ J : Finset I, J.card ≤ k → ∀ f : I → A → ℝ,
    avg p (fun o ↦ ∏ i ∈ J, f i (X i o)) = ∏ i ∈ J, avg p (fun o ↦ f i (X i o))

private lemma avg_sum [Fintype Ω] [Fintype I] (p : Ω → ℝ) (f : I → Ω → ℝ) :
    avg p (fun o ↦ ∑ i, f i o) = ∑ i, avg p (f i) := by
  simp only [avg, mul_sum]; rw [sum_comm]

private lemma centered [Fintype Ω] (p : Ω → ℝ) (hp : ∑ o, p o = 1) (f : Ω → ℝ) :
    avg p (fun o ↦ f o - avg p f) = 0 := by
  simp [avg, mul_sub, sum_sub_distrib, ← sum_mul, hp]

/-- **Singleton fibers vanish.** For a word of $k$ coordinate labels, the expectation of the
corresponding product of centered scores is zero if any label occurs exactly once. The scores
may take arbitrary real values here: the bounded range is needed only in the tail estimate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 3.8, p. 77, hints that words with more than half as many distinct labels as slots vanish.
Here the individual singleton-fiber mechanism is proved. -/
theorem singleton [Fintype Ω] [DecidableEq I] {k : ℕ} (p : Ω → ℝ) (hp : ∑ o, p o = 1)
    (X : I → Ω → A) (hind : KWise k p X) (score : I → A → ℝ) (w : Fin k → I) {a : I}
    (ha : #{j | w j = a} = 1) :
    avg p (fun o ↦ ∏ j, (score (w j) (X (w j) o) -
      avg p (fun z ↦ score (w j) (X (w j) z)))) = 0 := by
  let Z i u := score i u - avg p (fun z ↦ score i (X i z))
  let J := univ.image w
  have hj : J.card ≤ k := by simpa [J] using (card_image_le (s := univ) (f := w))
  have he o : (∏ j, Z (w j) (X (w j) o)) = ∏ i ∈ J, (Z i (X i o)) ^ #{j | w j = i} :=
    prod_comp (s := univ) (fun i ↦ Z i (X i o)) w
  change avg p (fun o ↦ ∏ j, Z (w j) (X (w j) o)) = 0
  simp_rw [he]; rw [hind J hj (fun i u ↦ Z i u ^ #{j | w j = i})]
  obtain ⟨j,hj'⟩ := card_pos.mp (show 0 < #{j | w j = a} by omega)
  apply prod_eq_zero (mem_image.mpr ⟨j,mem_univ _,(mem_filter.mp hj').2⟩)
  simpa only [ha, pow_one] using centered p hp (fun o ↦ score a (X a o))

private lemma few_labels {t h : ℕ} (w : Fin (2 * h) → Fin t)
    (hs : ∀ i, #{j | w j = i} ≠ 1) : (univ.image w).card ≤ h := by
  let J := univ.image w
  have hf i (hi : i ∈ J) : 2 ≤ #{j | w j = i} := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    have := card_pos.mpr (show (univ.filter fun z ↦ w z = w j).Nonempty from
      ⟨j, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩); specialize hs (w j); omega
  have he : J.card * 2 ≤ ∑ i ∈ J, #{j | w j = i} := by
    simpa using sum_le_sum (s := J) hf
  have hsum := card_eq_sum_card_image (s := univ) (f := w)
  change J.card ≤ h; simp only [card_univ, Fintype.card_fin] at hsum; dsimp only [J] at *; omega

private lemma small_count {t k h : ℕ} (ht : 0 < t) :
    #{w : Fin k → Fin t | (univ.image w).card ≤ h} ≤ t ^ h * h ^ k := by
  classical
  let build (p : (Fin h → Fin t) × (Fin k → Fin h)) := p.1 ∘ p.2
  have inc : (univ.filter fun w : Fin k → Fin t ↦ (univ.image w).card ≤ h) ⊆ univ.image build := by
    intro w hw; let J := univ.image w
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := J) (β := Fin h) (by rw [Fintype.card_coe, Fintype.card_fin]; exact (mem_filter.mp hw).2)
    let idx j : J := ⟨w j,mem_image_of_mem w (mem_univ j)⟩
    let val := Function.extend e (fun i : J ↦ (i : Fin t)) (fun _ ↦ ⟨0,ht⟩)
    refine mem_image.mpr ⟨(val, fun j ↦ e (idx j)), mem_univ _, funext fun j ↦ ?_⟩
    exact e.injective.extend_apply (fun i : J ↦ (i : Fin t)) (fun _ ↦ ⟨0,ht⟩) (idx j)
  exact (card_le_card inc).trans (card_image_le.trans (by simp [Fintype.card_prod]))

/-- **Even centered moment of the sum.** For $t>0$ observations that are $2h$-wise independent
and have scores in $[0,1]$, the $2h$th moment of the centered sum is at most $t^h h^{2h}$.
Each surviving ordered word names at most $h$ indices. It can be encoded by an $h$-tuple of
labels and a map from its $2h$ slots to that tuple; many encodings may specify the same word.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 3.8, p. 77, hints at cancellation in the expanded even moment. The finite word count and
its resulting moment bound are established here. -/
theorem even_moment [Fintype Ω] {t h : ℕ} (ht : 0 < t) (p : Ω → ℝ) (hn : ∀ o, 0 ≤ p o)
    (hp : ∑ o, p o = 1) (X : Fin t → Ω → A) (hind : KWise (2 * h) p X) (f : Fin t → A → ℝ)
    (hr : ∀ i o, f i (X i o) ∈ Set.Icc (0 : ℝ) 1) :
    let Z i o := f i (X i o) - avg p (fun z ↦ f i (X i z))
    avg p (fun o ↦ (∑ i, Z i o) ^ (2 * h)) ≤ (t : ℝ)^h * h^(2 * h) := by
  classical
  intro Z
  let val (w : Fin (2 * h) → Fin t) := avg p (fun o ↦ ∏ j, Z (w j) o)
  let kept := univ.filter (fun w : Fin (2 * h) → Fin t ↦ (univ.image w).card ≤ h)
  have hz i o : |Z i o| ≤ 1 := by
    have h0 : 0 ≤ avg p (fun z ↦ f i (X i z)) := sum_nonneg fun z _ ↦ mul_nonneg (hn z) (hr i z).1
    have h1 : avg p (fun z ↦ f i (X i z)) ≤ 1 := hp ▸ sum_le_sum (fun z _ ↦ by
      exact mul_le_of_le_one_right (hn z) (hr i z).2)
    rw [abs_le]; dsimp only [Z]; constructor <;> linarith [(hr i o).1, (hr i o).2]
  have hv w : val w ≤ 1 := by
    rw [← hp]; apply sum_le_sum; intro o _; apply mul_le_of_le_one_right (hn o)
    apply (le_abs_self _).trans; rw [Finset.abs_prod]
    exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun j _ ↦ hz (w j) o)
  have outside w (hw : w ∉ kept) : val w = 0 := by
    by_contra hv'; apply hw; apply mem_filter.mpr; refine ⟨mem_univ _, few_labels w ?_⟩
    exact fun i hi ↦ hv' (singleton p hp X hind f w hi)
  have expand o : (∑ i, Z i o) ^ (2 * h) = ∑ w : Fin (2 * h) → Fin t, ∏ j, Z (w j) o := by
    simpa using sum_pow' univ (fun i ↦ Z i o) (2 * h)
  simp_rw [expand]; rw [avg_sum]; change ∑ w, val w ≤ _
  rw [← sum_subset (subset_univ kept) (fun w _ hw ↦ outside w hw)]
  calc
    _ ≤ ∑ _w ∈ kept, (1 : ℝ) := sum_le_sum fun w _ ↦ hv w
    _ ≤ _ := by simpa [kept] using (show (kept.card : ℝ) ≤ ↑(t ^ h * h ^ (2 * h)) by
                  exact_mod_cast small_count (k := 2 * h) (h := h) ht)

private lemma lookup [Fintype Ω] [Fintype A] [DecidableEq A] (p : Ω → ℝ) (v : Ω → A)
    (g : A → ℝ) : (∑ a, (avg p fun o ↦ if v o = a then 1 else 0) * g a) =
      avg p (fun o ↦ g (v o)) := by
  simp only [avg, sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro o _
  simp [mul_ite, ite_mul, sum_ite_eq]

/-- **Joint atom probabilities suffice.** For finite observation alphabets, the usual
$k$-wise independence hypothesis is that the mass of each assignment on at most $k$ distinct
coordinates equals the product of its marginal atom masses. It implies factorization for
arbitrary real one-coordinate scores, not merely for the sampled variables themselves.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 3.8, p. 77, assumes $k$-wise independent variables. This finite atom-to-test conversion
supplies a criterion for the independence used here. -/
theorem of_atoms [Fintype Ω] [Finite A] [DecidableEq A] (k : ℕ) (p : Ω → ℝ) (X : I → Ω → A)
    (atoms : ∀ (J : Finset I), J.card ≤ k → ∀ a : J → A,
      (avg p fun o ↦ if (fun i : J ↦ X i o) = a then 1 else 0) =
        ∏ i : J, avg p (fun o ↦ if X i o = a i then 1 else 0)) : KWise k p X := by
  classical
  let _ := Fintype.ofFinite A
  intro J hJ f
  let v (o : Ω) (i : J) := X i o
  let m (i : J) a := avg p (fun o ↦ if X i o = a then 1 else 0)
  have H := lookup p v (fun a ↦ ∏ i : J, f i (a i))
  rw [← prod_coe_sort J (fun i ↦ avg p (fun o ↦ f i (X i o)))]
  simp_rw [← prod_coe_sort J (fun i ↦ f i (X i _))]
  rw [← H]; simp_rw [show ∀ a : J → A, (avg p fun o ↦ if v o = a then 1 else 0) =
    ∏ i : J, m i (a i) from atoms J hJ, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : J) a ↦ m i a * f i a)]
  exact prod_congr rfl fun i _ ↦ lookup p (X i) (f i)

/-- **Tail of the empirical average at general even order.** For $t>0$, integer $h>0$, and
positive $e$, let $V$ be the average of $t$ scores in $[0,1]$, independent on up to $2h$
coordinates. Then $\Pr[|V-EV|\ge e]\le (h^2/(t e^2))^h$. The means may differ, and the event
includes equality. For fixed $h$ this has order $t^{-h}$ at fixed positive deviation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.8, p. 77, asks for $(k^2/(4t e^2))^{k/2}$ for even $k$. Here $k=2h$ yields
exactly that constant, under the bounded range of Proposition 3.28, pp. 68–69. The probability
space is finite with explicitly normalized atom weights. -/
theorem tail [Fintype Ω] {t h : ℕ} (ht : 0 < t) (hh : 0 < h) (p : Ω → ℝ) (hn : ∀ o, 0 ≤ p o)
    (hp : ∑ o, p o = 1) (X : Fin t → Ω → A) (hind : KWise (2 * h) p X) (f : Fin t → A → ℝ)
    (hr : ∀ i o, f i (X i o) ∈ Set.Icc (0 : ℝ) 1) {e : ℝ} (he : 0 < e) :
    let V o := (∑ i, f i (X i o)) / t
    (∑ o ∈ univ.filter (fun o ↦ e ≤ |V o - avg p V|), p o) ≤ ((h : ℝ)^2 / (t * e^2))^h := by
  classical
  intro V
  have htr : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  let Z i o := f i (X i o) - avg p (fun z ↦ f i (X i z))
  have hz o : (∑ i, Z i o) = t * (V o - avg p V) := by
    have hv : avg p V = (∑ i, avg p (fun z ↦ f i (X i z))) / t := by
      simp only [V, avg, ← mul_div_assoc, ← sum_div, mul_sum]; rw [sum_comm]
    simp only [Z, sum_sub_distrib, hv, V]; field_simp
  let bad := univ.filter (fun o ↦ e ≤ |V o - avg p V|)
  let a := (t : ℝ) * e
  have ha : 0 < a := mul_pos htr he
  have H : (∑ o ∈ bad, p o) * a^(2 * h) ≤ avg p (fun o ↦ (∑ i, Z i o)^(2 * h)) := by
    rw [sum_mul]; apply (sum_le_sum fun o ho ↦ mul_le_mul_of_nonneg_left ?_ (hn o)).trans
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun o _ _ ↦
        mul_nonneg (hn o) (by rw [pow_mul]; positivity)
    · rw [← Even.pow_abs (even_two.mul_right h) (∑ i, Z i o)]
      apply pow_le_pow_left₀ ha.le; rw [hz, abs_mul, abs_of_pos htr]
      exact mul_le_mul_of_nonneg_left (mem_filter.mp ho).2 htr.le
  have bound := H.trans (even_moment ht p hn hp X hind f hr)
  apply (le_div_iff₀ (pow_pos ha (2 * h))).mpr at bound
  apply bound.trans_eq; dsimp [a]; simp only [pow_mul, mul_pow, div_pow]
  field_simp; ring

/-- **Independence of the uniform binary cube.** Under the law assigning each $t$-bit word
mass $2^{-t}$, the coordinate observations satisfy the finite product-test definition for
any requested order. In particular the fair-bit moment example satisfies the independence
assumption, not just the range bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 3.8, p. 77, only requires limited independence; the product-law factorization for the
particular scaling example is verified here. -/
theorem fair_independent (t k : ℕ) :
    KWise k (fun _ : Fin t → Bool ↦ ((2 : ℝ)^t)⁻¹) (fun i x ↦ x i) := by
  classical
  let p := fun _ : Fin t → Bool ↦ ((2 : ℝ)^t)⁻¹
  have H (g : Fin t → Bool → ℝ) : avg p (fun x ↦ ∏ i, g i (x i)) =
      ∏ i, ((g i true + g i false) / 2) := by
    simp only [p, avg, ← mul_sum, ← Fintype.prod_sum, Fintype.sum_bool, prod_div_distrib,
      prod_const, card_univ, Fintype.card_fin]; ring
  have piece (P : Prop) [Decidable P] (a b : ℝ) :
      ((if P then a else 1) + (if P then b else 1))/2 = (if P then (a+b)/2 else 1) := by
    split_ifs <;> norm_num
  have single (i : Fin t) (f : Bool → ℝ) : avg p (fun x ↦ f (x i)) = (f true + f false)/2 := by
    have aux := H (fun j b ↦ if j = i then f b else 1)
    simp only [piece] at aux; simpa using aux
  intro J _ f
  have aux := H (fun j b ↦ if j ∈ J then f j b else 1)
  change avg p _ = ∏ i ∈ J, avg p (fun o ↦ f i (o i))
  simp_rw [single]; simpa only [piece, prod_ite_mem, univ_inter] using aux

/-- **Fair independent bits attain the power of the sample count.** On the uniform binary
$t$-cube, sum the centered bit values $\pm1/2$. The second moment is exactly $t/4$; the
$2h$th moment is at least $(t/4)^h$. Thus the exponent $t^h$ in the sum-moment upper bound
cannot be decreased for fixed positive $h$. This is moment sharpness in order, not a matching
lower tail estimate at a fixed deviation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 3.8, p. 77, asks for an upper tail bound. The product-law example and Jensen lower bound
on the even moments are additional calculations here. -/
theorem fair_scaling (t h : ℕ) :
    let s (x : Fin t → Bool) := ∑ i, (if x i then (1/2 : ℝ) else -(1/2))
    let p := fun _ : Fin t → Bool ↦ ((2 : ℝ)^t)⁻¹
    avg p (fun x ↦ (s x)^2) = t/4 ∧ ((t : ℝ)/4)^h ≤ avg p (fun x ↦ (s x)^(2*h)) := by
  let S (n : ℕ) (x : Fin n → Bool) := ∑ i, (if x i then (1/2 : ℝ) else -(1/2))
  have unnorm n : (∑ x, (S n x)^2) = 2^n * ((n : ℝ)/4) := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      let e := Fin.consEquiv (fun _ : Fin (n+1) ↦ Bool)
      have head (b : Bool) (x : Fin n → Bool) : S (n+1) (e (b,x)) =
          (if b then (1/2 : ℝ) else -(1/2)) + S n x := by
        simp [S, e, Fin.consEquiv, Fin.sum_univ_succ]
      rw [← e.sum_comp (fun x ↦ (S (n+1) x)^2), Fintype.sum_prod_type, sum_comm]
      calc
        _ = ∑ x, (2*(S n x)^2 + 1/2) := sum_congr rfl fun x _ ↦ by
          rw [Fintype.sum_bool, head, head]; norm_num; ring
        _ = _ := by
          rw [sum_add_distrib, ← mul_sum, ih]; simp [pow_succ]; ring
  intro s p
  have hsq : avg p (fun x ↦ (s x)^2) = t/4 := by
    change (∑ x, ((2 : ℝ)^t)⁻¹ * (S t x)^2) = _; rw [← mul_sum, unnorm]; field_simp
  refine ⟨hsq, ?_⟩; rw [← hsq]
  have hn : ∑ x, p x = 1 := by simp [p]
  simpa only [smul_eq_mul, avg, pow_mul] using (convexOn_pow (𝕜 := ℝ) h).map_sum_le
    (fun x _ ↦ by dsimp [p]; positivity) hn (fun x _ ↦ show 0 ≤ (s x)^2 from sq_nonneg _)

end MathlibExt.Probability.LimitedIndependenceMoments
