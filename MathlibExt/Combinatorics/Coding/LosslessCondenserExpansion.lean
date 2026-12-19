/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lossless condensing and distinct neighbors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.3.3, Definition 6.32 and Proposition 6.33, p. 193; The book equates lossless condensing with expansion of K-sets;
here the optimal flat repair cost and required output capacity are explicit. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion

open Finset

variable {X D Y E : Type*}

/-- **Capped law.** On a finite alphabet, require nonnegative real atom masses summing to one,
each at most $c$. In particular, cap $1/K$ expresses min-entropy at least $\log_2 K$ for $K>0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.3.3, Definition 6.32, p. 193; The source compares to a distribution of prescribed min-entropy;
here a normalized mass vector with atom cap 1/K represents log₂ K bits. -/
def Capped [Fintype Y] (c : ℝ) (q : Y → ℝ) : Prop :=
  (∀ y, 0 ≤ q y ∧ q y ≤ c) ∧ ∑ y, q y = 1

/-- **Statistical distance of finite laws.** For two real mass vectors on a finite type, the sum
over all points of the positive excess `max (p y - q y) 0` of the first over the second.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.3.3, Proposition 6.33, p. 193; The source uses statistical distance to a high-entropy law;
here distance is expressed by summing positive excess masses. -/
noncomputable def tv [Fintype Y] (p q : Y → ℝ) := ∑ y, max (p y - q y) 0

/-- **Empirical output from labeled edges.** With one uniformly sampled label in a nonempty
finite type $E$, the mass at $y$ is its number of incoming labels divided by $|E|$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.3.3, Proof of Proposition 6.33, p. 193; The proof samples a labeled edge leaving a flat source;
here the empirical law counts each edge, including repeated endpoints. -/
noncomputable def empirical [Fintype E] [DecidableEq Y] (f : E → Y) (y : Y) : ℝ :=
  (#{e | f e = y} : ℕ) / (Fintype.card E : ℝ)

private lemma empirical_sum [Fintype E] [Nonempty E] [Fintype Y] [DecidableEq Y] (f : E → Y) :
    ∑ y, empirical f y = 1 := by
  have H : ∑ y, #{e | f e = y} = Fintype.card E := by
    simpa using sum_card_fiberwise_eq_card_filter univ univ f
  simp only [empirical, ← sum_div, ← Nat.cast_sum, H,
    div_self (by positivity : (Fintype.card E : ℝ) ≠ 0)]

private lemma event_le [Fintype Y] (p q : Y → ℝ) (A : Finset Y) :
    ∑ y ∈ A, p y ≤ ∑ y ∈ A, q y + tv p q := by
  have H : ∑ y ∈ A, (p y - q y) ≤ tv p q := calc
    _ ≤ ∑ y ∈ A, max (p y - q y) 0 := sum_le_sum fun _ _ ↦ le_max_left ..
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ le_max_right ..
  rw [sum_sub_distrib] at H; linarith

/-- **Optimal repair of a uniform labeled-edge law.**
Suppose there are $N>0$ equally likely labeled edges and at least $N$ output vertices. Keep one
unit of mass $1/N$ at each reached vertex, placing the remaining units on previously unused
vertices to complete a set $T$ of size $N$. The uniform law on $T$ attains the minimum TV over
all laws capped at $1/N$: this minimum is exactly $1-|\operatorname{image}(f)|/N$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.3.3, Proof of Proposition 6.33, p. 193; The source redirects collisions to distinct endpoints;
here, given room for N endpoints, 1−|image|/N is the attained minimum over capped laws. -/
theorem repair_flat [Fintype E] [Nonempty E] [Fintype Y] [DecidableEq Y] (f : E → Y)
    (hsize : Fintype.card E ≤ Fintype.card Y) :
    let N : ℝ := Fintype.card E
    let U := univ.image f
    let loss := 1 - U.card / N
    (∀ q, Capped (1/N) q → loss ≤ tv (empirical f) q) ∧
      ∃ T : Finset Y, U ⊆ T ∧ T.card = Fintype.card E ∧
        let q := fun y ↦ if y ∈ T then 1/N else 0
        Capped (1/N) q ∧ tv (empirical f) q = loss := by
  intro N U loss
  have hN : 0 < N := by dsimp [N]; positivity
  have hz {y} (hy : y ∉ U) : empirical f y = 0 := by
    have hn e : f e ≠ y := fun he ↦ hy (mem_image.mpr ⟨e, mem_univ _, he⟩)
    simp [empirical, hn]
  have hm {y} (hy : y ∈ U) : 1 / N ≤ empirical f y := by
    obtain ⟨e, _, he⟩ := mem_image.mp hy
    apply div_le_div_of_nonneg_right _ hN.le
    exact_mod_cast card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  have hs : ∑ y ∈ U, empirical f y = 1 :=
    (sum_subset (subset_univ _) fun y _ hy ↦ hz hy).trans (empirical_sum f)
  constructor
  · intro q hq
    have he := event_le (empirical f) q U
    have hh : ∑ y ∈ U, q y ≤ U.card * (1/N) := by
      simpa using sum_le_sum (s := U) (fun y _ ↦ (hq.1 y).2)
    rw [hs] at he; rw [mul_one_div] at hh; dsimp [loss]; linarith
  · obtain ⟨T, hUT, _, hT⟩ := exists_subsuperset_card_eq (subset_univ U)
      (card_image_le.trans_eq (card_univ (α := E))) (by simpa using hsize)
    refine ⟨T, hUT, hT, ?_, ?_⟩
    · constructor
      · intro y; dsimp only; split <;> constructor <;> first | positivity | rfl
      · simp [hT, N, hN.ne']
    · have he y : max (empirical f y - (if y ∈ T then 1/N else 0)) 0 =
          if y ∈ U then empirical f y - 1/N else 0 := by
        by_cases hy : y ∈ U
        · simp only [ite_eq_left hy, ite_eq_left (hUT hy), max_eq_left (sub_nonneg.mpr (hm hy))]
        · simp [hy, hz hy]; split <;> simp [hN.le]
      simp only [tv, he, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_sub_distrib, hs]
      simp [loss, div_eq_mul_inv]

/-- **Relocation of repeated edge labels.**
For a finite labeled endpoint map $f:E\to Y$ and any $|E|$-element output set $T$ containing
its image, there is a bijection $g : E \simeq T$ under which exactly $|\operatorname{image}(f)|$
labels keep their endpoint, so exactly $|E|-|\operatorname{image}(f)|$ labels move.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.3.3, Proof of Proposition 6.33, p. 193; The proof redirects repeated edges;
here a bijection to any N-element superset of the image moves exactly N−|image| labels. -/
theorem relocate [Fintype E] [DecidableEq Y] (f : E → Y) (T : Finset Y)
    (hi : univ.image f ⊆ T) (hT : T.card = Fintype.card E) :
    ∃ g : E ≃ T, #{e | (g e).val = f e} = (univ.image f).card := by
  classical
  let U := univ.image f
  have pre (y : U) : ∃ e, f e = y.val := by
    obtain ⟨e, _, he⟩ := mem_image.mp y.prop; exact ⟨e, he⟩
  let r (y : U) := (pre y).choose
  have hr y : f (r y) = y.val := (pre y).choose_spec
  let B := univ.image r
  have heB : B.card = U.card := by
    rw [card_image_of_injective _ (show Function.Injective r from fun a b h ↦
      Subtype.ext ((hr a).symm.trans ((congrArg f h).trans (hr b)))), card_univ, Fintype.card_coe]
  let k : ↥(Bᶜ : Finset E) ≃ ↥(T \ U) := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, card_compl, heB,
      card_sdiff_of_subset (show U ⊆ T from hi), hT])
  let g (e : E) : T := if h : e ∈ B then ⟨f e, hi (mem_image_of_mem _ (mem_univ _))⟩ else
    ⟨(k ⟨e, mem_compl.mpr h⟩).val, (mem_sdiff.mp (k ⟨e, mem_compl.mpr h⟩).prop).1⟩
  have inside e (h : e ∈ B) : (g e).val = f e := by simp [g, h]
  have outside e (h : e ∉ B) : (g e).val ∉ U := by simpa [g, h] using
    (mem_sdiff.mp (k ⟨e, mem_compl.mpr h⟩).prop).2
  have orig e : f e ∈ U := mem_image_of_mem _ (mem_univ _)
  have inj : Function.Injective g := by
    intro a b hab; have hv := congrArg Subtype.val hab
    by_cases ha : a ∈ B <;> by_cases hb : b ∈ B
    · rw [inside _ ha, inside _ hb] at hv
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha; obtain ⟨j, _, rfl⟩ := mem_image.mp hb
      exact congrArg r (Subtype.ext (by simpa only [hr] using hv))
    · exact (outside b hb (hv ▸ inside a ha ▸ orig a)).elim
    · exact (outside a ha (hv.symm ▸ inside b hb ▸ orig b)).elim
    · simp only [g, dite_eq_right ha, dite_eq_right hb] at hv
      exact congrArg Subtype.val (k.injective (Subtype.ext hv))
  refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inj, by simp [hT]⟩), ?_⟩
  convert heB using 2; ext e; simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun eq ↦ by_contra fun hn ↦ outside e hn (eq ▸ orig e), inside e⟩

/-- **Output capacity is necessary.** If a finite output alphabet supports any normalized law
capped at $1/N$ for $N>0$, its cardinality is at least $N$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.3.3, Proposition 6.33, p. 193; The proof uses KD distinct output positions;
here normalization alone proves that an atom cap of 1/N requires at least N positions. -/
theorem feasible [Fintype Y] {N : ℕ} (hN : 0 < N) {q : Y → ℝ} (hq : Capped (1 / (N : ℝ)) q) :
    N ≤ Fintype.card Y := by
  have H := sum_le_sum (s := univ) (fun y _ ↦ (hq.1 y).2)
  rw [hq.2, sum_const, card_univ, nsmul_eq_mul, mul_one_div] at H
  exact_mod_cast (one_le_div₀ (by exact_mod_cast hN)).mp H

/-- **Output under a general input law.** Select a left vertex with masses $w$, independently
select a uniform seed label in a nonempty finite type $D$, and return its neighbor. The output
weights mix the empirical laws of the rows, retaining parallel edges in each row.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.3.3, Definition 6.32, p. 193; The book applies a condenser with an independent uniform seed;
here a general input law weights the labeled neighbor histograms. -/
noncomputable def output [Fintype X] [Fintype D] [DecidableEq Y] (f : X → D → Y) (w : X → ℝ)
    (y : Y) := ∑ x, w x * empirical (f x) y

private lemma push_flat [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq Y]
    (f : X → D → Y) (S : Finset X) (y : Y) :
    output f (fun x ↦ if x ∈ S then 1/(S.card : ℝ) else 0) y =
      empirical (fun e : S × D ↦ f e.1 e.2) y := by
  have he : #{e : S × D | f e.1 e.2 = y} = ∑ x ∈ S, #{d | f x d = y} := by
    simp only [card_filter, ← univ_product_univ, sum_product]
    exact sum_coe_sort S (fun x ↦ ∑ d : D, if f x d = y then 1 else 0)
  simp only [output, empirical, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter,
    Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, ← mul_sum, ← sum_div, he, Nat.cast_sum]
  simp [div_eq_mul_inv, mul_comm, mul_assoc]

private lemma capped_flat [Fintype X] [DecidableEq X] (S : Finset X) (hs : 0 < S.card) :
    Capped (1 / (S.card : ℝ)) (fun x ↦ if x ∈ S then 1 / (S.card : ℝ) else 0) := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · dsimp only; split <;> constructor <;> first | positivity | rfl
  · simp [(show (S.card : ℝ) ≠ 0 by exact_mod_cast hs.ne')]

private lemma top_set [Fintype X] (g : X → ℝ) (K : ℕ) (hK : K ≤ Fintype.card X) :
    ∃ S : Finset X, S.card = K ∧ ∀ x ∈ S, ∀ y ∉ S, g y ≤ g x := by
  classical
  induction K with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨S, hs, hdom⟩ := ih (by omega)
    have hn : Sᶜ.Nonempty := card_pos.mp (by rw [card_compl, hs]; omega)
    obtain ⟨v, hv, hmax⟩ := exists_max_image Sᶜ g hn
    have hv' := mem_compl.mp hv
    refine ⟨insert v S, by simp [hv', hs], ?_⟩
    intro x hx y hy
    have hy' : y ∉ S := fun h ↦ hy (mem_insert_of_mem h)
    rcases mem_insert.mp hx with rfl | hx
    · exact hmax y (mem_compl.mpr hy')
    · exact hdom _ hx _ hy'

-- For one test statistic only: shift by the smallest of the top K values, then use the cap.
private lemma maximize [Fintype X] [DecidableEq X] {K : ℕ} (hk : 0 < K) (hK : K ≤ Fintype.card X)
    (g w : X → ℝ) (hw : Capped (1 / (K : ℝ)) w) : ∃ S : Finset X, S.card = K ∧
    ∑ x, w x * g x ≤ ∑ x, (if x ∈ S then 1 / (S.card : ℝ) else 0) * g x := by
  obtain ⟨S, hS, hdom⟩ := top_set g K hK
  have hn : 0 < S.card := hS ▸ hk
  obtain ⟨z, hz, hmin⟩ := exists_min_image S g (card_pos.mp hn)
  let v := fun x ↦ if x ∈ S then 1 / (S.card : ℝ) else 0
  have hm x : w x * (g x - g z) ≤ v x * (g x - g z) := by
    by_cases hx : x ∈ S
    · rw [show v x = 1 / (K : ℝ) by simp [v, hx, hS]]
      exact mul_le_mul_of_nonneg_right (hw.1 x).2 (sub_nonneg.mpr (hmin x hx))
    · rw [show v x = 0 by simp [v, hx], zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (hw.1 x).1 (sub_nonpos.mpr (hdom z hz x hx))
  have he := sum_le_sum (s := univ) (fun x _ ↦ hm x)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw.2,
    (show ∑ x, v x = 1 from (capped_flat S hn).2), one_mul] at he
  exact ⟨S, hS, (sub_le_sub_iff_right _).mp he⟩

-- Fill the space left by clipping in proportion to each atom's remaining capacity.
private lemma repair_any [Fintype Y] (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hs : ∑ y, p y = 1)
    {c : ℝ} (hc : 0 ≤ c) (hC : 1 ≤ Fintype.card Y * c) :
    ∃ q, Capped c q ∧ tv p q ≤ ∑ y, max (p y - c) 0 := by
  let l y := min (p y) c
  let L := ∑ y, l y
  let B := Fintype.card Y * c - L
  let a := (1-L)/B
  have hL : L ≤ 1 := (sum_le_sum (fun y _ ↦ min_le_left (p y) c)).trans_eq hs
  have hB : 1-L ≤ B := by dsimp [B]; linarith
  have hB' : 0 ≤ B := by linarith
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hL) hB'
  have ha' : a ≤ 1 := by
    rcases eq_or_lt_of_le hB' with hz | h
    · simp [a, ← hz]
    · exact (div_le_one h).mpr hB
  have hab : a*B = 1-L := by
    by_cases hz : B = 0
    · rw [hz, mul_zero]; linarith
    · exact div_mul_cancel₀ _ hz
  let q y := l y + a*(c-l y)
  have hq y : l y ≤ q y := le_add_of_nonneg_right (mul_nonneg ha (sub_nonneg.mpr (min_le_right ..)))
  refine ⟨q, ⟨fun y ↦ ⟨(le_min (hp y) hc).trans (hq y), ?_⟩, ?_⟩, ?_⟩
  · dsimp [q]; nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr (min_le_right (p y) c))]
  · simp only [q, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    change L + a*B = 1; rw [hab]; ring
  · apply sum_le_sum
    intro y _; by_cases hy : p y ≤ c
    · have hh : p y ≤ q y := by simpa [l, min_eq_left hy] using hq y
      rw [max_eq_right (sub_nonpos.mpr hh), max_eq_right (sub_nonpos.mpr hy)]
    · have hh : c ≤ q y := by simpa only [l, min_eq_right (le_of_not_ge hy)] using hq y
      exact max_le_max_right _ (sub_le_sub_left hh _)

/-- **Lossless condensing is vertex expansion.**
For positive $K\le |X|$, nonempty label alphabet of size $D$, and $|Y|\ge KD$, consider any
labeled neighbor map and real tolerance $\varepsilon$. Every input law capped at $1/K$ has
output within TV $\varepsilon$ of a $1/(KD)$-capped law exactly when every $K$-element left set
has at least $(1-\varepsilon)KD$ distinct neighbors. No graph construction is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.3.3, Proposition 6.33, p. 193.
The source states the equivalence for $\{0,1\}^n \times \{0,1\}^d \to \{0,1\}^m$ with
$K = 2^k \in \mathbb{N}$; here the three alphabets are arbitrary finite types. The source's proof
sends the $KD$ edges from a $K$-set to $KD$ distinct right vertices, which needs $|Y| \ge KD$;
here this is an explicit hypothesis, together with $0 < K \le |X|$. Expansion is tested on sets
of exactly $K$ vertices. -/
-- The hypothesis `|Y| ≥ KD` is needed: without it no `1/(KD)`-capped law exists (see
-- `feasible`), while the expansion side can still hold for large `ε`.
theorem condenser_iff [Fintype X] [Fintype D] [Nonempty D] [Fintype Y] [DecidableEq Y]
    (f : X → D → Y) {K : ℕ} (hk : 0 < K) (hK : K ≤ Fintype.card X)
    (hY : K * Fintype.card D ≤ Fintype.card Y) (ε : ℝ) :
    let N : ℝ := K * (Fintype.card D : ℝ)
    (∀ w, Capped (1 / (K : ℝ)) w → ∃ q, Capped (1/N) q ∧ tv (output f w) q ≤ ε) ↔
      ∀ S : Finset X, S.card = K →
        (1-ε)*N ≤ ((univ.image (fun e : S × D ↦ f e.1 e.2)).card : ℝ) := by
  classical
  intro N
  have hN : 0 < N := by dsimp [N]; positivity
  have hcapY : N ≤ Fintype.card Y := by dsimp [N]; exact_mod_cast hY
  constructor
  · intro HC S hS
    have hn : 0 < S.card := hS ▸ hk
    let : Nonempty S := (card_pos.mp hn).to_subtype
    let v := fun x ↦ if x ∈ S then 1 / (S.card : ℝ) else 0
    obtain ⟨q,hq,he⟩ := HC v (hS ▸ capped_flat S hn)
    have hf := (repair_flat (fun e : S × D ↦ f e.1 e.2) (by simpa [hS] using hY)).1 q
    simp only [Fintype.card_prod, Fintype.card_coe, hS, Nat.cast_mul] at hf
    have eq : output f v = empirical (fun e : S × D ↦ f e.1 e.2) := funext (push_flat f S)
    rw [eq] at he
    have hfrac : 1 - ((univ.image (fun e : S × D ↦ f e.1 e.2)).card : ℝ) / N ≤ ε :=
      (hf hq).trans he
    exact (le_div_iff₀ hN).mp (by linarith)
  · intro HE w hw
    let P := output f w
    have hp y : 0 ≤ P y :=
      sum_nonneg fun x _ ↦ mul_nonneg (hw.1 x).1 (by unfold empirical; positivity)
    have hsum : ∑ y, P y = 1 := by
      dsimp [P, output]; rw [sum_comm]; simp_rw [← mul_sum, empirical_sum, mul_one]; exact hw.2
    obtain ⟨q,hq,ht⟩ := repair_any P hp hsum (by positivity : 0 ≤ 1/N)
      (by rw [mul_one_div, one_le_div₀ hN]; exact hcapY)
    let A := univ.filter fun y ↦ 1/N < P y
    have hA : ∑ y, max (P y - 1/N) 0 = (∑ y ∈ A, P y) - A.card / N := by
      have he y : max (P y - 1/N) 0 = if 1/N < P y then P y - 1/N else 0 := by
        split <;> rename_i hy
        · exact max_eq_left (by linarith)
        · exact max_eq_right (by linarith)
      simp_rw [he, ← sum_filter]; rw [sum_sub_distrib]; simp [A, div_eq_mul_inv]
    let g x := ∑ y ∈ A, empirical (f x) y
    have ev (v : X → ℝ) : ∑ y ∈ A, output f v y = ∑ x, v x * g x := by
      simp only [output, g, mul_sum]; rw [sum_comm]
    obtain ⟨S,hS,hm⟩ := maximize hk hK g w hw
    let v := fun x ↦ if x ∈ S then 1 / (S.card : ℝ) else 0
    change (∑ x, w x * g x) ≤ ∑ x, v x * g x at hm
    rw [← ev, ← ev] at hm
    have hn : 0 < S.card := hS ▸ hk
    let : Nonempty S := (card_pos.mp hn).to_subtype
    obtain ⟨T, _, _, hT, hdist⟩ :=
      (repair_flat (fun e : S × D ↦ f e.1 e.2) (by simpa [hS] using hY)).2
    simp only [Fintype.card_prod, Fintype.card_coe, hS, Nat.cast_mul] at hT hdist
    let Q := fun y ↦ if y ∈ T then 1/N else 0
    have hQ : tv (output f v) Q ≤ ε := by
      rw [show output f v = _ from funext (push_flat f S), hdist]
      have hh := (le_div_iff₀ hN).mpr (HE S hS); linarith
    have hh := event_le (output f v) Q A
    have hcap : ∑ y ∈ A, Q y ≤ A.card / N := by
      have hle y : Q y ≤ 1/N := (hT.1 y).2
      simpa only [sum_const, nsmul_eq_mul, mul_one_div] using sum_le_sum (s := A) fun y _ ↦ hle y
    refine ⟨q,hq,ht.trans ?_⟩; rw [hA]; change (∑ y ∈ A, output f w y) - _ ≤ ε
    linarith

end MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion
