/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.IIDRepeatProbability
public import CSLibExt.Coding.LinearCode

/-!
# Pruning an affine word space by sampled coordinates

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.5, Exercise 17.4(1)–(2), pp. 367–368, asks for ambiguity and isolation bounds in one trial on a low-dimensional code subspace over F_q.
Here arbitrary affine translates and vector-valued symbols are allowed; no repeated-run
list-decoding guarantee is proved. -/

public section

namespace Cslib.CodingTheory.SampledPruning

open Finset Module

/-- **Kernel of sampled coordinate constraints.**
For a field $F$, an $F$-module of coordinate symbols $A$, and a subspace $V$ of length-$N$ words,
retain the directions vanishing on all coordinates of the ordered $t$-sample $J$. Repeated indices
represent repeated constraints and do not require special treatment.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.5, Exercise 17.4(1), p. 367: the hint introduces the homogeneous subspace of directions vanishing on the sampled coordinates.
Here the kernel uses an ordered sample with replacement and module-valued symbols over a field. -/
@[expose] def kernel {F A : Type*} [Field F] [AddCommGroup A] [Module F A] {N t : ℕ}
    (V : Submodule F (Fin N → A)) (J : Fin t → Fin N) : Submodule F (Fin N → A) :=
  V ⊓ LinearMap.ker (LinearMap.pi fun j ↦ LinearMap.proj (R := F) (φ := fun _ : Fin N ↦ A) (J j))

/-- **Membership in the surviving linear space.**
For any length-$N$ linear word space $V$ over a field with module-valued coordinates, a word $u$
lies in the restriction kernel of $J$ exactly when it belongs to $V$ and every sampled entry of
$u$ vanishes.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.5, Exercise 17.4(1), p. 367: the hint defines the homogeneous restrictions on V_w;
here membership in the sampled kernel is proved equivalent to the individual zero constraints on
the original space. -/
theorem mem_kernel {F A : Type*} [Field F] [AddCommGroup A] [Module F A] {N t : ℕ}
    (V : Submodule F (Fin N → A)) (J : Fin t → Fin N) (u : Fin N → A) :
    u ∈ kernel V J ↔ u ∈ V ∧ ∀ j, u (J j) = 0 := by
  simp [kernel, LinearMap.mem_ker, funext_iff]

/-- **Affine candidates agreeing with a received word.**
For a field $F$ and length $N$ over the $F$-module $A$, translate a direction space $V$ by $a$.
Given a word $y$ and $t$ sampled positions $J$, retain the candidates matching $y$ at every one of
them. The resulting set can be empty even when $V$ has positive dimension.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.5, Exercise 17.4(1), p. 367, restricts a linear candidate space by agreement with a received word. Here the parent space can be translated and the matching fiber is allowed to be empty. -/
@[expose] def fiber {F A : Type*} [Field F] [AddCommGroup A] [Module F A] {N t : ℕ}
    (V : Submodule F (Fin N → A)) (a y : Fin N → A) (J : Fin t → Fin N) : Set (Fin N → A) :=
  {x | x - a ∈ V ∧ ∀ j, x (J j) = y (J j)}

/-- **Direction space of a nonempty fiber.**
Let $V$ be a linear space of length-$N$ words over a field with module-valued symbols. In the
translate $a+V$, let $u$ match the received word at all sampled coordinates. A word $v$ belongs to
this same fiber precisely when $v-u$ belongs to $V$ and vanishes on the sample.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.5, Exercise 17.4(1), p. 367, asks about the dimension of the restricted affine set.
Here, after choosing one matching candidate, membership of another is characterized exactly by its
difference lying in the homogeneous kernel. -/
theorem mem_fiber_iff_sub {F A : Type*} [Field F] [AddCommGroup A] [Module F A] {N t : ℕ}
    (V : Submodule F (Fin N → A)) (a y : Fin N → A) (J : Fin t → Fin N) {u : Fin N → A}
    (hu : u ∈ fiber V a y J) (v : Fin N → A) : v ∈ fiber V a y J ↔ v - u ∈ kernel V J := by
  rw [mem_kernel]; change (_ ∧ _) ↔ _
  constructor
  · rintro ⟨hv, he⟩
    exact ⟨by simpa using V.sub_mem hv hu.1, fun j ↦ by simp [he j, hu.2 j]⟩
  · rintro ⟨hv, he⟩
    exact ⟨by simpa using V.add_mem hv hu.1, fun j ↦ (sub_eq_zero.mp (he j)).trans (hu.2 j)⟩

private abbrev cut {F A : Type*} [Field F] [AddCommGroup A] [Module F A] {N : ℕ}
    (V : Submodule F (Fin N → A)) (i : Fin N) :=
  V ⊓ LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : Fin N ↦ A) i)

private lemma kernel_cons {F A : Type*} [Field F] [AddCommGroup A] [Module F A] {N t : ℕ}
    (V : Submodule F (Fin N → A)) (i : Fin N) (J : Fin t → Fin N) :
    kernel V (Fin.cons i J) = kernel (cut V i) J := by
  ext u
  simp [mem_kernel, Fin.forall_fin_succ, and_assoc, LinearMap.mem_ker]

private noncomputable def freq {N : ℕ} (t : ℕ) (P : (Fin t → Fin N) → Prop) : ℝ :=
  open scoped Classical in
  (∑ J, if P J then (1 : ℝ) else 0) / (N : ℝ) ^ t

private lemma freq_le_one {N : ℕ} [NeZero N] (t : ℕ) (P : (Fin t → Fin N) → Prop) :
    freq t P ≤ 1 := by
  classical
  have h : (∑ J, if P J then (1 : ℝ) else 0) ≤ ∑ _ : Fin t → Fin N, (1 : ℝ) :=
    sum_le_sum fun j _ ↦ by split <;> norm_num
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [freq, div_le_one (pow_pos hN _)]
  simpa using h

private lemma freq_succ {N : ℕ} (t : ℕ) (P : (Fin (t + 1) → Fin N) → Prop) :
    freq (t + 1) P = (∑ i, freq t (fun J ↦ P (Fin.cons i J))) / N := by
  unfold freq
  rw [← (Fin.consEquiv (fun _ : Fin (t + 1) ↦ Fin N)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, ← sum_div, div_div, pow_succ]
  rfl

/-- **Probability of a coordinate-sample event.**
Draw $t$ independent uniform indices in a nonempty set of $N$ positions, with replacement. For a
predicate $P$ on the full sample, take its event mass under that product PMF as a real.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.5, Exercise 17.4, algorithm preceding part (1), p. 367: indices are independent and uniform. Here one trial uses the actual product PMF on ordered samples, including repeated positions. -/
noncomputable def sampleProb {N : ℕ} [NeZero N] (t : ℕ) (P : (Fin t → Fin N) → Prop) : ℝ :=
  (((PMF.uniformFintype (Fin N)).iidTuple t).toOuterMeasure {J | P J}).toReal

private lemma sampleProb_eq {N : ℕ} [NeZero N] (t : ℕ) (P : (Fin t → Fin N) → Prop) :
    sampleProb t P = freq t P := by
  classical
  rw [sampleProb, PMF.iidTuple_uniformFintype, PMF.toOuterMeasure_uniformFintype_apply, freq,
    ENNReal.toReal_div, sum_boole]
  simp [Fintype.card_subtype]

private lemma stall_count {F A : Type*} [Field F] [AddCommGroup A] [Module F A] [DecidableEq A]
    {N d : ℕ} (V : Submodule F (Fin N → A)) (hv : V ≠ ⊥)
    (sep : ∀ x ∈ V, x ≠ 0 → d ≤ hammingDist x 0) :
    open scoped Classical in
    ((univ.filter fun i ↦ cut V i = V).card : ℝ) ≤ (N : ℝ) - d := by
  classical
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  have sub : (univ.filter fun i ↦ cut V i = V) ⊆ univ.filter (fun i ↦ x i = 0) := by
    intro i hi
    have hxi : x ∈ cut V i := (mem_filter.mp hi).2.symm ▸ hx
    exact mem_filter.mpr ⟨mem_univ _, hxi.2⟩
  have h := card_filter_add_card_filter_not (s := univ) (fun i ↦ x i ≠ 0)
  simp only [not_not, card_univ, Fintype.card_fin] at h
  have hsep := sep x hx hn
  change d ≤ (univ.filter fun i ↦ x i ≠ 0).card at hsep
  have hs := card_le_card sub
  rw [le_sub_iff_add_le]
  exact_mod_cast (show (univ.filter fun i ↦ cut V i = V).card + d ≤ N by omega)

private noncomputable def survive {F A : Type*} [Field F] [AddCommGroup A] [Module F A] {N : ℕ}
    (V : Submodule F (Fin N → A)) (t : ℕ) := freq t (fun J ↦ kernel V J ≠ ⊥)

private theorem bound {F A : Type*} [Field F] [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    [DecidableEq A] {N d : ℕ} [NeZero N] (hd : d ≤ N) (t k : ℕ) (V : Submodule F (Fin N → A))
    (sep : ∀ x ∈ V, x ≠ 0 → d ≤ hammingDist x 0) (dim : finrank F V + k ≤ t + 1) :
    survive V t ≤ t.choose k * (1 - (d : ℝ) / N) ^ k := by
  classical
  let q := 1 - (d : ℝ) / N
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one hN).mpr (by exact_mod_cast hd))
  induction t generalizing V k with
  | zero =>
    by_cases hv : V = ⊥
    · subst V
      simpa only [survive, freq, kernel, bot_inf_eq, ne_eq, not_true_eq_false, ite_false,
        sum_const_zero, zero_div] using (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq k))
    · have hp : 0 < finrank F V := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hv)
      have hk : k = 0 := by omega
      simpa [hk, survive] using freq_le_one 0 (fun J ↦ kernel V J ≠ ⊥)
  | succ t ih =>
    by_cases hv : V = ⊥
    · subst V
      simpa only [survive, freq, kernel, bot_inf_eq, ne_eq, not_true_eq_false, ite_false,
        sum_const_zero, zero_div] using (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq k))
    cases k with
    | zero => simpa [survive] using freq_le_one (t + 1) (fun J ↦ kernel V J ≠ ⊥)
    | succ k =>
      let a := (t.choose k : ℝ) * q ^ k
      let b := (t.choose (k + 1) : ℝ) * q ^ (k + 1)
      have ha : 0 ≤ a := by dsimp [a]; positivity
      have hb : 0 ≤ b := by dsimp [b]; positivity
      have step (i : Fin N) : survive (cut V i) t ≤ (if cut V i = V then a else 0) + b := by
        by_cases h : cut V i = V
        · rw [h, ite_eq_left rfl]; exact (ih k V sep (by omega)).trans (le_add_of_nonneg_right hb)
        · rw [ite_eq_right h, zero_add]
          have hlt := Submodule.finrank_lt_finrank_of_lt
            (lt_of_le_of_ne (inf_le_left : cut V i ≤ V) h)
          change finrank F (cut V i) < finrank F V at hlt
          exact ih (k + 1) _ (fun x hx ↦ sep x hx.1) (by omega)
      change freq _ _ ≤ _
      rw [freq_succ]
      simp only [kernel_cons]
      change (∑ i, survive (cut V i) t) / (N : ℝ) ≤ _
      rw [div_le_iff₀ hN]
      have H := sum_le_sum (s := univ) fun i _ ↦ step i
      rw [sum_add_distrib] at H
      have eq : (∑ i, if cut V i = V then a else 0) =
          (univ.filter fun i ↦ cut V i = V).card * a := by
        rw [← sum_filter]; simp
      rw [eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at H
      have hh := mul_le_mul_of_nonneg_right (stall_count V hv sep) ha
      have Hq : q * (N : ℝ) = N - d := by dsimp [q]; field_simp
      change _ ≤ ((t + 1).choose (k + 1) : ℝ) * q ^ (k + 1) * N
      rw [Nat.choose_succ_succ, Nat.cast_add]
      calc _ ≤ ((N : ℝ) - d) * a + N * b := H.trans (by linarith)
           _ = _ := by rw [← Hq]; dsimp [a, b]; rw [pow_succ]; ring

/-- **Positive-dimensional kernel after uniform samples.**
Let $N>0$. Take an $F$-linear space $V$ of length-$N$ words with symbols in a finite-dimensional
$F$-module $A$. Distinct words of $V$ differ at $d$ or more positions, with $0\le d\le N$. Given
$0\le s\le t$ and $\dim V\le s$, draw $t$ independent uniform positions with replacement. The
probability that a nonzero direction survives is at most $\binom{t}{k}(1-d/N)^k$, where
$k=\max\{t-s,0\}+1$. Natural subtraction clips at zero but is exact because $s\le t$. The estimate
does not use the field size, and a symbol may itself be a vector.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.5, Exercise 17.4(1), p. 367, asks for binom(r,r−s+1)(1−δ)^(r−s+1).
Here δ=d/N and r=t≥s; the same bound is proved for a surviving nonzero kernel in a general linear
word space with finite-dimensional symbols, independently of field size. -/
theorem kernel_probability_le {F A : Type*} [Field F] [AddCommGroup A] [Module F A]
    [FiniteDimensional F A] [DecidableEq A] {N d s t : ℕ} [NeZero N] (hd : d ≤ N)
    (V : Submodule F (Fin N → A)) (hV : finrank F V ≤ s) (ht : s ≤ t)
    (dist : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → d ≤ hammingDist u v) :
    let k := t - s + 1
    sampleProb t (fun J ↦ 0 < finrank F (kernel V J)) ≤ t.choose k * (1 - (d : ℝ) / N) ^ k := by
  intro k
  rw [sampleProb_eq]
  simp only [Nat.pos_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero]
  exact bound hd t k V (fun u hu h ↦ dist u hu 0 V.zero_mem h) (by dsimp [k]; omega)

/-- **Zero kernel leaves at most one affine candidate.**
Fix a word space $V$ over a field, a translate $a$, a received word $y$, and any sample $J$ of $t$
positions out of $N$. If $V$ has no nonzero direction vanishing on $J$, the matching fiber inside
$a+V$ is empty or equals a singleton. Consistency with $y$ is not assumed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.5, Exercise 17.4(1)–(2), pp. 367–368, uses uniqueness after restriction.
Here a zero kernel gives an empty or singleton affine fiber, not recovery without evidence that
the constraints are consistent. -/
theorem fiber_empty_or_singleton {F A : Type*} [Field F] [AddCommGroup A] [Module F A] {N t : ℕ}
    (V : Submodule F (Fin N → A)) (a y : Fin N → A) (J : Fin t → Fin N) (h : kernel V J = ⊥) :
    fiber V a y J = ∅ ∨ ∃ c, fiber V a y J = {c} := by
  rcases Set.eq_empty_or_nonempty (fiber V a y J) with he | ⟨u, hu⟩
  · exact Or.inl he
  · refine Or.inr ⟨u, Set.ext fun v ↦ ?_⟩
    rw [mem_fiber_iff_sub V a y J hu, h, Submodule.mem_bot, sub_eq_zero, Set.mem_singleton_iff]

/-- **Probability of multiple affine candidates.**
For a translate $a+V$ of a linear word space of dimension at most $s$ over a field with
finite-dimensional coordinate symbols, suppose distinct words of $V$ have distance at least $d\le
N$, with $N>0$ and $0\le s\le t$. Against any received word $y$, the probability that two distinct
candidates match all $t$ uniform independent coordinates is at most $\binom{t}{k}(1-d/N)^k$, with
$k=\max\{t-s,0\}+1$ and exact natural subtraction. Empty fibers are not bad events.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.5, Exercise 17.4(1), p. 367, asks for a positive-dimension probability.
Here multiple candidates in a translate imply a surviving direction, giving the same bound with
k=t−s+1 for s≤t; empty fibers are not counted. -/
theorem multiple_probability_le {F A : Type*} [Field F] [AddCommGroup A] [Module F A]
    [FiniteDimensional F A] [DecidableEq A] {N d s t : ℕ} [NeZero N] (hd : d ≤ N)
    (V : Submodule F (Fin N → A)) (hV : finrank F V ≤ s) (ht : s ≤ t)
    (dist : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → d ≤ hammingDist u v) (a y : Fin N → A) :
    let k := t - s + 1
    sampleProb t (fun J ↦ ¬ (fiber V a y J).Subsingleton) ≤ t.choose k * (1 - (d : ℝ) / N) ^ k := by
  intro k
  apply le_trans _ (kernel_probability_le hd V hV ht dist)
  simp only [sampleProb_eq, freq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun J _ ↦ ?_
  by_cases h : 0 < finrank F (kernel V J)
  · simp [h]; split <;> norm_num
  · have hz : kernel V J = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    rcases fiber_empty_or_singleton V a y J hz with he | ⟨c, he⟩ <;> simp [he, h]

private lemma prob_split {N t : ℕ} [NeZero N] (P K Z : (Fin t → Fin N) → Prop)
    (hz : ∀ J, P J → ¬ K J → Z J) : sampleProb t P ≤ sampleProb t Z + sampleProb t K := by
  simp only [sampleProb_eq, freq, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_add_distrib]
  refine sum_le_sum fun J _ ↦ ?_
  by_cases hp : P J <;> by_cases hk : K J <;> by_cases hh : Z J <;> simp_all

/-- **Chance that a fixed word matches every draw.**
For two length-$N$ words $c,y$ over any alphabet with decidable equality, where $N>0$, sampling
$t$ independent uniform coordinates gives agreement at all draws with probability
$(1-\Delta(c,y)/N)^t$. Here $\Delta$ counts positions, not scalar components inside symbols.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.5, Exercise 17.4(2), p. 368, uses the agreement probability of a nearby candidate. Here the exact probability (1−Δ(c,y)/N)^t is proved for any two words and uniform independent coordinate draws. -/
theorem prob_agree {A : Type*} [DecidableEq A] {N : ℕ} [NeZero N] (c y : Fin N → A) (t : ℕ) :
    sampleProb t (fun J ↦ ∀ j, c (J j) = y (J j)) = (1 - (hammingDist c y : ℝ) / N) ^ t := by
  classical
  let g (i : Fin N) : ℝ := if c i = y i then 1 else 0
  have term (J : Fin t → Fin N) : (if ∀ j, c (J j) = y (J j) then (1 : ℝ) else 0) =
      ∏ j, g (J j) := by
    by_cases h : ∀ j, c (J j) = y (J j)
    · simp [h, g]
    · push Not at h
      obtain ⟨j, hj⟩ := h
      rw [ite_eq_right (fun hh ↦ hj (hh j)), prod_eq_zero (mem_univ j) (by simp [g, hj])]
  trans (∑ J : Fin t → Fin N, ∏ j, g (J j)) / (N : ℝ) ^ t
  · rw [sampleProb_eq, freq]
    congr 1; refine sum_congr rfl fun J _ ↦ ?_
    by_cases hh : ∀ j, c (J j) = y (J j) <;> simpa only [hh, ite_true, ite_false] using term J
  rw [← Fintype.sum_pow, ← div_pow]
  congr 1
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hc := card_filter_add_card_filter_not (s := univ) (fun i ↦ c i = y i)
  change _ + hammingDist c y = _ at hc
  rw [card_univ, Fintype.card_fin] at hc
  dsimp [g]; rw [sum_boole]
  field_simp
  rw [eq_sub_iff_add_eq]
  exact_mod_cast (by omega : (univ.filter fun i ↦ c i = y i).card + hammingDist c y = N)

/-- **Isolation probability for a specified affine candidate.**
Take $V$ of dimension at most $s$ in a length-$N$ word space over a field with finite-dimensional
symbols, where $N>0$, $0\le s\le t$, and the distance between distinct members is at least $d\le
N$. For $c$ in the translate $a+V$, the chance that $t$ iid uniform checks against $y$ leave
exactly $c$ is at least its all-draw agreement probability minus $\binom{t}{k}(1-d/N)^k$, with
$k=\max\{t-s,0\}+1$ (no truncation under $s\le t$). This is a lower bound even when its value is
negative.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.5, Exercise 17.4(2), eq. (17.20), p. 368, asks for isolation of a word within (δ−ε)N of the target.
Here a single candidate in any translate has its exact agreement probability minus the part-(1)
binomial bound, rather than the coarser expression in (17.20); no runtime or whole-list claim. -/
theorem isolate_probability_ge {F A : Type*} [Field F] [AddCommGroup A] [Module F A]
    [FiniteDimensional F A] [DecidableEq A] {N d s t : ℕ} [NeZero N] (hd : d ≤ N)
    (V : Submodule F (Fin N → A)) (hV : finrank F V ≤ s) (ht : s ≤ t)
    (dist : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → d ≤ hammingDist u v)
    (a y c : Fin N → A) (hc : c - a ∈ V) :
    let k := t - s + 1
    (1 - (hammingDist c y : ℝ) / N) ^ t - t.choose k * (1 - (d : ℝ) / N) ^ k ≤
      sampleProb t (fun J ↦ fiber V a y J = {c}) := by
  intro k
  have hk := kernel_probability_le hd V hV ht dist
  have h := prob_split (N := N) (t := t) (fun J ↦ ∀ j, c (J j) = y (J j))
    (fun J ↦ 0 < finrank F (kernel V J)) (fun J ↦ fiber V a y J = {c}) (by
      intro J hmatch hz
      have he : kernel V J = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have hf : c ∈ fiber V a y J := ⟨hc, hmatch⟩
      ext u
      rw [mem_fiber_iff_sub V a y J hf, he, Submodule.mem_bot, sub_eq_zero, Set.mem_singleton_iff])
  rw [prob_agree] at h
  linarith

end Cslib.CodingTheory.SampledPruning
