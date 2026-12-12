/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomBernoulliMatrices.Averaging.Defs
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Computability.Reduce
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Sym.Card

/-!
# The lattice sets `𝒜(n, δ, ν, T)`

Section 5 of the paper: the product set `𝒜(n, δ, ν, T) ⊆ ℤⁿ` that contains, after a
permutation from a family of `Cⁿ` permutations, every integer approximation of
`(√n / 𝒯) x` for incompressible `x` with threshold `𝒯 ∈ [T/2, T]` (Lemma 5.3 and
Corollary 5.4), and its admissibility (Lemma 5.5). Coordinates are `0`-based: coordinate `i`
of the paper's `1`-based index `k = i + 1`.

## References

* K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191 (2020),
  arXiv:1812.09016.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomBernoulliMatrices

open Finset

/-- The radius of the `k`-th coordinate set (`1`-based `k`) of `𝒜(n, δ, ν, T)`: for
`2 ≤ k ≤ δ n` the dyadic level is `j = ⌊log₂ (δ n / k)⌋ + 1`, so
`2^(-j) δ n < k ≤ 2^(-j+1) δ n`. -/
noncomputable def latticeRadius (n : ℕ) (δ T : ℝ) (k : ℕ) : ℤ :=
  if k = 1 then ⌈2 * Real.sqrt n / T⌉ + 1
  else if (k : ℝ) ≤ δ * n then
    ⌈(2 : ℝ) ^ ((((Nat.log 2 ⌊δ * n / k⌋₊ + 1 : ℕ) : ℝ) + 3) / 2) / (Real.sqrt δ * T)⌉ + 1
  else ⌈Real.sqrt 8 / (Real.sqrt δ * T)⌉ + 1

/-- The coordinate sets of `𝒜(n, δ, ν, T)`. The first `δ n` coordinates avoid
`[1 - ⌊ν/T⌋, ⌊ν/T⌋ - 1]`. -/
noncomputable def latticeBox (n : ℕ) (δ ν T : ℝ) (i : Fin n) : Finset ℤ :=
  if ((i : ℕ) + 1 : ℝ) ≤ δ * n then
    {z ∈ Icc (-latticeRadius n δ T (i + 1)) (latticeRadius n δ T (i + 1)) | ⌊ν / T⌋ ≤ |z|}
  else Icc (-latticeRadius n δ T (i + 1)) (latticeRadius n δ T (i + 1))

/-! ### A family of permutations sorting a vector at prescribed cut points -/

/-- Stars and bars: a finite set of functions `Fin n → ℕ` with sums at most `n` has at most
`4 ^ n` elements. -/
private theorem card_le_four_pow_of_sum_le {n : ℕ} (F : Finset (Fin n → ℕ))
    (hF : ∀ g ∈ F, ∑ c, g c ≤ n) : F.card ≤ 4 ^ n := by
  classical
  let code : (Fin n → ℕ) → Sym (Option (Fin n)) n := fun g =>
    if h : ∑ c, g c ≤ n then
      Sym.mk ((∑ c, Multiset.replicate (g c) (some c)) + Multiset.replicate (n - ∑ c, g c) none)
        (by simp only [Multiset.card_add, Multiset.card_sum, Multiset.card_replicate]; omega)
    else Sym.replicate n none
  have hcount : ∀ g, ∑ c, g c ≤ n → ∀ c,
      Multiset.count (some c) (code g : Multiset (Option (Fin n))) = g c := by
    intro g hg c
    simp only [code, hg, ↓reduceDIte, Sym.coe_mk]
    simp [Multiset.count_sum', Multiset.count_replicate]
  have hinj : Set.InjOn code F := by
    intro g hg g' hg' h
    funext c
    rw [← hcount g (hF g hg) c, ← hcount g' (hF g' hg') c, h]
  calc F.card = (F.image code).card := (card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Sym (Option (Fin n)) n) := card_le_univ _
    _ = (2 * n).choose n := by
        rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin]; congr 1; omega
    _ ≤ 2 ^ (2 * n) := Nat.choose_le_two_pow _ _
    _ = 4 ^ n := by rw [pow_mul]; norm_num

/-- Given cut points `s j` (`j < J`) of total size at most `n`, there are at most `4 ^ n`
permutations such that every `w : Fin n → ℝ` is sorted by one of them across every cut: the
first `s j` positions carry values at least as large as all later positions. -/
private theorem exists_perm_family_sorted (n J : ℕ) (s : ℕ → ℕ)
    (hs : ∑ j ∈ range J, s j ≤ n) :
    ∃ perms : Finset (Equiv.Perm (Fin n)), perms.card ≤ 4 ^ n ∧
      ∀ w : Fin n → ℝ, ∃ σ ∈ perms, ∀ j < J, ∀ ℓ i : Fin n, (ℓ : ℕ) < s j → s j ≤ i →
        w (σ i) ≤ w (σ ℓ) := by
  classical
  -- `b i` is the number of cuts that position `i` lies before.
  let b : Fin n → ℕ := fun i => ((range J).filter fun j => (i : ℕ) < s j).card
  have hanti : ∀ i i' : Fin n, i ≤ i' → b i' ≤ b i := by
    intro i i' h
    apply card_le_card
    intro j hj
    simp only [mem_filter] at hj ⊢
    exact ⟨hj.1, lt_of_le_of_lt (Fin.le_def.1 h) hj.2⟩
  have hstrict : ∀ j < J, ∀ ℓ i : Fin n, (ℓ : ℕ) < s j → s j ≤ i → b i < b ℓ := by
    intro j hj ℓ i hℓ hi
    have hle : ℓ ≤ i := Fin.le_def.2 (by omega)
    have hsub : ((range J).filter fun j => (i : ℕ) < s j) ⊆
        ((range J).filter fun j => (ℓ : ℕ) < s j) := by
      intro j' hj'
      simp only [mem_filter] at hj' ⊢
      exact ⟨hj'.1, lt_of_le_of_lt (Fin.le_def.1 hle) hj'.2⟩
    apply card_lt_card
    refine (ssubset_iff_of_subset hsub).2 ⟨j, mem_filter.2 ⟨mem_range.2 hj, hℓ⟩, ?_⟩
    simp only [mem_filter, not_and, not_lt]
    exact fun _ => hi
  let canon : (Fin n → ℕ) → Equiv.Perm (Fin n) := fun g =>
    if h : ∃ σ : Equiv.Perm (Fin n), ∀ i, g (σ i) = b i then h.choose else 1
  let codes : Finset (Fin n → ℕ) := univ.image fun π : Equiv.Perm (Fin n) => b ∘ π.symm
  refine ⟨codes.image canon, ?_, ?_⟩
  · refine card_image_le.trans (card_le_four_pow_of_sum_le codes ?_)
    intro g hg
    obtain ⟨π, -, rfl⟩ := mem_image.1 hg
    calc ∑ c, (b ∘ π.symm) c = ∑ i, b i := Equiv.sum_comp π.symm b
      _ = ∑ j ∈ range J, ((univ : Finset (Fin n)).filter fun i : Fin n => (i : ℕ) < s j).card := by
          simp only [b, card_filter]
          exact sum_comm
      _ ≤ ∑ j ∈ range J, s j := by
          refine sum_le_sum fun j _ => ?_
          refine (card_le_card_of_injOn (fun i : Fin n => (i : ℕ)) (t := range (s j)) ?_
            (fun a _ a' _ h => Fin.ext h)).trans (card_range _).le
          intro i hi
          simpa using hi
      _ ≤ n := hs
  · intro w
    let π := Tuple.sort fun c => -w c
    have hπ : ∀ a a' : Fin n, a ≤ a' → w (π a') ≤ w (π a) := by
      intro a a' h
      have := Tuple.monotone_sort (fun c => -w c) h
      simp only [Function.comp_apply] at this
      linarith
    have hex : ∃ σ : Equiv.Perm (Fin n), ∀ i, (b ∘ π.symm) (σ i) = b i :=
      ⟨π, fun i => by simp⟩
    refine ⟨canon (b ∘ π.symm), mem_image_of_mem _ (mem_image_of_mem _ (mem_univ π)), ?_⟩
    have hσ : ∀ i, b (π.symm (canon (b ∘ π.symm) i)) = b i := by
      intro i
      have := hex.choose_spec i
      simp only [canon, hex, ↓reduceDIte]
      simpa using this
    intro j hj ℓ i hℓ hi
    have hlt : π.symm (canon (b ∘ π.symm) ℓ) < π.symm (canon (b ∘ π.symm) i) := by
      by_contra h
      have h1 := hanti _ _ (not_lt.1 h)
      rw [hσ, hσ] at h1
      exact absurd (hstrict j hj ℓ i hℓ hi) (not_lt.2 h1)
    simpa using hπ _ _ hlt.le

/-! ### Coordinate bounds for incompressible vectors -/

/-- If `x` is incompressible and the coordinate `c` dominates every coordinate outside a set
`S` of at most `δ n` coordinates, then `|x c| > ν / √n`. -/
private theorem lt_abs_of_mem_incomp {n : ℕ} {δ ν : ℝ} (hν : 0 ≤ ν)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Incomp n δ ν) (S : Finset (Fin n))
    (hS : (S.card : ℝ) ≤ δ * n) (c : Fin n) (hc : ∀ c' ∉ S, |x c'| ≤ |x c|) :
    ν / Real.sqrt n < |x c| := by
  classical
  by_contra h
  replace h := not_lt.1 h
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos c
  apply hx.2
  refine ⟨hx.1, WithLp.toLp 2 (fun c' => if c' ∈ S then x c' else 0), ?_, ?_⟩
  · refine le_trans ?_ hS
    have hsub : {i | (WithLp.toLp 2 (fun c' => if c' ∈ S then x c' else 0) :
        EuclideanSpace ℝ (Fin n)) i ≠ 0} ⊆ (S : Set (Fin n)) := by
      intro i hi
      by_contra his
      have his' : i ∉ S := by simpa using his
      exact hi (by simp [his'])
    calc (({i | (WithLp.toLp 2 (fun c' => if c' ∈ S then x c' else 0) :
          EuclideanSpace ℝ (Fin n)) i ≠ 0}.ncard : ℕ) : ℝ)
        ≤ ((S : Set (Fin n)).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hsub (S.finite_toSet)
      _ = S.card := by rw [Set.ncard_coe_finset]
  · rw [EuclideanSpace.norm_eq]
    have hterm : ∀ i, ‖(x - WithLp.toLp 2 (fun c' => if c' ∈ S then x c' else 0) :
        EuclideanSpace ℝ (Fin n)).ofLp i‖ ^ 2 ≤ (ν / Real.sqrt n) ^ 2 := by
      intro i
      by_cases hi : i ∈ S
      · simp only [PiLp.sub_apply, hi, ↓reduceIte, sub_self, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
      · simp only [WithLp.ofLp_sub, Pi.sub_apply, hi, ↓reduceIte, sub_zero, Real.norm_eq_abs,
          sq_abs]
        have h1 : |x i| ≤ ν / Real.sqrt n := (hc i hi).trans h
        have h2 : 0 ≤ |x i| := abs_nonneg _
        rw [← sq_abs]
        exact pow_le_pow_left₀ h2 h1 2
    calc Real.sqrt (∑ i, ‖(x - WithLp.toLp 2 (fun c' => if c' ∈ S then x c' else 0) :
          EuclideanSpace ℝ (Fin n)).ofLp i‖ ^ 2)
        ≤ Real.sqrt (∑ _i : Fin n, (ν / Real.sqrt n) ^ 2) :=
          Real.sqrt_le_sqrt (sum_le_sum fun i _ => hterm i)
      _ = ν := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
            Real.sq_sqrt hn.le, mul_div_cancel₀ _ hn.ne', Real.sqrt_sq hν]

/-- A unit vector cannot have `S.card` coordinates of absolute value at least `|x c|` unless
`x c ^ 2 * S.card ≤ 1`. -/
private theorem sq_mul_card_le {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (S : Finset (Fin n)) (c : Fin n) (hc : ∀ c' ∈ S, |x c| ≤ |x c'|) :
    x c ^ 2 * S.card ≤ 1 := by
  have hnorm : ∑ i, x i ^ 2 = 1 := by
    have := congrArg (· ^ 2) hx
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, one_pow] at this
    rwa [Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)] at this
  calc x c ^ 2 * S.card = ∑ _c' ∈ S, x c ^ 2 := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ c' ∈ S, x c' ^ 2 := by
        refine sum_le_sum fun c' hc' => ?_
        rw [← sq_abs, ← sq_abs (x c')]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc c' hc') 2
    _ ≤ ∑ c', x c' ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => sq_nonneg _)
    _ = 1 := hnorm

/-- The scaling estimate behind the upper bounds of Lemma 5.3: from `x ^ 2 * s ≤ 1` and
`s ≥ δ n / q` one gets `(√n / τ) |x| ≤ √(4 q) / (√δ T)` for `τ ≥ T / 2`. -/
private theorem sqrt_div_mul_le {n δ T τ X s q : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hT : 0 < T)
    (hτ : T / 2 ≤ τ) (hX : 0 ≤ X) (hXs : X ^ 2 * s ≤ 1) (hq : 0 < q)
    (hsq : δ * n / q ≤ s) : Real.sqrt n / τ * X ≤ Real.sqrt (4 * q) / (Real.sqrt δ * T) := by
  have hτ0 : 0 < τ := by linarith
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow, div_pow,
    div_pow, mul_pow, Real.sq_sqrt hn.le, Real.sq_sqrt (by positivity), Real.sq_sqrt hδ.le]
  have hX2 : X ^ 2 ≤ q / (δ * n) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : δ * n ≤ s * q := by rwa [div_le_iff₀ hq] at hsq
    nlinarith [sq_nonneg X]
  have hτ2 : T ^ 2 / 4 ≤ τ ^ 2 := by nlinarith
  calc n / τ ^ 2 * X ^ 2 ≤ n / τ ^ 2 * (q / (δ * n)) := by gcongr
    _ = q / (δ * τ ^ 2) := by field_simp
    _ ≤ q / (δ * (T ^ 2 / 4)) := by gcongr
    _ = 4 * q / (δ * T ^ 2) := by field_simp

/-- `2 ^ ((j + 3) / 2) = √(4 ⬝ 2 ^ (j + 1))`. -/
private theorem two_rpow_eq_sqrt (j : ℕ) :
    (2 : ℝ) ^ (((j : ℝ) + 3) / 2) = Real.sqrt (4 * 2 ^ (j + 1)) := by
  have h : (4 : ℝ) * 2 ^ (j + 1) = 2 ^ ((j : ℝ) + 3) := by
    rw [show (j : ℝ) + 3 = ((j + 3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    ring
  rw [h, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- `⌊z⌋₊ ≥ z / 2` for `z ≥ 1`. -/
private theorem half_le_floor {z : ℝ} (hz : 1 ≤ z) : z / 2 ≤ (⌊z⌋₊ : ℝ) := by
  have h1 : (1 : ℝ) ≤ ⌊z⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hz)
  have h2 := Nat.lt_floor_add_one z
  linarith

/-- The dyadic level `j = ⌊log₂ ⌊δ n / k⌋⌋ + 1` of `latticeRadius` satisfies
`δ n / k < 2 ^ j ≤ 2 δ n / k` for `1 ≤ k ≤ δ n`. -/
private theorem two_pow_level_bounds {n k : ℕ} {δ : ℝ} (hk1 : 1 ≤ k) (hk : (k : ℝ) ≤ δ * n) :
    (2 : ℝ) ^ (Nat.log 2 ⌊δ * n / k⌋₊ + 1) ≤ 2 * (δ * n / k) ∧
      δ * n / k < 2 ^ (Nat.log 2 ⌊δ * n / k⌋₊ + 1) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hm1 : 1 ≤ δ * n / k := by rw [le_div_iff₀ hkpos]; linarith
  have hm0 : ⌊δ * n / k⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊δ * n / k⌋₊ := Nat.le_floor (by exact_mod_cast hm1)
    omega
  have hm_le : (⌊δ * n / k⌋₊ : ℝ) ≤ δ * n / k := Nat.floor_le (by linarith)
  have hm_lt : δ * n / k < ⌊δ * n / k⌋₊ + 1 := Nat.lt_floor_add_one _
  constructor
  · have h1 : 2 ^ Nat.log 2 ⌊δ * n / k⌋₊ ≤ ⌊δ * n / k⌋₊ := Nat.pow_log_le_self 2 hm0
    have h2 : 2 ^ (Nat.log 2 ⌊δ * n / k⌋₊ + 1) ≤ 2 * ⌊δ * n / k⌋₊ := by rw [pow_succ]; omega
    have h3 : (2 : ℝ) ^ (Nat.log 2 ⌊δ * n / k⌋₊ + 1) ≤ 2 * ⌊δ * n / k⌋₊ := by exact_mod_cast h2
    linarith
  · have h1 : ⌊δ * n / k⌋₊ < 2 ^ (Nat.log 2 ⌊δ * n / k⌋₊ + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : ⌊δ * n / k⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊δ * n / k⌋₊ + 1) := h1
    have h3 : (⌊δ * n / k⌋₊ : ℝ) + 1 ≤ 2 ^ (Nat.log 2 ⌊δ * n / k⌋₊ + 1) := by exact_mod_cast h2
    linarith

/-- **Lemma 5.3 and Corollary 5.4 of the paper.** For `n ≥ 2` and `δ ∈ [1/n, 1/2]` there is a
family of at most `Cⁿ` permutations of `Fin n` with the following property: whenever
`x ∈ Incomp_n(δ, ν)`, `ν / T ≥ 2`, `τ ∈ [T/2, T]` and the integer vector `y` is within
sup-distance `1` of `(√n / τ) x`, some permutation of the family moves `y` into
`latticeBox n δ ν T`. The family consists of permutations sorting vectors by absolute value
across the cuts `⌊2⁻ʲ δ n⌋`; it depends on `δ`, which is all the proof of Theorem A needs. -/
theorem exists_perm_family_mem_latticeBox :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ δ : ℝ, 1 / n ≤ δ → δ ≤ 1 / 2 →
      ∃ perms : Finset (Equiv.Perm (Fin n)), (perms.card : ℝ) ≤ C ^ n ∧
        ∀ (ν T τ : ℝ), 0 < ν → ν ≤ 1 → 0 < T → 2 ≤ ν / T → T / 2 ≤ τ → τ ≤ T →
          ∀ x ∈ Incomp n δ ν, ∀ y : Fin n → ℤ,
            (∀ i, |Real.sqrt n / τ * x i - y i| ≤ 1) →
            ∃ σ ∈ perms, ∀ i, y (σ i) ∈ latticeBox n δ ν T i := by
  refine ⟨4, by norm_num, fun n hn δ hδn hδ => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδn
  have hδn1 : 1 ≤ δ * n := by rw [div_le_iff₀ hn0] at hδn; linarith
  -- the cut points `s j = ⌊2⁻ʲ δ n⌋`
  set s : ℕ → ℕ := fun j => ⌊δ * n / 2 ^ j⌋₊ with hs_def
  have hs_le : ∀ j, (s j : ℝ) ≤ δ * n / 2 ^ j := fun j => Nat.floor_le (by positivity)
  have hs_lt : ∀ j, s j < n := by
    intro j
    have : (s j : ℝ) < n :=
      calc (s j : ℝ) ≤ δ * n / 2 ^ j := hs_le j
        _ ≤ δ * n := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
        _ < n := by nlinarith
    exact_mod_cast this
  have hsum : ∑ j ∈ range (n + 1), s j ≤ n := by
    have : (∑ j ∈ range (n + 1), (s j : ℝ)) ≤ n :=
      calc (∑ j ∈ range (n + 1), (s j : ℝ)) ≤ ∑ j ∈ range (n + 1), δ * n * (1 / 2) ^ j :=
            sum_le_sum fun j _ => by rw [one_div_pow, mul_one_div]; exact hs_le j
        _ = δ * n * ∑ j ∈ range (n + 1), (1 / 2 : ℝ) ^ j := by rw [mul_sum]
        _ ≤ δ * n * 2 := by gcongr; exact sum_geometric_two_le _
        _ ≤ n := by nlinarith
    exact_mod_cast this
  obtain ⟨perms, hcard, hperm⟩ := exists_perm_family_sorted n (n + 1) s hsum
  refine ⟨perms, by exact_mod_cast hcard, ?_⟩
  intro ν T τ hν0 hν1 hT0 hνT hτ1 hτ2 x hx y hy
  obtain ⟨σ, hσ, hsort⟩ := hperm fun c => |x c|
  refine ⟨σ, hσ, fun i => ?_⟩
  have hτ0 : 0 < τ := by linarith
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hx1 : ∀ c, |x c| ≤ 1 := by
    intro c
    have := sq_mul_card_le hx.1 {c} c (by simp)
    rw [card_singleton, Nat.cast_one, mul_one] at this
    exact (sq_le_one_iff_abs_le_one _).1 this
  -- bounds on `y` from bounds on `x`
  have hyup : |(y (σ i) : ℝ)| ≤ Real.sqrt n / τ * |x (σ i)| + 1 := by
    have h1 := hy (σ i)
    have h2 := abs_sub_abs_le_abs_sub (y (σ i) : ℝ) (Real.sqrt n / τ * x (σ i))
    rw [abs_sub_comm, abs_mul, abs_of_pos (div_pos hsqrt hτ0)] at h2
    linarith
  have hylo : Real.sqrt n / τ * |x (σ i)| - 1 ≤ |(y (σ i) : ℝ)| := by
    have h1 := hy (σ i)
    have h2 := abs_sub_abs_le_abs_sub (Real.sqrt n / τ * x (σ i)) (y (σ i) : ℝ)
    rw [abs_mul, abs_of_pos (div_pos hsqrt hτ0)] at h2
    linarith
  -- the upper bound coming from the `j`-th cut
  have hcut : ∀ j ≤ n, 1 ≤ δ * n / 2 ^ j → s j ≤ (i : ℕ) →
      Real.sqrt n / τ * |x (σ i)| ≤ Real.sqrt (4 * 2 ^ (j + 1)) / (Real.sqrt δ * T) := by
    intro j hj hsj hji
    have hsj' : δ * n / 2 ^ j / 2 ≤ (s j : ℝ) := half_le_floor hsj
    have hsq : x (σ i) ^ 2 * (s j : ℝ) ≤ 1 := by
      have := sq_mul_card_le hx.1 ((Iio (⟨s j, hs_lt j⟩ : Fin n)).map σ.toEmbedding) (σ i) ?_
      · simpa [Fin.card_Iio] using this
      intro c' hc'
      obtain ⟨ℓ, hℓ, rfl⟩ := mem_map.1 hc'
      exact hsort j (by omega) ℓ i (by simpa [Fin.lt_def] using hℓ) hji
    refine sqrt_div_mul_le hn0 hδ0 hT0 hτ1 (abs_nonneg _) (by rwa [sq_abs]) (by positivity) ?_
    rw [pow_succ, ← div_div]
    exact hsj'
  have hceil : ∀ r : ℝ, |(y (σ i) : ℝ)| ≤ r + 1 → |y (σ i)| ≤ ⌈r⌉ + 1 := by
    intro r hr
    have h1 : ((|y (σ i)| - 1 : ℤ) : ℝ) ≤ ((⌈r⌉ : ℤ) : ℝ) := by
      push_cast
      linarith [Int.le_ceil r]
    have := Int.cast_le.1 h1
    linarith
  have hi0 : ∀ i' : Fin n, ((i' : ℕ) + 1 : ℝ) ≤ δ * n ↔ (i' : ℕ) < s 0 := by
    intro i'
    simp only [s, pow_zero, div_one]
    rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff (by positivity)]
    push_cast
    rfl
  unfold latticeBox
  split_ifs with hsmall
  · -- a small coordinate: both bounds
    rw [mem_filter, mem_Icc, ← abs_le]
    have hi : (i : ℕ) < s 0 := (hi0 i).1 hsmall
    have hlow : ν / Real.sqrt n < |x (σ i)| := by
      refine lt_abs_of_mem_incomp hν0.le hx ((Iio (⟨s 0, hs_lt 0⟩ : Fin n)).map σ.toEmbedding)
        ?_ (σ i) ?_
      · have := hs_le 0
        simp only [pow_zero, div_one] at this
        simpa [Fin.card_Iio] using this
      · intro c' hc'
        have h' : s 0 ≤ (σ.symm c' : ℕ) := by
          by_contra h
          exact hc' (mem_map.2 ⟨σ.symm c', by simpa [Fin.lt_def] using not_le.1 h, by simp⟩)
        simpa using hsort 0 (by omega) i (σ.symm c') hi h'
    refine ⟨?_, ?_⟩
    · unfold latticeRadius
      split_ifs with hk1 hk
      · apply hceil
        have h1 : Real.sqrt n / τ ≤ 2 * Real.sqrt n / T := by
          calc Real.sqrt n / τ ≤ Real.sqrt n / (T / 2) :=
                div_le_div_of_nonneg_left hsqrt.le (by positivity) hτ1
            _ = 2 * Real.sqrt n / T := by field_simp
        have h2 : Real.sqrt n / τ * |x (σ i)| ≤ Real.sqrt n / τ :=
          mul_le_of_le_one_right (by positivity) (hx1 _)
        linarith
      · apply hceil
        have hk2 : (2 : ℝ) ≤ (((i : ℕ) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 ≤ (i : ℕ) + 1)
        have hkpos : (0 : ℝ) < (((i : ℕ) + 1 : ℕ) : ℝ) := by positivity
        obtain ⟨hj1, hj2⟩ := two_pow_level_bounds (by omega) hk
        set j := Nat.log 2 ⌊δ * n / (((i : ℕ) + 1 : ℕ) : ℝ)⌋₊ + 1 with hj
        have hjδ : (2 : ℝ) ^ j ≤ δ * n := by
          have : δ * n / (((i : ℕ) + 1 : ℕ) : ℝ) * 2 ≤ δ * n := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hkpos]
            nlinarith
          linarith
        have hjn : j ≤ n := by
          have h1 : (2 : ℝ) ^ j ≤ n := hjδ.trans (by nlinarith)
          have h2 : 2 ^ j ≤ n := by exact_mod_cast h1
          have h3 : j < 2 ^ j := Nat.lt_two_pow_self
          omega
        have hsj : 1 ≤ δ * n / 2 ^ j := by rw [le_div_iff₀ (by positivity)]; linarith
        have hji : s j ≤ (i : ℕ) := by
          have h1 : δ * n / 2 ^ j < (((i : ℕ) + 1 : ℕ) : ℝ) := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hkpos).1 hj2
            linarith
          have h2 : (s j : ℝ) < (((i : ℕ) + 1 : ℕ) : ℝ) := (hs_le j).trans_lt h1
          have h3 : s j < (i : ℕ) + 1 := by exact_mod_cast h2
          omega
        have := hcut j hjn hsj hji
        rw [two_rpow_eq_sqrt]
        linarith
      · exact absurd (by push_cast; linarith) hk
    · rw [Int.floor_le_iff]
      push_cast
      have h1 : ν / T ≤ ν / τ := div_le_div_of_nonneg_left hν0.le hτ0 hτ2
      have h2 : Real.sqrt n / τ * (ν / Real.sqrt n) < Real.sqrt n / τ * |x (σ i)| :=
        mul_lt_mul_of_pos_left hlow (div_pos hsqrt hτ0)
      have e : Real.sqrt n / τ * (ν / Real.sqrt n) = ν / τ := by field_simp
      linarith
  · -- a large coordinate
    rw [mem_Icc, ← abs_le]
    have hi : s 0 ≤ (i : ℕ) := not_lt.1 fun h => hsmall ((hi0 i).2 h)
    unfold latticeRadius
    split_ifs with hk1 hk
    · exact absurd (by have : (i : ℕ) = 0 := by omega
                       rw [this]; push_cast; linarith) hsmall
    · exact absurd (by push_cast at hk; linarith) hsmall
    · apply hceil
      have := hcut 0 (Nat.zero_le _) (by simpa using hδn1) hi
      norm_num at this
      linarith

/-! ### Admissibility of the lattice box -/

/-- `(√a / (√δ T)) ^ 2 = a / (δ T ^ 2)`. -/
private theorem sqrt_div_sq {a δ T : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    (Real.sqrt a / (Real.sqrt δ * T)) ^ 2 = a / (δ * T ^ 2) := by
  rw [div_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hδ]

/-- Every radius of the lattice box is `⌈r⌉ + 1` for a real `r` with `2 / T ≤ r`,
`r ≤ √(8 n) / T`, and `r ^ 2 ≤ 8 w / (δ T ^ 2)`, where the weight `w` is `2 δ n / k` for the
first `δ n` coordinates and `1` for the others. -/
private theorem latticeRadius_spec {n : ℕ} {δ T : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδn : 1 ≤ δ * n) (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    ∃ r : ℝ, 0 ≤ r ∧ latticeRadius n δ T k = ⌈r⌉ + 1 ∧ 4 / T ^ 2 ≤ r ^ 2 ∧
      r ^ 2 ≤ 8 * n / T ^ 2 ∧
      r ^ 2 ≤ 8 * (if (k : ℝ) ≤ δ * n then 2 * δ * n / k else 1) / (δ * T ^ 2) := by
  have hn : (0 : ℝ) < n := by
    by_contra h
    have : (n : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg n)
    rw [this, mul_zero] at hδn
    linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases hk1 : k = 1
  · subst hk1
    have hs : ((1 : ℕ) : ℝ) ≤ δ * n := by simpa using hδn
    simp only [latticeRadius, ↓reduceIte, hs]
    refine ⟨2 * Real.sqrt n / T, by positivity, rfl, ?_, ?_, ?_⟩ <;>
      rw [div_pow, mul_pow, Real.sq_sqrt hn.le]
    · rw [div_le_div_iff_of_pos_right (by positivity)]; nlinarith
    · rw [div_le_div_iff_of_pos_right (by positivity)]; linarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      simp only [Nat.cast_one, div_one]
      nlinarith [sq_nonneg T, mul_pos hδ0 hn]
  by_cases hs : (k : ℝ) ≤ δ * n
  · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    obtain ⟨hj1, -⟩ := two_pow_level_bounds hk hs
    set j := Nat.log 2 ⌊δ * n / k⌋₊ + 1 with hj
    simp only [latticeRadius, hk1, hs, ↓reduceIte]
    rw [two_rpow_eq_sqrt]
    have hjpos : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hjδ : (2 : ℝ) ^ j ≤ δ * n := by
      have : δ * n / k * 2 ≤ δ * n := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hkpos]
        nlinarith
      linarith
    refine ⟨Real.sqrt (4 * 2 ^ (j + 1)) / (Real.sqrt δ * T), by positivity, rfl, ?_, ?_, ?_⟩ <;>
      rw [sqrt_div_sq (by positivity) hδ0.le, pow_succ (2 : ℝ) j]
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hδ0 (pow_pos hT 2)]
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hT 2]
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc 4 * (2 ^ j * 2) = 8 * 2 ^ j := by ring
        _ ≤ 8 * (2 * (δ * n / k)) := by gcongr
        _ = 8 * (2 * δ * n / k) := by ring
  · simp only [latticeRadius, hk1, hs, ↓reduceIte]
    refine ⟨Real.sqrt 8 / (Real.sqrt δ * T), by positivity, rfl, ?_, ?_, ?_⟩ <;>
      rw [sqrt_div_sq (by norm_num) hδ0.le]
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hδ0 (pow_pos hT 2), pow_pos hT 2]
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hT 2]
    · simp

/-- **Lemma 5.5 of the paper** (admissibility of `𝒜(n, δ, ν, T)`). For `δ ∈ (0, 1/2]` and
`ν ∈ (0, 1]` there are `n₀` and `K ≥ 1` such that for all `n ≥ n₀` and `0 < T ≤ ν / 2` the box
`latticeBox n δ ν T` is `(⌊ν / T⌋ - 1, n, K, δ)`-admissible. The constant is
`K = 120 / (√δ ν)`; the product bound uses `∏_{k ≤ δ n} (2 δ n / k) ≤ e^{2 δ n}`. -/
theorem latticeBox_isAdmissible {δ ν : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) (hν₀ : 0 < ν)
    (hν₁ : ν ≤ 1) :
    ∃ n₀ : ℕ, ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, n₀ ≤ n → ∀ T : ℝ, 0 < T → T ≤ ν / 2 →
      IsAdmissible (⌊ν / T⌋₊ - 1) n K δ (latticeBox n δ ν T) := by
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ₀
  have hsδ1 : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  refine ⟨⌈1 / δ⌉₊ + ⌈1024 / ν ^ 2⌉₊ + 1, 120 / (Real.sqrt δ * ν), ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity), one_mul]
    nlinarith
  intro n hn T hT0 hT
  have hn1 : 1 / δ ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / δ⌉₊ ≤ n))
  have hn2 : 1024 / ν ^ 2 ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1024 / ν ^ 2⌉₊ ≤ n))
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn1
  have hδn : 1 ≤ δ * n := by rw [div_le_iff₀ hδ₀] at hn1; linarith
  have hsqrtn : 32 / ν ≤ Real.sqrt n := by
    rw [show (32 : ℝ) / ν = Real.sqrt ((32 / ν) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow]
    norm_num
    linarith
  have hsqrtn1 : 1 ≤ Real.sqrt n := by
    have : (32 : ℝ) ≤ 32 / ν := by rw [le_div_iff₀ hν₀]; linarith
    linarith
  have hT2 : 2 ≤ 1 / T := by rw [le_div_iff₀ hT0]; linarith
  set x := ν / T with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : 2 ≤ x := by rw [hx, le_div_iff₀ hT0]; linarith
  have hx1 : x ≤ 1 / T := by rw [hx]; exact div_le_div_of_nonneg_right hν₁ hT0.le
  have hF : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx2)
  set N := ⌊x⌋₊ - 1 with hN_def
  have hNr : (N : ℝ) = ⌊x⌋₊ - 1 := by rw [hN_def, Nat.cast_sub (by omega)]; simp
  have hFx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hN4 : x / 4 ≤ N := by
    have h1 := Nat.lt_floor_add_one x
    have h2 : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hF
    rw [hNr]
    linarith
  have hTN : 1 / T ≤ 4 * N / ν := by
    have h : ν ≤ 4 * N * T := by
      have := hN4
      rw [hx, div_div, div_le_iff₀ (by positivity)] at this
      linarith
    rw [div_le_div_iff₀ hT0 hν₀]
    linarith
  have hT2N : 1 / T ^ 2 ≤ 16 * N ^ 2 / ν ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hTN 2
    calc 1 / T ^ 2 = (1 / T) ^ 2 := by ring
      _ ≤ (4 * N / ν) ^ 2 := this
      _ = 16 * N ^ 2 / ν ^ 2 := by ring
  have hZ : ⌊x⌋ = (N : ℤ) + 1 := by
    rw [← Int.natCast_floor_eq_floor hx0]
    omega
  have hspec := fun i : Fin n =>
    latticeRadius_spec hδ₀ (by linarith) hδn hT0 (k := (i : ℕ) + 1) (by omega)
  -- every radius is at least `2 N + 2`
  have hrlo : ∀ i : Fin n, ∀ r : ℝ, 0 ≤ r → 4 / T ^ 2 ≤ r ^ 2 → 2 / T ≤ r := by
    intro i r hr0 hr1
    rw [← pow_le_pow_iff_left₀ (by positivity) hr0 two_ne_zero, div_pow]
    norm_num
    exact hr1
  have hRlo : ∀ i : Fin n, 2 * (N : ℤ) + 2 ≤ latticeRadius n δ T ((i : ℕ) + 1) := by
    intro i
    obtain ⟨r, hr0, hR, hr1, -, -⟩ := hspec i
    rw [hR]
    have h1 := hrlo i r hr0 hr1
    have h2 : (2 * N + 2 : ℝ) ≤ 2 / T := by
      rw [hNr, show 2 / T = 2 * (1 / T) by ring]
      linarith
    have h3 : ((2 * N + 2 : ℤ) : ℝ) ≤ ((⌈r⌉ + 1 : ℤ) : ℝ) := by
      push_cast
      linarith [Int.le_ceil r]
    exact_mod_cast h3
  -- cardinality of a coordinate set
  have hcardR : ∀ i : Fin n, ((latticeBox n δ ν T i).card : ℝ) ≤
      2 * (latticeRadius n δ T ((i : ℕ) + 1) : ℝ) + 1 := by
    intro i
    have hR0 := hRlo i
    have h1 : (latticeBox n δ ν T i).card ≤ (Icc (-latticeRadius n δ T ((i : ℕ) + 1))
        (latticeRadius n δ T ((i : ℕ) + 1))).card := by
      unfold latticeBox
      split_ifs
      · exact card_filter_le _ _
      · exact le_rfl
    rw [Int.card_Icc] at h1
    have h2 : (((latticeRadius n δ T ((i : ℕ) + 1)) + 1 - -latticeRadius n δ T ((i : ℕ) + 1)).toNat
        : ℤ) = 2 * latticeRadius n δ T ((i : ℕ) + 1) + 1 := by
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have h3 : ((latticeBox n δ ν T i).card : ℤ) ≤ 2 * latticeRadius n δ T ((i : ℕ) + 1) + 1 := by
      rw [← h2]
      exact_mod_cast h1
    exact_mod_cast h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- small coordinates
    intro i hi
    refine ⟨⌊x⌋, latticeRadius n δ T ((i : ℕ) + 1), by omega, ?_, ?_⟩
    · have := hRlo i
      omega
    · unfold latticeBox
      simp only [hi, ↓reduceIte]
      ext z
      simp only [mem_filter, mem_Icc, mem_union, le_abs']
      rw [← hx]
      omega
  · -- large coordinates
    intro i hi
    refine ⟨latticeRadius n δ T ((i : ℕ) + 1), by have := hRlo i; omega, ?_⟩
    unfold latticeBox
    simp only [not_le.2 hi, ↓reduceIte]
  · -- the product of the cardinalities
    set w : Fin n → ℝ := fun i =>
      if (((i : ℕ) + 1 : ℕ) : ℝ) ≤ δ * n then 2 * δ * n / (((i : ℕ) + 1 : ℕ) : ℝ) else 1
      with hw
    have hw0 : ∀ i, 0 ≤ w i := by
      intro i
      simp only [hw]
      split_ifs <;> positivity
    have hcard_sq : ∀ i : Fin n, ((latticeBox n δ ν T i).card : ℝ) ^ 2 ≤
        4608 * N ^ 2 / (δ * ν ^ 2) * w i := by
      intro i
      obtain ⟨r, hr0, hR, hr1, -, hr3⟩ := hspec i
      have hc := hcardR i
      rw [hR] at hc
      push_cast at hc
      have hr4 : 4 ≤ r := by
        have := hrlo i r hr0 hr1
        rw [show 2 / T = 2 * (1 / T) by ring] at this
        linarith
      have hc' : ((latticeBox n δ ν T i).card : ℝ) ≤ 6 * r := by
        linarith [Int.ceil_lt_add_one r]
      calc ((latticeBox n δ ν T i).card : ℝ) ^ 2 ≤ (6 * r) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hc' 2
        _ = 36 * r ^ 2 := by ring
        _ ≤ 36 * (8 * w i / (δ * T ^ 2)) := by gcongr
        _ = 288 * w i / δ * (1 / T ^ 2) := by field_simp; ring
        _ ≤ 288 * w i / δ * (16 * N ^ 2 / ν ^ 2) := by gcongr
        _ = 4608 * N ^ 2 / (δ * ν ^ 2) * w i := by field_simp; ring
    have hprodw : ∏ i, w i ≤ Real.exp n := by
      have hM : ⌊δ * n⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith)
      have h1 : ∏ i, w i = ∏ i ∈ range n,
          (if (((i + 1 : ℕ)) : ℝ) ≤ δ * n then 2 * δ * n / (((i + 1 : ℕ)) : ℝ) else 1) :=
        Fin.prod_univ_eq_prod_range
          (fun i : ℕ => if (((i + 1 : ℕ)) : ℝ) ≤ δ * n then 2 * δ * n / (((i + 1 : ℕ)) : ℝ)
            else 1) n
      have hfilt : (range n).filter (fun i : ℕ => (((i + 1 : ℕ)) : ℝ) ≤ δ * n) =
          range ⌊δ * n⌋₊ := by
        ext i
        simp only [mem_filter, mem_range]
        rw [← Nat.le_floor_iff (by positivity)]
        omega
      rw [h1, ← prod_filter, hfilt, prod_div_distrib, prod_const, card_range,
        ← Nat.cast_prod, prod_range_add_one_eq_factorial]
      exact (Real.pow_div_factorial_le_exp _ (by positivity) _).trans
        (Real.exp_le_exp.2 (by nlinarith))
    have hK : 4608 * N ^ 2 / (δ * ν ^ 2) * Real.exp 1 ≤ (120 / (Real.sqrt δ * ν) * N) ^ 2 := by
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hδ₀.le]
      have hN0 : 0 ≤ (N : ℝ) ^ 2 / (δ * ν ^ 2) := by positivity
      calc 4608 * N ^ 2 / (δ * ν ^ 2) * Real.exp 1
          = 4608 * Real.exp 1 * (N ^ 2 / (δ * ν ^ 2)) := by ring
        _ ≤ 14400 * (N ^ 2 / (δ * ν ^ 2)) := by gcongr; linarith
        _ = 120 ^ 2 / (δ * ν ^ 2) * N ^ 2 := by ring
    have hsq : (∏ i, ((latticeBox n δ ν T i).card : ℝ)) ^ 2 ≤
        ((120 / (Real.sqrt δ * ν) * N) ^ n) ^ 2 := by
      rw [← prod_pow]
      calc ∏ i, ((latticeBox n δ ν T i).card : ℝ) ^ 2
          ≤ ∏ i : Fin n, (4608 * N ^ 2 / (δ * ν ^ 2) * w i) :=
            Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hcard_sq i)
        _ = (4608 * N ^ 2 / (δ * ν ^ 2)) ^ n * ∏ i, w i := by
            rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
        _ ≤ (4608 * N ^ 2 / (δ * ν ^ 2)) ^ n * Real.exp n := by gcongr
        _ = (4608 * N ^ 2 / (δ * ν ^ 2) * Real.exp 1) ^ n := by
            rw [mul_pow, Real.exp_one_pow]
        _ ≤ ((120 / (Real.sqrt δ * ν) * N) ^ 2) ^ n := by gcongr
        _ = ((120 / (Real.sqrt δ * ν) * N) ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    exact (pow_le_pow_iff_left₀ (prod_nonneg fun i _ => Nat.cast_nonneg _) (by positivity)
      two_ne_zero).1 hsq
  · -- every element is below `n N`
    intro i z hz
    have hzR : z ≤ latticeRadius n δ T ((i : ℕ) + 1) := by
      unfold latticeBox at hz
      split_ifs at hz
      · exact (mem_Icc.1 (mem_filter.1 hz).1).2
      · exact (mem_Icc.1 hz).2
    obtain ⟨r, hr0, hR, -, hr2, -⟩ := hspec i
    rw [hR] at hzR
    have hr : r ≤ 3 * Real.sqrt n * (1 / T) := by
      rw [← pow_le_pow_iff_left₀ hr0 (by positivity) two_ne_zero]
      calc r ^ 2 ≤ 8 * n / T ^ 2 := hr2
        _ ≤ 9 * n / T ^ 2 := by gcongr; norm_num
        _ = (3 * Real.sqrt n * (1 / T)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hn0.le]; ring
    have hz' : (z : ℝ) ≤ 3 * Real.sqrt n * (1 / T) + 2 := by
      have h1 : (z : ℝ) ≤ ((⌈r⌉ + 1 : ℤ) : ℝ) := by exact_mod_cast hzR
      push_cast at h1
      linarith [Int.ceil_lt_add_one r]
    have hnN : 8 * Real.sqrt n * (1 / T) ≤ n * N := by
      have hxu : x = ν * (1 / T) := by rw [hx]; ring
      have h1 : 32 ≤ Real.sqrt n * ν := by rwa [div_le_iff₀ hν₀] at hsqrtn
      calc 8 * Real.sqrt n * (1 / T) = Real.sqrt n * (32 * (1 / T)) / 4 := by ring
        _ ≤ Real.sqrt n * (Real.sqrt n * ν * (1 / T)) / 4 := by gcongr
        _ = Real.sqrt n * Real.sqrt n * (x / 4) := by rw [hxu]; ring
        _ = n * (x / 4) := by rw [Real.mul_self_sqrt hn0.le]
        _ ≤ n * N := by gcongr
    have hfin : (z : ℝ) < n * N := by
      have h1 : 0 < Real.sqrt n * (1 / T) := by positivity
      nlinarith
    exact_mod_cast hfin

end MathlibExt.Probability.RandomBernoulliMatrices
