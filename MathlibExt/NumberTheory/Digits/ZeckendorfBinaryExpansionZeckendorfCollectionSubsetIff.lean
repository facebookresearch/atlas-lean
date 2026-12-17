/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.ZeckendorfSubcollection
import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Criterion for one Zeckendorf collection to contain another

For Zeckendorf collections `E` and `E'`, `zeckendorfCollection_subset_iff` shows that `E ⊆ E'`
if and only if `E'` contains the immediate predecessor in `E` of every basis coefficient function
`Finsupp.single m 1` with `m ≥ 1`.

Every step of a Zeckendorf collection replaces `x` by `Finsupp.single j 1 + x.filter (j ≤ ·)`
for some `j`. Fix a level `i` and consider the elements of a collection whose entries at indices
`≥ i` are prescribed. If the parts below `i` of two such families separate, each one in turn
jumps over the current element of the other at a strictly higher level, so the two families never
share a part below `i` again.

The forward direction holds because each predecessor lies in `E`. For the converse direction,
take an element of `E` outside `E'` that is maximal below a fixed basis digit. The step of `E'`
that jumps over it starts from an element `z` of `E'` and is a carry at some level `k`. The
elements of `E` sharing its entries at indices `≥ k` end with a carry at a level `i > k`, from an
element whose part below `i` is the predecessor of the basis digit at `i` in `E`. That
predecessor lies in `E'`, and its part below `i` lies strictly between the parts below `i` of `z`
and of the step of `E'` at `k`. By maximality the element produced by the carry in `E` lies in
`E'`, so its predecessor in `E'` has as part below `i` the predecessor of the basis digit at `i`
in `E'`. The separation argument at level `i` rules this out.

## References

* Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
  Proposition 1 (arXiv:2308.12872v1, Section 2.2).
  <https://math.colgate.edu/~integers/z25/z25.pdf>
-/

namespace MetaMathlibExt

namespace zeckendorfCollection_subset_iff

private abbrev Digits := ℕ →₀ ℕ

/-- The coefficient function reached from `x` by a step at index `m`. -/
private noncomputable def carry (m : ℕ) (x : Digits) : Digits :=
  Finsupp.single m 1 + x.filter (m ≤ ·)

private theorem carry_apply (m : ℕ) (x : Digits) (l : ℕ) :
    carry m x l = (if l = m then 1 else 0) + (if m ≤ l then x l else 0) := by
  simp [carry, Finsupp.single_apply, Finsupp.filter_apply, eq_comm]

private theorem lt_iff {x y : Digits} :
    toColex x < toColex y ↔ ∃ t, x t < y t ∧ ∀ l, t < l → x l = y l := by
  simp only [Finsupp.Colex.lt_iff, ofColex_toColex, and_comm]

private theorem asc_iff {x y : Digits} : AscLexLT x y ↔ toColex x < toColex y :=
  lt_iff.symm

-- The elements strictly between `z` and its step at `k` agree with `z` from index `k` on.
private theorem gap {z x : Digits} {k : ℕ} (h₁ : toColex z < toColex x)
    (h₂ : toColex x < toColex (carry k z)) : ∀ l, k ≤ l → x l = z l := by
  obtain ⟨s, hs, hs'⟩ := lt_iff.mp h₂
  rcases lt_trichotomy s k with h | rfl | h
  · simp [carry_apply, h.ne, not_le.mpr h] at hs
  · have hgt (l : ℕ) (hl : s < l) : x l = z l := by
      simpa [carry_apply, hl.ne', hl.le] using hs' l hl
    intro l hl
    rcases hl.eq_or_lt with heq | hl
    · rw [← heq]
      by_contra hne
      have h1 : x s < 1 + z s := by simpa [carry_apply] using hs
      exact lt_asymm h₁ (lt_iff.mpr ⟨s, by omega, hgt⟩)
    · exact hgt l hl
  · refine (lt_asymm h₁ (lt_iff.mpr ⟨s, ?_, fun l hl => ?_⟩)).elim
    · simpa [carry_apply, h.ne', h.le] using hs
    · simpa [carry_apply, (h.trans hl).ne', (h.trans hl).le] using hs' l hl

private theorem lt_carry {z x : Digits} {k : ℕ} (h : ∀ l, k ≤ l → x l = z l) :
    toColex x < toColex (carry k z) :=
  lt_iff.mpr ⟨k, by simp [carry_apply, h k le_rfl], fun l hl => by
    simp [carry_apply, hl.ne', hl.le, h l hl.le]⟩

private theorem lt_iff_filter {x y : Digits} {i : ℕ} (h : ∀ l, i ≤ l → x l = y l) :
    toColex x < toColex y ↔ toColex (x.filter (· < i)) < toColex (y.filter (· < i)) := by
  simp only [lt_iff, Finsupp.filter_apply]
  constructor
  · rintro ⟨t, ht, ht'⟩
    have hti : t < i := by
      by_contra hti
      exact (h t (not_lt.mp hti) ▸ ht).false
    refine ⟨t, by simpa [hti] using ht, fun l hl => ?_⟩
    split_ifs
    · exact ht' l hl
    · rfl
  · rintro ⟨t, ht, ht'⟩
    have hti : t < i := by
      by_contra hti
      simp [hti] at ht
    refine ⟨t, by simpa [hti] using ht, fun l hl => ?_⟩
    by_cases hli : l < i
    · simpa [hli] using ht' l hl
    · exact h l (not_lt.mp hli)

private theorem le_iff_filter {x y : Digits} {i : ℕ} (h : ∀ l, i ≤ l → x l = y l) :
    toColex x ≤ toColex y ↔ toColex (x.filter (· < i)) ≤ toColex (y.filter (· < i)) := by
  rw [← not_lt, ← not_lt, lt_iff_filter fun l hl => (h l hl).symm]

private theorem filter_filter_lt (x : Digits) (i : ℕ) :
    (x.filter (· < i)).filter (· < i) = x.filter (· < i) := by
  ext l
  by_cases hl : l < i <;> simp [hl]

private theorem filter_carry {i j : ℕ} (hji : j < i) (x : Digits) :
    (carry j x).filter (· < i) = carry j (x.filter (· < i)) := by
  ext l
  simp only [Finsupp.filter_apply, carry_apply]
  split_ifs <;> omega

private theorem eq_zero_of_lt_single {t : Digits} {i : ℕ}
    (h : toColex t < toColex (Finsupp.single i 1)) : ∀ l, i ≤ l → t l = 0 := by
  obtain ⟨s, hs, hs'⟩ := lt_iff.mp h
  obtain rfl : s = i := by
    by_contra hne
    simp [Ne.symm hne] at hs
  intro l hl
  rcases hl.eq_or_lt with rfl | hl
  · simpa using hs
  · simpa [Finsupp.single_apply, hl.ne] using hs' l hl

private theorem exists_lt_single (y : Digits) : ∃ K, toColex y < toColex (Finsupp.single K 1) := by
  have hz (l : ℕ) (hl : y.support.sup id < l) : y l = 0 := by
    by_contra hne
    have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
    simp only [id] at this
    omega
  refine ⟨y.support.sup id + 1, lt_iff.mpr ⟨y.support.sup id + 1, ?_, fun l hl => ?_⟩⟩
  · simp [hz _ (Nat.lt_succ_self _)]
  · simp [hz l (by omega), hl.ne]

private theorem finite_lt {F : Set Digits} (hF : IsZeckendorfCollection F) (t : Digits) :
    {y | y ∈ F ∧ toColex y < toColex t}.Finite := by
  obtain ⟨K, hK⟩ := exists_lt_single t
  exact (hF.2.2.1 _ (hF.2.1 K)).subset fun y hy => ⟨hy.1, asc_iff.mpr (hy.2.trans hK)⟩

private theorem exists_succ {F : Set Digits} (hF : IsZeckendorfCollection F) (y : Digits) :
    ∃ y', IsImmediateSuccessor F y y' := by
  obtain ⟨K, hK⟩ := exists_lt_single y
  obtain ⟨t, ht, hmin⟩ := Set.exists_min_image
    {s | (s ∈ F ∧ toColex s < toColex (Finsupp.single (K + 1) 1)) ∧ toColex y < toColex s}
    toColex ((finite_lt hF _).subset fun s hs => hs.1)
    ⟨_, ⟨hF.2.1 K, Finsupp.Colex.single_lt_iff.mpr K.lt_succ_self⟩, hK⟩
  refine ⟨t, ht.1.1, asc_iff.mpr ht.2, fun ξ hξ hyξ => ?_⟩
  rcases lt_or_ge (toColex ξ) (toColex (Finsupp.single (K + 1) 1)) with h | h
  · rcases (hmin ξ ⟨⟨hξ, h⟩, asc_iff.mp hyξ⟩).eq_or_lt with he | hlt
    · exact Or.inl (toColex.injective he).symm
    · exact Or.inr (asc_iff.mpr hlt)
  · exact Or.inr (asc_iff.mpr (ht.1.2.trans_le h))

-- Every step of a Zeckendorf collection is a step at some index, a carry when the index is
-- positive.
private theorem succ_eq_carry {F : Set Digits} (hF : IsZeckendorfCollection F) {y y' : Digits}
    (hy : y ∈ F) (h : IsImmediateSuccessor F y y') :
    ∃ m, y' = carry m y ∧
      (1 ≤ m → IsImmediatePredecessor F (Finsupp.single m 1) (y.filter (· < m))) := by
  by_cases h0 : y' = Finsupp.single 0 1 + y
  · refine ⟨0, ?_, fun h => absurd h (by omega)⟩
    rw [h0]
    ext l
    simp [carry_apply, Finsupp.single_apply, eq_comm]
  · obtain ⟨m, _, hp, he⟩ := hF.2.2.2 y hy y' h h0
    exact ⟨m, he, fun _ => hp⟩

private theorem carry_inj {m m' : ℕ} {y y' : Digits} (h : carry m y = carry m' y') :
    m = m' ∧ ∀ l, m ≤ l → y l = y' l := by
  have key {a b : ℕ} {u v : Digits} (h : carry a u = carry b v) : a ≤ b := by
    by_contra hab
    have := DFunLike.congr_fun h b
    simp [carry_apply, show b ≠ a by omega, show ¬a ≤ b by omega] at this
    omega
  obtain rfl := le_antisymm (key h) (key h.symm)
  refine ⟨rfl, fun l hl => ?_⟩
  have := DFunLike.congr_fun h l
  simp only [carry_apply, hl, ite_true] at this
  omega

private theorem pred_unique {F : Set Digits} {ν μ₁ μ₂ : Digits}
    (h₁ : IsImmediatePredecessor F ν μ₁) (h₂ : IsImmediatePredecessor F ν μ₂) : μ₁ = μ₂ := by
  rcases h₁.2.2 μ₂ h₂.1 h₂.2.1 with h | h
  · exact h.symm
  rcases h₂.2.2 μ₁ h₁.1 h₁.2.1 with h' | h'
  · exact h'
  exact absurd ((asc_iff.mp h).trans (asc_iff.mp h')) (lt_irrefl _)

private theorem le_pred {F : Set Digits} {m : ℕ} {μ t : Digits}
    (h : IsImmediatePredecessor F (Finsupp.single m 1) μ) (ht : t ∈ F)
    (htm : toColex t < toColex (Finsupp.single m 1)) : toColex t ≤ toColex μ :=
  (h.2.2 t ht (asc_iff.mpr htm)).elim (fun he => he ▸ le_rfl) fun hl => (asc_iff.mp hl).le

-- Two families of elements with prescribed entries at indices `≥ i` never share a part below `i`
-- again once a step of the first jumps over the part below `i` of an element of the second.
private theorem no_meet {F : Set Digits} (hF : IsZeckendorfCollection F) (i : ℕ) :
    ∀ n j, i = j + n + 1 → ∀ x y : Digits, x ∈ F → y ∈ F →
      IsImmediateSuccessor F x (carry j x) →
      toColex (x.filter (· < i)) < toColex (y.filter (· < i)) →
      toColex (y.filter (· < i)) < toColex ((carry j x).filter (· < i)) →
      ∀ u ∈ F, ∀ v ∈ F, (∀ l, i ≤ l → u l = x l) → (∀ l, i ≤ l → v l = y l) →
        toColex (y.filter (· < i)) ≤ toColex (v.filter (· < i)) →
        u.filter (· < i) ≠ v.filter (· < i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j hij x y hx hy hsx hxy hyx u hu v hv hux hvy hyv huv
  have hji : j < i := by omega
  have hcx (l : ℕ) (hl : i ≤ l) : carry j x l = x l := by
    simp [carry_apply, show l ≠ j by omega, show j ≤ l by omega]
  have hxu : toColex x < toColex u :=
    (lt_iff_filter fun l hl => (hux l hl).symm).mpr (hxy.trans_le (hyv.trans_eq (by rw [huv])))
  have hcu : toColex ((carry j x).filter (· < i)) ≤ toColex (u.filter (· < i)) := by
    rcases hsx.2.2 u hu (asc_iff.mpr hxu) with he | hlt
    · rw [he]
    · exact ((lt_iff_filter fun l hl => (hcx l hl).trans (hux l hl).symm).mp
        (asc_iff.mp hlt)).le
  have hcv : toColex ((carry j x).filter (· < i)) ≤ toColex (v.filter (· < i)) :=
    hcu.trans_eq (by rw [huv])
  obtain ⟨y₂, hy₂, hmax⟩ := Set.exists_max_image
    {t | t ∈ F ∧ (∀ l, i ≤ l → t l = y l) ∧
      toColex (t.filter (· < i)) < toColex ((carry j x).filter (· < i))}
    toColex ((finite_lt hF v).subset fun t ht => ⟨ht.1,
      (lt_iff_filter fun l hl => (ht.2.1 l hl).trans (hvy l hl).symm).mpr
        (ht.2.2.trans_le hcv)⟩) ⟨y, hy, fun _ _ => rfl, hyx⟩
  obtain ⟨hy₂F, hy₂y, hy₂c⟩ := hy₂
  have hy₂v : toColex y₂ < toColex v :=
    (lt_iff_filter fun l hl => (hy₂y l hl).trans (hvy l hl).symm).mpr (hy₂c.trans_le hcv)
  obtain ⟨y₃, hs₃⟩ := exists_succ hF y₂
  have hy₃v : toColex y₃ ≤ toColex v := by
    rcases hs₃.2.2 v hv (asc_iff.mpr hy₂v) with he | hlt
    · rw [he]
    · exact (asc_iff.mp hlt).le
  obtain ⟨j₂, rfl, hp₂⟩ := succ_eq_carry hF hy₂F hs₃
  have hj₂i : j₂ < i := by
    by_contra hge
    replace hge := not_lt.mp hge
    refine not_lt.mpr hy₃v (lt_iff.mpr ⟨j₂, ?_, fun l hl => ?_⟩)
    · simp [carry_apply, hvy j₂ hge, hy₂y j₂ hge]
    · simp [carry_apply, hl.ne', hl.le, hvy l (hge.trans hl.le), hy₂y l (hge.trans hl.le)]
  have h₃y (l : ℕ) (hl : i ≤ l) : carry j₂ y₂ l = y l := by
    simp [carry_apply, show l ≠ j₂ by omega, show j₂ ≤ l by omega, hy₂y l hl]
  have hc₃ : toColex ((carry j x).filter (· < i)) ≤ toColex ((carry j₂ y₂).filter (· < i)) := by
    by_contra hlt
    replace hlt := not_le.mp hlt
    exact not_lt.mpr (hmax _ ⟨hs₃.1, h₃y, hlt⟩) (asc_iff.mp hs₃.2.1)
  have hy₂ge : toColex (y.filter (· < i)) ≤ toColex (y₂.filter (· < i)) :=
    (le_iff_filter fun l hl => (hy₂y l hl).symm).mp (hmax y ⟨hy, fun _ _ => rfl, hyx⟩)
  have hxy₂ : toColex (x.filter (· < i)) < toColex (y₂.filter (· < i)) := hxy.trans_le hy₂ge
  have hagree : ∀ l, j ≤ l → (y₂.filter (· < i)) l = (x.filter (· < i)) l :=
    gap hxy₂ (by rw [← filter_carry hji]; exact hy₂c)
  have hagree' (l : ℕ) (hjl : j ≤ l) (hli : l < i) : y₂ l = x l := by
    simpa [Finsupp.filter_apply, hli] using hagree l hjl
  have hne : y₂.filter (· < i) ≠ x.filter (· < i) := fun h => (ne_of_gt hxy₂) (by rw [h])
  rcases lt_trichotomy j₂ j with hlt | hjj | hgt
  · refine absurd hc₃ (not_le.mpr ?_)
    rw [filter_carry hji]
    refine lt_carry fun l hl => ?_
    rw [filter_carry hj₂i]
    simpa [carry_apply, show l ≠ j₂ by omega, show j₂ ≤ l by omega] using hagree l hl
  · exfalso
    obtain ⟨m, hm, hpm⟩ := succ_eq_carry hF hx hsx
    obtain ⟨hjm, -⟩ := carry_inj hm
    rw [← hjm] at hpm
    rw [hjj] at hp₂
    have hj1 : 1 ≤ j := by
      by_contra h0
      exact hne (Finsupp.ext fun l => hagree l (by omega))
    have heq := pred_unique (hp₂ hj1) (hpm hj1)
    refine hne (Finsupp.ext fun l => ?_)
    by_cases hlj : j ≤ l
    · exact hagree l hlj
    · have := DFunLike.congr_fun heq l
      simp only [Finsupp.filter_apply, not_le.mp hlj, ite_true] at this
      simp [Finsupp.filter_apply, this]
  · have h23 : toColex ((carry j x).filter (· < i)) < toColex ((carry j₂ y₂).filter (· < i)) := by
      refine lt_iff.mpr ⟨j₂, ?_, fun l hl => ?_⟩
      · simp [hj₂i, carry_apply, hgt.ne', hgt.le, hagree' j₂ hgt.le hj₂i]
      · by_cases hli : l < i
        · simp [hli, carry_apply, show l ≠ j by omega,
            show l ≠ j₂ by omega, show j ≤ l by omega, show j₂ ≤ l by omega,
            hagree' l (by omega) hli]
        · simp [hli]
    exact ih (i - j₂ - 1) (by omega) j₂ (by omega) y₂ (carry j x) hy₂F hsx.1 hs₃ hy₂c h23 v hv u
      hu (fun l hl => (hvy l hl).trans (hy₂y l hl).symm)
      (fun l hl => (hux l hl).trans (hcx l hl).symm) hcu huv.symm

end zeckendorfCollection_subset_iff

open zeckendorfCollection_subset_iff in
/-- **Criterion for one Zeckendorf collection to contain another.** Let $E$ and $\tilde E$ be
Zeckendorf collections. For $n \ge 2$ let $\beta^n$ be the basis coefficient function with entry
$1$ at position $n$ (positions counted from $1$) and $0$ elsewhere, and let $\hat\beta^n$ be the
immediate predecessor of $\beta^n$ in $E$ (the largest element of $E$ that is $<_a \beta^n$ in the
ascending lexicographic order). Then $E \subseteq \tilde E$ if and only if
$\hat\beta^n \in \tilde E$ for all $n \ge 2$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Proposition 1 (`integers-2025-A25-prop-1`; arXiv:2308.12872v1, Section 2.2). -/
public theorem zeckendorfCollection_subset_iff {E E' : Set (ℕ →₀ ℕ)}
    (hE' : IsZeckendorfCollection E') (hE : IsZeckendorfCollection E) (θ : ℕ → ℕ →₀ ℕ)
    (hθ : ∀ m, 1 ≤ m → IsImmediatePredecessor E (Finsupp.single m 1) (θ m)) :
    E ⊆ E' ↔ ∀ m, 1 ≤ m → θ m ∈ E' := by
  refine ⟨fun h m hm => h (hθ m hm).1, fun hθ' => ?_⟩
  intro x₀ hx₀
  by_contra hx₀'
  obtain ⟨M, hM⟩ := exists_lt_single x₀
  -- An element of `E` outside `E'`, maximal below the basis digit at `M`.
  obtain ⟨x, ⟨⟨hxE, hxM⟩, hxE'⟩, hxmax⟩ := Set.exists_max_image
    {y | (y ∈ E ∧ toColex y < toColex (Finsupp.single M 1)) ∧ y ∉ E'} toColex
    ((finite_lt hE _).subset fun y hy => hy.1) ⟨x₀, ⟨hx₀, hM⟩, hx₀'⟩
  have hx0 : toColex (0 : ℕ →₀ ℕ) < toColex x :=
    lt_of_le_of_ne (Finsupp.toColex_monotone (zero_le : (0 : ℕ →₀ ℕ) ≤ x))
      fun h => hxE' (toColex.injective h ▸ hE'.1)
  -- The step of `E'` jumping over `x` is a carry at some index `k ≥ 1`.
  obtain ⟨z, ⟨hzE', hzx⟩, hzmax⟩ := Set.exists_max_image {y | y ∈ E' ∧ toColex y < toColex x}
    toColex (finite_lt hE' x) ⟨0, hE'.1, hx0⟩
  obtain ⟨z', hz'⟩ := exists_succ hE' z
  have hxz' : toColex x < toColex z' := by
    rcases lt_or_ge (toColex x) (toColex z') with h | h
    · exact h
    rcases h.eq_or_lt with h | h
    · exact (hxE' (toColex.injective h ▸ hz'.1)).elim
    · exact (not_lt.mpr (hzmax z' ⟨hz'.1, h⟩) (asc_iff.mp hz'.2.1)).elim
  obtain ⟨k, rfl, hk⟩ := succ_eq_carry hE' hzE' hz'
  have hxz := gap hzx hxz'
  have hk1 : 1 ≤ k := by
    by_contra h0
    exact (ne_of_gt hzx) (by rw [Finsupp.ext fun l => hxz l (by omega)])
  have hθk : toColex (θ k) ≤ toColex (z.filter (· < k)) :=
    le_pred (hk hk1) (hθ' k hk1) (asc_iff.mp (hθ k hk1).2.1)
  have hzxk : toColex (z.filter (· < k)) < toColex (x.filter (· < k)) :=
    (lt_iff_filter fun l hl => (hxz l hl).symm).mp hzx
  -- The elements of `E` agreeing with `x` from index `k` on end with a carry at `i > k`.
  obtain ⟨w, ⟨hwE, hwx⟩, hwmax⟩ := Set.exists_max_image {y | y ∈ E ∧ ∀ l, k ≤ l → y l = x l}
    toColex ((finite_lt hE (carry k x)).subset fun y hy => ⟨hy.1, lt_carry hy.2⟩)
    ⟨x, hxE, fun _ _ => rfl⟩
  have hxw : toColex x ≤ toColex w := hwmax x ⟨hxE, fun _ _ => rfl⟩
  have hxwk : toColex (x.filter (· < k)) ≤ toColex (w.filter (· < k)) :=
    (le_iff_filter fun l hl => (hwx l hl).symm).mp hxw
  obtain ⟨x₂, hs₂⟩ := exists_succ hE w
  obtain ⟨i, rfl, hi⟩ := succ_eq_carry hE hwE hs₂
  have hki : k < i := by
    by_contra hik
    replace hik := not_lt.mp hik
    rcases hik.eq_or_lt with rfl | hik
    · have hθw := pred_unique (hθ i hk1) (hi hk1)
      exact absurd (hθk.trans_lt (hzxk.trans_le hxwk)) (by rw [hθw]; exact lt_irrefl _)
    · refine not_lt.mpr (hwmax _ ⟨hs₂.1, fun l hl => ?_⟩) (asc_iff.mp hs₂.2.1)
      simp [carry_apply, show l ≠ i by omega, show i ≤ l by omega, hwx l hl]
  have hθi : w.filter (· < i) = θ i := pred_unique (hi (by omega)) (hθ i (by omega))
  have hwz (l : ℕ) (hl : k ≤ l) : w l = z l := (hwx l hl).trans (hxz l hl)
  -- `E'` never reaches the predecessor of the basis digit at `i` above `z`.
  have hsep := no_meet hE' i (i - k - 1) k (by omega) z (w.filter (· < i)) hzE' (hθi ▸ hθ' i
    (by omega)) hz'
    (by
      rw [filter_filter_lt]
      exact (lt_iff_filter fun l hl => (hwz l (by omega)).symm).mp (hzx.trans_le hxw))
    (by
      rw [filter_filter_lt, filter_carry hki]
      refine lt_carry fun l hl => ?_
      by_cases hli : l < i <;> simp [hli, hwz l hl])
  -- So the element of `E` reached by the carry at `i` lies in `E'`, by maximality of `x`.
  have hx₂E' : carry i w ∈ E' := by
    by_contra hn
    refine not_lt.mpr (hxmax (carry i w) ⟨⟨hs₂.1, ?_⟩, hn⟩) (hxw.trans_lt (asc_iff.mp hs₂.2.1))
    have hxM' := eq_zero_of_lt_single hxM
    by_cases hw : ∀ l, i ≤ l → w l = 0
    · refine (hn ?_).elim
      convert hE'.2.1 i using 1
      ext l
      by_cases hl : i ≤ l
      · simp [carry_apply, hl, hw l hl, Finsupp.single_apply, eq_comm]
      · simp [carry_apply, hl, show l ≠ i by omega]
    obtain ⟨l₀, hl₀, hwl₀⟩ : ∃ l, i ≤ l ∧ w l ≠ 0 := by
      by_contra hn'
      exact hw fun l hl => by_contra fun h => hn' ⟨l, hl, h⟩
    have hiM : i < M := by
      by_contra hMi
      exact hwl₀ ((hwx l₀ (by omega)).trans (hxM' l₀ (by omega)))
    refine lt_iff.mpr ⟨M, ?_, fun l hl => ?_⟩
    · simp [carry_apply, hiM.ne', hiM.le, hwx M (by omega), hxM' M le_rfl]
    · simp [carry_apply, (hiM.trans hl).ne', (hiM.trans hl).le, hl.ne,
        hwx l (by omega), hxM' l hl.le]
  -- Its predecessor in `E'` then agrees with `z` from index `i` on and has that predecessor of
  -- the basis digit at `i` as its part below `i`.
  obtain ⟨y, ⟨hyE', hyx₂⟩, hymax⟩ := Set.exists_max_image
    {t | t ∈ E' ∧ toColex t < toColex (carry i w)} toColex (finite_lt hE' _)
    ⟨z, hzE', hzx.trans_le (hxw.trans (asc_iff.mp hs₂.2.1).le)⟩
  have hsy : IsImmediateSuccessor E' y (carry i w) := by
    refine ⟨hx₂E', asc_iff.mpr hyx₂, fun ξ hξ hyξ => ?_⟩
    rcases lt_trichotomy (toColex ξ) (toColex (carry i w)) with h | h | h
    · exact (not_lt.mpr (hymax ξ ⟨hξ, h⟩) (asc_iff.mp hyξ)).elim
    · exact Or.inl (toColex.injective h)
    · exact Or.inr (asc_iff.mpr h)
  obtain ⟨m, hm, hpm⟩ := succ_eq_carry hE' hyE' hsy
  obtain ⟨him, hwy⟩ := carry_inj hm
  rw [← him] at hpm
  have hpi := hpm (by omega)
  refine hsep y hyE' (y.filter (· < i)) hpi.1 (fun l hl => ?_) (fun l hl => ?_) ?_
    (filter_filter_lt y i).symm
  · exact (hwy l hl).symm.trans (hwz l (by omega))
  · simp [not_lt.mpr hl]
  · rw [filter_filter_lt, filter_filter_lt, hθi]
    exact le_pred hpi (hθ' i (by omega)) (asc_iff.mp (hθ i (by omega)).2.1)

end MetaMathlibExt
