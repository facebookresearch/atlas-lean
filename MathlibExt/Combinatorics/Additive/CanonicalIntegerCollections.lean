/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import MathlibExt.Combinatorics.Additive.AdditiveSystem
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Finsupp.Basic

/-!
# Canonical collections for the integers

The ordered data choose one integer representative of each residue at each place. Scaling the
representatives by the preceding radix product gives the places of a canonical collection.
We sum finitely supported choices from these places, as in `IsAdditiveSystem`. Such a sum is
always direct; its range consists exactly of the integers whose digit-removal trajectories
reach zero. The trajectory uses the ordered presentation, not just the unordered collection.

See Andrei Zabolotskii, *Additive systems for Z are undecidable*,
[doi:10.61091/jcmcc130-16](https://doi.org/10.61091/jcmcc130-16),
Definitions 3.3 and 4.1, Fact (1), Proposition 4.2 and Corollary 4.3. In
[arXiv:2508.17285v2](https://arxiv.org/abs/2508.17285v2) these are Definitions 4–5,
Fact 1, Proposition 1 and Corollary 1.
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Combinatorics.Additive

/-- Ordered mixed-radix data for the integers. At each place the radix is greater than one,
and `digit` selects an integer representative of the input's residue, depending only on that
residue and sending zero to zero. Representatives need not be nonnegative. -/
structure CanonicalIntegerData where
  base : ℕ → ℤ
  one_lt_base : ∀ i, 1 < base i
  digit : ℕ → ℤ → ℤ
  digit_modEq : ∀ i n, digit i n ≡ n [ZMOD base i]
  digit_congr : ∀ i {m n : ℤ}, m ≡ n [ZMOD base i] → digit i m = digit i n
  digit_zero : ∀ i, digit i 0 = 0

namespace CanonicalIntegerData

variable (C : CanonicalIntegerData)

/-- The unscaled set of chosen residue representatives at place `i`. -/
def digitSet (i : ℕ) : Set ℤ := Set.range (C.digit i)

private theorem digit_eq_of_mem {i : ℕ} {d n : ℤ} (hd : d ∈ C.digitSet i)
    (h : d ≡ n [ZMOD C.base i]) : C.digit i n = d := by
  obtain ⟨m, rfl⟩ := hd
  exact (C.digit_congr i ((C.digit_modEq i m).symm.trans h)).symm

/-- Construct ordered mixed-radix data from radices `b i > 1` and integer digit sets `T i`.
Each `T i` contains zero and exactly one representative of every residue class modulo `b i`. -/
noncomputable def ofDigitSets (b : ℕ → ℤ) (hb : ∀ i, 1 < b i) (T : ℕ → Set ℤ)
    (hzero : ∀ i, 0 ∈ T i) (h : ∀ i n, ∃! d, d ∈ T i ∧ d ≡ n [ZMOD b i]) :
    CanonicalIntegerData where
  base := b
  one_lt_base := hb
  digit i n := (h i n).exists.choose
  digit_modEq i n := (h i n).exists.choose_spec.2
  digit_congr i {m n} hmn :=
    (h i n).unique ⟨(h i m).exists.choose_spec.1,
      (h i m).exists.choose_spec.2.trans hmn⟩ (h i n).exists.choose_spec
  digit_zero i := (h i 0).unique (h i 0).exists.choose_spec ⟨hzero i, Int.ModEq.refl _⟩

/-- Constructing a presentation from residue sets recovers those sets as its unscaled digits. -/
theorem digitSet_ofDigitSets (b : ℕ → ℤ) (hb : ∀ i, 1 < b i) (T : ℕ → Set ℤ)
    (hzero : ∀ i, 0 ∈ T i) (h : ∀ i n, ∃! d, d ∈ T i ∧ d ≡ n [ZMOD b i]) (i : ℕ) :
    (ofDigitSets b hb T hzero h).digitSet i = T i := by
  ext d
  constructor
  · rintro ⟨n, rfl⟩
    exact (h i n).exists.choose_spec.1
  · intro hd
    exact ⟨d, (h i d).unique (h i d).exists.choose_spec ⟨hd, Int.ModEq.refl _⟩⟩

/-- The unscaled digits contain precisely one representative of each residue. -/
theorem existsUnique_digit (i : ℕ) (n : ℤ) :
    ∃! d, d ∈ C.digitSet i ∧ d ≡ n [ZMOD C.base i] :=
  ⟨C.digit i n, ⟨⟨n, rfl⟩, C.digit_modEq i n⟩,
    fun _ hd => (C.digit_eq_of_mem hd.1 hd.2).symm⟩

/-- The product of the radices strictly before place `i`. -/
def weight (i : ℕ) : ℤ := ∏ j ∈ Finset.range i, C.base j

private theorem weight_succ (i : ℕ) : C.weight (i + 1) = C.weight i * C.base i :=
  Finset.prod_range_succ _ _

private theorem weight_pos (i : ℕ) : 0 < C.weight i := by
  induction i with
  | zero => simp [weight]
  | succ i ih =>
    rw [weight_succ]
    exact Int.mul_pos ih (lt_trans Int.zero_lt_one (C.one_lt_base i))

/-- The digit set at place `i`, scaled by the product of the radices strictly before `i`. -/
def place (i : ℕ) : Set ℤ := (C.weight i * ·) '' C.digitSet i

/-- The unordered collection of scaled digit sets of an ordered presentation. -/
def collection : Set (Set ℤ) := Set.range C.place

private theorem zero_mem_place (i : ℕ) : 0 ∈ C.place i :=
  ⟨0, ⟨0, C.digit_zero i⟩, mul_zero _⟩

private theorem exists_ne_zero_mem_place (i : ℕ) : ∃ x ∈ C.place i, x ≠ 0 := by
  have h : C.digit i 1 ≠ 0 := by
    intro hzero
    have hmod := C.digit_modEq i 1
    rw [hzero] at hmod
    have hone := Int.emod_eq_of_lt (a := 1) (by decide) (C.one_lt_base i)
    change 0 % C.base i = 1 % C.base i at hmod
    simp [hone] at hmod
  exact ⟨C.weight i * C.digit i 1, ⟨_, ⟨1, rfl⟩, rfl⟩,
    mul_ne_zero (ne_of_gt (C.weight_pos i)) h⟩

/-- One digit-removal step: subtract the chosen representative, then divide by the radix. -/
def step (i : ℕ) (n : ℤ) : ℤ := (n - C.digit i n) / C.base i

/-- The digit-removal maps fix zero. -/
@[simp] theorem step_zero (i : ℕ) : C.step i 0 = 0 := by simp [step, C.digit_zero]

private theorem digit_add_mul_step (i : ℕ) (n : ℤ) :
    C.digit i n + C.base i * C.step i n = n := by
  rw [step, Int.mul_ediv_cancel_of_dvd (Int.modEq_iff_dvd.mp (C.digit_modEq i n))]
  exact add_sub_cancel _ _

private theorem strip {i : ℕ} {d q : ℤ} (hd : d ∈ C.digitSet i) :
    C.digit i (d + C.base i * q) = d ∧ C.step i (d + C.base i * q) = q := by
  have h := C.digit_eq_of_mem hd (Int.modEq_iff_dvd.mpr ⟨q, add_sub_cancel_left _ _⟩)
  exact ⟨h, by simp [step, h, Int.mul_ediv_cancel_left _
    (ne_of_gt (lt_trans Int.zero_lt_one (C.one_lt_base i)))]⟩

/-- The residual at time `k` after applying the first `k` digit-removal maps to `n`. -/
def trajectory (n : ℤ) : ℕ → ℤ
  | 0 => n
  | k + 1 => C.step k (trajectory n k)

/-- The trajectory starts at the given integer. -/
@[simp] theorem trajectory_zero (n : ℤ) : C.trajectory n 0 = n := rfl

/-- To advance the trajectory, strip the next digit at the current place. -/
@[simp] theorem trajectory_succ (n : ℤ) (k : ℕ) :
    C.trajectory n (k + 1) = C.step k (C.trajectory n k) := rfl

/-- Once a trajectory reaches zero, all later residuals are zero. -/
theorem trajectory_eq_zero_of_le {n : ℤ} {k l : ℕ} (hk : C.trajectory n k = 0) (hkl : k ≤ l) :
    C.trajectory n l = 0 := by
  induction l, hkl using Nat.le_induction with
  | base => exact hk
  | succ l _ ih => simp [ih]

private theorem trajectory_prefix (n : ℤ) (k : ℕ) :
    (∑ i ∈ Finset.range k, C.weight i * C.digit i (C.trajectory n i)) +
      C.weight k * C.trajectory n k = n := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [Finset.sum_range_succ, trajectory_succ, weight_succ, add_assoc, mul_assoc,
      ← mul_add, digit_add_mul_step]
    exact ih

private def suffixWeight (i k : ℕ) : ℤ := ∏ j ∈ Finset.range k, C.base (i + j)

-- Horner evaluation of a finite suffix of unscaled digits.
private def value (d : ℕ → ℤ) (i : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => d i + C.base i * value d (i + 1) k

private theorem suffixWeight_succ (i k : ℕ) :
    C.suffixWeight i (k + 1) = C.base i * C.suffixWeight (i + 1) k := by
  rw [suffixWeight, Finset.prod_range_succ', suffixWeight, Nat.add_zero, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [Nat.add_assoc, Nat.add_comm 1 j]

private theorem value_eq_sum (d : ℕ → ℤ) (i k : ℕ) :
    C.value d i k = ∑ j ∈ Finset.range k, C.suffixWeight i j * d (i + j) := by
  induction k generalizing i with
  | zero => simp [value]
  | succ k ih =>
    rw [value, ih, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    simp only [show C.suffixWeight i 0 = 1 by simp [suffixWeight], one_mul, Nat.add_zero]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by
      rw [suffixWeight_succ, mul_assoc, Nat.add_assoc i 1 j, Nat.add_comm 1 j]

private theorem trace_value (d : ℕ → ℤ) (hd : ∀ i, d i ∈ C.digitSet i) {n : ℤ} {N : ℕ}
    (h : C.value d 0 N = n) :
    (∀ i < N, C.digit i (C.trajectory n i) = d i) ∧ C.trajectory n N = 0 := by
  have track (i : ℕ) (hi : i ≤ N) : C.trajectory n i = C.value d i (N - i) := by
    induction i with
    | zero => simpa using h.symm
    | succ i ih =>
      rw [trajectory_succ, ih (Nat.le_of_succ_le hi), show N - i = N - (i + 1) + 1 by omega, value]
      exact (C.strip (hd i)).2
  refine ⟨fun i hi => ?_, by simpa [value] using track N le_rfl⟩
  rw [track i hi.le, show N - i = N - (i + 1) + 1 by omega, value]
  exact (C.strip (hd i)).1

private theorem trace_representation (a : ℕ →₀ ℤ) (ha : ∀ i, a i ∈ C.place i) :
    let n := a.sum fun _ x => x
    (∀ i, a i = C.weight i * C.digit i (C.trajectory n i)) ∧ ∃ N, C.trajectory n N = 0 := by
  classical
  intro n
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range a.support
  have hex (i : ℕ) : ∃ d ∈ C.digitSet i, C.weight i * d = a i := ha i
  choose d hd hda using hex
  have hs : C.value d 0 N = n := by
    dsimp only [n]
    rw [value_eq_sum, Finsupp.sum_of_support_subset a hN (fun _ x => x) (fun _ _ => rfl)]
    have hw (i : ℕ) : C.suffixWeight 0 i = C.weight i := by simp [suffixWeight, weight]
    simp only [Nat.zero_add, hw, hda]
  obtain ⟨hdigit, hzero⟩ := C.trace_value d hd hs
  refine ⟨fun i => ?_, ⟨N, hzero⟩⟩
  by_cases hi : i < N
  · rw [hdigit i hi, hda]
  · have hai : a i = 0 := Finsupp.notMem_support_iff.mp (fun h => hi (Finset.mem_range.mp (hN h)))
    rw [C.trajectory_eq_zero_of_le hzero (Nat.le_of_not_gt hi), C.digit_zero, mul_zero, hai]

/-- The finite sumset of the scaled places, using the same finitely supported choices as
`IsAdditiveSystem`. -/
def sumset : Set ℤ :=
  Set.range (fun a : {a : ℕ →₀ ℤ // ∀ i, a i ∈ C.place i} => a.val.sum fun _ x => x)

/-- The finite sumset of a canonical collection is direct: the weighted digits of a finite
representation are determined by its sum (Zabolotskii, Fact (1) after published Definition 3.3,
also Fact 1 after Definition 4 in arXiv v2). -/
theorem sum_injective :
    Function.Injective (fun a : {a : ℕ →₀ ℤ // ∀ i, a i ∈ C.place i} =>
      a.val.sum fun _ x => x) := by
  intro a b hab
  change a.val.sum (fun _ x => x) = b.val.sum (fun _ x => x) at hab
  apply Subtype.ext
  ext i
  rw [(C.trace_representation a.val a.property).1 i, (C.trace_representation b.val b.property).1 i,
    hab]

private theorem place_injective : Function.Injective C.place := by
  intro i j hij
  by_contra hne
  obtain ⟨x, hx, hxne⟩ := C.exists_ne_zero_mem_place i
  have single_mem (k : ℕ) (hk : x ∈ C.place k) (l : ℕ) :
      Finsupp.single k x l ∈ C.place l := by
    by_cases e : k = l
    · subst l; simpa using hk
    · simpa [Finsupp.single_apply, e] using C.zero_mem_place l
  have h : Finsupp.single i x = Finsupp.single j x :=
    congrArg Subtype.val (C.sum_injective (a₁ := ⟨_, single_mem i hx⟩)
      (a₂ := ⟨_, single_mem j (hij ▸ hx)⟩) (by simp [Finsupp.sum_single_index]))
  have hi := congrArg (fun a : ℕ →₀ ℤ => a i) h
  simp [Ne.symm hne, hxne] at hi

/-- An integer is in the finite sumset if and only if its trajectory reaches zero (and hence
stays zero), as in Zabolotskii's published Proposition 4.2 (Proposition 1 in arXiv v2). -/
theorem mem_sumset_iff (n : ℤ) : n ∈ C.sumset ↔ ∃ N, C.trajectory n N = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact (C.trace_representation a.val a.property).2
  · rintro ⟨N, hN⟩
    let f (i : ℕ) := C.weight i * C.digit i (C.trajectory n i)
    have hf (i : ℕ) (hi : f i ≠ 0) : i ∈ Finset.range N := by
      by_contra hn
      have hz := C.trajectory_eq_zero_of_le hN (Nat.le_of_not_gt (hn ∘ Finset.mem_range.mpr))
      exact hi (by simp [f, hz, C.digit_zero])
    let a := Finsupp.onFinset (Finset.range N) f hf
    have ha (i : ℕ) : a i ∈ C.place i := by
      change f i ∈ C.place i
      exact ⟨_, ⟨C.trajectory n i, rfl⟩, rfl⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    change a.sum (fun _ x => x) = n
    dsimp only [a]
    rw [Finsupp.sum_onFinset _ _ hf _ (fun _ _ => rfl)]
    simpa [f, hN] using C.trajectory_prefix n N

/-- A canonical collection is complete exactly when the trajectory of every integer reaches
zero, as in Zabolotskii's published Corollary 4.3 (Corollary 1 in arXiv v2). -/
theorem isAdditiveSystem_iff : IsAdditiveSystem C.place ↔ ∀ n, ∃ N, C.trajectory n N = 0 := by
  rw [isAdditiveSystem_iff_existsUnique]
  constructor
  · intro h n
    obtain ⟨a, ha, _⟩ := h.2.2.2 n
    exact (C.mem_sumset_iff n).mp ⟨⟨a, ha.1⟩, ha.2⟩
  · intro h
    refine ⟨inferInstance, C.zero_mem_place, C.exists_ne_zero_mem_place, fun n => ?_⟩
    obtain ⟨a, ha⟩ := (C.mem_sumset_iff n).mpr (h n)
    exact ⟨a.val, ⟨a.property, ha⟩, fun b hb =>
      congrArg Subtype.val (C.sum_injective (a₁ := ⟨b, hb.1⟩) (a₂ := a) (hb.2.trans ha.symm))⟩

/-- Completeness is a property of the unordered collection: indexing by the member sets
rather than by their places gives the same additive-system condition. -/
theorem isAdditiveSystem_collection_iff :
    IsAdditiveSystem (fun A : C.collection => A.val) ↔ IsAdditiveSystem C.place := by
  classical
  let e : ℕ ≃ C.collection := Equiv.ofInjective C.place C.place_injective
  have he (i : ℕ) : (e i).val = C.place i := rfl
  have he' (A : C.collection) : C.place (e.symm A) = A.val := by
    rw [← he, e.apply_symm_apply]
  have hzero (A : C.collection) : 0 ∈ A.val := he' A ▸ C.zero_mem_place (e.symm A)
  have hne (A : C.collection) : ∃ x ∈ A.val, x ≠ 0 :=
    he' A ▸ C.exists_ne_zero_mem_place (e.symm A)
  have hreindex (n : ℤ) :
      (∃! a : ℕ →₀ ℤ, (∀ i, a i ∈ C.place i) ∧ a.sum (fun _ x => x) = n) ↔
        ∃! a : C.collection →₀ ℤ, (∀ A, a A ∈ A.val) ∧ a.sum (fun _ x => x) = n := by
    apply (Finsupp.equivCongrLeft e).existsUnique_congr
    intro a
    simp only [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply,
      Finsupp.sum_equivMapDomain, ← he']
    exact and_congr_left fun _ => e.symm.forall_congr_right.symm
  rw [isAdditiveSystem_iff_existsUnique, isAdditiveSystem_iff_existsUnique]
  exact ⟨fun h => ⟨inferInstance, C.zero_mem_place, C.exists_ne_zero_mem_place,
      fun n => (hreindex n).mpr (h.2.2.2 n)⟩,
    fun h => ⟨e.symm.injective.countable, hzero, hne, fun n => (hreindex n).mp (h.2.2.2 n)⟩⟩

end CanonicalIntegerData
end MathlibExt.Combinatorics.Additive
