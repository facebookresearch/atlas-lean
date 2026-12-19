/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import MathlibExt.Probability.FiniteStatisticalDistance
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Linear extraction from coordinate-fixing sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209. The exercise asks for a ternary symbol-fixing extractor with a
prescribed approximate-output guarantee. The finite-field linear ensemble examined here has an
exact affine output law, not that ternary construction.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.FreeCoordinateExtraction

open Finset LinearMap Module
open MathlibExt.Probability.MarkovMixing (tvDist)
open MathlibExt.Probability.FiniteStatisticalDistance (sum_min_eq_one_sub_tvDist)

variable {F : Type*} [Field F] {n m : ℕ}

/-- **Restricted column map.** For a set $S$ of free coordinates, weight its columns by the
free values and sum in the output space. This is linear in the free assignment, including
when $S$ is empty and the domain has dimension zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209, specifies free versus fixed symbols; the restricted linear map
is introduced here for field-valued extraction. -/
def columns (A : Fin n → Fin m → F) (S : Finset (Fin n)) : (S → F) →ₗ[F] (Fin m → F) :=
  ∑ i : S, (LinearMap.proj (R := F) (φ := fun _ : S ↦ F) i).smulRight (A i)

private lemma columns_apply (A : Fin n → Fin m → F) (S : Finset (Fin n)) (u : S → F) :
    columns A S u = ∑ i : S, u i • A i := by simp [columns, LinearMap.sum_apply]

/-- **Completed word.** Replace only the designated coordinates of the fixed word by the
independent field symbols. This construction concerns coordinate subsets, not arbitrary unknown
affine input subspaces of a prescribed dimension.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209, specifies independent uniform free symbols. Here a uniform tuple
of field values parametrizes all completions exactly once. -/
def fill (S : Finset (Fin n)) (fixed : Fin n → F) (u : S → F) (i : Fin n) : F :=
  if h : i ∈ S then u ⟨i,h⟩ else fixed i

/-- **Affine form of the actual output.** On a completed word, ordinary matrix evaluation
splits into the sum of the fixed-column contribution and the restricted linear image.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209, asks about deterministic extraction. This affine decomposition
of a field-linear map is the starting point here. -/
theorem evaluation (A : Fin n → Fin m → F) (S : Finset (Fin n)) (fixed : Fin n → F) (u : S → F) :
    (∑ i, fill S fixed u i • A i) = (∑ i ∈ Sᶜ, fixed i • A i) + columns A S u := by
  rw [← sum_add_sum_compl S (fun i ↦ fill S fixed u i • A i), add_comm, columns_apply]
  congr 1
  · apply sum_congr rfl; intro i hi; simp [fill, mem_compl.mp hi]
  · rw [← sum_coe_sort S]; apply sum_congr rfl; intro i _; simp [fill, i.property]

variable [Fintype F] [DecidableEq F]

/-- **Output atom for independent uniform free symbols.** Count the assignments leading to
an output and divide by their total number. The shift is the fixed coordinates' contribution;
allowing arbitrary shifts also covers every fixed word.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209, asks for an approximate extractor. This finite atom law models
precisely the different, linear field-output setting. -/
noncomputable def mass (A : Fin n → Fin m → F) (S : Finset (Fin n)) (b y : Fin m → F) : ℝ :=
  (#{u : S → F | b + columns A S u = y} : ℝ) / Fintype.card (S → F)

private lemma total (A : Fin n → Fin m → F) (S : Finset (Fin n)) (b : Fin m → F) :
    ∑ y, mass A S b y = 1 := by
  simp only [mass, ← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  simp [Fintype.card_ne_zero]

omit [DecidableEq F] in
open scoped Classical in
private lemma image_size {S : Finset (Fin n)} (f : (S → F) →ₗ[F] (Fin m → F)) (b : Fin m → F) :
    #{z | z-b ∈ LinearMap.range f} = Fintype.card F ^ finrank F (LinearMap.range f) := by
  classical
  let T := univ.filter (fun z ↦ z-b ∈ LinearMap.range f)
  change T.card = _
  let e : T ≃ LinearMap.range f :=
    ⟨fun i ↦ ⟨i.val-b, (mem_filter.mp i.property).2⟩,
     fun z ↦ ⟨z.val+b, mem_filter.mpr ⟨mem_univ _, by simp [z.property]⟩⟩,
     fun i ↦ by ext1; simp, fun z ↦ by ext1; simp⟩
  rw [← Fintype.card_coe, Fintype.card_congr e, Module.card_eq_pow_finrank (K := F)]

open scoped Classical in
/-- **The exact affine output law.** For a finite field of size $q$ and restricted rank $r$,
a point has probability $1/q^r$ if its difference from the fixed shift belongs to the column
image, and zero otherwise. This includes rank zero and arbitrary prescribed symbols.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209, concerns a walk. Uniformity on an affine image and the rank
formula for map fibers are derived here, not stated by the exercise. -/
theorem affine_law (A : Fin n → Fin m → F) (S : Finset (Fin n)) (b y : Fin m → F) :
    mass A S b y = if y-b ∈ LinearMap.range (columns A S) then
      ((Fintype.card F : ℝ)^finrank F (LinearMap.range (columns A S)))⁻¹ else 0 := by
  classical
  let f := columns A S
  let T := univ.filter (fun z ↦ z-b ∈ LinearMap.range f)
  have hc : T.card = Fintype.card F ^ finrank F (LinearMap.range f) := image_size f b
  have hT : b ∈ T := mem_filter.mpr ⟨mem_univ _, by simp⟩
  have eqv (z : Fin m → F) (hz : z ∈ T) : mass A S b z = mass A S b b := by
    obtain ⟨x,hx⟩ := (mem_filter.mp hz).2
    have he : b + f x = z := by rw [hx]; abel
    unfold mass; congr 1; congr 1
    apply card_nbij' (fun u ↦ u-x) (fun v ↦ v+x)
    · intro u hu; simp only [mem_coe, mem_filter, mem_univ, true_and] at hu ⊢
      change b + f (u-x) = b; rw [map_sub]; change b + f u = z at hu
      have hfu : f u = f x := add_left_cancel (hu.trans he.symm)
      rw [hfu, sub_self, add_zero]
    · intro u hu; simp only [mem_coe, mem_filter, mem_univ, true_and] at hu ⊢
      change b + f (u+x) = z; rw [map_add]; change b + f u = b at hu
      simp_all
    · intro u _; simp
    · intro u _; simp
  have zero (z : Fin m → F) (hz : z ∉ T) : mass A S b z = 0 := by
    unfold mass; apply div_eq_zero_iff.mpr; left; norm_cast; rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr; intro u hu; apply hz
    obtain ⟨_,hu'⟩ := mem_filter.mp hu; apply mem_filter.mpr; refine ⟨mem_univ _, u, ?_⟩
    rw [← hu']; change f u = b + f u - b; abel
  have hp z : mass A S b z = if z ∈ T then mass A S b b else 0 := by
    split_ifs with h; exacts [eqv z h, zero z h]
  have ht := total A S b
  rw [sum_congr rfl (fun z _ ↦ hp z), ← sum_filter] at ht
  simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul] at ht
  have hn : (0 : ℝ) < T.card := Nat.cast_pos.mpr (card_pos.mpr ⟨b,hT⟩)
  have hv : mass A S b b = (T.card : ℝ)⁻¹ := by
    rw [← one_div]; apply (eq_div_iff hn.ne').mpr; linarith
  rw [hp y, hv, hc]; simp [T, f]

/-- **Rank determines statistical distance.** For a finite field of size $q$, $m$ output
symbols, and a free set with restricted rank $r$, TV from uniform is exactly $1-q^r/q^m$.
This holds for any shift and at $m=0$. The ratio form is $q^{r-m}$ without natural subtraction.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209, asks about approximate extraction over a ternary input alphabet
to bits. This same-field rank-error equality is derived here. -/
theorem distance (A : Fin n → Fin m → F) (S : Finset (Fin n)) (b : Fin m → F) :
    tvDist (mass A S b) (fun _ ↦ ((Fintype.card F : ℝ)^m)⁻¹) =
      1 - (Fintype.card F : ℝ)^finrank F (LinearMap.range (columns A S)) / (Fintype.card F)^m := by
  classical
  let T := univ.filter (fun z ↦ z-b ∈ LinearMap.range (columns A S))
  let q := Fintype.card F; let r := finrank F (LinearMap.range (columns A S))
  have ht : T.card = q^r := image_size (columns A S) b
  have hm : (q : ℝ)^r ≤ (q : ℝ)^m := by
    have h := card_le_univ T; rw [ht] at h; exact_mod_cast (by simpa [q] using h : q^r ≤ q^m)
  let u := ((q : ℝ)^m)⁻¹
  have hu : (∑ _y : Fin m → F, u) = 1 := by simp [u,q,Fintype.card_ne_zero]
  have H := sum_min_eq_one_sub_tvDist (total A S b) hu
  have Hmin y : min (mass A S b y) u = if y ∈ T then u else 0 := by
    rw [affine_law]; by_cases h : y-b ∈ LinearMap.range (columns A S)
    · simp only [T, mem_filter, mem_univ, true_and, h, ↓reduceIte]
      apply min_eq_right; exact inv_anti₀ (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _) hm
    · simp only [T, mem_filter, mem_univ, true_and, h, ↓reduceIte]
      exact min_eq_left (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg q) _))
  simp_rw [Hmin] at H; rw [← sum_filter] at H
  simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, ht, Nat.cast_pow] at H
  change _ = 1 - (q : ℝ)^r / (q : ℝ)^m; rw [div_eq_mul_inv]; dsimp only [u] at *; linarith

/-- **Uniform for a fixed coordinate pattern exactly when onto.** On a finite field the
uniformity test may be made at any one shift. If the restriction is not onto, the output is
not uniform, whatever the fixed symbols.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209, asks for approximate extraction. The surjectivity equivalence is
specific to this exact finite-field model. -/
theorem uniform_iff (A : Fin n → Fin m → F) (S : Finset (Fin n)) (b : Fin m → F) :
    (∀ y, mass A S b y = ((Fintype.card F : ℝ)^m)⁻¹) ↔ Function.Surjective (columns A S) := by
  classical
  constructor
  · intro h z; by_contra hz
    have H := h (z+b); rw [affine_law] at H; simp only [add_sub_cancel_right] at H
    have he : z ∉ LinearMap.range (columns A S) := hz
    rw [ite_eq_right he] at H
    exact (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) m)).ne' H.symm
  · intro h y; rw [affine_law, LinearMap.range_eq_top.mpr h]; simp

omit [Fintype F] [DecidableEq F] in
private lemma onto (A : Fin n → Fin m → F) (S : Finset (Fin n)) :
    Function.Surjective (columns A S) ↔
      ∀ φ : Module.Dual F (Fin m → F), (∀ i ∈ S, φ (A i) = 0) → φ = 0 := by
  classical
  constructor
  · intro h φ hz; apply LinearMap.ext; intro x; obtain ⟨u,rfl⟩ := h x
    simp [columns_apply, map_sum, hz, map_smul]
  · intro h; by_contra hnot
    have hlt := lt_top_iff_ne_top.mpr (fun ht ↦ hnot (LinearMap.range_eq_top.mp ht))
    obtain ⟨φ,hφ,hker⟩ := (LinearMap.range (columns A S)).exists_le_ker_of_lt_top hlt
    apply hφ; apply h; intro i hi
    have he : columns A S (Pi.single (⟨i,hi⟩ : S) (1 : F)) = A i := by
      simp [columns_apply, Pi.single_apply, ite_smul, sum_ite_eq']
    exact hker ⟨_,he⟩

/-- **Uniform extraction for every free set and the dual distance threshold.**
Over a finite field, for $k\le n$, exact uniformity for every choice of $k$ free coordinates and
every fixed word is equivalent to every such restriction being onto. Equivalently, each *nonzero
output functional* must be nonzero on more than $n-k$ columns. In particular a nonzero functional
pulled back to zero is counted, not discarded as a zero codeword. With no nonzero output
functionals the condition is vacuous, correctly covering zero-dimensional output.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209, asks for an approximate walk-based construction. The exact
erasure and dual weight criteria for field-linear output are proved here. -/
theorem threshold (A : Fin n → Fin m → F) (k : ℕ) (hk : k ≤ n) :
    let perfect := ∀ S : Finset (Fin n), S.card = k → ∀ (fixed : Fin n → F) y,
      mass A S (∑ i ∈ Sᶜ, fixed i • A i) y = ((Fintype.card F : ℝ)^m)⁻¹
    let ontoAll := ∀ S : Finset (Fin n), S.card = k → Function.Surjective (columns A S)
    (perfect ↔ ontoAll) ∧ (ontoAll ↔
      ∀ φ : Module.Dual F (Fin m → F), φ ≠ 0 → n-k < #{i | φ (A i) ≠ 0}) := by
  intro perfect ontoAll
  have H : ontoAll ↔ ∀ φ : Module.Dual F (Fin m → F), φ ≠ 0 → n-k < #{i | φ (A i) ≠ 0} := by
    constructor
    · intro h φ hφ; by_contra! hbad
      let zeros := univ.filter fun i ↦ φ (A i) = 0
      have hsum : zeros.card + #{i | φ (A i) ≠ 0} = n := by
        have he : zerosᶜ = univ.filter fun i ↦ φ (A i) ≠ 0 := by ext; simp [zeros]
        rw [← he, card_compl, Fintype.card_fin]; have hs := card_le_univ zeros
        rw [Fintype.card_fin] at hs; omega
      obtain ⟨S,hs,hk'⟩ := exists_subset_card_eq (show k ≤ zeros.card by omega)
      exact hφ ((onto A S).mp (h S hk') φ (fun i hi ↦ (mem_filter.mp (hs hi)).2))
    · intro h S hS; apply (onto A S).mpr; intro φ hz; by_contra hφ
      have H := h φ hφ
      have inc : (univ.filter fun i ↦ φ (A i) ≠ 0) ⊆ Sᶜ := fun i hi ↦
        mem_compl.mpr (fun hs ↦ (mem_filter.mp hi).2 (hz i hs))
      have := card_le_card inc; rw [card_compl, Fintype.card_fin, hS] at this; omega
  have H' : perfect ↔ ontoAll := ⟨fun h S hs ↦ (uniform_iff A S _).mp (h S hs 0),
    fun h S hs fixed ↦ (uniform_iff A S _).mpr (h S hs)⟩
  exact ⟨H',H⟩

omit [Fintype F] [DecidableEq F] in
private lemma linear_form (φ : Module.Dual F (Fin m → F)) (x : Fin m → F) :
    φ x = ∑ j, x j * φ (Pi.single j 1) := by
  classical
  have he : (∑ j, x j • Pi.single j (1 : F)) = x := by
    funext i; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
  rw [← he] at ⊢; rw [map_sum]; simp only [map_smul, smul_eq_mul, he]

/-- **A Vandermonde perfect extractor.** Let $n$ distinct evaluation labels be supplied in a
finite field. Use the first $m$ powers of each label as its column. With at least $m$ free
positions the restricted columns span the whole $m$-symbol output, so the output is exactly
uniform at every fixed assignment. Distinct labels require $n\le |F|$; this is not an
unbounded-length construction over the ternary field, nor a conversion to unbiased bits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209, asks for approximate binary output and hints at a walk. The
exact, field-valued Vandermonde construction below is supplied here. -/
theorem vandermonde (label : Fin n ↪ F) (S : Finset (Fin n)) (hm : m ≤ S.card) :
    let A := fun (i : Fin n) (j : Fin m) ↦ label i ^ (j : ℕ)
    Function.Surjective (columns A S) ∧ ∀ b y, mass A S b y = ((Fintype.card F : ℝ)^m)⁻¹ := by
  classical
  intro A
  have hs : Function.Surjective (columns A S) := by
    apply (onto A S).mpr; intro φ hz
    obtain ⟨T,hTS,hcard⟩ := exists_subset_card_eq hm
    let e : Fin m ≃ T := Fintype.equivOfCardEq (by simp [hcard])
    let a (j : Fin m) := label (e j).val
    have ha : Function.Injective a := label.injective.comp (Subtype.val_injective.comp e.injective)
    let c (j : Fin m) := φ (Pi.single j 1)
    have hzero : c = 0 := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero ha (fun j ↦ by
      have H := hz (e j).val (hTS (e j).property)
      rw [linear_form φ] at H; exact H)
    apply LinearMap.ext; intro x; rw [linear_form]; change (∑ j, x j * c j) = 0
    simp [hzero]
  exact ⟨hs, fun b ↦ (uniform_iff A S b).mpr hs⟩

omit [Field F] [Fintype F] [DecidableEq F] in
/-- **Distinct completions from the free tuples.** Free values are recovered by reading the
completed word on the selected positions, including the empty free-set case.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209, specifies independent free symbols. This injective
parametrization verifies that a uniform free tuple does not weight words twice. -/
theorem fill_injective (S : Finset (Fin n)) (fixed : Fin n → F) :
    Function.Injective (fill S fixed) := by
  intro u v h; funext i; simpa [fill, i.property] using congrFun h i.val

end MathlibExt.InformationTheory.FreeCoordinateExtraction
