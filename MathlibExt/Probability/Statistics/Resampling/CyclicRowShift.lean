/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Probability.UniformOn
public import MathlibExt.Probability.Statistics.MultipleTesting.PermutationPValue

/-!
# Cyclic shifts of a real measurement matrix

Columns are indexed in cyclic order, starting at zero. A vector of offsets shifts each row
individually; a constant vector shifts *all* columns together. The uniform law on offsets
induces the uniform law on distinct shifted matrices, even for periodic rows.

Source: V. Walter, F. A. Wright and A. B. Nobel, *Consistent testing for recurrent genomic
aberrations*, Biometrika 102 (2015), §§2.1–2.4. https://doi.org/10.1093/biomet/asv046
-/

@[expose] public section

namespace MathlibExt.Statistics.CyclicShift

open Finset MeasureTheory ProbabilityTheory

variable {n m : ℕ} [NeZero m]

/-- Shift each row left by its own offset, with addition modulo the number of columns. -/
def shift (k : Fin n → Fin m) (X : Fin n → Fin m → ℝ) (i : Fin n) (j : Fin m) : ℝ :=
  X i (j + k i)

@[simp] theorem shift_zero (X : Fin n → Fin m → ℝ) : shift 0 X = X := by
  funext i j
  simp [shift]

theorem shift_shift (k l : Fin n → Fin m) (X : Fin n → Fin m → ℝ) :
    shift k (shift l X) = shift (k + l) X := by
  funext i j
  simp [shift, add_assoc]

theorem shift_neg_cancel (k : Fin n → Fin m) (X : Fin n → Fin m → ℝ) :
    shift (-k) (shift k X) = X := by simp [shift_shift]

/-- The multiset of cyclically adjacent pairs in each row is preserved, including the pair
across the last/first boundary. This does not assert preservation of all *linear* adjacencies. -/
theorem cyclicPairs_shift (k : Fin n → Fin m) (X : Fin n → Fin m → ℝ) (i : Fin n) :
    univ.val.map (fun j => (shift k X i j, shift k X i (j + 1))) =
      univ.val.map (fun j => (X i j, X i (j + 1))) := by
  let e := (Equiv.addRight (k i)).toEmbedding
  have h (j : Fin m) : (shift k X i j, shift k X i (j + 1)) = (X i (e j), X i (e j + 1)) := by
    simp [shift, e, add_right_comm]
  rw [show (fun j => (shift k X i j, shift k X i (j + 1))) =
        (fun j => (X i j, X i (j + 1))) ∘ e from funext h,
    ← Multiset.map_map]
  change ((univ.map e).val.map _) = _
  simp [e]

/-- Invariance under a *single* shift applied to every row. -/
def SynchronizedInvariant (T : (Fin n → Fin m → ℝ) → ℝ) : Prop :=
  ∀ X k, T (shift (fun _ => k) X) = T X

omit [NeZero m] in
/-- A common column score followed by a cyclically invariant aggregation is invariant. -/
theorem synchronizedInvariant_aggregate {β : Type*} (h : (Fin n → ℝ) → β)
    (g : (Fin m → β) → ℝ) (hg : ∀ y k, g (fun j => y (j + k)) = g y) :
    SynchronizedInvariant (fun X => g fun j => h fun i => X i j) :=
  fun X k => hg (fun j => h fun i => X i j) k

/-- Largest column total. -/
noncomputable def maxColumnSum (X : Fin n → Fin m → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun j => ∑ i, X i j

/-- Smallest column total. Use its negative in an upper-tail test for small totals. -/
noncomputable def minColumnSum (X : Fin n → Fin m → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun j => ∑ i, X i j

theorem synchronizedInvariant_maxColumnSum :
    SynchronizedInvariant (maxColumnSum (n := n) (m := m)) := by
  apply synchronizedInvariant_aggregate (fun v => ∑ i, v i) (fun y => univ.sup' univ_nonempty y)
  intro y k
  simpa using sup'_comp_eq_map (f := (Equiv.addRight k).toEmbedding) y univ_nonempty

theorem synchronizedInvariant_minColumnSum :
    SynchronizedInvariant (minColumnSum (n := n) (m := m)) := by
  apply synchronizedInvariant_aggregate (fun v => ∑ i, v i) (fun y => univ.inf' univ_nonempty y)
  intro y k
  simpa using inf'_comp_eq_map (f := (Equiv.addRight k).toEmbedding) y univ_nonempty

open scoped Classical in
/-- The distinct matrices obtained from all vectors of row offsets. -/
noncomputable def orbit (X : Fin n → Fin m → ℝ) : Finset (Fin n → Fin m → ℝ) :=
  univ.image fun k => shift k X

open scoped Classical in
private theorem fiber_card (X : Fin n → Fin m → ℝ) (k : Fin n → Fin m) :
    (univ.filter fun l => shift l X = X).card =
      (univ.filter fun l => shift l X = shift k X).card := by
  apply Finset.card_equiv (Equiv.addRight k)
  intro l
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight]
  rw [add_comm l k, ← shift_shift]
  constructor
  · exact congrArg (shift k)
  · intro h
    simpa [shift_shift] using congrArg (shift (-k)) h

open scoped Classical in
private theorem count_preimage (X : Fin n → Fin m → ℝ) (s : Finset (Fin n → Fin m → ℝ))
    (hs : s ⊆ orbit X) :
    (univ.filter fun k => shift k X ∈ s).card =
      s.card * (univ.filter fun k => shift k X = X).card := by
  rw [← sum_card_fiberwise_eq_card_filter univ s (fun k => shift k X)]
  apply sum_const_nat
  intro Y hY
  obtain ⟨k, _, rfl⟩ := mem_image.mp (hs hY)
  exact (fiber_card X k).symm

open scoped Classical in
/-- The uniform offset probability of any event equals its fraction of the distinct orbit.
Every orbit point has the same multiplicity, that of the original matrix's stabilizer. -/
theorem offset_fraction_eq_orbit_fraction (X : Fin n → Fin m → ℝ)
    (A : (Fin n → Fin m → ℝ) → Prop) :
    ((univ.filter fun k => A (shift k X)).card : ℝ) / Fintype.card (Fin n → Fin m) =
      (((orbit X).filter A).card : ℝ) / (orbit X).card := by
  have mem (k : Fin n → Fin m) : shift k X ∈ orbit X := mem_image_of_mem _ (mem_univ k)
  have total := count_preimage X (orbit X) (Subset.rfl)
  have hits := count_preimage X ((orbit X).filter A) (filter_subset _ _)
  simp only [mem_filter, mem, true_and, filter_true, card_univ] at total hits
  have hd : (0 : ℝ) < Fintype.card (Fin n → Fin m) := by exact_mod_cast Fintype.card_pos
  have ho : (0 : ℝ) < (orbit X).card := by exact_mod_cast card_pos.mpr ⟨_, mem 0⟩
  apply (div_eq_div_iff hd.ne' ho.ne').2
  exact_mod_cast (show (univ.filter fun k => A (shift k X)).card * (orbit X).card =
      ((orbit X).filter A).card * Fintype.card (Fin n → Fin m) by
    rw [hits, total]
    ac_rfl)

open scoped Classical in
private theorem uniformOn_real (α : Type*) [MeasurableSpace α] [MeasurableSingletonClass α]
    (s : Finset α) (A : Set α) :
    (uniformOn (s : Set α)).real A = ((s.filter (· ∈ A)).card : ℝ) / s.card := by
  classical
  let t := s.filter (· ∈ A)
  have ht : (t : Set α) = (s : Set α) ∩ A := by ext; simp [t]
  have hst : s ∩ t = t := Finset.inter_eq_right.mpr (filter_subset _ _)
  rw [measureReal_def, ← uniformOn_inter_self s.finite_toSet, ← ht,
    uniformOn_apply_finset, hst, ENNReal.toReal_div]
  simp [t]

omit [NeZero m] in
/-- Independent uniform row offsets are jointly uniform over the product of cyclic groups. -/
theorem uniform_offsets_eq_product :
    uniformOn (Set.univ : Set (Fin n → Fin m)) =
      Measure.pi (fun _ : Fin n => uniformOn (Set.univ : Set (Fin m))) := by
  simpa using (uniformOn_pi (f := fun _ : Fin n => (Set.univ : Set (Fin m))))

/-- Pushing the uniform law on offsets through the shift gives uniform mass to distinct
matrices, not mass `1 / m^n` to each distinct matrix in the presence of collisions. -/
theorem map_shift_uniformOn (X : Fin n → Fin m → ℝ) :
    (uniformOn Set.univ).map (fun k => shift k X) = uniformOn (orbit X : Set _) := by
  classical
  have hne : (orbit X).Nonempty := ⟨_, mem_image_of_mem _ (mem_univ (0 : Fin n → Fin m))⟩
  let := isProbabilityMeasure_uniformOn (orbit X).finite_toSet hne.to_set
  ext A hA
  rw [Measure.map_apply (measurable_of_finite _) hA]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (uniformOn Set.univ).real ((fun k => shift k X) ⁻¹' A) = _
  rw [← Finset.coe_univ, uniformOn_real]
  change _ = (uniformOn (orbit X : Set _)).real A
  rw [uniformOn_real]
  simpa only [Finset.card_univ, Set.mem_preimage] using
    offset_fraction_eq_orbit_fraction X (· ∈ A)

/-- Exact inclusive upper-tail probability on distinct cyclic shifts of the fixed matrix. -/
noncomputable def exactTail (T : (Fin n → Fin m → ℝ) → ℝ) (X : Fin n → Fin m → ℝ) : ℝ :=
  (((orbit X).filter fun Y => T X ≤ T Y).card : ℝ) / (orbit X).card

theorem exactTail_eq_offset_fraction (T : (Fin n → Fin m → ℝ) → ℝ) (X : Fin n → Fin m → ℝ) :
    exactTail T X = ((univ.filter fun k => T X ≤ T (shift k X)).card : ℝ) /
      Fintype.card (Fin n → Fin m) :=
  (offset_fraction_eq_orbit_fraction X (fun Y => T X ≤ T Y)).symm

omit [NeZero m] in
/-- With no collisions the distinct-orbit denominator is the full number of offset vectors. -/
theorem card_orbit_of_injective (X : Fin n → Fin m → ℝ)
    (h : Function.Injective fun k => shift k X) : (orbit X).card = m ^ n := by
  simp [orbit, card_image_of_injective _ h]

/-- The multiplicative presentation of the additive offset group, acting by row shifts.
The action is explicit so that it does not override pointwise instances on function spaces. -/
@[instance_reducible] def rowAction :
    MulAction (Multiplicative (Fin n → Fin m)) (Fin n → Fin m → ℝ) where
  smul k := shift k.toAdd
  one_smul := shift_zero
  mul_smul k l X := (shift_shift k.toAdd l.toAdd X).symm

/-- The finite-group permutation tail for the row-shift action equals the distinct-orbit tail.
This identifies the statistic; it does not assume an invariant data law. -/
theorem exactTail_eq_permutationPValue (T : (Fin n → Fin m → ℝ) → ℝ) (X : Fin n → Fin m → ℝ) :
    letI := rowAction (n := n) (m := m)
    exactTail T X = MathlibExt.Probability.Statistics.MultipleTesting.permutationPValue
      (Multiplicative (Fin n → Fin m)) T X := by
  rw [exactTail_eq_offset_fraction,
    MathlibExt.Probability.Statistics.MultipleTesting.permutationPValue]
  congr 2
  · apply Finset.card_equiv Multiplicative.ofAdd
    intro k
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and]
    rfl
  · exact Fintype.card_congr Multiplicative.ofAdd

theorem exactTail_eq_measure (T : (Fin n → Fin m → ℝ) → ℝ) (X : Fin n → Fin m → ℝ) :
    exactTail T X = (uniformOn (Set.univ : Set (Fin n → Fin m))).real
      {k | T X ≤ T (shift k X)} := by
  rw [exactTail_eq_offset_fraction, ← Finset.coe_univ, uniformOn_real]
  simp only [Set.mem_ofPred_eq, Finset.card_univ]

end MathlibExt.Statistics.CyclicShift
