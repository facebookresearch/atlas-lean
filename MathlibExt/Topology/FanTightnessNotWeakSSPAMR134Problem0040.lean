/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.SelectionPrinciplesShared
import MathlibExt.Topology.MonotonicNotWeakSSPAMR134Problem0041

/-!
# Fan tightness of `C_p(X)` and weak sequence selection

This module defines countable fan tightness at every point and the proposed implication to weak
sequence selection for sets of reals. Compactness of finite powers gives countable fan tightness
of `C_p(X)` for nonempty compact `X`. Combining this with the Cantor set's failure of weak sequence
selection refutes the implication.

Following the source's convention (Section 2.3), `X` ranges over sets of reals. `C_p(X)` is the set
of continuous real functions on `X` with the pointwise topology. Countable fan tightness is the
source's Section 15 definition (at every point). The sequence selection property asks, for every
sequence of sequences `(f^n_k)_k` in `C_p(X)` converging to `𝟎`, for indices `k_n` with `f^n_{k_n} →
𝟎`; the weak version only asks that `𝟎` be in the closure of `{f^n_{k_n} : n}`.

## References

* B. Tsaban, Selection principles in mathematics: A milestone of open problems, Note di
  Matematica 22 (2003/2004), arXiv:math/0312182, Problem 15.3 (M. Scheepers, Proc. Amer. Math. Soc.
  125 (1997), Problem 1).
* M. Sakai, The sequence selection properties of C_p(X), Topology Appl. 154 (2007), 552-560,
  doi:10.1016/j.topol.2006.07.008.
-/

@[expose] public section

open Set Filter Topology MathlibExt.Topology.SelectionPrinciplesShared

namespace MathlibExt.Topology.FanTightnessNotWeakSSPAMR134Problem0040Wanted

/-- Countable fan tightness (Arhangel'skiĭ): for every point `y` and sets `Aₙ` with `y` in the
closure of each `Aₙ`, there are finite `Fₙ ⊆ Aₙ` with `y` in the closure of `⋃ₙ Fₙ`. -/
def HasCountableFanTightness (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ y : Y, ∀ A : ℕ → Set Y, (∀ n, y ∈ closure (A n)) →
    ∃ F : ℕ → Finset Y, (∀ n, (F n : Set Y) ⊆ A n) ∧ y ∈ closure (⋃ n, (F n : Set Y))

/-- Tsaban, Milestone Problem 15.3 (Scheepers): for every set of reals `X`, countable fan tightness
of `C_p(X)` implies the weak sequence selection property of `C_p(X)`. -/
def fanTightnessImpliesWeakSSP : Prop :=
  ∀ X : Set ℝ, HasCountableFanTightness (Cp X) → HasWeakSSP X

private theorem hasCountableFanTightness_of_compactSpace (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] : HasCountableFanTightness (Cp X) := by
  classical
  intro y A hA
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hselect (n : ℕ) : ∃ F : Finset (Cp X), (F : Set (Cp X)) ⊆ A n ∧
      ∀ x : Fin n → X, ∃ f ∈ F, ∀ i, dist (f.1 (x i)) (y.1 (x i)) < ε n := by
    let U (f : A n) : Set (Fin n → X) :=
      {x | ∀ i, dist (f.1.1 (x i)) (y.1 (x i)) < ε n}
    have hopen (f : A n) : IsOpen (U f) := by
      simp only [U, Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt ((f.1.2.comp (continuous_apply i)).dist
          (y.2.comp (continuous_apply i))) continuous_const
    have hcover : (Set.univ : Set (Fin n → X)) ⊆ ⋃ f, U f := by
      intro x _
      let V : Set (Cp X) := {f | ∀ i : Fin n, dist (f.1 (x i)) (y.1 (x i)) < ε n}
      have hV : IsOpen V := by
        simp only [V, Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i =>
          isOpen_lt (((continuous_apply (x i)).comp continuous_subtype_val).dist
            continuous_const) continuous_const
      have hy : y ∈ V := by simpa [V] using fun _ : Fin n => hε n
      obtain ⟨f, hfV, hfA⟩ := mem_closure_iff.mp (hA n) V hV hy
      exact Set.mem_iUnion.mpr ⟨⟨f, hfA⟩, hfV⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
    refine ⟨t.image Subtype.val, ?_, ?_⟩
    · intro f hf
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hf
      exact g.2
    · intro x
      obtain ⟨g, hgt, hg⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
      exact ⟨g.1, Finset.mem_image.mpr ⟨g, hgt, rfl⟩, hg⟩
  choose F hFA hF using hselect
  refine ⟨F, hFA, mem_closure_iff_nhds.mpr ?_⟩
  intro V hV
  obtain ⟨W, hW, hWV⟩ := (mem_nhds_subtype {f : X → ℝ | Continuous f} y V).mp hV
  rw [nhds_pi, Filter.mem_pi'] at hW
  obtain ⟨I, t, ht, hIt⟩ := hW
  have hballs (x : X) : ∃ r > 0, Metric.ball (y.1 x) r ⊆ t x :=
    Metric.mem_nhds_iff.mp (ht x)
  choose r hr hrt using hballs
  have hsmall : ∀ᶠ n in atTop, ∀ x ∈ I, ε n < r x :=
    (Filter.eventually_all_finset I).mpr fun x _ =>
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (hr x))
  obtain ⟨n, hn, hnr⟩ := ((eventually_ge_atTop I.card).and hsmall).exists
  let e : I ↪ Fin n := I.equivFin.toEmbedding.trans (Fin.castLEEmb hn)
  let x : Fin n → X := Function.extend e Subtype.val (fun _ => Classical.choice ‹Nonempty X›)
  obtain ⟨f, hfF, hf⟩ := hF n x
  refine ⟨f, hWV (hIt ?_), Set.mem_iUnion.mpr ⟨n, hfF⟩⟩
  intro z hz
  have hx : x (e ⟨z, hz⟩) = z := e.injective.extend_apply _ _ _
  apply hrt z
  change dist (f.1 z) (y.1 z) < r z
  simpa only [hx] using (hf (e ⟨z, hz⟩)).trans (hnr z hz)

/--
Resolved false: Sakai proved that `C_p(X)` has the weak sequence selection property only when `X` is
zero-dimensional, so `C_p([0, 1])` lacks it, while `C_p([0, 1])` has countable fan tightness (all
finite powers of `[0, 1]` are compact; Arkhangel'skiĭ's theorem in the source's Section 15); the
problem list's Notes added in proof record the negative answer. Source: B. Tsaban, Selection
principles in mathematics: A milestone of open problems, Note di Matematica 22 (2003/2004),
arXiv:math/0312182, Problem 15.3 (M. Scheepers, Proc. Amer. Math. Soc. 125 (1997), Problem 1);
resolution: M. Sakai, The sequence selection properties of C_p(X), Topology Appl. 154 (2007),
552-560, doi:10.1016/j.topol.2006.07.008, zbMATH review Zbl 1109.54014 (T. Natkaniec): if C_p(X) has
the weak sequence selection property then X is zero-dimensional, so C_p([0,1]) does not have it,
which solves problems of Scheepers; the problem list's Notes added in proof: 'Sakai also settled
Problems 15.3 and 15.4 in the negative', https://doi.org/10.1016/j.topol.2006.07.008.
-/
public theorem fanTightnessImpliesWeakSSP_refuted : ¬ fanTightnessImpliesWeakSSP := by
  intro h
  let _ : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  let _ : Nonempty cantorSet := ⟨cantorSetHomeomorphNatToBool.symm (fun _ => false)⟩
  exact MathlibExt.Topology.MonotonicNotWeakSSPAMR134Problem0041Wanted.cantorSet_not_hasWeakSSP
    (h cantorSet (hasCountableFanTightness_of_compactSpace cantorSet))

end MathlibExt.Topology.FanTightnessNotWeakSSPAMR134Problem0040Wanted
