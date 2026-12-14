/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.SupportIdealCube.Blocks
public import Mathlib.Basic.Denumerable
import Mathlib.Tactic

/-!
# Reading the first missing bit
-/

public noncomputable section

open Set Function Filter Topology Order
open scoped Topology
namespace Topology.SupportIdealCube

variable {A : Type*}
local notation "B" => A → Bool
local notation "X(" J ")" => {x : B // x ⁻¹' singleton true ∈ J}

variable {J : Order.Ideal (Set A)}

lemma missing_range (fin : AdmitsFinite J) (bad : ¬ AdmitsCountable J) :
    ∃ e : ℕ ↪ A, range e ∉ J := by
  classical
  obtain ⟨S, cnt, no⟩ : ∃ S : Set A, S.Countable ∧ S ∉ J := by simpa [AdmitsCountable] using bad
  have : Countable S := cnt.to_subtype
  have : Infinite S := (show S.Infinite from fun h => no (fin S h)).to_subtype
  obtain ⟨d⟩ : Nonempty (ℕ ≃ S) := inferInstance
  let e := d.toEmbedding.trans (Embedding.subtype _)
  have eq : range e = S := by
    ext i; constructor
    · rintro ⟨n, rfl⟩; exact (d n).property
    · intro hi; exact ⟨d.symm ⟨i, hi⟩, congrArg Subtype.val (d.apply_symm_apply _)⟩
  exact ⟨e, eq ▸ no⟩

private lemma missing_exists {e : ℕ ↪ A} (no : range e ∉ J) (x : X(J)) :
    ∃ n, x.val (e n) = false := by
  by_contra! h; apply no; apply J.lower _ x.property
  rintro _ ⟨n, rfl⟩; exact Bool.eq_true_of_not_eq_false (h n)

def firstMissing {e : ℕ ↪ A} (no : range e ∉ J) (x : X(J)) : ℕ := Nat.find (missing_exists no x)

lemma missing_spec {e : ℕ ↪ A} (no : range e ∉ J) (x : X(J)) (n : ℕ) :
    firstMissing no x = n ↔ x.val (e n) = false ∧ ∀ k < n, x.val (e k) ≠ false := Nat.find_eq_iff _

lemma missing_cont {e : ℕ ↪ A} (no : range e ∉ J) : Continuous (firstMissing no) := by
  classical apply continuous_discrete_rng.mpr; intro n
  have eq : firstMissing no ⁻¹' {n} = {x : X(J) | x.val (e n) = false} ∩
      ⋂ k ∈ Finset.range n, {x : X(J) | x.val (e k) ≠ false} := by
    ext x; simp only [mem_preimage, mem_singleton_iff, missing_spec, mem_inter_iff, mem_iInter,
      mem_ofPred_eq, Finset.mem_range]
  rw [eq]; apply IsOpen.inter
  · exact (isOpen_discrete ({false} : Set Bool)).preimage
      ((continuous_apply (A := fun _ : A => Bool) (e n)).comp continuous_subtype_val)
  · apply isOpen_biInter_finset; intro i _
    exact isOpen_ne_fun ((continuous_apply _).comp continuous_subtype_val) continuous_const

abbrev initialBits (e : ℕ ↪ A) (n : ℕ) : Set A := e '' (Finset.range n : Set ℕ)
lemma missing_marks (fin : AdmitsFinite J) {e : ℕ ↪ A} (no : range e ∉ J) :
    ∃ s : ℕ → X(J), (∀ n, firstMissing no (s n) = n) ∧
    Tendsto (fun n => (s n).val) atTop (𝓝 (range e).boolIndicator) := by
  classical
  let s (n : ℕ) : X(J) := ⟨(initialBits e n).boolIndicator, by
    rw [preimage_boolIndicator_true]; exact fin _ ((Finset.range n).finite_toSet.image _)⟩
  have bits (k n : ℕ) : e k ∈ initialBits e n ↔ k < n := by simp [initialBits, e.injective.eq_iff]
  refine ⟨s, ?_, ?_⟩
  · intro n; apply (missing_spec ..).mpr; constructor
    · exact ((initialBits e n).notMem_iff_boolIndicator _).mp (fun h => (bits n n).mp h |>.false)
    · intro k hk
      have one : (s n).val (e k) = true :=
        ((initialBits e n).mem_iff_boolIndicator _).mp ((bits ..).mpr hk)
      rw [one]; decide
  · apply tendsto_pi_nhds.mpr; intro i; apply tendsto_nhds_of_eventually_eq
    by_cases hi : i ∈ range e
    · obtain ⟨k, rfl⟩ := hi
      filter_upwards [eventually_gt_atTop k] with n hn
      exact (((initialBits e n).mem_iff_boolIndicator _).mp ((bits ..).mpr hn)).trans
        (((range e).mem_iff_boolIndicator _).mp (mem_range_self k)).symm
    · exact Eventually.of_forall fun n => (((initialBits e n).notMem_iff_boolIndicator _).mp
        (fun v => hi (image_subset_range _ _ v))).trans
          (((range e).notMem_iff_boolIndicator _).mp hi).symm

/-- **A missing countable support yields an escaping natural-number observation.**
Suppose the ideal contains all finite sets but not every countable set. There is a continuous
natural-number observation and a sequence of supported points on which it reads every index
exactly. In the full Boolean cube the sequence converges to a point outside the subspace.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20′4, 20.G–H and 20.15, printed p. 109, for context on binary product topologies only.
The ideal-level statement here is derived. -/
theorem missing_observation (fin : AdmitsFinite J) (bad : ¬ AdmitsCountable J) :
    ∃ r : C(X(J), ℕ), ∃ s : ℕ → X(J), ∃ z : B, support z ∉ J ∧ LeftInverse r s ∧
      Tendsto (fun n => (s n).val) atTop (𝓝 z) := by
  obtain ⟨e, no⟩ := missing_range fin bad; obtain ⟨s, marks, lim⟩ := missing_marks fin no
  exact ⟨⟨_, missing_cont no⟩, s, _, by simpa only [support, preimage_boolIndicator_true] using no,
    marks, lim⟩

end Topology.SupportIdealCube
