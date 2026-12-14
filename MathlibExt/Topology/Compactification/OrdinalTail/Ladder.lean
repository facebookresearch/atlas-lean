/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OrdinalTail.Cap
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic

/-!
# A marked clopen ladder at countable cofinality
-/

public noncomputable section

open Set Function Filter Ordinal Order Topology Cardinal
open scoped Topology Cardinal Ordinal
namespace Topology.OrdinalTail

universe u v w
variable {o : Ordinal.{u}}

lemma ladder_exists (cnt : o.cof = ℵ₀) : ∃ s : ℕ → Iio o, StrictMono s ∧ IsCofinal (range s) := by
  obtain ⟨g, h⟩ := Ordinal.exists_isFundamentalSeq (o := o) (a := ω) (by simp [cnt])
  let f (n : ℕ) : Iio (ω : Ordinal.{u}) := ⟨n, natCast_lt_omega0 n⟩
  have mono : StrictMono f := fun _ _ lt => (show (_ : Ordinal) < _ from Nat.cast_lt.mpr lt)
  refine ⟨g ∘ f, h.strictMono.comp mono, ?_⟩
  intro x; obtain ⟨_, ⟨t, rfl⟩, hx⟩ := h.isCofinal_range x
  obtain ⟨n, eq⟩ := lt_omega0.mp t.property
  exact ⟨_, ⟨n, rfl⟩, show x ≤ g (f n) by rwa [← (show t = f n from Subtype.ext eq)]⟩

private lemma slot_exists {s : ℕ → Iio o} (cof : IsCofinal (range s)) (x : Iio o) :
    ∃ n, x ≤ s n := by
  obtain ⟨_, ⟨n, rfl⟩, le⟩ := cof x; exact ⟨n, le⟩

noncomputable def slot {s : ℕ → Iio o} (cof : IsCofinal (range s)) (x : Iio o) : ℕ := by
  classical exact Nat.find (slot_exists cof x)

lemma slot_spec {s : ℕ → Iio o} (cof : IsCofinal (range s)) (x : Iio o) (n : ℕ) :
    slot cof x = n ↔ x ≤ s n ∧ ∀ m < n, ¬ x ≤ s m := by
  classical exact Nat.find_eq_iff _

lemma slot_mark {s : ℕ → Iio o} (mono : StrictMono s) (cof : IsCofinal (range s)) (n : ℕ) :
    slot cof (s n) = n := (slot_spec ..).mpr ⟨le_rfl, fun _ h => (mono h).not_ge⟩

lemma slot_cont {s : ℕ → Iio o} (cof : IsCofinal (range s)) : Continuous (slot cof) := by
  classical
  apply continuous_discrete_rng.mpr; intro n
  have e : slot cof ⁻¹' {n} = (Subtype.val ⁻¹' Iic (s n).val) ∩
      ⋂ i ∈ Finset.range n, Subtype.val ⁻¹' Ioi (s i).val := by
    ext x; simp only [mem_preimage, mem_singleton_iff, slot_spec, mem_inter_iff, mem_iInter,
      Finset.mem_range, mem_Iic, mem_Ioi, not_le]; rfl
  rw [e]; exact (SuccOrder.isOpen_Iic.preimage continuous_subtype_val).inter
    (isOpen_biInter_finset fun _ _ => isOpen_Ioi.preimage continuous_subtype_val)

lemma ladder_tendsto {s : ℕ → Iio o} (mono : Monotone s) (cof : IsCofinal (range s)) :
    Tendsto s atTop atTop := by
  exact mono.tendsto_atTop_atTop (slot_exists cof)

/-- **A countable-cofinality ordinal segment retracts onto an escaping discrete ladder.**
For an ordinal of countably infinite cofinality there are a strictly increasing cofinal
sequence of marked points below its endpoint and a continuous map back to the discrete
natural numbers. The latter takes the $n$th mark exactly to $n$.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Kx, printed p. 102, for context on compactifications only.
The ordinal statement here is derived. -/
theorem clopen_ladder (cnt : o.cof = ℵ₀) : ∃ s : ℕ → Iio o, ∃ r : C(Iio o, ℕ),
    StrictMono s ∧ IsCofinal (range s) ∧ LeftInverse r s := by
  obtain ⟨s, m, c⟩ := ladder_exists cnt
  exact ⟨s, ⟨slot c, slot_cont c⟩, m, c, slot_mark m c⟩

end Topology.OrdinalTail
