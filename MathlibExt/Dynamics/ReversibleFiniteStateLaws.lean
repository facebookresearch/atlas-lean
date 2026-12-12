/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.List.TFAE
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.TFAE

/-!
# Reversible deterministic laws on a finite state space

A map `F : S → S` on a finite set of states is read as the discrete-time law `s_{k+1} = F s_k`.
It is reversible, every state having exactly one predecessor, exactly when it is injective, when
it is surjective, when it is a bijection, and when every set of states has a preimage with as
many states. A bijective law splits the states into disjoint cycles, so a positive power of `F`
is the identity, and its real conserved quantities are the functions constant on each cycle:
they form a real algebra whose dimension is the number of cycles. A law that is not injective
has a state with no predecessor and two distinct states with a common successor.

## Main definitions

- `Function.conservedQuantities`: the subalgebra of functions `Q` with `Q ∘ F = Q`.

## Main results

- `Function.reversible_laws_finite_state_space`: the four statements above, for real-valued
  conserved quantities.

## References

- Y. Vorobets, MATH 433 Applied Algebra, Texas A&M University, Spring 2023, Lecture 17 (every
  permutation of a finite set is a product of disjoint cycles) and Lecture 18 (the order of a
  permutation is the least common multiple of its cycle lengths).
- L. Susskind and G. Hrabovsky, *The Theoretical Minimum: What You Need to Know to Start Doing
  Physics*, Basic Books, New York, 2013, Lecture 1 (state diagrams, determinism and
  reversibility, the conservation of information).
-/

public section

namespace Function

open Set

variable {S : Type*}

/-- The conserved quantities of a law `F : S → S` with values in an `R`-algebra `A`: the
functions `Q : S → A` with `Q ∘ F = Q`, as an `R`-subalgebra of all functions `S → A`. -/
@[expose] def conservedQuantities (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    (F : S → S) : Subalgebra R (S → A) where
  carrier := {Q | Q ∘ F = Q}
  mul_mem' {P Q} (hP : P ∘ F = P) (hQ : Q ∘ F = Q) := funext fun s => by
    simp only [comp_apply, Pi.mul_apply]
    rw [show P (F s) = P s from congrFun hP s, show Q (F s) = Q s from congrFun hQ s]
  add_mem' {P Q} (hP : P ∘ F = P) (hQ : Q ∘ F = Q) := funext fun s => by
    simp only [comp_apply, Pi.add_apply]
    rw [show P (F s) = P s from congrFun hP s, show Q (F s) = Q s from congrFun hQ s]
  algebraMap_mem' _ := rfl

@[simp]
theorem mem_conservedQuantities {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {F : S → S} {Q : S → A} : Q ∈ conservedQuantities R A F ↔ Q ∘ F = Q :=
  Iff.rfl

/- For a periodic state, the states on its trajectory are those reached in fewer steps than
its least period. -/
private lemma range_iterate_eq_image (F : S → S) {s : S} (hs : s ∈ periodicPts F) :
    (range fun k : ℕ => F^[k] s) = (fun k => F^[k] s) '' Iio (minimalPeriod F s) := by
  apply Subset.antisymm
  · rintro _ ⟨k, rfl⟩
    exact ⟨k % minimalPeriod F s, Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hs),
      iterate_mod_minimalPeriod_eq⟩
  · rintro _ ⟨k, -, rfl⟩
    exact ⟨k, rfl⟩

/- The trajectory of a periodic state has as many states as its least period. -/
private lemma ncard_range_iterate (F : S → S) {s : S} (hs : s ∈ periodicPts F) :
    (range fun k : ℕ => F^[k] s).ncard = minimalPeriod F s := by
  rw [range_iterate_eq_image F hs, iterate_injOn_Iio_minimalPeriod.ncard_image,
    ← Finset.coe_range, ncard_coe_finset, Finset.card_range]

/- A state on the trajectory of a periodic state has the same trajectory. -/
private lemma range_iterate_eq_of_mem (F : S → S) {s u : S} (hs : s ∈ periodicPts F)
    (hu : u ∈ range fun k : ℕ => F^[k] s) :
    (range fun k : ℕ => F^[k] u) = range fun k : ℕ => F^[k] s := by
  obtain ⟨a, rfl⟩ := hu
  apply Subset.antisymm
  · rintro _ ⟨k, rfl⟩
    exact ⟨k + a, iterate_add_apply F k a s⟩
  · rintro _ ⟨k, rfl⟩
    have hp : 0 < minimalPeriod F s := minimalPeriod_pos_of_mem_periodicPts hs
    have hle : a ≤ minimalPeriod F s * (a + 1) := by nlinarith
    have hper : F^[minimalPeriod F s * (a + 1)] s = s :=
      ((isPeriodicPt_minimalPeriod F s).mul_const (a + 1)).eq
    refine ⟨k + (minimalPeriod F s * (a + 1) - a), ?_⟩
    change F^[k + (minimalPeriod F s * (a + 1) - a)] (F^[a] s) = F^[k] s
    rw [← iterate_add_apply, Nat.add_assoc, Nat.sub_add_cancel hle, iterate_add_apply, hper]

/-- **Reversible deterministic laws on a finite state space.** Let `S` be a finite nonempty set
of states and `F : S → S` a map, read as the discrete-time law `s_{k+1} = F s_k`. Call `F`
reversible when every state `t` has exactly one predecessor, a state `s` with `F s = t`, and call
`Q : S → ℝ` conserved when `Q ∘ F = Q`. Write `C(s)` for the orbit `{F^[k] s | k : ℕ}` of a
state `s`.

1. The following are equivalent: `F` is reversible; `F` is injective; `F` is surjective; `F` is a
   bijection; the counting measure is invariant, `|F⁻¹(A)| = |A|` for every `A ⊆ S`.
2. Let `F` be a bijection. Every state `s` lies in its orbit `C(s)`, and two orbits are equal or
   disjoint, so `S` is the disjoint union of the distinct orbits. Each orbit `C(s)` is a cycle:
   with `ℓ = |C(s)|`, `ℓ > 0`, `F^[ℓ] s = s`, the states `s, F s, …, F^[ℓ - 1] s` are distinct,
   and they are all the states of `C(s)`. With `L` the least common multiple of the orbit sizes
   `|C(s)|` over all states `s`, that is, of the cycle lengths, `L > 0` and `F^[L]` is the
   identity of `S`, so every trajectory is periodic.
3. Let `F` be a bijection. Then `Q` is conserved if and only if it is constant on each orbit:
   `Q t = Q s` whenever `t ∈ C(s)`. The conserved functions form the real subalgebra
   `conservedQuantities ℝ ℝ F` of `S → ℝ`, whose dimension over `ℝ` is the number of distinct
   orbits, that is, of cycles.
4. If `F` is not injective, then some state has no predecessor, and two distinct states have a
   common successor.

The hypothesis `_hS` that `S` is nonempty is kept from the statement of the planned page; the
proof does not use it, since every clause also holds for the empty set of states.

Source: Y. Vorobets, MATH 433 Applied Algebra, Texas A&M University, Spring 2023, Lecture 17
(every permutation of a finite set is a product of disjoint cycles, used in (2)) and Lecture 18
(the order of a permutation is the least common multiple of its cycle lengths, used in (2));
L. Susskind and G. Hrabovsky, *The Theoretical Minimum: What You Need to Know to Start Doing
Physics*, Basic Books, New York, 2013, Lecture 1 (state diagrams, determinism and reversibility,
the conservation of information). The equivalences in (1), the description and the dimension of
the conserved quantities in (3) and the statement (4) are derived here. -/
theorem reversible_laws_finite_state_space [Fintype S] (_hS : Nonempty S) (F : S → S) :
    [∀ t, ∃! s, F s = t, Injective F, Surjective F, Bijective F,
      ∀ A : Set S, (F ⁻¹' A).ncard = A.ncard].TFAE ∧
    (Bijective F →
      (∀ s, s ∈ range fun k : ℕ => F^[k] s) ∧
      (∀ s t, (range fun k : ℕ => F^[k] s) = (range fun k : ℕ => F^[k] t) ∨
        Disjoint (range fun k : ℕ => F^[k] s) (range fun k : ℕ => F^[k] t)) ∧
      (∀ s, 0 < (range fun k : ℕ => F^[k] s).ncard ∧
        F^[(range fun k : ℕ => F^[k] s).ncard] s = s ∧
        InjOn (fun k => F^[k] s) (Iio (range fun k : ℕ => F^[k] s).ncard) ∧
        (range fun k : ℕ => F^[k] s) =
          (fun k => F^[k] s) '' Iio (range fun k : ℕ => F^[k] s).ncard) ∧
      0 < Finset.univ.lcm (fun s => (range fun k : ℕ => F^[k] s).ncard) ∧
      F^[Finset.univ.lcm fun s => (range fun k : ℕ => F^[k] s).ncard] = id) ∧
    (Bijective F →
      (∀ Q : S → ℝ, Q ∘ F = Q ↔ ∀ s, ∀ t ∈ range fun k : ℕ => F^[k] s, Q t = Q s) ∧
      Module.finrank ℝ (conservedQuantities ℝ ℝ F) =
        (range fun s => range fun k : ℕ => F^[k] s).ncard) ∧
    (¬Injective F → (∃ t, ∀ s, F s ≠ t) ∧ ∃ s₁ s₂, s₁ ≠ s₂ ∧ F s₁ = F s₂) := by
  classical
  -- Every state of a bijective law is periodic, so its trajectory is its cycle.
  have hper (hF : Bijective F) (s : S) : s ∈ periodicPts F := hF.injective.mem_periodicPts s
  have hconst (hF : Bijective F) (Q : S → ℝ) :
      Q ∘ F = Q ↔ ∀ s, ∀ t ∈ range fun k : ℕ => F^[k] s, Q t = Q s := by
    constructor
    · rintro hQ s _ ⟨k, rfl⟩
      induction k with
      | zero => rfl
      | succ k ih =>
        dsimp only at ih ⊢
        rw [iterate_succ_apply', show Q (F _) = Q _ from congrFun hQ _, ih]
    · intro h
      funext s
      exact h s (F s) ⟨1, rfl⟩
  refine ⟨?_, fun hF => ⟨fun s => ⟨0, rfl⟩, fun s t => ?_, fun s => ?_, ?_, ?_⟩,
    fun hF => ⟨hconst hF, ?_⟩, fun hF => ⟨?_, ?_⟩⟩
  · tfae_have 1 ↔ 4 := (bijective_iff_existsUnique F).symm
    tfae_have 2 ↔ 3 := Finite.injective_iff_surjective
    tfae_have 2 ↔ 4 := Finite.injective_iff_bijective
    tfae_have 4 → 5 := fun hF A =>
      ncard_preimage_of_injective_subset_range hF.injective (by simp [hF.surjective.range_eq])
    tfae_have 5 → 3 := fun h t => by
      obtain ⟨s, hs⟩ := ncard_eq_one.mp ((h {t}).trans (ncard_singleton t))
      have hmem : s ∈ F ⁻¹' {t} := hs ▸ mem_singleton s
      exact ⟨s, hmem⟩
    tfae_finish
  · rcases em (Disjoint (range fun k : ℕ => F^[k] s) (range fun k : ℕ => F^[k] t)) with h | h
    · exact Or.inr h
    · obtain ⟨u, hus, hut⟩ := not_disjoint_iff.mp h
      exact Or.inl <| (range_iterate_eq_of_mem F (hper hF s) hus).symm.trans
        (range_iterate_eq_of_mem F (hper hF t) hut)
  · rw [ncard_range_iterate F (hper hF s)]
    exact ⟨minimalPeriod_pos_of_mem_periodicPts (hper hF s), iterate_minimalPeriod,
      iterate_injOn_Iio_minimalPeriod, range_iterate_eq_image F (hper hF s)⟩
  · exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun s _ => by
      rw [ncard_range_iterate F (hper hF s)]
      exact (minimalPeriod_pos_of_mem_periodicPts (hper hF s)).ne')
  · funext s
    have hdvd : minimalPeriod F s ∣
        Finset.univ.lcm fun s => (range fun k : ℕ => F^[k] s).ncard := by
      rw [← ncard_range_iterate F (hper hF s)]
      exact Finset.dvd_lcm (Finset.mem_univ s)
    exact (isPeriodicPt_iff_minimalPeriod_dvd.mpr hdvd).eq
  · -- A conserved quantity is a function of the orbit.
    set O : S → Set S := fun s => range fun k : ℕ => F^[k] s
    have hO (s : S) : O (F s) = O s := range_iterate_eq_of_mem F (hper hF s) ⟨1, rfl⟩
    have hval (Q : conservedQuantities ℝ ℝ F) (s t : S) (h : O s = O t) :
        (Q : S → ℝ) s = (Q : S → ℝ) t := by
      have hs : s ∈ O t := h ▸ ⟨0, rfl⟩
      exact (hconst hF (Q : S → ℝ)).mp Q.2 t s hs
    let rep : range O → S := fun c => Classical.choose c.2
    have hrep (c : range O) : O (rep c) = c := Classical.choose_spec c.2
    let e : conservedQuantities ℝ ℝ F ≃ₗ[ℝ] (range O → ℝ) :=
      { toFun := fun Q c => (Q : S → ℝ) (rep c)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun g => ⟨fun s => g ⟨O s, s, rfl⟩, funext fun s => by
          simp only [comp_apply, hO]⟩
        left_inv := fun Q => Subtype.ext <| funext fun s =>
          hval Q (rep ⟨O s, s, rfl⟩) s (hrep ⟨O s, s, rfl⟩)
        right_inv := fun g => funext fun c => congrArg g (Subtype.ext (hrep c)) }
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  · have hns : ¬Surjective F := fun h => hF (Finite.injective_iff_surjective.mpr h)
    simpa [Surjective] using hns
  · simp only [Injective, not_forall] at hF
    obtain ⟨a, b, hab, hne⟩ := hF
    exact ⟨a, b, hne, hab⟩

end Function
