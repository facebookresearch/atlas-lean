/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Multiset.FinsetOps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Finite.Lattice
public import CSLibExt.Logics.SeparationLogic.ResourceAlgebra
public import Mathlib.Data.Set.Insert

/-!
# Frame-preserving updates and fresh exclusive names

The choice of a target may depend on the frame. For exclusive name claims this distinguishes
allocation from an infinite pool from any deterministic promise of a particular fresh name.
-/

public section

namespace Cslib.ResourceAlgebra

/-- Compose a resource with an optional frame; the adjoined `1` represents no frame. -/
def mulFrame {M : Type*} [Mul M] (a : M) (c : WithOne M) : M :=
  WithOne.recOneCoe a (fun c => a * c) c

/-- **Frame-preserving updates.** The first relation describes updates from a resource `a`
to a set `B`: for every optional frame whose composition with `a` is valid, some `b ∈ B`
has a valid composition with the same frame. The witness may depend on the frame, including
the absent frame. The second relation abbreviates an update to the singleton set `{b}`.

Source: Ralf Jung, Robbert Krebbers, Jacques-Henri Jourdan, Aleš Bizjak, Lars Birkedal,
and Derek Dreyer, *Iris from the ground up: a modular foundation for higher-order concurrent
separation logic*, Journal of Functional Programming 28, e20 (2018), §2.1, Figure 3 and
the discussion of frame-preserving updates. <https://doi.org/10.1017/S0956796818000151> -/
def framePreservingUpdates (M : Type*) [ResourceAlgebra M] :
    { updates : (M → Set M → Prop) × (M → M → Prop) //
      (∀ (a : M) (B : Set M), updates.1 a B ↔
        ∀ c : WithOne M, Valid (mulFrame a c) →
          ∃ b ∈ B, Valid (mulFrame b c)) ∧
      (∀ a b : M, updates.2 a b ↔ updates.1 a {b}) } := by
  let upd (a : M) (B : Set M) :=
    ∀ c : WithOne M, Valid (mulFrame a c) → ∃ b ∈ B, Valid (mulFrame b c)
  exact ⟨(upd, fun a b => upd a {b}), fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- **Absent and present frames.** An absent frame leaves the resource alone; an embedded
frame composes using the carrier operation, even if that operation has no identity.

Source: Jung et al., [§2.1, Fig. 3 and footnote 6 on p. 12](https://robbertkrebbers.nl/research/articles/iris_ground_up.pdf#page=12),
for optional frames in a possibly nonunital algebra. -/
theorem mulFrame_cases {M : Type*} [Mul M] (a : M) :
    mulFrame a 1 = a ∧ ∀ d : M, mulFrame a (↑d) = a * d := ⟨rfl, fun _ => rfl⟩

/-- **The frame rule for a nondeterministic resource update.** If $a$ can update to a member
of $B$, adjoining a fixed resource $d$ gives an update from $a d$ to a member of the image
of $B$ under composition with $d$. The witness may still depend on the external frame.

Source: Jung et al., [*Iris from the ground up*, §2.1, Fig. 3 and p. 12](https://robbertkrebbers.nl/research/articles/iris_ground_up.pdf#page=12),
for the definition with optional frames; this image formulation follows by associativity. -/
theorem update_mul_frame {M : Type*} [ResourceAlgebra M] {a : M} {B : Set M}
    (h : (framePreservingUpdates M).val.1 a B) (d : M) :
    (framePreservingUpdates M).val.1 (a * d) ((fun b => b * d) '' B) := by
  have spec := (framePreservingUpdates M).property.1
  apply (spec _ _).mpr; intro c valid
  induction c using WithOne.recOneCoe with
  | one =>
    obtain ⟨b, hb, ok⟩ := (spec _ _).mp h (↑d) valid
    exact ⟨_, ⟨b, hb, rfl⟩, ok⟩
  | coe e =>
    change Valid ((a * d) * e) at valid
    rw [mul_assoc] at valid
    obtain ⟨b, hb, ok⟩ := (spec _ _).mp h (↑(d * e)) valid
    refine ⟨_, ⟨b, hb, rfl⟩, ?_⟩
    change Valid ((b * d) * e); rw [mul_assoc]; exact ok

/-- **Exclusive claims on finitely many names.** A carrier element records a finite multiset
of names. Composition adds the multisets; a duplicate means conflicting claims and is invalid.
The empty multiset is a unit. Keeping invalid multisets makes composition total.

Source: Jung et al., [§3.1, exclusive resources, and §3.2, finite maps](https://robbertkrebbers.nl/research/articles/iris_ground_up.pdf#page=20),
for the exclusive-ownership and fresh-allocation ideas. The multiset representation is used here. -/
@[ext] structure NameClaims (K : Type*) where
  /-- **Finite claims on names.** Multiplicities are retained so duplicate ownership can be
  represented and rejected by the validity predicate.

  Source: Jung et al., [§3.1, exclusive resources](https://robbertkrebbers.nl/research/articles/iris_ground_up.pdf#page=18),
  for exclusivity. Here finite multisets record combinations of claims. -/
  names : Multiset K

namespace NameClaims

variable {K : Type*}

/-- **Resource algebra of exclusive name claims.** The core is always the empty multiset;
conflicts in the total composition are detected by validity rather than a partial operation.

Source: Jung et al., [§2.1, Fig. 3 and §3.2, FMAP-ALLOC](https://robbertkrebbers.nl/research/articles/iris_ground_up.pdf#page=20),
for resource-algebra laws and finite-map allocation. This carrier models only name ownership. -/
instance instResourceAlgebra : ResourceAlgebra (NameClaims K) where
  mul a b := ⟨a.names + b.names⟩
  mul_assoc a b c := NameClaims.ext (add_assoc _ _ _)
  mul_comm a b := NameClaims.ext (add_comm _ _)
  Valid a := a.names.Nodup
  pcore _ := ↑(⟨0⟩ : NameClaims K)
  pcore_mul := by
    intro a c hc; obtain rfl := WithOne.coe_injective hc; exact NameClaims.ext (zero_add _)
  pcore_idem := by intro _ _ h; exact h
  pcore_mono := by
    intro a b c h _; obtain rfl := WithOne.coe_injective h
    exact ⟨⟨0⟩, rfl, ⟨⟨0⟩, NameClaims.ext (zero_add _).symm⟩⟩
  valid_mul_left h := (Multiset.nodup_add.mp h).1

private def external (c : WithOne (NameClaims K)) : Multiset K :=
  WithOne.recOneCoe 0 (fun a => a.names) c

private theorem valid_iff (a : NameClaims K) (c : WithOne (NameClaims K)) :
    Valid (mulFrame a c) ↔ (a.names + external c).Nodup := by
  induction c using WithOne.recOneCoe with
  | one => change a.names.Nodup ↔ (a.names + 0).Nodup; rw [add_zero]
  | coe => rfl

/-- **Allocate a batch of names from a pool.** A candidate target adds one claim for every
member of a set of $r$ distinct eligible names. Freshness with respect to both the old claims
and the external frame is enforced by target validity in the update, not assumed here.

Source: Jung et al., [§3.2, FMAP-ALLOC, p. 20](https://robbertkrebbers.nl/research/articles/iris_ground_up.pdf#page=20),
for allocation at one fresh name. The pool and prescribed finite batch size are parameters here. -/
@[expose] def batchTargets (a : NameClaims K) (pool : Set K) (r : ℕ) : Set (NameClaims K) :=
  {b | ∃ F : Finset K, (F : Set K) ⊆ pool ∧ F.card = r ∧ b.names = a.names + F.val}

/-- **Sharp pool criterion for frame-preserving batch allocation.** From a valid claim state,
allocating a positive finite batch against every compatible frame is possible exactly when
the pool is infinite. For an invalid state the implication is vacuous, and a batch of size
zero always works. This is not merely a test of how many names are free in the current state.

Sources:
- Jung et al., [*Iris from the ground up*, §3.2, FMAP-ALLOC, p. 20](https://robbertkrebbers.nl/research/articles/iris_ground_up.pdf#page=20), for one fresh allocation from an arbitrary finite map; the name depends on the frame.
- Iris Team, [*The Iris 3.1 Documentation*, §4.4, FPFN-ALLOC-STRONG, p. 12](https://plv.mpi-sws.org/iris/appendix-3.1.pdf#page=12), for one allocation from the empty map into a specified infinite pool in a countably infinite key space. The equivalence here includes finite pools, arbitrary key types and prescribed batch sizes. -/
theorem update_batch_iff (a : NameClaims K) (pool : Set K) (r : ℕ) :
    (framePreservingUpdates (NameClaims K)).val.1 a (batchTargets a pool r) ↔
      ¬ a.names.Nodup ∨ r = 0 ∨ pool.Infinite := by
  classical
  rw [(framePreservingUpdates _).property.1]
  constructor
  · intro upd
    by_contra! h
    obtain ⟨valid, positive, fin⟩ := h
    let F := fin.toFinset \ a.names.toFinset
    have sep : Disjoint a.names F.val := Multiset.disjoint_toFinset.mp (by
      simpa only [Finset.val_toFinset] using (Finset.disjoint_sdiff : Disjoint a.names.toFinset F))
    let c : WithOne (NameClaims K) := ↑(⟨F.val⟩ : NameClaims K)
    have ok : Valid (mulFrame a c) := Multiset.nodup_add.mpr ⟨valid, F.nodup, sep⟩
    obtain ⟨b, ⟨B, hB, card, eq⟩, ok'⟩ := upd c ok
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    change (b.names + F.val).Nodup at ok'
    rw [eq] at ok'
    have dis₁ := Multiset.disjoint_of_nodup_add (Multiset.nodup_add.mp ok').1
    have dis₂ := Multiset.disjoint_of_nodup_add ok'
    have xa : x ∉ a.names := fun ha => Multiset.disjoint_left.mp dis₁ ha hx
    have xf : x ∈ F := Finset.mem_sdiff.mpr ⟨fin.mem_toFinset.mpr (hB hx), by simpa using xa⟩
    exact Multiset.disjoint_left.mp dis₂ (Multiset.mem_add.mpr (Or.inr hx)) xf
  · rintro (invalid | rfl | unbounded) c ok
    · exact (invalid ((Multiset.nodup_add.mp ((valid_iff a c).mp ok)).1)).elim
    · exact ⟨a, ⟨∅, by simp, rfl, (add_zero _).symm⟩, ok⟩
    · let used := a.names + external c
      have valid : used.Nodup := (valid_iff a c).mp ok
      have inf : (pool \ (used.toFinset : Set K)).Infinite :=
        unbounded.sdiff used.toFinset.finite_toSet
      obtain ⟨F, hF, card⟩ := inf.exists_subset_card_eq r
      let b : NameClaims K := ⟨a.names + F.val⟩
      refine ⟨b, ⟨F, fun _ hx => (hF hx).1, card, rfl⟩, (valid_iff b c).mpr ?_⟩
      change (a.names + F.val + external c).Nodup
      rw [add_right_comm]
      apply Multiset.nodup_add.mpr; refine ⟨valid, F.nodup, ?_⟩
      apply Multiset.disjoint_left.mpr; intro x hx hfx
      exact (hF hfx).2 (Multiset.mem_toFinset.mpr hx)

/-- **Deterministic updates of valid claims only relinquish ownership.** An update to a
fixed target is frame preserving exactly when that target has no duplicate and every name it
claims was already claimed by the source. Thus an infinite pool permits allocation without
permitting any particular new name to be promised in advance.

Source: Jung et al., [§3.2, p. 20, discussion of FMAP-ALLOC](https://robbertkrebbers.nl/research/articles/iris_ground_up.pdf#page=20),
for why the allocated name cannot be selected in advance. The full fixed-target criterion
for this exclusive-name algebra is derived here. -/
theorem fixed_update_iff (a b : NameClaims K) (ha : a.names.Nodup) :
    (framePreservingUpdates (NameClaims K)).val.2 a b ↔ b.names.Nodup ∧ b.names ⊆ a.names := by
  classical
  rw [(framePreservingUpdates _).property.2, (framePreservingUpdates _).property.1]
  simp only [Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro upd
    have vb : b.names.Nodup := upd 1 ha
    refine ⟨vb, fun x hx => ?_⟩
    by_contra missing
    let c : WithOne (NameClaims K) := ↑(⟨{x}⟩ : NameClaims K)
    have valid : Valid (mulFrame a c) := by
      change (a.names + {x}).Nodup
      rw [add_comm, Multiset.singleton_add, Multiset.nodup_cons]; exact ⟨missing, ha⟩
    have v := upd c valid
    change (b.names + {x}).Nodup at v
    rw [add_comm, Multiset.singleton_add, Multiset.nodup_cons] at v
    exact v.1 hx
  · rintro ⟨vb, sub⟩ c ok
    exact (valid_iff b c).mpr (Multiset.nodup_of_le
      (add_le_add_left ((Multiset.le_iff_subset vb).mpr sub) _) ((valid_iff a c).mp ok))

end NameClaims

end Cslib.ResourceAlgebra
