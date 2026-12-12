/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-!
# Hidden transposition partners from local readout supports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and error models, pp. 132–134. Vadhan measures the fraction of coordinates
where words disagree. The disjoint-swap report channel and the support-based inverse are derived
here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.HiddenSwapPartnerSupport

/-- **Support of a disjoint binary-swap channel.** Each site has a partner chosen by
an involution. A switch flag constant on each orbit swaps that pair's two values. Every
orbit can independently take either flag; no probability weights are required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and error models, pp. 132–134. Vadhan measures the fraction of coordinates
where words disagree. The disjoint random-swap support model is defined here. -/
def emits {I : Type*} (x : I → Bool) (f : I → I) (r : I → Bool) :=
  ∃ s : I → Bool,(∀ i,s (f i)=s i) ∧ ∀ i,r i=if s i then x (f i) else x i

/-- **Variable sites and always-opposite partners determine all possible reports.**
A site can change precisely when its bit differs from its partner's. At such a site,
its partner is the unique site opposite to it in every possible report. On all remaining
sites the singleton report is the original bit. Conversely those fixed values and the
opposite-bit condition on the active pairs suffice for a full report, regardless of
how pairs of equal original bits were matched. The original orientation of active pairs
is not needed by this description.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and error models, pp. 132–134. Vadhan considers binary corruption. The one-
and two-site support tests and the full support characterization are proved here. -/
theorem identify {I : Type*} (f : I → I) (inv : Function.Involutive f) (x : I → Bool) :
    (∀ i,(∃ r,emits x f r ∧ r i≠x i) ↔ x i≠x (f i)) ∧
      (∀ i,x i≠x (f i) → ∀ j,(∀ r,emits x f r → r i≠r j) ↔ j=f i) ∧
      ∀ r,emits x f r ↔ (∀ i,x i=x (f i) → r i=x i) ∧ ∀ i,x i≠x (f i) → r i≠r (f i) := by
  classical
  have bits (a b c d : Bool) (ab : a≠b) (cd : c≠d) : (c≠a ↔ d≠b) ∧ (c≠a → c=b) := by
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all
  have plain : emits x f x := ⟨fun _ ↦ false,fun _ ↦ rfl,fun _ ↦ rfl⟩
  let single := fun i j ↦ if j=i ∨ j=f i then x (f j) else x j
  have make i : emits x f (single i) := by
    refine ⟨fun j ↦ decide (j=i ∨ j=f i),?_,?_⟩
    · intro j; have e : (f j=i ∨ f j=f i) ↔ (j=i ∨ j=f i) := by
        rw [inv.injective.eq_iff]; have v : f j=i ↔ j=f i := by
          constructor
          · intro h; rw [← h,inv j]
          · intro h; rw [h,inv i]
        tauto
      simp only [e]
    · intro j; by_cases h : j=i ∨ j=f i <;> simp [single,h]
  have support r : emits x f r ↔ (∀ i,x i=x (f i) → r i=x i) ∧
      ∀ i,x i≠x (f i) → r i≠r (f i) := by
    constructor
    · rintro ⟨s,same,out⟩; constructor
      · intro i h; rw [out]; split <;> simp_all
      · intro i ne; rw [out i,out (f i),inv i,same i]; cases s i <;> simp [ne,Ne.symm ne]
    · rintro ⟨fixed,opp⟩; refine ⟨fun i ↦ decide (r i≠x i),?_,?_⟩
      · intro i; by_cases h : x i=x (f i)
        · have e := fixed (f i) (by rw [inv i]; exact h.symm)
          simp [fixed i h,e]
        · have e := (bits _ _ _ _ h (opp i h)).1
          by_cases ne : r i≠x i
          · simp [ne,e.mp ne]
          · simp [ne,mt e.mpr ne]
      · intro i; by_cases ne : r i≠x i
        · have h : x i≠x (f i) := fun eq ↦ ne (fixed i eq)
          simpa [ne] using (bits _ _ _ _ h (opp i h)).2 ne
        · simp [not_ne_iff.mp ne]
  refine ⟨?_,?_,support⟩
  · intro i; constructor
    · rintro ⟨r,hr,ne⟩ eq; exact ne ((support r).mp hr |>.1 i eq)
    · intro ne; exact ⟨single i,make i,by simpa [single] using Ne.symm ne⟩
  · intro i ne j; constructor
    · intro all; by_contra ji; have diff := all x plain
      have hi : j≠i := fun eq ↦ diff (eq ▸ rfl)
      have second : x (f i)≠x j := by simpa [single,ji,hi] using all (single i) (make i)
      have impossible (a b c : Bool) : a≠b → a≠c → b≠c → False := by
        cases a <;> cases b <;> cases c <;> decide
      exact impossible _ _ _ ne diff second
    · rintro rfl r ok; exact (support r).mp ok |>.2 i ne

end MathlibExt.InformationTheory.HiddenSwapPartnerSupport
