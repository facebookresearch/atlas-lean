/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.Data.ZMod.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# Actual cyclic carry cocycles and coefficient maps

The carry of exponent addition modulo n is an integer-valued two-cocycle.
Multiplying it by a coefficient vector gives a native cocycle for the
trivial representation. Associativity is proved from the quotient/remainder
equations. The native H2 projection and coefficient maps retain these actual
representatives; no cohomology value or nonzero conclusion is an input.
-/

@[expose] public noncomputable section

namespace groupCohomology

/-- Associativity of the two actual carries of exponent addition. -/
lemma cyclicCarry_assoc (n a b c : ℕ) (hn : 0 < n) :
    (a + b) / n + ((a + b) % n + c) / n =
      (b + c) / n + (a + (b + c) % n) / n := by
  have h₁ : ((a + b) % n + c) % n = (a + b + c) % n := by
    rw [Nat.add_mod ((a + b) % n) c n, Nat.mod_mod]
    exact (Nat.add_mod (a + b) c n).symm
  have h₂ : (a + (b + c) % n) % n = (a + b + c) % n := by
    rw [Nat.add_mod a ((b + c) % n) n, Nat.mod_mod]
    simpa only [Nat.add_assoc] using (Nat.add_mod a (b + c) n).symm
  have hab := Nat.mod_add_div (a + b) n
  have hlc := Nat.mod_add_div ((a + b) % n + c) n
  have hbc := Nat.mod_add_div (b + c) n
  have har := Nat.mod_add_div (a + (b + c) % n) n
  have hL : n * ((a + b) / n + ((a + b) % n + c) / n) + (a + b + c) % n = a + b + c := by
    rw [Nat.mul_add, ← h₁]
    omega
  have hR : n * ((b + c) / n + (a + (b + c) % n) / n) + (a + b + c) % n = a + b + c := by
    rw [Nat.mul_add, ← h₂]
    omega
  exact mul_left_cancel₀ (Nat.ne_of_gt hn) (Nat.add_right_cancel (hL.trans hR.symm))

variable {k V W : Type} [CommRing k] [AddCommGroup V] [Module k V]
variable [AddCommGroup W] [Module k W]

/-- The carry cocycle on the actual cyclic group, with its chosen coefficient vector. -/
def cyclicCarryCocycle (n : ℕ) [NeZero n] (v : V) :
    cocycles₂ (Rep.trivial k (Multiplicative (ZMod n)) V) :=
  ⟨fun g => ((g.1.toAdd.val + g.2.toAdd.val) / n) • v, by
    apply (mem_cocycles₂_iff _).2
    intro g h j
    simp only [Rep.trivial_ρ, LinearMap.id_apply, ZMod.val_add]
    change (((g.toAdd.val + h.toAdd.val) % n + j.toAdd.val) / n) • v +
        ((g.toAdd.val + h.toAdd.val) / n) • v =
      ((h.toAdd.val + j.toAdd.val) / n) • v +
        ((g.toAdd.val + (h.toAdd.val + j.toAdd.val) % n) / n) • v
    rw [← add_nsmul, ← add_nsmul]
    exact congrArg (fun a : ℕ => a • v)
      ((Nat.add_comm _ _).trans (cyclicCarry_assoc n g.toAdd.val h.toAdd.val j.toAdd.val
        (NeZero.pos n)))⟩

/-- The native degree-two class is formed from the actual carry cocycle. -/
def cyclicCarryClass (n : ℕ) [NeZero n] (v : V) :
    H2 (Rep.trivial k (Multiplicative (ZMod n)) V) :=
  H2π _ (cyclicCarryCocycle n v)

@[simp]
lemma cyclicCarryCocycle_zero (n : ℕ) [NeZero n] :
    cyclicCarryCocycle (k := k) n (0 : V) = 0 := by
  apply Subtype.ext
  funext g
  exact nsmul_zero _

@[simp]
lemma cyclicCarryClass_zero (n : ℕ) [NeZero n] : cyclicCarryClass (k := k) n (0 : V) = 0 := by
  rw [cyclicCarryClass, cyclicCarryCocycle_zero, map_zero]

/-- The carry representative is additive in the original coefficient vector. -/
lemma cyclicCarryCocycle_sub (n : ℕ) [NeZero n] (v w : V) :
    cyclicCarryCocycle (k := k) n (v - w) =
      cyclicCarryCocycle (k := k) n v - cyclicCarryCocycle (k := k) n w := by
  apply Subtype.ext
  funext g
  exact nsmul_sub _ _ _

lemma cyclicCarryClass_sub (n : ℕ) [NeZero n] (v w : V) :
    cyclicCarryClass (k := k) n (v - w) =
      cyclicCarryClass (k := k) n v - cyclicCarryClass (k := k) n w := by
  rw [cyclicCarryClass, cyclicCarryCocycle_sub, map_sub]

/-- Coefficient maps act on the vector before passing through the native H2 projection. -/
lemma mapCocycles₂_cyclicCarry (n : ℕ) [NeZero n]
    (f : Rep.trivial k (Multiplicative (ZMod n)) V ⟶ Rep.trivial k (Multiplicative (ZMod n)) W)
    (v : V) :
    mapCocycles₂ (MonoidHom.id _) f (cyclicCarryCocycle n v) = cyclicCarryCocycle n (f.hom v) := by
  apply Subtype.ext
  funext g
  change f.hom (((g.1.toAdd.val + g.2.toAdd.val) / n) • v) =
    ((g.1.toAdd.val + g.2.toAdd.val) / n) • f.hom v
  exact f.hom.map_nsmul _ _

/-- The actual class coefficient law uses the published native projection square. -/
lemma cyclicCarryClass_coefficient (n : ℕ) [NeZero n]
    (f : Rep.trivial k (Multiplicative (ZMod n)) V ⟶ Rep.trivial k (Multiplicative (ZMod n)) W)
    (v : V) :
    map (MonoidHom.id _) f 2 (cyclicCarryClass n v) = cyclicCarryClass n (f.hom v) := by
  have h := congrArg (fun a => a (cyclicCarryCocycle n v)) (H2π_comp_map (MonoidHom.id _) f)
  change map (MonoidHom.id _) f 2 (cyclicCarryClass n v) =
    H2π _ (mapCocycles₂ (MonoidHom.id _) f (cyclicCarryCocycle n v)) at h
  rw [h, mapCocycles₂_cyclicCarry]

end groupCohomology
