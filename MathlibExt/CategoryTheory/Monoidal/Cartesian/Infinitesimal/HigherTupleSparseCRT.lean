/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteNoncoprimeCRT
public import Mathlib.Logic.Relation

/-!
# Sparse compatibility for finite higher-tuple remaindering

Agreement on selected edges suffices when the graph remains connected on the
indices carrying each prime power. A path must stay inside that support:
an intervening modulus that omits the prime power cannot propagate its residue.
-/

public noncomputable section

open CategoryTheory Limits
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

/-- For every positive prime power, selected edges connect all indices divisible
by it, without passing through indices not divisible by it. Edges are undirected. -/
def CRTPrimePowerConnected {I : Type*} (M : I → ℕ) (E : I → I → Prop) : Prop :=
  ∀ p e, Nat.Prime p → 0 < e → ∀ i j, p ^ e ∣ M i → p ^ e ∣ M j →
    Relation.ReflTransGen (fun a b ↦ (E a b ∨ E b a) ∧ p ^ e ∣ M a ∧ p ^ e ∣ M b) i j

private theorem modEq_of_primePowers {a b d : ℕ}
    (h : ∀ p e, Nat.Prime p → 0 < e → p ^ e ∣ d → a ≡ b [MOD p ^ e]) :
    a ≡ b [MOD d] := by
  rw [Nat.modEq_iff_dvd, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  cases e with
  | zero => simp
  | succ e => exact Int.natCast_dvd.mp (h p (e + 1) hp (Nat.succ_pos _) hd).dvd

private theorem pairwise_modEq {I : Type*} {M a : I → ℕ} {E : I → I → Prop}
    (connected : CRTPrimePowerConnected M E)
    (edge : ∀ i j, E i j → a i ≡ a j [MOD Nat.gcd (M i) (M j)]) (i j : I) :
    a i ≡ a j [MOD Nat.gcd (M i) (M j)] := by
  apply modEq_of_primePowers
  intro p e hp he hd
  have path := connected p e hp he i j
    (hd.trans (Nat.gcd_dvd_left _ _)) (hd.trans (Nat.gcd_dvd_right _ _))
  clear hd
  induction path with
  | refl => exact Nat.ModEq.rfl
  | @tail u v _ huv ih =>
    have step : a u ≡ a v [MOD p ^ e] := by
      rcases huv with ⟨huv | hvu, hpu, hpv⟩
      · exact (edge u v huv).of_dvd (Nat.dvd_gcd hpu hpv)
      · exact ((edge v u hvu).of_dvd (Nat.dvd_gcd hpv hpu)).symm
    exact ih.trans step

variable {I : Type} (M : I → ℕ) (E : I → I → Prop) (k r : ℕ) {T : Type}

local notation "LCM[" M "]" => (Finset.univ.lcm M : ℕ)
local notation "G[" M "," i "," j "]" => Nat.gcd (M i) (M j)
local notation "p[" M "," i "]" =>
  ZMod.castHom (Finset.dvd_lcm (f := M) (Finset.mem_univ i)) (ZMod (M i))
local notation "g₁[" M "," i "," j "]" =>
  ZMod.castHom (Nat.gcd_dvd_left (M i) (M j)) (ZMod G[M,i,j])
local notation "g₂[" M "," i "," j "]" =>
  ZMod.castHom (Nat.gcd_dvd_right (M i) (M j)) (ZMod G[M,i,j])

variable [∀ i, CommRingObj (C := Type) (ZMod (M i))]
  [∀ i j, CommRingObj (C := Type) (ZMod G[M,i,j])]
  [∀ i j, IsRingHom (↾(g₁[M,i,j]) : ZMod (M i) ⟶ ZMod G[M,i,j])]
  [∀ i j, IsRingHom (↾(g₂[M,i,j]) : ZMod (M j) ⟶ ZMod G[M,i,j])]

local notation "D[" n "]" => higherInfinitesimalsTuple (ZMod n) k r
local notation "rc[" X "," Y "," f "]" =>
  (CommRingObjCat.Hom.mk (↾f) : CommRingObjCat.mk (ZMod X) ⟶ CommRingObjCat.mk (ZMod Y))
local notation "left[" i "," j "]" => rc[M i,G[M,i,j],g₁[M,i,j]]
local notation "right[" i "," j "]" => rc[M j,G[M,i,j],g₂[M,i,j]]

private theorem tuple_pair_iff (hM : ∀ i, M i ≠ 0) (x : ∀ i, T ⟶ D[M i]) (i j : I) :
    x i ≫ map k r left[i,j] = x j ≫ map k r right[i,j] ↔
      ∀ c : Fin r, ∀ t : T,
        ((x i ≫ coord (ZMod (M i)) k r c) t).val ≡
          ((x j ≫ coord (ZMod (M j)) k r c) t).val [MOD G[M,i,j]] := by
  have : ∀ i, NeZero (M i) := fun i ↦ ⟨hM i⟩
  have coords (c : Fin r) (t : T) :
      g₁[M,i,j] ((x i ≫ coord (ZMod (M i)) k r c) t) =
        g₂[M,i,j] ((x j ≫ coord (ZMod (M j)) k r c) t) ↔
      ((x i ≫ coord (ZMod (M i)) k r c) t).val ≡
        ((x j ≫ coord (ZMod (M j)) k r c) t).val [MOD G[M,i,j]] := by
    rw [← ZMod.natCast_eq_natCast_iff, ← map_natCast (g₁[M,i,j]),
      ← map_natCast (g₂[M,i,j]), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  constructor
  · intro h c t
    apply (coords c t).mp
    have e := congrArg (fun w : T ⟶ D[G[M,i,j]] ↦ w ≫ coord (ZMod G[M,i,j]) k r c) h
    rw [Category.assoc, Category.assoc, map_coord, map_coord] at e
    exact ConcreteCategory.congr_hom e t
  · intro h
    apply hom_ext (ZMod G[M,i,j]) k r
    intro c
    rw [Category.assoc, Category.assoc, map_coord, map_coord]
    exact ConcreteCategory.ext_apply fun t ↦ (coords c t).mpr (h c t)

/-- Under prime-power connectivity, agreement on the selected native pairwise gcd
maps is equivalent to agreement on every pair of their original gcd maps. -/
theorem finiteCRTTuple_pairwise_iff_edges (hM : ∀ i, M i ≠ 0)
    (connected : CRTPrimePowerConnected M E) (x : ∀ i, T ⟶ D[M i]) :
    (∀ i j, x i ≫ map k r left[i,j] = x j ≫ map k r right[i,j]) ↔
      (∀ i j, E i j → x i ≫ map k r left[i,j] = x j ≫ map k r right[i,j]) := by
  refine ⟨fun all i j _ ↦ all i j, fun edges i j ↦ ?_⟩
  apply (tuple_pair_iff M k r hM x i j).2
  intro c t
  exact pairwise_modEq connected
    (fun i j hij ↦ (tuple_pair_iff M k r hM x i j).1 (edges i j hij) c t) i j

/-- The native tuple family whose compatibility is imposed only on the selected edges. -/
abbrev FiniteCRTSparseTupleFamily (T : Type) :=
  {x : ∀ i, T ⟶ D[M i] // ∀ i j, E i j → x i ≫ map k r left[i,j] = x j ≫ map k r right[i,j]}

variable [Fintype I] [CommRingObj (C := Type) (ZMod LCM[M])]
  [∀ i, IsRingHom (↾(p[M,i]) : ZMod LCM[M] ⟶ ZMod (M i))]

/-- On a prime-power connected edge set, the native finite CRT inverse reconstructs
sparse compatible families without changing any of their tuples. -/
def finiteNoncoprimeCRTSparseTupleEquiv (hM : ∀ i, M i ≠ 0)
    (connected : CRTPrimePowerConnected M E) :
    (T ⟶ D[LCM[M]]) ≃ FiniteCRTSparseTupleFamily M E k r T :=
  (finiteNoncoprimeCRTTupleEquiv M k r hM).trans
    { toFun := fun x ↦ ⟨x.val, fun i j _ ↦ x.property i j⟩
      invFun := fun x ↦ ⟨x.val, (finiteCRTTuple_pairwise_iff_edges M E k r hM connected x.val).mpr
        x.property⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }

end CategoryTheory.higherInfinitesimalsTuple
