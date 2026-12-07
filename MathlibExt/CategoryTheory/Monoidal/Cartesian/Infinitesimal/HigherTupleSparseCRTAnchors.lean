/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseCRTObstruction
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseCRT

/-!
# Anchors for sparse higher-tuple remaindering

On a prime-power support, an anchor is a modulus whose valuation forces
all native tuple coordinates to vanish at that prime power. At positive arity,
edge agreement suffices exactly when every component of a disconnected support
has such an anchor.
-/

public noncomputable section

open CategoryTheory Limits
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

variable {I : Type} [Finite I] (M : I → ℕ) (E : I → I → Prop) (k r : ℕ)

local notation "Step[" p "," d "]" =>
  (fun i j ↦ (E i j ∨ E j i) ∧ p ^ (d + 1) ∣ M i ∧ p ^ (d + 1) ∣ M j)

variable [∀ i, CommRingObj (C := Type) (ZMod (M i))]
  [∀ i j, CommRingObj (C := Type) (ZMod (Nat.gcd (M i) (M j)))]
  [∀ i j, IsRingHom (↾(ZMod.castHom (Nat.gcd_dvd_left (M i) (M j)) _) :
    ZMod (M i) ⟶ ZMod (Nat.gcd (M i) (M j)))]
  [∀ i j, IsRingHom (↾(ZMod.castHom (Nat.gcd_dvd_right (M i) (M j)) _) :
    ZMod (M j) ⟶ ZMod (Nat.gcd (M i) (M j)))]

private theorem anchor_dvd {m p d k z : ℕ} (hm : m ≠ 0) (hp : Nat.Prime p)
    (bound : d * (k + 1) < m.factorization p) (hz : m ∣ z ^ (k + 1)) : p ^ (d + 1) ∣ z := by
  by_cases hzero : z = 0
  · subst z
    exact dvd_zero _
  have hv := (Nat.factorization_le_iff_dvd hm (pow_ne_zero _ hzero)).mpr hz p
  rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul] at hv
  change m.factorization p ≤ (k + 1) * z.factorization p at hv
  rw [mul_comm (k + 1)] at hv
  apply (hp.pow_dvd_iff_le_factorization hzero).mpr
  apply Nat.succ_le_of_lt
  by_contra! h
  exact (not_lt_of_ge (hv.trans (Nat.mul_le_mul_right (k + 1) h))) bound

/-- For singleton-stage native tuples of positive arity, every sparse family extends
without changing its tuples iff each component of every disconnected prime-power support
contains a modulus whose valuation forces the coordinates to vanish at that prime power.
The components are tested by ordered pairs of separated endpoints, so the condition
applies to both components. The evaluation maps use the ordinary residue-ring operations. -/
theorem finiteCRTSparseTuple_extends_iff_anchored_support
    (hM : ∀ i, M i ≠ 0) (eval : ∀ i, (PUnit ⟶ ZMod (M i)) →+* ZMod (M i))
    (heval : ∀ i (f : PUnit ⟶ ZMod (M i)), eval i f = f PUnit.unit) (c : Fin r) :
    (∀ x : FiniteCRTSparseTupleFamily M E k r PUnit,
      ∃ y : FiniteCRTTupleFamily M k r PUnit, y.val = x.val) ↔
    ∀ p d, Nat.Prime p → ∀ i j, p ^ (d + 1) ∣ M i → p ^ (d + 1) ∣ M j →
      ¬ Relation.ReflTransGen (Step[p,d]) i j →
      ∃ l, Relation.ReflTransGen (Step[p,d]) i l ∧ d * (k + 1) < (M l).factorization p := by
  classical
  constructor
  · intro extendAll p d hp i j hi hj sep
    by_contra! h
    obtain ⟨x, hx⟩ := exists_sparseTuple_not_pairwise_of_separated_support M E k r
      hM eval heval c hp i j hi hj sep h
    exact hx (extendAll x)
  · intro anchors x
    refine ⟨⟨x.val, ?_⟩, rfl⟩
    intro i j
    apply (tuple_pair_iff M k r hM x.val i j).mpr
    intro l t
    cases t
    let z (i : I) := (x.val i ≫ coord (ZMod (M i)) k r l) PUnit.unit
    change (z i).val ≡ (z j).val [MOD Nat.gcd (M i) (M j)]
    apply modEq_of_primePowers
    intro p e hp he hd
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have along {a b : I} (h : Relation.ReflTransGen (Step[p,d]) a b) :
        (z a).val ≡ (z b).val [MOD p ^ (d + 1)] := by
      induction h with
      | refl => exact Nat.ModEq.rfl
      | @tail u v _ huv ih =>
        rcases huv with ⟨edge | edge, hu, hv⟩
        · exact ih.trans (((tuple_pair_iff M k r hM x.val u v).mp
            (x.property u v edge) l PUnit.unit).of_dvd (Nat.dvd_gcd hu hv))
        · exact ih.trans ((((tuple_pair_iff M k r hM x.val v u).mp
            (x.property v u edge) l PUnit.unit).of_dvd (Nat.dvd_gcd hv hu)).symm)
    by_cases path : Relation.ReflTransGen (Step[p,d]) i j
    · exact along path
    have reverse {a b : I} (h : Relation.ReflTransGen (Step[p,d]) a b) :
        Relation.ReflTransGen (Step[p,d]) b a := by
      induction h with
      | refl => exact .refl
      | tail _ huv ih =>
        exact (Relation.ReflTransGen.single (r := Step[p,d])
          ⟨huv.1.symm, huv.2.2, huv.2.1⟩).trans ih
    have vanish (a : I) (h : d * (k + 1) < (M a).factorization p) :
        (z a).val ≡ 0 [MOD p ^ (d + 1)] := by
      let _ : NeZero (M a) := ⟨hM a⟩
      have pure := prod_coord (ZMod (M a)) k r (x.val a) (fun _ ↦ l)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at pure
      have zero : z a ^ (k + 1) = 0 := by
        have hz : eval a (x.val a ≫ coord (ZMod (M a)) k r l) = z a := heval a _
        rw [← hz, ← map_pow, pure, map_zero]
      have dv : M a ∣ (z a).val ^ (k + 1) := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_pow, ZMod.natCast_zmod_val, zero]
      exact Nat.modEq_zero_iff_dvd.mpr (anchor_dvd (hM a) hp h dv)
    have hi := hd.trans (Nat.gcd_dvd_left _ _)
    have hj := hd.trans (Nat.gcd_dvd_right _ _)
    obtain ⟨a, ha, av⟩ := anchors p d hp i j hi hj path
    obtain ⟨b, hb, bv⟩ := anchors p d hp j i hj hi (fun h ↦ path (reverse h))
    exact ((along ha).trans (vanish a av)).trans (((along hb).trans (vanish b bv)).symm)

end CategoryTheory.higherInfinitesimalsTuple
