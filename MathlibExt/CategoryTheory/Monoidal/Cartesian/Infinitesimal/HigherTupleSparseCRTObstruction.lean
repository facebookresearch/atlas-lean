/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseCRT

/-!
# A valuation obstruction to sparse higher-tuple remaindering

On one component of the support of `p^(d+1)`, take a scalar of valuation `d`
with all the other prime factors of the total modulus. Put zero off that
component. The valuation bound on the component guarantees the defining
word equations. Edges crossing the component do not see the mismatch, but
two separated vertices in the support do.
-/

public noncomputable section

open CategoryTheory Limits
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

private theorem dvd_scaledOrdCompl {m L p d l : ℕ} (h : m ∣ L) (hl : l ≠ 0)
    (hv : m.factorization p ≤ d * l) : m ∣ (p ^ d * ordCompl[p] L) ^ l := by
  rw [mul_pow, ← pow_mul, ← Nat.ordProj_mul_ordCompl_eq_self m p]
  exact Nat.mul_dvd_mul (pow_dvd_pow p hv) (dvd_pow (Nat.ordCompl_dvd_ordCompl_of_dvd h p) hl)

private theorem scaledOrdCompl_valuation {L p d : ℕ} (hp : p.Prime) (hL : L ≠ 0) :
    (p ^ d * ordCompl[p] L).factorization p = d := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Nat.ordCompl_pos p hL).ne',
    Finsupp.add_apply, Nat.factorization_pow_self hp, Nat.factorization_ordCompl,
    Finsupp.erase_same, add_zero]

variable {I : Type} [Finite I] (M : I → ℕ) (E : I → I → Prop) (k r : ℕ)

local notation "L" => (Finset.univ.lcm M : ℕ)
local notation "G[" i "," j "]" => Nat.gcd (M i) (M j)
local notation "g₁[" i "," j "]" => ZMod.castHom (Nat.gcd_dvd_left (M i) (M j)) (ZMod G[i,j])
local notation "g₂[" i "," j "]" => ZMod.castHom (Nat.gcd_dvd_right (M i) (M j)) (ZMod G[i,j])

variable [∀ i, CommRingObj (C := Type) (ZMod (M i))]
  [∀ i j, CommRingObj (C := Type) (ZMod (Nat.gcd (M i) (M j)))]
  [∀ i j, IsRingHom (↾(ZMod.castHom (Nat.gcd_dvd_left (M i) (M j)) _) :
    ZMod (M i) ⟶ ZMod (Nat.gcd (M i) (M j)))]
  [∀ i j, IsRingHom (↾(ZMod.castHom (Nat.gcd_dvd_right (M i) (M j)) _) :
    ZMod (M j) ⟶ ZMod (Nat.gcd (M i) (M j)))]

local notation "D[" m "]" => higherInfinitesimalsTuple (ZMod m) k r
local notation "rc[" a "," b "," f "]" =>
  (CommRingObjCat.Hom.mk (↾f) : CommRingObjCat.mk (ZMod a) ⟶ CommRingObjCat.mk (ZMod b))
local notation "supportStep[" p "," d "]" =>
  (fun i j ↦ (E i j ∨ E j i) ∧ p ^ (d + 1) ∣ M i ∧ p ^ (d + 1) ∣ M j)

private def constantTuple (eval : ∀ i, (PUnit ⟶ ZMod (M i)) →+* ZMod (M i))
    (heval : ∀ i (f : PUnit ⟶ ZMod (M i)), eval i f = f PUnit.unit)
    (i : I) (a : ℕ) (h : M i ∣ a ^ (k + 1)) : PUnit ⟶ D[M i] :=
  lift (ZMod (M i)) k r (fun _ ↦ ↾fun _ ↦ (a : ZMod (M i))) (by
    intro word
    apply ConcreteCategory.ext_apply
    rintro ⟨⟩
    change (_ : PUnit ⟶ ZMod (M i)) PUnit.unit = (0 : PUnit ⟶ ZMod (M i)) PUnit.unit
    rw [← heval, ← heval, map_prod, map_zero]
    have hv : eval i (↾fun _ : PUnit ↦ (a : ZMod (M i))) = (a : ZMod (M i)) := heval i _
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hv, ← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr h)

/-- If a component of the `p^(d+1)` support has `p`-valuations at most `d * (k+1)`,
then it can be distinguished from any other component by an edge-compatible family
of native order-`k` tuples. There is no pairwise-compatible family with those tuples.
The evaluation hypothesis uses the ordinary residue-ring operations at the singleton stage. -/
theorem exists_sparseTuple_not_pairwise_of_separated_support
    (hM : ∀ i, M i ≠ 0) (eval : ∀ i, (PUnit ⟶ ZMod (M i)) →+* ZMod (M i))
    (heval : ∀ i (f : PUnit ⟶ ZMod (M i)), eval i f = f PUnit.unit)
    (c : Fin r) {p d : ℕ} (hp : p.Prime) (a b : I)
    (ha : p ^ (d + 1) ∣ M a) (hb : p ^ (d + 1) ∣ M b)
    (hsep : ¬ Relation.ReflTransGen (supportStep[p,d]) a b)
    (hval : ∀ i, Relation.ReflTransGen (supportStep[p,d]) a i →
      (M i).factorization p ≤ d * (k + 1)) :
    ∃ x : FiniteCRTSparseTupleFamily M E k r PUnit,
      ¬ ∃ y : FiniteCRTTupleFamily M k r PUnit, y.val = x.val := by
  classical
  let _ := Fintype.ofFinite I
  let reach (i : I) := Relation.ReflTransGen (supportStep[p,d]) a i
  let w := p ^ d * ordCompl[p] L
  let value (i : I) := if reach i then w else 0
  have hL : L ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i _ ↦ hM i
  have divL (i : I) : M i ∣ L := Finset.dvd_lcm (Finset.mem_univ i)
  have hreach (i : I) (hi : reach i) : p ^ (d + 1) ∣ M i := by
    cases hi with
    | refl => exact ha
    | tail _ step => exact step.2.2
  have words (i : I) : M i ∣ (value i) ^ (k + 1) := by
    unfold value
    split
    · exact dvd_scaledOrdCompl (divL i) (Nat.succ_ne_zero k) (hval i ‹reach i›)
    · rw [zero_pow (Nat.succ_ne_zero k)]
      exact dvd_zero _
  let x (i : I) := constantTuple M k r eval heval i (value i) (words i)
  have coord_read (i : I) (j : Fin r) : x i ≫ coord (ZMod (M i)) k r j =
      ↾fun _ ↦ (value i : ZMod (M i)) := by
    unfold x constantTuple
    rw [lift_coord]
  have crossing (i j : I) (hn : ¬ p ^ (d + 1) ∣ G[i,j]) : G[i,j] ∣ w := by
    have hv : G[i,j].factorization p ≤ d * 1 := by
      have hlt := not_le.mp (mt (hp.pow_dvd_iff_le_factorization
        (Nat.gcd_ne_zero_left (hM i))).mpr hn)
      simpa only [mul_one] using Nat.le_of_lt_succ hlt
    simpa only [pow_one] using
      dvd_scaledOrdCompl ((Nat.gcd_dvd_left (M i) (M j)).trans (divL i)) one_ne_zero hv
  have cross (i j : I) (e : E i j) (hi : reach i) (hj : ¬ reach j) : G[i,j] ∣ w :=
    crossing i j fun h ↦ hj (hi.tail ⟨Or.inl e, hreach i hi, h.trans (Nat.gcd_dvd_right _ _)⟩)
  have cross' (i j : I) (e : E i j) (hi : ¬ reach i) (hj : reach j) : G[i,j] ∣ w :=
    crossing i j fun h ↦ hi (hj.tail ⟨Or.inr e, hreach j hj, h.trans (Nat.gcd_dvd_left _ _)⟩)
  let left (i j : I) := rc[M i,G[i,j],g₁[i,j]]
  let right (i j : I) := rc[M j,G[i,j],g₂[i,j]]
  have readLeft (i j : I) (l : Fin r) :
      ((x i ≫ map k r (left i j)) ≫ coord (ZMod G[i,j]) k r l) PUnit.unit =
        (value i : ZMod G[i,j]) := by
    rw [Category.assoc, map_coord k r (left i j), ← Category.assoc, coord_read]
    exact map_natCast (g₁[i,j]) _
  have readRight (i j : I) (l : Fin r) :
      ((x j ≫ map k r (right i j)) ≫ coord (ZMod G[i,j]) k r l) PUnit.unit =
        (value j : ZMod G[i,j]) := by
    rw [Category.assoc, map_coord k r (right i j), ← Category.assoc, coord_read]
    exact map_natCast (g₂[i,j]) _
  have edges (i j : I) (e : E i j) : x i ≫ map k r (left i j) = x j ≫ map k r (right i j) := by
    apply hom_ext (ZMod G[i,j]) k r
    intro l
    apply ConcreteCategory.ext_apply
    rintro ⟨⟩
    rw [readLeft, readRight]
    by_cases hi : reach i <;> by_cases hj : reach j
    · simp only [value, ite_eq_left hi, ite_eq_left hj]
    · simpa only [value, ite_eq_left hi, ite_eq_right hj, Nat.cast_zero] using
        (ZMod.natCast_eq_zero_iff w G[i,j]).mpr (cross i j e hi hj)
    · simpa only [value, ite_eq_right hi, ite_eq_left hj, Nat.cast_zero] using
        ((ZMod.natCast_eq_zero_iff w G[i,j]).mpr (cross' i j e hi hj)).symm
    · simp only [value, ite_eq_right hi, ite_eq_right hj]
  refine ⟨⟨x, edges⟩, ?_⟩
  rintro ⟨y, hy⟩
  have he := y.property a b
  change y.val a ≫ map k r (left a b) = y.val b ≫ map k r (right a b) at he
  change y.val = x at hy
  rw [hy] at he
  have hcoord := congrArg (fun f : PUnit ⟶ D[G[a,b]] ↦
    (f ≫ coord (ZMod G[a,b]) k r c) PUnit.unit) he
  rw [readLeft, readRight] at hcoord
  have hw : (w : ZMod G[a,b]) = 0 := by
    have here : reach a := .refl
    have there : ¬ reach b := hsep
    simpa only [value, ite_eq_left here, ite_eq_right there, Nat.cast_zero] using hcoord
  have hd := (Nat.dvd_gcd ha hb).trans ((ZMod.natCast_eq_zero_iff _ _).mp hw)
  have hwne : w ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) (Nat.ordCompl_pos p hL).ne'
  have hn := (hp.pow_dvd_iff_le_factorization hwne).mp hd
  rw [show w.factorization p = d from scaledOrdCompl_valuation hp hL] at hn
  exact Nat.not_succ_le_self d hn

end CategoryTheory.higherInfinitesimalsTuple
