/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CylinderBurnside
import MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilings
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Burnside count of torus tilings under the rectangle group

Let both side lengths be positive, let `R` be a subgroup of the dihedral group of order `8`
contained in the rectangle symmetries, and let `R` act on a finite set of designs with decidable
equality. The number of torus tilings up to shifts and `R` is the sum of the torus shift sums
divided by the product of the number of cells and the order of `R`. The shifts and rectangle
symmetries compose by a semidirect product: each symmetry reverses the direction of shifts in
the coordinates it reflects.

## References

* Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 37
  (`jis-2024-24.6.1-thm-37`).
-/

namespace MetaMathlibExt

open scoped BigOperators

private def torusAut (n m : ℕ) (bc br : Bool) :
    MulAut (Multiplicative (ZMod n) × Multiplicative (ZMod m)) where
  toFun p := ((if bc then p.1⁻¹ else p.1), (if br then p.2⁻¹ else p.2))
  invFun p := ((if bc then p.1⁻¹ else p.1), (if br then p.2⁻¹ else p.2))
  left_inv p := by cases bc <;> cases br <;> simp
  right_inv p := by cases bc <;> cases br <;> simp
  map_mul' p q := by
    refine Prod.ext ?_ ?_ <;> cases bc <;> cases br <;> simp [mul_inv_rev, mul_comm]

-- A symmetry conjugates torus shifts to shifts in the reflected directions.
private def rectShiftAut (n m : ℕ) :
    DihedralGroup 4 → MulAut (Multiplicative (ZMod n) × Multiplicative (ZMod m))
  | .r i => if i = 2 then torusAut n m true true else torusAut n m false false
  | .sr i =>
      if i = 0 then torusAut n m true false
      else if i = 2 then torusAut n m false true
      else torusAut n m false false

private theorem rectShiftAut_mul {g h : DihedralGroup 4}
    (hg : g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2)
    (hh : h = .r 0 ∨ h = .r 2 ∨ h = .sr 0 ∨ h = .sr 2)
    (hgh : g * h = .r 0 ∨ g * h = .r 2 ∨ g * h = .sr 0 ∨ g * h = .sr 2)
    (n m : ℕ) :
    rectShiftAut n m (g * h) = rectShiftAut n m g * rectShiftAut n m h := by
  apply MulEquiv.ext
  intro p
  change rectShiftAut n m (g * h) p = rectShiftAut n m g (rectShiftAut n m h p)
  rcases hg with rfl | rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl | rfl <;>
    rcases hgh with hgh | hgh | hgh | hgh <;>
    (first | exact absurd hgh (by decide) | rw [hgh]) <;>
    simp [-DihedralGroup.r_zero, rectShiftAut, torusAut,
      show (0 : ZMod 4) ≠ 2 by decide, show (2 : ZMod 4) ≠ 0 by decide]

private def torusAction (n m : ℕ) (R : Subgroup (DihedralGroup 4))
    (hR : ∀ g ∈ R, g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2) :
    R →* MulAut (Multiplicative (ZMod n) × Multiplicative (ZMod m)) where
  toFun g := rectShiftAut n m g
  map_one' := by
    apply MulEquiv.ext
    intro p
    change rectShiftAut n m (1 : DihedralGroup 4) p = p
    rw [DihedralGroup.one_def]
    rfl
  map_mul' g h := rectShiftAut_mul (hR _ g.property) (hR _ h.property)
    (hR _ (g * h).property) n m

private theorem rectCellAction_shift_mul_torus {g h : DihedralGroup 4}
    (hg : g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2)
    (hh : h = .r 0 ∨ h = .r 2 ∨ h = .sr 0 ∨ h = .sr 2)
    (hgh : g * h = .r 0 ∨ g * h = .r 2 ∨ g * h = .sr 0 ∨ g * h = .sr 2)
    (n m : ℕ) (c : ZMod n × ZMod m) (a1 : ZMod n) (a2 : ZMod m)
    (b1 : Multiplicative (ZMod n)) (b2 : Multiplicative (ZMod m)) :
    rectCellAction n m (g * h)
        (c.1 + (a1 + ((rectShiftAut n m g) (b1, b2)).1.toAdd),
          c.2 + (a2 + ((rectShiftAut n m g) (b1, b2)).2.toAdd)) =
      let u := rectCellAction n m g (c.1 + a1, c.2 + a2)
      rectCellAction n m h (u.1 + b1.toAdd, u.2 + b2.toAdd) := by
  rcases hg with rfl | rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl | rfl <;>
    rcases hgh with hgh | hgh | hgh | hgh <;>
    (first | exact absurd hgh (by decide) | rw [hgh]) <;>
    refine Prod.ext ?_ ?_ <;>
    simp [-DihedralGroup.r_zero, rectCellAction_r_zero, rectCellAction_r_two,
      rectCellAction_sr_zero, rectCellAction_sr_two, rectShiftAut, torusAut,
      cellR2, cellF, cellR2F, show (0 : ZMod 4) ≠ 2 by decide,
      show (2 : ZMod 4) ≠ 0 by decide] <;>
    ring

private abbrev TorusGroup (n m : ℕ) (R : Subgroup (DihedralGroup 4))
    (hR : ∀ g ∈ R, g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2) :=
  (Multiplicative (ZMod n) × Multiplicative (ZMod m)) ⋊[torusAction n m R hR] R

@[instance_reducible] private def actOnTilings {T : Type*} (n m : ℕ)
    (R : Subgroup (DihedralGroup 4))
    (hR : ∀ g ∈ R, g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2) [MulAction R T] :
    MulAction (TorusGroup n m R hR) (ZMod n × ZMod m → T) where
  smul s F := fun c =>
    s.right⁻¹ • F (rectCellAction n m s.right (c.1 + s.left.1.toAdd, c.2 + s.left.2.toAdd))
  one_smul F := by
    funext c
    change (1 : R)⁻¹ • F (rectCellAction n m (1 : DihedralGroup 4) (c.1 + 0, c.2 + 0)) = F c
    rw [DihedralGroup.one_def, rectCellAction_r_zero]
    simp
  mul_smul s t F := by
    funext c
    let u := rectCellAction n m s.right (c.1 + s.left.1.toAdd, c.2 + s.left.2.toAdd)
    change (s.right * t.right)⁻¹ • F (rectCellAction n m ((s.right : DihedralGroup 4) * t.right)
        (c.1 + (s.left.1.toAdd + ((rectShiftAut n m s.right) (t.left.1, t.left.2)).1.toAdd),
          c.2 + (s.left.2.toAdd + ((rectShiftAut n m s.right) (t.left.1, t.left.2)).2.toAdd))) =
      s.right⁻¹ • (t.right⁻¹ • F
        (rectCellAction n m t.right (u.1 + t.left.1.toAdd, u.2 + t.left.2.toAdd)))
    rw [rectCellAction_shift_mul_torus (hR _ s.right.property) (hR _ t.right.property)
      (hR _ (s.right * t.right).property), mul_inv_rev, ← mul_smul]
    have hst : Commute s.right t.right := by
      apply Subtype.ext
      change (s.right : DihedralGroup 4) * t.right = t.right * s.right
      rcases hR _ s.right.property with hs | hs | hs | hs <;>
        rcases hR _ t.right.property with ht | ht | ht | ht <;> rw [hs, ht] <;> decide
    rw [(hst.inv_left.inv_right).eq]

/-- **Burnside count of torus tilings under the rectangle group.** Let $T$ be a finite set of tile
designs and let $n, m \ge 1$. Let $R$ be a subgroup of the dihedral group of order $8$, whose
elements are the rotations $r_i$ and reflections $sr_i$ for $i \in \mathbb{Z}/4\mathbb{Z}$, such
that every element of $R$ is one of $r_0$, $r_2$, $sr_0$, $sr_2$, and let $R$ act on $T$. Tilings
of the $n \times m$ torus are maps $F : \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z} \to T$.
Identify tilings under the equivalence relation generated by
$F \sim \bigl(c \mapsto g^{-1} \cdot F(g \cdot (c + v))\bigr)$ for
$v \in \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$ and $g \in R$, where $g$ acts on cells
by the rectangle-group cell action. Then the number of equivalence classes is

$$\frac{1}{n m \lvert R \rvert} \sum_{g \in R} \mathrm{fix}_g,$$

where $\mathrm{fix}_g$ is the torus shift sum of the cell map of $g$ and the permutation
$t \mapsto g \cdot t$ of $T$, that is, the number of pairs $(v, F)$ of a shift
$v \in \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$ and a tiling $F$ with
$F(g \cdot (c + v)) = g \cdot F(c)$ for every cell $c$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 37
        (`jis-2024-24.6.1-thm-37`). -/
public theorem rectTorus_distinctTilings_burnside {T : Type*} [Fintype T]
    [DecidableEq T] (n m : ℕ) [NeZero n] [NeZero m]
    (R : Subgroup (DihedralGroup 4)) [DecidablePred (· ∈ R)] [MulAction R T]
    (hR : ∀ g ∈ R, g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2) :
    (Nat.card (Quot fun F F' : ZMod n × ZMod m → T =>
        ∃ v : ZMod n × ZMod m, ∃ g : R, ∀ c, F' c = g⁻¹ • F (rectCellAction n m g (c + v))) : ℚ) =
      1 / (n * m * Nat.card R) * ∑ g : R,
        (torusShiftSum n m (rectCellAction n m g) (MulAction.toPerm g : Equiv.Perm T) : ℚ) := by
  classical
  let A := TorusGroup n m R hR
  let X := ZMod n × ZMod m → T
  let : MulAction A X := actOnTilings n m R hR
  let e : A ≃ R × ZMod n × ZMod m :=
    ⟨fun s => (s.right, s.left.1.toAdd, s.left.2.toAdd),
      fun p => ⟨(Multiplicative.ofAdd p.2.1, Multiplicative.ofAdd p.2.2), p.1⟩,
      fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  let : Fintype A := Fintype.ofEquiv _ e.symm
  let Ω := Quotient (MulAction.orbitRel A X)
  let : Fintype Ω := Fintype.ofFinite Ω
  let (s : A) : Fintype (MulAction.fixedBy X s) := Fintype.ofFinite _
  let o : (Quot fun F F' : X => ∃ v : ZMod n × ZMod m, ∃ g : R,
      ∀ c, F' c = g⁻¹ • F (rectCellAction n m g (c + v))) ≃ Ω :=
    Quot.congrRight fun F F' => by
      refine (show _ ↔ MulAction.orbitRel A X F' F from ?_).trans
        ⟨(MulAction.orbitRel A X).iseqv.symm, (MulAction.orbitRel A X).iseqv.symm⟩
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      constructor
      · rintro ⟨v, g, h⟩
        refine ⟨⟨(Multiplicative.ofAdd v.1, Multiplicative.ofAdd v.2), g⟩, ?_⟩
        funext c
        exact (h c).symm
      · rintro ⟨s, h⟩
        refine ⟨(s.left.1.toAdd, s.left.2.toAdd), s.right, fun c => ?_⟩
        exact (congrFun h c).symm
  have hfixed (s : A) : Fintype.card (MulAction.fixedBy X s) =
      fixedTilingCount
        (fun c : ZMod n × ZMod m =>
          rectCellAction n m s.right (c.1 + s.left.1.toAdd, c.2 + s.left.2.toAdd))
        (MulAction.toPerm s.right : Equiv.Perm T) := by
    unfold fixedTilingCount
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro F
    rw [MulAction.mem_fixedBy, funext_iff]
    exact forall_congr' fun c => inv_smul_eq_iff
  have hsum : (∑ g : R, torusShiftSum n m (rectCellAction n m g)
      (MulAction.toPerm g : Equiv.Perm T)) = Fintype.card Ω * Fintype.card A := by
    rw [← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group A X]
    simp only [torusShiftSum, ← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv e _ _ hfixed).symm
  have hcard : Fintype.card A = n * m * Nat.card R := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card,
      ← Nat.card_eq_fintype_card (α := R)]
    ring
  have hne : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum' := congrArg (fun k : ℕ => (k : ℚ)) hsum
  push_cast at hsum'
  have hD : (n : ℚ) * (m : ℚ) * (Nat.card R : ℚ) = (Fintype.card A : ℚ) := by
    exact_mod_cast hcard.symm
  rw [Nat.card_congr o, Nat.card_eq_fintype_card, hsum', hD]
  field_simp

end MetaMathlibExt
