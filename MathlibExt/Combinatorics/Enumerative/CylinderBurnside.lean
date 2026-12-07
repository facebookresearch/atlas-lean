/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridSecondReflectionTilings
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Burnside's lemma for cylinder tilings

Let both side lengths be positive, let `R` be a subgroup of the rectangle symmetries, and let
`R` act on a finite set of designs with decidable equality. The number of cylinder tilings up to
cyclic column shifts and `R` is the sum of the fixed-tiling counts divided by the product of
the cylinder width and the order of `R`. The shift and rectangle symmetry compose by a
semidirect product: the horizontal reflection and the half-turn reverse the direction of shifts.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, pp. 1–35. Definition 2 (p. 6) gives
  the cell symmetries, Definition 5 (p. 7) gives the column-sign action, and Theorem 32 (p. 21)
  gives the Burnside count, with the rectangle-group restriction of Section 4 (p. 16).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf
-/

namespace MetaMathlibExt

open scoped BigOperators

@[expose] public section

/-- **Action of the rectangle group on grid cells.** Let $n, m \in \mathbb{N}$ and consider the
pairs in $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$ (for $n, m \ge 1$, the cells of the
$n \times m$ grid). Write the elements of the dihedral group of order $8$ as rotations $r_i$ and
reflections $sr_i$ for $i \in \mathbb{Z}/4\mathbb{Z}$. Each element acts on these pairs as follows:
$r_0$ by the identity, $r_i$ with $i \ne 0$ by the half-turn $(x, y) \mapsto (-1 - x, -1 - y)$,
$sr_0$ by the reflection $(x, y) \mapsto (-1 - x, y)$, and $sr_i$ with $i \ne 0$ by the reflection
$(x, y) \mapsto (x, -1 - y)$.

The paper's rectangle group $D_4 = \langle r^2, f \rangle$ is the subgroup
$\{r_0, r_2, sr_0, sr_2\}$, with $f = sr_0$, $r^2 = r_2$ and $r^2 f = sr_2$. On this subgroup the
assignment of cell maps is a homomorphism into maps under composition; the values at $r_1$, $r_3$,
$sr_1$ and $sr_3$ are never used.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Definition 2 (p. 6; the
        dihedral action on cells). -/
public def rectCellAction (n m : ℕ) : DihedralGroup 4 → ZMod n × ZMod m → ZMod n × ZMod m
  | .r i => if i = 0 then id else cellR2 n m
  | .sr i => if i = 0 then cellF n m else cellR2F n m

/-- **Rectangle-group cell action of the identity.** Let $n, m \in \mathbb{N}$, and let $r_i$
($i \in \mathbb{Z}/4\mathbb{Z}$) denote the rotations of the dihedral group of order $8$. Under the
rectangle-group action on $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$ (for $n, m \ge 1$,
the cells of the $n \times m$ grid), the identity element $r_0$ acts as the identity map.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Definition 2 (p. 6). -/
public theorem rectCellAction_r_zero (n m : ℕ) : rectCellAction n m (.r 0) = id := rfl

/-- **Rectangle-group cell action of the half-turn.** Let $n, m \in \mathbb{N}$, and let $r_i$
($i \in \mathbb{Z}/4\mathbb{Z}$) denote the rotations of the dihedral group of order $8$. Under the
rectangle-group action on $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$ (for $n, m \ge 1$,
the cells of the $n \times m$ grid), $r_2$ acts as the half-turn $(x, y) \mapsto (-1 - x, -1 - y)$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Definition 2 (p. 6). -/
public theorem rectCellAction_r_two (n m : ℕ) : rectCellAction n m (.r 2) = cellR2 n m := by
  simp [rectCellAction, show (2 : ZMod 4) ≠ 0 by decide]

/-- **Rectangle-group cell action of the reflection f.** Let $n, m \in \mathbb{N}$, and let $sr_i$
($i \in \mathbb{Z}/4\mathbb{Z}$) denote the reflections of the dihedral group of order $8$. Under
the rectangle-group action on $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$ (for
$n, m \ge 1$, the cells of the $n \times m$ grid), $sr_0$ (the paper's $f$) acts as the reflection
$(x, y) \mapsto (-1 - x, y)$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Definition 2 (p. 6). -/
public theorem rectCellAction_sr_zero (n m : ℕ) : rectCellAction n m (.sr 0) = cellF n m := rfl

/-- **Rectangle-group cell action of the reflection r²f.** Let $n, m \in \mathbb{N}$, and let
$sr_i$ ($i \in \mathbb{Z}/4\mathbb{Z}$) denote the reflections of the dihedral group of order $8$.
Under the rectangle-group action on $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$ (for
$n, m \ge 1$, the cells of the $n \times m$ grid), $sr_2$ (the paper's $r^2 f$) acts as the
reflection $(x, y) \mapsto (x, -1 - y)$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Definition 2 (p. 6). -/
public theorem rectCellAction_sr_two (n m : ℕ) : rectCellAction n m (.sr 2) = cellR2F n m := by
  simp [rectCellAction, show (2 : ZMod 4) ≠ 0 by decide]

end

private abbrev IsRectSymmetry (g : DihedralGroup 4) : Prop :=
  g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2

private def flipsColumn : DihedralGroup 4 → Bool
  | .r i => decide (i = 2)
  | .sr i => decide (i = 0)

private def flipsRow : DihedralGroup 4 → Bool
  | .r i | .sr i => decide (i = 2)

private theorem flipsColumn_mul {g h : DihedralGroup 4}
    (hg : IsRectSymmetry g) (hh : IsRectSymmetry h) :
    flipsColumn (g * h) = Bool.xor (flipsColumn g) (flipsColumn h) := by
  rcases hg with rfl | rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl | rfl <;> decide

private theorem flipsRow_mul {g h : DihedralGroup 4}
    (hg : IsRectSymmetry g) (hh : IsRectSymmetry h) :
    flipsRow (g * h) = Bool.xor (flipsRow g) (flipsRow h) := by
  rcases hg with rfl | rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl | rfl <;> decide

private def reflectCoord {n : ℕ} (b : Bool) (x : ZMod n) : ZMod n := if b then -1 - x else x

private theorem rectCellAction_eq_reflect {g : DihedralGroup 4} (hg : IsRectSymmetry g)
    (n m : ℕ) (c : ZMod n × ZMod m) :
    rectCellAction n m g c = (reflectCoord (flipsColumn g) c.1, reflectCoord (flipsRow g) c.2) := by
  rcases hg with rfl | rfl | rfl | rfl <;>
    simp [-DihedralGroup.r_zero, rectCellAction_r_zero, rectCellAction_r_two,
      rectCellAction_sr_zero, rectCellAction_sr_two, reflectCoord, flipsColumn, flipsRow,
      cellR2, cellF, cellR2F, show (0 : ZMod 4) ≠ 2 by decide, show (2 : ZMod 4) ≠ 0 by decide]

-- A horizontal reflection conjugates translation to translation in the opposite direction.
private def signedShift (n : ℕ) (b : Bool) : MulAut (Multiplicative (ZMod n)) where
  toFun a := if b then a⁻¹ else a
  invFun a := if b then a⁻¹ else a
  left_inv a := by cases b <;> simp
  right_inv a := by cases b <;> simp
  map_mul' a c := by cases b <;> simp [mul_inv_rev, mul_comm]

private def horizontalAction (n : ℕ) (R : Subgroup (DihedralGroup 4))
    (hR : ∀ g ∈ R, IsRectSymmetry g) : R →* MulAut (Multiplicative (ZMod n)) where
  toFun g := signedShift n (flipsColumn g)
  map_one' := by
    ext a
    change signedShift n (flipsColumn (1 : DihedralGroup 4)) a = a
    rw [DihedralGroup.one_def]
    rfl
  map_mul' g h := by
    ext a
    change signedShift n (flipsColumn ((g : DihedralGroup 4) * h)) a =
      signedShift n (flipsColumn g) (signedShift n (flipsColumn h) a)
    rw [flipsColumn_mul (hR _ g.property) (hR _ h.property)]
    cases flipsColumn (g : DihedralGroup 4) <;> cases flipsColumn (h : DihedralGroup 4) <;>
      simp [signedShift, Bool.xor]

private theorem rectCellAction_shift_mul {g h : DihedralGroup 4}
    (hg : IsRectSymmetry g) (hh : IsRectSymmetry h) (hgh : IsRectSymmetry (g * h))
    (n m : ℕ) (c : ZMod n × ZMod m) (a : ZMod n) (b : Multiplicative (ZMod n)) :
    rectCellAction n m (g * h) (c.1 + (a + (signedShift n (flipsColumn g) b).toAdd), c.2) =
      let u := rectCellAction n m g (c.1 + a, c.2)
      rectCellAction n m h (u.1 + b.toAdd, u.2) := by
  rw [rectCellAction_eq_reflect hgh, rectCellAction_eq_reflect hg, rectCellAction_eq_reflect hh,
    flipsColumn_mul hg hh, flipsRow_mul hg hh]
  apply Prod.ext
  · cases flipsColumn g <;> cases flipsColumn h <;>
      simp [reflectCoord, signedShift, Bool.xor, toAdd_inv] <;> ring
  · cases flipsRow g <;> cases flipsRow h <;> simp [reflectCoord, Bool.xor]

private abbrev CylinderGroup (n : ℕ) (R : Subgroup (DihedralGroup 4))
    (hR : ∀ g ∈ R, IsRectSymmetry g) := Multiplicative (ZMod n) ⋊[horizontalAction n R hR] R

@[instance_reducible] private def actOnTilings {T : Type*} (n m : ℕ)
    (R : Subgroup (DihedralGroup 4)) (hR : ∀ g ∈ R, IsRectSymmetry g) [MulAction R T] :
    MulAction (CylinderGroup n R hR) (ZMod n × ZMod m → T) where
  smul s F := fun c => s.right⁻¹ • F (rectCellAction n m s.right (c.1 + s.left.toAdd, c.2))
  one_smul F := by
    funext c
    change (1 : R)⁻¹ • F (rectCellAction n m (1 : DihedralGroup 4) (c.1 + 0, c.2)) = F c
    rw [DihedralGroup.one_def, rectCellAction_r_zero]
    simp
  mul_smul s t F := by
    funext c
    let u := rectCellAction n m s.right (c.1 + s.left.toAdd, c.2)
    change (s.right * t.right)⁻¹ • F (rectCellAction n m ((s.right : DihedralGroup 4) * t.right)
      (c.1 + (s.left.toAdd + (signedShift n (flipsColumn s.right) t.left).toAdd), c.2)) =
      s.right⁻¹ • (t.right⁻¹ • F (rectCellAction n m t.right (u.1 + t.left.toAdd, u.2)))
    rw [rectCellAction_shift_mul (hR _ s.right.property) (hR _ t.right.property)
      (hR _ (s.right * t.right).property), mul_inv_rev, ← mul_smul]
    -- The two inverse design actions commute because the rectangle subgroup is abelian.
    have hst : Commute s.right t.right := by
      apply Subtype.ext
      change (s.right : DihedralGroup 4) * t.right = t.right * s.right
      rcases hR _ s.right.property with hs | hs | hs | hs <;>
        rcases hR _ t.right.property with ht | ht | ht | ht <;> rw [hs, ht] <;> decide
    rw [(hst.inv_left.inv_right).eq]

/-- **Burnside count of cylinder tilings under rectangle symmetries.** Let $T$ be a finite set of
tile designs, let $n, m \ge 1$, and let $R$ be a subgroup of the dihedral group
$\langle r, f \rangle$ of order $8$ that is contained in the rectangle group
$\lbrace 1, r^2, f, r^2 f \rbrace$ and acts on $T$. For $g \in R$ let $\phi_g$ be its cell map on
$\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$: $\phi_1(x, y) = (x, y)$,
$\phi_{r^2}(x, y) = (-1 - x, -1 - y)$, $\phi_f(x, y) = (-1 - x, y)$ and
$\phi_{r^2 f}(x, y) = (x, -1 - y)$. Consider the equivalence relation on tilings
$F : \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z} \to T$ generated by relating $F$ to $F'$
whenever there are $a \in \mathbb{Z}/n\mathbb{Z}$ and $g \in R$ with
$F'(x, y) = g^{-1} \cdot F(\phi_g(x + a, y))$ for every cell $(x, y)$. For $g \in R$ let $N_g$ be
the sum over $a \in \mathbb{Z}/n\mathbb{Z}$ of the number of tilings $F$ with
$F(\phi_g(x + a, y)) = g \cdot F(x, y)$ for every cell $(x, y)$. Then the number of equivalence
classes is $\frac{1}{n|R|} \sum_{g \in R} N_g$.

As in the paper, the tile designs form an $R$-set: only the subgroup $R$ acts on $T$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 32
        (`jis-2024-24.6.1-thm-32`). -/
public theorem cylinder_distinctTilings_burnside {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m]
    (R : Subgroup (DihedralGroup 4)) [DecidablePred (· ∈ R)] [MulAction R T]
    (hR : ∀ g ∈ R, g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2) :
    (Nat.card (Quot fun F F' : ZMod n × ZMod m → T =>
        ∃ a : ZMod n, ∃ g : R, ∀ c, F' c = g⁻¹ • F (rectCellAction n m g (c.1 + a, c.2))) : ℚ) =
      1 / (n * Nat.card R) * ∑ g : R,
        (cylinderShiftSum n m (rectCellAction n m g) (MulAction.toPerm g : Equiv.Perm T) : ℚ) := by
  classical
  let A := CylinderGroup n R hR
  let X := ZMod n × ZMod m → T
  let : MulAction A X := actOnTilings n m R hR
  let e : A ≃ R × ZMod n :=
    ⟨fun s => (s.right, s.left.toAdd), fun p => ⟨Multiplicative.ofAdd p.2, p.1⟩,
      fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  let : Fintype A := Fintype.ofEquiv _ e.symm
  let Ω := Quotient (MulAction.orbitRel A X)
  let : Fintype Ω := Fintype.ofFinite Ω
  let (s : A) : Fintype (MulAction.fixedBy X s) := Fintype.ofFinite _
  let o : (Quot fun F F' : X => ∃ a : ZMod n, ∃ g : R,
      ∀ c, F' c = g⁻¹ • F (rectCellAction n m g (c.1 + a, c.2))) ≃ Ω :=
    Quot.congrRight fun F F' => by
      refine (show _ ↔ MulAction.orbitRel A X F' F from ?_).trans
        ⟨(MulAction.orbitRel A X).iseqv.symm, (MulAction.orbitRel A X).iseqv.symm⟩
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      exact ⟨fun ⟨a, g, h⟩ => ⟨⟨Multiplicative.ofAdd a, g⟩, funext fun c => (h c).symm⟩,
        fun ⟨s, h⟩ => ⟨s.left.toAdd, s.right, fun c => (congrFun h c).symm⟩⟩
  have hfixed (s : A) : Fintype.card (MulAction.fixedBy X s) =
      fixedTilingCount
        (fun c : ZMod n × ZMod m => rectCellAction n m s.right (c.1 + s.left.toAdd, c.2))
        (MulAction.toPerm s.right : Equiv.Perm T) := by
    unfold fixedTilingCount
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro F
    rw [MulAction.mem_fixedBy, funext_iff]
    exact forall_congr' fun c => inv_smul_eq_iff
  have hsum : (∑ g : R, cylinderShiftSum n m (rectCellAction n m g)
      (MulAction.toPerm g : Equiv.Perm T)) = Fintype.card Ω * Fintype.card A := by
    rw [← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group A X]
    simp only [cylinderShiftSum, ← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv e _ _ hfixed).symm
  have hcard : Fintype.card A = n * Nat.card R := by
    rw [Fintype.card_congr e, Fintype.card_prod, ← Nat.card_eq_fintype_card (α := R),
      ZMod.card, Nat.mul_comm]
  have hne : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum' := congrArg (fun k : ℕ => (k : ℚ)) hsum
  push_cast at hsum'
  rw [Nat.card_congr o, Nat.card_eq_fintype_card, hsum', ← Nat.cast_mul, ← hcard]
  field_simp

end MetaMathlibExt
