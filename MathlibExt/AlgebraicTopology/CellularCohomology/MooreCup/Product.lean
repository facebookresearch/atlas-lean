/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularCohomology.MooreCup.Classes

/-!
# A mixed torsion product distinguishes the graded rings
-/

@[expose] public noncomputable section

namespace MooreCup

variable (k : ℤ)

def rep (x : Data) : cycles k := ⟨pack k x.1 (fun i => (x.2 i).val), pack_closed ..⟩

lemma rep_read (x : Data) : additive k (classOf k (rep k x)) = x := by
  rw [additive_class, rep, read_pack]; ext i <;> simp

lemma rep_class (x : H k) : classOf k (rep k (additive k x)) = x :=
  (additive k).injective (rep_read ..)

abbrev scalar (x : Data) (i : Free) : ZMod 2 := x.1 i

def multiply (x y : Data) : Data := (fun
  | .pt => x.1 .pt * y.1 .pt
  | .a => x.1 .pt * y.1 .a + x.1 .a * y.1 .pt
  | .top => x.1 .pt * y.1 .top + x.1 .top * y.1 .pt, fun
  | .u => scalar x .pt * y.2 .u + x.2 .u * scalar y .pt
  | .v => scalar x .pt * y.2 .v + x.2 .v * scalar y .pt
  | .av => scalar x .pt * y.2 .av + scalar x .a * y.2 .v + x.2 .v * scalar y .a +
      x.2 .av * scalar y .pt
  | .mix => scalar x .pt * y.2 .mix + x.2 .mix * scalar y .pt
  | .uv => scalar x .pt * y.2 .uv + x.2 .u * y.2 .v + x.2 .v * y.2 .u + x.2 .uv * scalar y .pt
  | .topv => scalar x .pt * y.2 .topv + scalar x .top * y.2 .v +
      k * (scalar x .a * y.2 .mix + x.2 .mix * scalar y .a) +
      x.2 .v * scalar y .top + x.2 .topv * scalar y .pt)

private lemma read_rep_mul (x y : Data) : readCycle k (rep k x * rep k y) = multiply k x y := by
  apply Prod.ext <;> funext i <;> cases i <;>
    simp [readCycle, rep, pack, free, tors, multiply, scalar, cup, baseCup, parity,
    show ∀ x y : Co k, x*y = cup x y from fun _ _ => rfl] <;> ring

/-- **All integral cup coordinates of the two product models.** For the sphere-pair
attachment and the wedge attachment, multiply integral cohomology classes by multiplying
their cocycle representatives. In the resulting normal form the only coefficient involving
the mixed four-cell attachment is the top torsion coordinate. Its additional term is $k$
times the sum of the two cross-products of the degree-two free and degree-five mixed entries,
reduced modulo two.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed pp. 307–308, for the distinguishing
cup. The multiplication on arbitrary integral classes is derived here. -/
theorem read_mul (x y : H k) : additive k (x*y) = multiply k (additive k x) (additive k y) := by
  conv_lhs => rw [← rep_class k x, ← rep_class k y, ← map_mul, additive_class]
  exact read_rep_mul ..

def Free.deg : Free → ℕ | .pt => 0 | .a => 2 | .top => 4

def Tor.deg : Tor → ℕ | .u | .v => 3 | .av | .mix => 5 | .uv => 6 | .topv => 7

def Homogeneous {R : Type*} [CommRing R] {k : R} (n : ℕ) (x : Co k) : Prop :=
  ∀ j i, j.deg + i.deg ≠ n → x j i = 0

def Pure (n : ℕ) (x : H k) : Prop := ∃ c : cycles k, Homogeneous n c.val ∧ classOf k c = x

theorem pure_mul {n m : ℕ} {x y : H k} (hx : Pure k n x) (hy : Pure k m y) :
    Pure k (n+m) (x*y) := by
  obtain ⟨c,hc,rfl⟩ := hx; obtain ⟨z,hz,rfl⟩ := hy; refine ⟨c*z,?_,map_mul _ _ _⟩
  have hv (j : YCell) (i : XCell) (j' : YCell) (i' : XCell)
      (h : (j.deg+i.deg)+(j'.deg+i'.deg) ≠ n+m) :
      c.val j i * z.val j' i' = 0 := by
    by_cases e : j.deg+i.deg = n
    · rw [hz j' i' (by omega), mul_zero]
    · rw [hc j i e, zero_mul]
  intro j i hi; change cup c.val z.val j i = _
  cases j <;> cases i <;> simp only [XCell.deg, YCell.deg] at hi <;>
    simp (disch := (simp only [XCell.deg,YCell.deg]; omega)) [cup, baseCup, parity, mul_neg, hv]

def InDegree (n : ℕ) (x : Data) : Prop :=
  (∀ i : Free, i.deg ≠ n → x.1 i = 0) ∧ (∀ i : Tor, i.deg ≠ n → x.2 i = 0)

/-- **The degrees of the free and torsion coordinates of a Moore product.** An integral
cellular cohomology class in the fifteen-cell product model has a representative supported
in degree $n$ exactly when its coordinates in the other degrees vanish. The three free
coordinates have degrees $0,2,4$; the six order-two coordinates have degrees $3,3,5,5,6,7$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed pp. 307–308, for the graded groups.
The representative criterion for arbitrary mixed attachment coefficient is derived here. -/
lemma pure_iff (n : ℕ) (x : H k) : Pure k n x ↔ InDegree n (additive k x) := by
  constructor
  · rintro ⟨c,h,rfl⟩; rw [additive_class]; constructor
    · intro i hi; cases i
      · exact h .pt .pt hi
      · exact h .pt .a hi
      · exact h .pt .top hi
    · intro i hi; cases i
      · change ((c.val .pt .u : ℤ) : ZMod 2) = 0; rw [h .pt .u hi, Int.cast_zero]
      · change ((c.val .v .pt : ℤ) : ZMod 2) = 0; rw [h .v .pt hi, Int.cast_zero]
      · change ((c.val .v .a : ℤ) : ZMod 2) = 0; rw [h .v .a hi, Int.cast_zero]
      · change ((c.val .v .b : ℤ) : ZMod 2) = 0; rw [h .v .b hi, Int.cast_zero]
      · change ((c.val .v .u : ℤ) : ZMod 2) = 0; rw [h .v .u hi, Int.cast_zero]
      · change ((c.val .v .top : ℤ) : ZMod 2) = 0; rw [h .v .top hi, Int.cast_zero]
  · intro h; refine ⟨rep k (additive k x), ?_, rep_class k x⟩
    intro j i hi; cases j <;> cases i <;> simp only [rep, pack] <;> first
      | exact h.1 .pt hi | exact h.1 .a hi | exact h.1 .top hi
      | rw [h.2 .u hi]; rfl | rw [h.2 .v hi]; rfl | rw [h.2 .av hi]; rfl
      | rw [h.2 .mix hi]; rfl | rw [h.2 .uv hi]; rfl | rw [h.2 .topv hi]; rfl

def genF (i : Free) : H k := classOf k (rep k (Pi.single i 1,0))
def genT (i : Tor) : H k := classOf k (rep k (0,Pi.single i 1))

lemma genF_read (i : Free) : additive k (genF k i) = (Pi.single i 1,0) := rep_read ..
lemma genT_read (i : Tor) : additive k (genT k i) = (0,Pi.single i 1) := rep_read ..

lemma genF_pure (i : Free) : Pure k i.deg (genF k i) := by
  rw [pure_iff, genF_read]; constructor
  · intro j h; apply Pi.single_eq_of_ne; exact fun e => h (e ▸ rfl)
  · exact fun _ _ => rfl

lemma genT_pure (i : Tor) : Pure k i.deg (genT k i) := by
  rw [pure_iff, genT_read]; constructor
  · exact fun _ _ => rfl
  · intro j h; apply Pi.single_eq_of_ne; exact fun e => h (e ▸ rfl)

lemma torsion_order (i : Tor) : genT k i ≠ 0 ∧ 2 • genT k i = 0 := by
  constructor
  · intro h; have he := congrArg (fun z => (additive k z).2 i) h; simp [genT_read] at he
  · apply (additive k).injective; rw [two_nsmul, map_add, genT_read, map_zero]
    apply Prod.ext
    · simp
    · let g : Tor → ZMod 2 := Pi.single i 1
      funext j; change g j + g j = 0
      rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- **The degree-two class reads the parity of the mixed attachment.** In the integral
cellular cohomology ring after taking the Moore product, the degree-two sphere class times
the linked degree-five class is zero if the mixed four-cell coefficient is even and is the
top degree-seven torsion generator if it is odd.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed p. 308, for the coefficients one and
zero. The parity parameter is derived here. -/
lemma cup_mixed : genF k .a * genT k .mix = if Even k then 0 else genT k .topv := by
  apply (additive k).injective; rw [read_mul, genF_read, genT_read]
  split_ifs with he
  · rw [map_zero]; have hk := he.intCast_zmod_two
    apply Prod.ext <;> funext i <;> cases i <;> simp [multiply, scalar, hk]
  · rw [genT_read]; have hk := (Int.not_even_iff_odd.mp he).intCast_zmod_two
    apply Prod.ext <;> funext i <;> cases i <;> simp [multiply, scalar, hk]

/-- **The entire degree-two by degree-five pairing vanishes for the wedge attachment.**
Start with the wedge of two two-spheres and a four-sphere, attach a three-cell to the second
two-sphere by degree two, and take the cellular product model with the degree-two Moore
space. Every product of an integral degree-two class and a degree-five class is zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed pp. 307–308. -/
lemma wedge_pairing_zero (x y : H 0) (hx : Pure 0 2 x) (hy : Pure 0 5 y) : x*y = 0 := by
  have ⟨fx,tx⟩ := (pure_iff ..).mp hx; have ⟨fy,ty⟩ := (pure_iff ..).mp hy
  apply (additive 0).injective; rw [map_zero,read_mul]
  apply Prod.ext <;> funext i <;> cases i <;>
    simp [multiply, scalar, fx .pt (by decide), fx .top (by decide),
      fy .pt (by decide), fy .a (by decide), fy .top (by decide),
      tx .u (by decide), tx .v (by decide), tx .av (by decide), tx .mix (by decide),
      tx .uv (by decide), tx .topv (by decide), ty .v (by decide), ty .u (by decide),
      ty .topv (by decide), ty .uv (by decide)]

/-- **The two Moore products have different graded integral cohomology rings.** For the
cellular models with product and wedge four-cell attachment, there is no injective ring map
from the cohomology of the former Moore product to the latter that takes homogeneous classes
of degrees two and five to classes in those same degrees.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed pp. 307–308. The obstruction to
injective degree-preserving maps is derived here from the stated pairing. -/
theorem no_graded_injection (F : H 1 →+* H 0) (injective : Function.Injective F)
    (two : ∀ x, Pure 1 2 x → Pure 0 2 (F x)) (five : ∀ y, Pure 1 5 y → Pure 0 5 (F y)) : False := by
  have h := wedge_pairing_zero (F (genF 1 .a)) (F (genT 1 .mix)) (two _ (genF_pure 1 .a))
    (five _ (genT_pure 1 .mix))
  rw [← map_mul, ← F.map_zero] at h
  have e := injective h; rw [cup_mixed, ite_eq_right (by decide)] at e
  have q := congrArg (fun z => (additive 1 z).2 .topv) e
  simp [genT_read] at q

end MooreCup
