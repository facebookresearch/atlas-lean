/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularCohomology.MooreCup.Product

/-!
# The factor rings before taking the product

The first factor is the row indexed by the Moore vertex, the second the column indexed by
the other vertex. Restricting to either is a cellular cochain retraction. In particular,
being a boundary in such a factor is not a condition imposed using an unrelated complex.
-/

@[expose] public noncomputable section
namespace MooreCup

inductive Side | first | second deriving DecidableEq

variable {k : ℤ}

def cut : Side → Co k → Co k
  | .first, x, .pt, i => x .pt i
  | .second, x, j, .pt => x j .pt
  | _, _, _, _ => 0

lemma cut_add (s) (x y : Co k) : cut s (x+y) = cut s x + cut s y := by
  funext j i; cases s <;> cases j <;> cases i <;> simp [cut, add_entry]

lemma cut_mul (s) (x y : Co k) : cut s (x*y) = cut s x * cut s y := by
  change cut s (cup x y) = cup (cut s x) (cut s y)
  funext j i; cases s <;> cases j <;> cases i <;> simp [cut, cup, baseCup, parity]

lemma cut_d (s) (x : Co k) : cut s (d x) = d (cut s x) := by
  funext j i; cases s <;> cases j <;> cases i <;> simp [cut,d,differential,baseD,parity]

variable (k) (s : Side)

def axisCycles : Subring (cycles k) where
  carrier := {x | cut s x.val = x.val}
  add_mem' {x y} hx hy := (cut_add ..).trans (congrArg₂ (· + ·) hx hy)
  mul_mem' {x y} hx hy := (cut_mul ..).trans (congrArg₂ (· * ·) hx hy)
  zero_mem' := by funext j i; cases s <;> cases j <;> cases i <;> rfl
  one_mem' := by funext j i; cases s <;> cases j <;> cases i <;> rfl
  neg_mem' := by
    intro x hx; change cut s (-x.val) = -x.val
    have he : cut s (-x.val) = -cut s x.val := by
      funext j i; cases s <;> cases j <;> cases i <;> simp [cut,neg_entry]
    rw [he, hx]

def axisClass := (classOf k).comp (axisCycles k s).subtype
abbrev axisIdeal := RingHom.ker (axisClass k s)
abbrev axisH := (axisCycles k s) ⧸ axisIdeal k s

/-- **A class on a factor is a boundary exactly when it bounds on that factor.** For the
cellular product cochain complex with its first-factor and Moore-factor axes, a cocycle on
one axis dies in the product's integral cohomology precisely when it is the differential
of an integral cochain on the same axis.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed pp. 307–308, for the factors and the
cellular groups. The statement with the axis retractions is derived here. -/
theorem axis_boundary (x : axisCycles k s) : x ∈ axisIdeal k s ↔
    ∃ q : Co k, cut s q = q ∧ d q = x.val.val := by
  change classOf k x.val = 0 ↔ _; rw [Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro ⟨y,hy⟩; refine ⟨cut s y,?_,?_⟩
    · funext j i; cases s <;> cases j <;> cases i <;> rfl
    · exact (cut_d s y).symm.trans ((congrArg (cut s) hy).trans x.property)
  · rintro ⟨y,-,hy⟩; exact ⟨y,hy⟩

private lemma axis_b (x : axisCycles k s) (j) : x.val.val j .b = 0 := by
  have e := closed_read k x.val
  have h := congrFun (congrFun x.property j) XCell.b
  cases j with
  | pt => exact (congrFun (congrFun e _) _).symm
  | c => exact (congrFun (congrFun e _) _).symm
  | v => cases s <;> exact h.symm

variable (l : ℤ)

lemma cut_tag (x : Co k) : cut (k := l) s x = cut (k := k) s x := by
  funext j i; cases s <;> cases j <;> cases i <;> rfl

def changeCycles : axisCycles k s ≃+* axisCycles l s where
  toFun x := ⟨⟨x.val.val,x.val.property⟩, (cut_tag k s l _).trans x.property⟩
  invFun x := ⟨⟨x.val.val,x.val.property⟩, (cut_tag l s k _).trans x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    apply Subtype.ext; apply Subtype.ext; funext j i
    change cup (k := k) x.val.val y.val.val j i = cup (k := l) x.val.val y.val.val j i
    cases j <;> cases i <;> simp [cup, baseCup, parity, axis_b k s x, axis_b k s y]

def descend : axisH k s →+* axisH l s := Ideal.Quotient.lift _
  ((Ideal.Quotient.mk _).comp (changeCycles k s l).toRingHom) (by
    intro x hx; apply Ideal.Quotient.eq_zero_iff_mem.mpr
    obtain ⟨v,hv,hd⟩ := (axis_boundary k s x).mp hx
    exact (axis_boundary ..).mpr ⟨v, (cut_tag k s l v).trans hv,hd⟩)

/-- **The two first-factor cohomology rings agree before taking products.** In the finite
cell models with product or trivial four-cell attachment the integral cohomology rings of
the first factors are isomorphic by identity on cocycle coordinates. This holds also for
the common Moore factor, and for any two integer mixed attachment coefficients. It is an
isomorphism of cohomology rings, not an identification of cochain products on the first factors.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed p. 307, for the identical factor rings.
The equivalence for arbitrary mixed attachment coefficients is derived here. -/
def factorIso : axisH k s ≃+* axisH l s := RingEquiv.ofRingHom
  (descend k s l) (descend l s k) (by
    apply RingHom.ext; intro x; obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective x; rfl) (by
    apply RingHom.ext; intro x; obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective x; rfl)

def axisPure (n : ℕ) (x : axisH k s) : Prop := ∃ z : axisCycles k s,
  Homogeneous n z.val.val ∧ Ideal.Quotient.mk _ z = x

lemma factorIso_degree (n : ℕ) (x : axisH k s) :
    axisPure l s n (factorIso k s l x) ↔ axisPure k s n x := by
  constructor
  · rintro ⟨z,hz,he⟩; refine ⟨changeCycles l s k z,hz,?_⟩
    exact (factorIso k s l).injective (by exact he)
  · rintro ⟨z,hz,rfl⟩; exact ⟨changeCycles k s l z,hz,rfl⟩

/-- **Positive-degree products vanish in both factor rings.** On either cellular factor
of either attachment, the cup of two homogeneous integral classes of positive degrees is
zero. This does not say that the positive-degree cup products of the product space vanish.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed p. 307, for the two factor rings.
The assertion for arbitrary integer mixed attachment coefficients is derived here. -/
theorem factor_positive {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {x y : axisH k s}
    (hx : axisPure k s n x) (hy : axisPure k s m y) : x*y = 0 := by
  obtain ⟨c,hc,rfl⟩ := hx; obtain ⟨z,hz,rfl⟩ := hy
  rw [← map_mul, ← (Ideal.Quotient.mk _).map_zero]; congr 1
  apply Subtype.ext; apply Subtype.ext
  have h₁ : c.val.val .pt .pt = 0 := hc _ _ (Nat.ne_of_gt hn).symm
  have h₂ : z.val.val .pt .pt = 0 := hz _ _ (Nat.ne_of_gt hm).symm
  change cup c.val.val z.val.val = 0
  rw [← c.property, ← z.property]; funext j i; cases s <;> cases j <;> cases i <;>
    simp [cup, parity, cut, baseCup, zero_entry, h₁, h₂, axis_b k _ c, axis_b k _ z]

def additiveIso : H k ≃+ H l := (additive k).trans (additive l).symm

lemma additiveIso_degree (n : ℕ) (x : H k) : Pure l n (additiveIso k l x) ↔ Pure k n x := by
  rw [pure_iff, pure_iff]; simp [additiveIso]

/-- **Same graded factor rings and additive product groups, but different graded products.**
The cellular models with product or wedge four-cell attachment have isomorphic integral
factor rings and isomorphic graded additive groups after multiplication by the common Moore
factor. No graded ring isomorphism of the products can identify even the degree-two and
degree-five parts in the indicated direction.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed pp. 307–308, for the cohomology
ring counterexample. The explicit equivalences of cellular models are derived here. -/
theorem counterexample :
    (∀ s, ∃ e : axisH 1 s ≃+* axisH 0 s, ∀ n x, axisPure 0 s n (e x) ↔ axisPure 1 s n x) ∧
    (∃ e : H 1 ≃+ H 0, ∀ n x, Pure 0 n (e x) ↔ Pure 1 n x) ∧
    ¬∃ e : H 1 ≃+* H 0, ∀ n x, Pure 1 n x → Pure 0 n (e x) := by
  refine ⟨fun s => ⟨factorIso 1 s 0, factorIso_degree 1 s 0⟩,
    ⟨additiveIso 1 0, additiveIso_degree 1 0⟩, ?_⟩
  rintro ⟨e,he⟩; exact no_graded_injection e.toRingHom e.injective (he 2) (he 5)

end MooreCup
