/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularCohomology.MooreCup.Cochains
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Data.ZMod.Basic

/-!
# Integral classes in the product cellular algebra

Compute cycles inside all fifteen integral cell coordinates. The mixed class is represented
by the sum of the $(3,2)$ and $(2,3)$ cells, not by either one separately.
-/

@[expose] public noncomputable section

namespace MooreCup

variable {R : Type*} [CommRing R] (k : R)

def cycles : Subring (Co k) where
  carrier := {x | d x = 0}
  zero_mem' := map_zero _
  one_mem' := d_one
  add_mem' hx hy := (map_add (d (k := k)) ..).trans (by rw [hx, hy, add_zero])
  neg_mem' hx := (map_neg (d (k := k)) _).trans (by rw [hx, neg_zero])
  mul_mem' {x y} hx hy := (d_laws x y).2.trans (by rw [hx,hy,zero_mul,mul_zero,add_zero])

private lemma sign_invol (x : Co k) : sign (sign x) = x := by
  funext j i; cases j <;> cases i <;> simp [sign, parity]

private lemma sign_zero : sign (0 : Co k) = 0 := by
  funext j i; cases j <;> cases i <;> simp [sign, parity, zero_entry]

/-- **Integral cellular coboundaries form a two-sided ideal in the cocycles.** In the
signed product cellular algebra with mixed attachment coefficient $k$, an element of this
ideal is exactly the coboundary of a cochain. Multiplication on either side by a cocycle
preserves the ideal, so multiplication descends to cohomology.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed pp. 307–308, for the cellular product
calculation. The ideal over an arbitrary commutative coefficient ring is derived here. -/
def boundaries : Ideal (cycles k) where
  carrier := {x | ∃ y : Co k, d y = x.val}
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨y,hy⟩ ⟨z,hz⟩; exact ⟨y+z,(map_add d y z).trans (congrArg₂ (· + ·) hy hz)⟩
  smul_mem' := by
    rintro c x ⟨y,hy⟩; refine ⟨sign c.val * y,?_⟩
    rw [(d_laws ..).2, d_sign, c.property, sign_zero, neg_zero, zero_mul, zero_add, sign_invol, hy]
    rfl

instance instTwoSidedBoundaries : (boundaries k).IsTwoSided where
  mul_mem_of_left := by
    rintro x c ⟨y,hy⟩; refine ⟨y*c.val,?_⟩
    rw [(d_laws ..).2, c.property, mul_zero, add_zero, hy]; rfl

abbrev H := (cycles k) ⧸ boundaries k
abbrev classOf := Ideal.Quotient.mk (boundaries k)

inductive Free | pt | a | top deriving DecidableEq, Repr
inductive Tor | u | v | av | mix | uv | topv deriving DecidableEq, Repr

variable (k : ℤ)

def free (x : Co k) : Free → ℤ
  | .pt => x .pt .pt | .a => x .pt .a | .top => x .pt .top

def tors (x : Co k) : Tor → ℤ
  | .u => x .pt .u | .v => x .v .pt | .av => x .v .a
  | .mix => x .v .b | .uv => x .v .u | .topv => x .v .top

def pack (f : Free → ℤ) (t : Tor → ℤ) : Co k
  | .pt, .pt => f .pt | .pt, .a => f .a | .pt, .top => f .top
  | .pt, .u => t .u | .c, .u => t .mix | .v, .b => t .mix
  | .v, .pt => t .v | .v, .a => t .av | .v, .u => t .uv | .v, .top => t .topv
  | _, _ => 0

lemma pack_closed (f t) : d (pack k f t) = 0 := by
  funext j i; cases j <;> cases i <;> simp [d, differential, baseD, parity, pack, zero_entry]
  omega

/-- **The mixed integral cocycle has two linked coordinates.** In the cellular model for
Hatcher's Moore-space products, every integral cocycle is determined by three free integer
coordinates and six more integer coordinates before quotienting by boundaries. In particular,
the coefficient on the $(3,2)$ cell equals that on the $(2,3)$ cell; all other unrecorded
coordinates vanish.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed pp. 307–308, for the mixed class and
its two summands. The integral normal form is derived here. -/
theorem closed_read (x : cycles k) : pack k (free k x.val) (tors k x.val) = x.val := by
  have h (j i) := congrFun (congrFun x.property j) i
  have b := h .pt .u; have c := h .c .u
  have z := h .v .pt; have a := h .v .a; have u := h .v .u; have t := h .v .top
  simp [d, differential, parity, baseD, zero_entry] at b c z a u t
  funext j i; cases j <;> cases i <;> simp [pack, free, tors] <;> omega

abbrev Data := (Free → ℤ) × (Tor → ZMod 2)

def readCycle : cycles k →+ Data where
  toFun x := (free k x.val, fun i => (tors k x.val i : ZMod 2))
  map_zero' := by apply Prod.ext <;> funext i <;> cases i <;> rfl
  map_add' x y := by
    apply Prod.ext
    · funext i; cases i <;> rfl
    · funext i; change ((tors k (x.val+y.val) i : ℤ) : ZMod 2) = _
      cases i <;> simp [tors, add_entry, Int.cast_add]

lemma read_pack (f t) : readCycle k ⟨pack k f t,pack_closed ..⟩ = (f,fun i => (t i : ZMod 2)) := by
  apply Prod.ext <;> funext i <;> cases i <;> rfl

private def fill (t : Tor → ℤ) : Co k
  | .pt,.b => t .u | .c,.pt => t .v | .c,.a => t .av | .c,.b => t .mix
  | .v,.b => t .uv | .c,.top => t .topv | _,_ => 0

private lemma d_fill (t) : d (fill k t) = pack k 0 (fun i => 2 * t i) := by
  funext j i; cases j <;> cases i <;> simp [d, differential, baseD, parity, fill, pack] <;> omega

private lemma d_read (x : Co k) : readCycle k ⟨d x,(d_laws x x).1⟩ = 0 := by
  apply Prod.ext
  · funext i; cases i <;> rfl
  · funext i; cases i <;>
      simp [readCycle, tors, d, differential, parity, baseD, Int.cast_add, Int.cast_mul] <;>
      ring_nf <;> simp [show (2 : ZMod 2) = 0 by decide]

lemma mem_boundaries (x : cycles k) : x ∈ boundaries k ↔ readCycle k x = 0 := by
  constructor
  · rintro ⟨y,hy⟩; exact (congrArg (readCycle k) (Subtype.ext hy)).symm.trans (d_read k y)
  · intro h
    have hf : free k x.val = 0 := congrArg Prod.fst h
    have hv (i : Tor) : (2 : ℤ) ∣ tors k x.val i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      (congrFun (congrArg Prod.snd h) i)
    choose t ht using hv
    refine ⟨fill k t, (d_fill k t).trans ?_⟩
    rw [← funext ht, ← hf]; exact closed_read k x

/-- **The additive integral cohomology of both product models.** For either four-cell
attachment, the cohomology of the product with the degree-two Moore model has three free
integer coordinates and six order-two coordinates.
The coordinate of the mixed class of degree five is the common value on the two mixed cells,
reduced modulo two.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed pp. 307–308. The explicit class map and
boundary fillings are derived here. -/
def additive : H k ≃+ Data := by
  let m := QuotientAddGroup.lift (boundaries k).toAddSubgroup (readCycle k)
    (fun x hx => (mem_boundaries k x).mp hx)
  refine AddEquiv.ofBijective m ⟨(AddMonoidHom.ker_eq_bot_iff _).mp ?_, ?_⟩
  · apply bot_unique; intro x hx; obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_boundaries k c).mpr hx))
  · rintro ⟨f,t⟩
    choose v hv using fun i => ZMod.intCast_surjective (n := 2) (t i)
    exact ⟨classOf k ⟨pack k f v,pack_closed ..⟩, (read_pack k f v).trans (by rw [funext hv])⟩

lemma additive_class (x : cycles k) : additive k (classOf k x) = readCycle k x := by rfl

end MooreCup
