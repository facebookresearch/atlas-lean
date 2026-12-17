/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quandle
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.SemidirectProduct
public import MathlibExt.Algebra.CyclicHolomorph
public import MathlibExt.Algebra.Quandle
public import MathlibExt.Algebra.VirtualQuandle
public import MathlibExt.Algebra.VirtualRackConjugacy
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The number of virtual racks on a rack

For a rack $R$, the number $v(R)$ counts the isomorphism classes of virtual racks with underlying
rack $R$. Since isomorphism of virtual structures is conjugacy in the automorphism group
$\operatorname{Aut} R$, $v(R)$ is the number of conjugacy classes of $\operatorname{Aut} R$. The
automorphisms of the dihedral quandle $R_n$, the set $\mathbb{Z}/n\mathbb{Z}$ with
$x \triangleleft y = 2x - y$, are the affine maps $T_{a,u} \colon x \mapsto a + u x$ with $u$ a
unit, and $(a, u) \mapsto T_{a,u}$ is a group isomorphism from the holomorph
$\mathbb{Z}/n\mathbb{Z} \rtimes (\mathbb{Z}/n\mathbb{Z})^\times$ onto $\operatorname{Aut} R_n$. With
the class number of the holomorph, this gives $v(R_n) = \varphi(n) \sum_{d \mid n} 1/\varphi(d)$
for $n > 0$.

## Main definitions

* `MetaMathlibExt.virtualRackClassCount`: the number $v(R)$.
* `MetaMathlibExt.dihedralAffineEquiv`: the isomorphism from the holomorph of
  $\mathbb{Z}/n\mathbb{Z}$ onto $\operatorname{Aut} R_n$.

## Main statements

* `MetaMathlibExt.virtualRackClassCount_eq_card_conjClasses`: $v(R)$ is the number of conjugacy
  classes of $\operatorname{Aut} R$.
* `MetaMathlibExt.mem_rackAut_dihedral_iff`: the automorphisms of $R_n$ are the maps $T_{a,u}$.
* `MetaMathlibExt.virtualRackClassCount_dihedral`: for $n > 0$,
  $v(R_n) = \varphi(n) \sum_{d \mid n} 1/\varphi(d)$.

## Implementation notes

A map $f$ of $\mathbb{Z}/n\mathbb{Z}$ with $f(2x - y) = 2f(x) - f(y)$ is affine,
$f(x) = f(0) + (f(1) - f(0)) x$: by induction along $k + 1 = 2k - (k - 1)$ at the images of the
natural numbers, and through $f(-k) = 2f(0) - f(k)$ at their negatives. Every element of
$\mathbb{Z}/n\mathbb{Z}$ is the image of an integer, so this holds for every $n$, $n = 0$
included, and the isomorphism needs no hypothesis on $n$.

## References

* [L. Ta, *Enumeration of Virtual Quandles up to Isomorphism*][ta2025virtualquandles]
-/

namespace MetaMathlibExt

open Equiv Quandles

/-- For every `n`, a map `f` of `ZMod n` with `f (2x - y) = 2 f(x) - f(y)` is affine:
`f x = f 0 + (f 1 - f 0) x`. -/
private theorem eq_add_mul_of_forall_map_two_mul_sub {n : ℕ} (f : ZMod n → ZMod n)
    (hf : ∀ x y, f (2 * x - y) = 2 * f x - f y) (x : ZMod n) :
    f x = f 0 + (f 1 - f 0) * x := by
  have key : ∀ k : ℕ, f k = f 0 + (f 1 - f 0) * k ∧ f (k + 1) = f 0 + (f 1 - f 0) * (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨by exact_mod_cast ih.2, ?_⟩
      have h := hf ((k : ZMod n) + 1) k
      have e : 2 * ((k : ZMod n) + 1) - k = ((k + 1 : ℕ) : ZMod n) + 1 := by
        push_cast
        ring
      rw [e, ih.2, ih.1] at h
      rw [h]
      push_cast
      ring
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · exact_mod_cast (key k).1
  · have h := hf 0 (k : ZMod n)
    rw [mul_zero, zero_sub, (key k).1] at h
    push_cast
    rw [h]
    ring

@[expose] public section

/-- **Number of isomorphism classes of virtual racks on a rack.** For a rack $R$, let
$\operatorname{Aut} R$ be its group of rack automorphisms; a virtual structure on $R$ is an
element $f \in \operatorname{Aut} R$, and $(R, f)$ is the corresponding virtual rack. The number
$v(R)$ is the number of classes of virtual structures on $R$, where $f, g \in \operatorname{Aut} R$
are identified when the virtual racks $(R, f)$ and $(R, g)$ are isomorphic; that is, the number
of isomorphism classes of virtual racks with underlying rack $R$. It is $0$ when there are
infinitely many classes.

Every virtual rack whose underlying rack is isomorphic to $R$ is isomorphic to one of the form
$(R, f)$.

Source: Lực Ta, *Enumeration of Virtual Quandles Up to Isomorphism*, Journal of Integer
Sequences 28 (2025), Article 25.8.4, Section 3.2.2 (the invariant `v(R)`). -/
noncomputable def virtualRackClassCount (R : Type*) [Rack R] : ℕ :=
  Nat.card (Quot fun f g : rackAut R => VirtualRackIso (f : Perm R) (g : Perm R))

/-- **Reflexivity of virtual rack isomorphism.** For every rack $R$ and every permutation $f$ of
$R$, the pair $(R, f)$ is isomorphic to itself in the sense of virtual rack isomorphism. The
permutation $f$ need not be a rack automorphism.

Source: Lực Ta, *Enumeration of Virtual Quandles Up to Isomorphism*, Journal of Integer
Sequences 28 (2025), Article 25.8.4, Section 2.2 (virtual rack isomorphisms). -/
theorem virtualRackIso_refl {R : Type*} [Rack R] (f : Perm R) : VirtualRackIso f f :=
  ⟨Equiv.refl R, fun _ _ => rfl, fun _ => rfl⟩

/-- **Affine maps are automorphisms of the dihedral quandle.** For every natural number $n$,
every $a \in \mathbb{Z}/n\mathbb{Z}$ and every unit $u \in (\mathbb{Z}/n\mathbb{Z})^\times$, the
affine map $T_{a,u} \colon x \mapsto a + u x$ is a rack automorphism of the dihedral quandle
$R_n$, the set $\mathbb{Z}/n\mathbb{Z}$ with $x \triangleleft y = 2x - y$.

Source: Lực Ta, *Enumeration of Virtual Quandles Up to Isomorphism*, Journal of Integer
Sequences 28 (2025), Article 25.8.4, Section 2.2 (virtual structures on the dihedral quandle). -/
theorem dihedralAffinePerm_mem_rackAut (n : ℕ) (a : ZMod n) (u : (ZMod n)ˣ) :
    dihedralAffinePerm n a u ∈ rackAut (Quandle.Dihedral n) := by
  change ∀ x y : ZMod n, _ = _
  intro x y
  change a + (u : ZMod n) * (2 * x - y) = 2 * (a + (u : ZMod n) * x) - (a + (u : ZMod n) * y)
  ring

/-- **Virtual rack classes are conjugacy classes.** For every rack $R$, let
$\operatorname{Aut} R$ be its group of rack automorphisms; the virtual rack $(R, f)$ is $R$
together with an element $f \in \operatorname{Aut} R$. Let $v(R)$ be the number of classes of
elements of $\operatorname{Aut} R$, where $f$ and $g$ are identified when the virtual racks
$(R, f)$ and $(R, g)$ are isomorphic. Then $v(R)$ equals the number of conjugacy classes of
$\operatorname{Aut} R$. Each of the two numbers is read as $0$ when it is infinite.

Source: [L. Ta, *Enumeration of Virtual Quandles up to Isomorphism* (Section 3.2.2, equation (2),
p. 5)][ta2025virtualquandles]. -/
theorem virtualRackClassCount_eq_card_conjClasses (R : Type*) [Rack R] :
    virtualRackClassCount R = Nat.card (ConjClasses (rackAut R)) :=
  Nat.card_congr (Quot.congrRight fun f g => virtualRackIso_iff_isConj f g)

/-- **Automorphisms of the dihedral quandle are affine.** For every natural number $n$, let $R_n$
be the dihedral quandle, the set $\mathbb{Z}/n\mathbb{Z}$ (the integers when $n = 0$) with
$x \triangleleft y = 2x - y$. A permutation $f$ of $R_n$ is a rack automorphism of $R_n$, that is,
$f(2x - y) = 2f(x) - f(y)$ for all $x, y$, if and only if $f$ is the affine map
$T_{a,u} \colon x \mapsto a + u x$ for some $a \in \mathbb{Z}/n\mathbb{Z}$ and some unit
$u \in (\mathbb{Z}/n\mathbb{Z})^\times$.

Source: [L. Ta, *Enumeration of Virtual Quandles up to Isomorphism*
(Example 12, p. 4)][ta2025virtualquandles], which is stated there for positive $n$. -/
theorem mem_rackAut_dihedral_iff (n : ℕ) (f : Perm (Quandle.Dihedral n)) :
    f ∈ rackAut (Quandle.Dihedral n) ↔
      ∃ (a : ZMod n) (u : (ZMod n)ˣ), f = dihedralAffinePerm n a u := by
  constructor
  · intro hf
    let F : ZMod n → ZMod n := fun x => f x
    have hF : ∀ x y : ZMod n, F (2 * x - y) = 2 * F x - F y := hf
    have haff : ∀ x, F x = F 0 + (F 1 - F 0) * x :=
      eq_add_mul_of_forall_map_two_mul_sub F hF
    -- A surjective affine map has a unit slope.
    have hw : IsUnit (F 1 - F 0) := by
      obtain ⟨x, hx⟩ : ∃ x : ZMod n, F x = F 0 + 1 := f.surjective (F 0 + 1)
      rw [haff x] at hx
      exact IsUnit.of_mul_eq_one x (by linear_combination hx)
    exact ⟨F 0, hw.unit, Equiv.ext fun x => haff x⟩
  · rintro ⟨a, u, rfl⟩
    exact dihedralAffinePerm_mem_rackAut n a u

/-- **Holomorph form of the automorphism group of the dihedral quandle.** For a natural number
$n$, let $R_n$ be the dihedral quandle, the set $\mathbb{Z}/n\mathbb{Z}$ with
$x \triangleleft y = 2x - y$, and for $a \in \mathbb{Z}/n\mathbb{Z}$ and
$u \in (\mathbb{Z}/n\mathbb{Z})^\times$ let $T_{a,u}$ be the affine map $x \mapsto a + u x$. This
is the group isomorphism from the holomorph
$\mathbb{Z}/n\mathbb{Z} \rtimes (\mathbb{Z}/n\mathbb{Z})^\times$, with product
$(a, u)(b, v) = (a + u b, u v)$, onto the group $\operatorname{Aut} R_n$ of rack automorphisms of
$R_n$ that sends $(a, u)$ to $T_{a,u}$.

Source: introduced here, for the isomorphism $T_{a,u} \mapsto (a, u)$ from
$\operatorname{Aut} R_n$ onto the holomorph in [L. Ta, *Enumeration of Virtual Quandles up to
Isomorphism* (Section 4.1, p. 7)][ta2025virtualquandles], which is stated there for positive
$n$. -/
noncomputable def dihedralAffineEquiv (n : ℕ) :
    cyclicHolomorph n ≃* rackAut (Quandle.Dihedral n) :=
  MulEquiv.ofBijective (F := cyclicHolomorph n →* rackAut (Quandle.Dihedral n))
    { toFun := fun g =>
        ⟨dihedralAffinePerm n g.left.toAdd g.right, dihedralAffinePerm_mem_rackAut n _ _⟩
      map_one' := Subtype.ext <| Equiv.ext fun (x : ZMod n) => by
        change (0 : ZMod n) + ((1 : (ZMod n)ˣ) : ZMod n) * x = x
        simp
      map_mul' := fun g h => Subtype.ext <| Equiv.ext fun (x : ZMod n) => by
        change g.left.toAdd + (g.right : ZMod n) * h.left.toAdd +
            ((g.right : ZMod n) * (h.right : ZMod n)) * x =
          g.left.toAdd + (g.right : ZMod n) * (h.left.toAdd + (h.right : ZMod n) * x)
        ring }
    ⟨fun g h hgh => by
      -- Compare the two affine maps at `0` and at `1`.
      have key : ∀ x : ZMod n, g.left.toAdd + (g.right : ZMod n) * x =
          h.left.toAdd + (h.right : ZMod n) * x := fun x =>
        Equiv.congr_fun (congrArg Subtype.val hgh) x
      have h0 := key 0
      have h1 := key 1
      rw [mul_zero, add_zero, mul_zero, add_zero] at h0
      rw [mul_one, mul_one] at h1
      refine SemidirectProduct.ext h0 (Units.ext ?_)
      linear_combination h1 - h0,
    fun f => by
      obtain ⟨a, u, hf⟩ := (mem_rackAut_dihedral_iff n f).1 f.2
      exact ⟨⟨Multiplicative.ofAdd a, u⟩, Subtype.ext hf.symm⟩⟩

/-- **Virtual quandle structures on the dihedral quandle.** For every $n > 0$, the number
$v(R_n)$ of isomorphism classes of virtual racks whose underlying rack is the dihedral quandle
$R_n$ (the set $\mathbb{Z}/n\mathbb{Z}$ with $x \triangleleft y = 2x - y$) equals
$\varphi(n) \sum_{d \mid n} 1/\varphi(d)$, where $\varphi$ is Euler's totient function.

Source: Lực Ta, *Enumeration of Virtual Quandles Up to Isomorphism*, Journal of Integer
Sequences 28 (2025), Article 25.8.4, Theorem 1 (`jis-2025-25.8.4-thm-1`). -/
theorem virtualRackClassCount_dihedral (n : ℕ) (hn : 0 < n) :
    (virtualRackClassCount (Quandle.Dihedral n) : ℚ) =
      n.totient * ∑ d ∈ n.divisors, (1 : ℚ) / d.totient := by
  rw [virtualRackClassCount_eq_card_conjClasses, ← card_conjClasses_cyclicHolomorph n hn]
  -- Isomorphic groups have equally many conjugacy classes.
  let e := (dihedralAffineEquiv n).symm
  have hconj : ∀ f g, IsConj f g ↔ IsConj (e f) (e g) := fun f g =>
    ⟨e.toMonoidHom.map_isConj, fun h => by
      simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
        e.symm.toMonoidHom.map_isConj h⟩
  have hcard : Nat.card (ConjClasses (rackAut (Quandle.Dihedral n))) =
      Nat.card (ConjClasses (cyclicHolomorph n)) :=
    Nat.card_congr (Quotient.congr e.toEquiv hconj)
  exact_mod_cast hcard

end

end MetaMathlibExt
