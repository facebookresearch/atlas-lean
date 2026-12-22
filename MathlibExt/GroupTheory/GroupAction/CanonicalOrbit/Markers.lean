/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Morphisms of canonical left orbits

All group actions are left actions. A representative of the image of the identity coset
acts on representatives on the right. Different elements inducing the same target coset
are not different morphisms.
-/

@[expose] public section
open CategoryTheory
universe u
namespace CanonicalOrbit

variable {G : Type u} [Group G]
abbrev orbit (H : Subgroup G) := Action.ofMulAction G (G ⧸ H)
abbrev root (H : Subgroup G) : G ⧸ H := (1 : G)

variable {H K L : Subgroup G} {Y : Type u} [MulAction G Y]

lemma read_mk (f : (G ⧸ H) →[G] Y) (g : G) :
    f (g : G ⧸ H) = g • (f (root H) : Y) := by
  simpa [root, MulAction.Quotient.smul_coe] using f.map_smul g (root H)

lemma hom_ext {f k : (G ⧸ H) →[G] Y} (e : f (root H) = k (root H)) :
    f = k := by
  apply DFunLike.ext; intro x
  induction x using QuotientGroup.induction_on with | H g =>
    exact (read_mk f g).trans ((congrArg (g • ·) e).trans (read_mk k g).symm)

abbrev Marks (H : Subgroup G) (Y : Type u) [MulAction G Y] :=
  ↥(MulAction.fixedPoints H Y)

def induced (y : Marks H Y) : (G ⧸ H) →[G] Y where
  toFun := MulAction.ofQuotientStabilizer G y.val ∘
    Subgroup.quotientMapOfLE (fun _ hg => y.property ⟨_, hg⟩)
  map_smul' g x := by
    induction x using QuotientGroup.induction_on with | H a =>
      change (g * a) • y.val = g • a • y.val; exact mul_smul ..

def value (f : (G ⧸ H) →[G] Y) : Marks H Y :=
  ⟨f (root H), fun ⟨g, hg⟩ => by
    change g • (f (root H) : Y) = f (root H)
    rw [← f.map_smul]; apply congrArg f
    change g ∈ MulAction.stabilizer G ((1 : G) : G ⧸ H)
    rwa [MulAction.stabilizer_quotient]⟩

/-- **Maps out of a canonical orbit are determined by a fixed point.** For a left action of
$G$ on $Y$, evaluation at the identity coset identifies the equivariant maps $G/H\to Y$ with
the points of $Y$ fixed by $H$. The map belonging to $y$ takes $gH$ to $gy$.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised online edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 3, §4, second lemma, printed p. 24, for maps between
canonical orbits. The fixed-point statement for any target action is derived here. -/
def markEquiv : ((G ⧸ H) →[G] Y) ≃ Marks H Y where
  toFun := value
  invFun := induced
  left_inv f := hom_ext (by change (1 : G) • (f (root H) : Y) = _; rw [one_smul])
  right_inv y := Subtype.ext (one_smul G y.val)

lemma mark_read (f : (G ⧸ H) →[G] Y) : (markEquiv f).val = f (root H) := rfl
lemma mark_build (y : Marks H Y) (g : G) : (markEquiv.symm y) (g : G ⧸ H) = g • y.val := rfl

abbrev Arrow (H K : Subgroup G) := Marks H (G ⧸ K)

/-- **Transporter cosets represent the morphisms of canonical orbits.** A left coset $aK$ is fixed
by $H$ if and only if $a^{-1}ha$ lies in $K$ for every $h$ in $H$. Thus a morphism
$G/H\to G/K$ is marked by a target coset, not merely by the truth of a subgroup inclusion.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised online edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 3, §4, second and third lemmas, printed p. 24. -/
theorem admissible (a : G) : H ≤ MulAction.stabilizer G (a : G ⧸ K) ↔
    ∀ h ∈ H, a⁻¹ * h * a ∈ K := by
  constructor
  · intro e h hh
    have eq : (a : G ⧸ K) = ((h * a : G) : G ⧸ K) := (e hh : h • (a : G ⧸ K) = _).symm
    simpa [mul_assoc] using QuotientGroup.eq.mp eq
  · intro e h hh; change ((h * a : G) : G ⧸ K) = a
    symm; exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using e h hh)

def ofRep (a : G) (ha : ∀ h ∈ H, a⁻¹ * h * a ∈ K) : Arrow H K :=
  ⟨(a : G ⧸ K), fun g => (admissible a).mpr ha g.property⟩

lemma ofRep_eq {a b : G} (ha hb) : ofRep (H := H) (K := K) a ha = ofRep b hb ↔ a⁻¹ * b ∈ K :=
  Subtype.ext_iff.trans QuotientGroup.eq

lemma build_rep (a g : G) (ha) : (markEquiv.symm (ofRep (H := H) (K := K) a ha))
    (g : G ⧸ H) = ((g * a : G) : G ⧸ K) := mark_build ..

lemma exists_rep (x : Arrow H K) : ∃ a : G, ∃ ha, ofRep a ha = x := by
  obtain ⟨x, hx⟩ := x; induction x using QuotientGroup.induction_on with | H a =>
    exact ⟨a, (admissible a).mp (fun _ hg => hx ⟨_, hg⟩), rfl⟩

end CanonicalOrbit
