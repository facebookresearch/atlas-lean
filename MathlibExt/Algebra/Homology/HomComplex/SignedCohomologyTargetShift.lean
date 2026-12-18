/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology

/-!
# Native target shifts descend through their signed incoming primitives

The native right shift of a cocycle preserves its original cochain values through
the target shift comparison. Its differential is multiplied by the integer unit
$(-1)^a$. Multiplying the shifted incoming primitive by that same unit earns the
original shifted boundary, because the unit has square one. This gives additive
right-shift and right-unshift maps on actual cohomology quotients in every integer
degree, with inverse laws, using the existing native cocycle equivalence.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {K L : CochainComplex C ℤ}

namespace Cocycle

/-- **The native right-shifted boundary retains a signed actual incoming primitive.**
Fix preadditive $C:\mathrm{Type}\,u$ with Hom world $v$ and zero object,
integer complexes $K,L$, integers $m,n,a,m',n'$ with $m'+a=m$, $n'+a=n$,
a native $z\in Z^n\operatorname{Hom}(K,L)$ and an actual cochain $b$ of degree $m$
with $\delta_{m,n}b=z$. Write $\epsilon_a=a.\operatorname{negOnePow}\in\mathbb Z^\times$.
Then $\delta_{m',n'}(\epsilon_a\cdot\operatorname{rightShift}_a b)
=\operatorname{rightShift}_a z$. The integer unit is part of the primitive.

Source: derived here. -/
lemma rightShift_boundary_primitive {m n a m' n' : ℤ} (z : Cocycle K L n)
    (b : Cochain K L m) (hb : δ m n b = (z : Cochain K L n))
    (hm : m' + a = m) (hn : n' + a = n) :
    δ m' n' (a.negOnePow • b.rightShift a m' hm) =
      (z.rightShift a n' hn : Cochain K (L⟦a⟧) n') := by
  rw [Cocycle.rightShift_coe, Cochain.δ_units_smul,
    Cochain.δ_rightShift b a m' n' hm n hn, hb,
    ← mul_smul, Int.units_mul_self, one_smul]

/-- **The inverse native target shift also has its actual signed primitive.**
For preadditive $C:\mathrm{Type}\,u$ with Hom world $v$ and zero object, integer
complexes $K,L$ and integers $m,n,a,m',n'$ with $m'+a=m$, $n'+a=n$,
let $z\in Z^{n'}\operatorname{Hom}(K,L[a])$ and $b$ of degree $m'$ satisfy
$\delta_{m',n'}b=z$. Then the actual primitive
$\epsilon_a\cdot\operatorname{rightUnshift}_a b$ has differential
$\operatorname{rightUnshift}_a z$ in degree $n$; $\epsilon_a=(-1)^a$ is the native integer unit.

Source: derived here. -/
lemma rightUnshift_boundary_primitive {m n a m' n' : ℤ}
    (z : Cocycle K (L⟦a⟧) n') (b : Cochain K (L⟦a⟧) m')
    (hb : δ m' n' b = (z : Cochain K (L⟦a⟧) n'))
    (hm : m' + a = m) (hn : n' + a = n) :
    δ m n (a.negOnePow • b.rightUnshift m hm) =
      (z.rightUnshift n hn : Cochain K L n) := by
  rw [Cocycle.rightUnshift_coe, Cochain.δ_units_smul,
    Cochain.δ_rightUnshift b m hm n n' hn, hb,
    ← mul_smul, Int.units_mul_self, one_smul]

/-- **Right shift sends the original boundary subgroup into the actual shifted boundary subgroup.**
Fix preadditive $C$ with independent object/Hom worlds and zero object, integer
complexes $K,L$, integers $n,a,n'$ with $n'+a=n$ and a native degree-$n$ cocycle $z$.
If $z$ is an original incoming boundary, then its native right shift is a boundary
in $\operatorname{Hom}(K,L[a])$ of degree $n'$. The preceding signed primitive earns membership.

Source: derived here. -/
lemma rightShift_mem_coboundaries {n a n' : ℤ} (z : Cocycle K L n)
    (hz : z ∈ coboundaries K L n) (hn : n' + a = n) :
    z.rightShift a n' hn ∈ coboundaries K (L⟦a⟧) n' := by
  obtain ⟨b, hb⟩ := (mem_coboundaries_iff z ((n' - 1) + a) (by omega)).1 hz
  apply (mem_coboundaries_iff (z.rightShift a n' hn) (n' - 1) (by omega)).2
  exact ⟨a.negOnePow • b.rightShift a (n' - 1) rfl,
    rightShift_boundary_primitive z b hb rfl hn⟩

/-- **Right unshift sends actual shifted boundaries back to original boundaries.**
For preadditive $C$ with independent object/Hom worlds and zero object, integer
complexes $K,L$, integers $n,a,n'$ with $n'+a=n$ and
$z\in Z^{n'}\operatorname{Hom}(K,L[a])$, shifted boundary membership implies
that $\operatorname{rightUnshift}_a z$ is an original degree-$n$ boundary.
The incoming primitive carries the same native integer unit $(-1)^a$.

Source: derived here. -/
lemma rightUnshift_mem_coboundaries {n a n' : ℤ} (z : Cocycle K (L⟦a⟧) n')
    (hz : z ∈ coboundaries K (L⟦a⟧) n') (hn : n' + a = n) :
    z.rightUnshift n hn ∈ coboundaries K L n := by
  obtain ⟨b, hb⟩ := (mem_coboundaries_iff z ((n - 1) - a) (by omega)).1 hz
  apply (mem_coboundaries_iff (z.rightUnshift n hn) (n - 1) (by omega)).2
  exact ⟨a.negOnePow • b.rightUnshift (n - 1) (by omega),
    rightUnshift_boundary_primitive z b hb (by omega) hn⟩

end Cocycle

namespace CohomologyClass

/-- **The native target right shift descends to an additive original quotient map.**
Fix preadditive $C:\mathrm{Type}\,u$ with Hom world $v$ and a zero object,
integer complexes $K,L$ and integers $n,a,n'$ with $n'+a=n$.
The map $S_a:H^n\operatorname{Hom}(K,L)\to H^{n'}\operatorname{Hom}(K,L[a])$
sends $[z]$ to $[\operatorname{rightShift}_a z]$; the actual signed incoming
primitive proves its boundary descent. Additivity is the existing native cocycle equivalence.

Source: derived here. -/
def rightShiftAddHom {n : ℤ} (a n' : ℤ) (hn : n' + a = n) :
    CohomologyClass K L n →+ CohomologyClass K (L⟦a⟧) n' :=
  descAddMonoidHom
    ((mkAddMonoidHom K (L⟦a⟧) n').comp
      (Cocycle.rightShiftAddEquiv n a n' hn).toAddMonoidHom) (by
    intro z hz
    change mk (z.rightShift a n' hn) = 0
    exact (mk_eq_zero_iff _).2 (Cocycle.rightShift_mem_coboundaries z hz hn))

/-- **The native inverse target shift gives an additive quotient map back to the original complex.**
For preadditive $C:\mathrm{Type}\,u$ with Hom world $v$ and zero object,
integer complexes $K,L$ and integers $n,a,n'$ with $n'+a=n$,
$U_a:H^{n'}\operatorname{Hom}(K,L[a])\to H^n\operatorname{Hom}(K,L)$ sends
$[z]$ to $[\operatorname{rightUnshift}_a z]$. Native signed primitive transport
proves the descent, and the native inverse cocycle equivalence supplies additivity.

Source: derived here. -/
def rightUnshiftAddHom {n a n' : ℤ} (hn : n' + a = n) :
    CohomologyClass K (L⟦a⟧) n' →+ CohomologyClass K L n :=
  descAddMonoidHom
    ((mkAddMonoidHom K L n).comp
      (Cocycle.rightShiftAddEquiv n a n' hn).symm.toAddMonoidHom) (by
    intro z hz
    change mk (z.rightUnshift n hn) = 0
    exact (mk_eq_zero_iff _).2 (Cocycle.rightUnshift_mem_coboundaries z hz hn))

/-- **The quotient right-shift map retains the native original cocycle representative.**
For preadditive $C$ with independent worlds and zero object, integer complexes
$K,L$, integers $n,a,n'$ with $n'+a=n$ and native $z\in Z^n\operatorname{Hom}(K,L)$,
$S_a([z])=[\operatorname{rightShift}_a z]$ in degree $n'$.

Source: derived here. -/
lemma rightShiftAddHom_mk {n : ℤ} (a n' : ℤ) (hn : n' + a = n) (z : Cocycle K L n) :
    rightShiftAddHom a n' hn (mk z) = mk (z.rightShift a n' hn) := rfl

/-- **The quotient inverse shift retains its native right-unshift representative.**
For preadditive $C$ with independent worlds and zero object, integer complexes
$K,L$, integers $n,a,n'$ with $n'+a=n$ and $z\in Z^{n'}\operatorname{Hom}(K,L[a])$,
$U_a([z])=[\operatorname{rightUnshift}_a z]$ in the original degree $n$.

Source: derived here. -/
lemma rightUnshiftAddHom_mk {n a n' : ℤ} (hn : n' + a = n)
    (z : Cocycle K (L⟦a⟧) n') :
    rightUnshiftAddHom hn (mk z) = mk (z.rightUnshift n hn) := rfl

/-- **The two actual quotient maps cancel on every original class.**
Fix preadditive $C$ with independent worlds and zero object, integer complexes
$K,L$, integers $n,a,n'$ with $n'+a=n$ and $x\in H^n\operatorname{Hom}(K,L)$.
Then $U_a(S_a(x))=x$, inherited from the existing native cocycle inverse law.

Source: derived here. -/
lemma rightUnshift_rightShift {n : ℤ} (a n' : ℤ) (hn : n' + a = n)
    (x : CohomologyClass K L n) :
    rightUnshiftAddHom hn (rightShiftAddHom a n' hn x) = x := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  rw [rightShiftAddHom_mk, rightUnshiftAddHom_mk]
  change mk ((Cocycle.rightShiftAddEquiv n a n' hn).symm
    ((Cocycle.rightShiftAddEquiv n a n' hn) z)) = mk z
  rw [AddEquiv.symm_apply_apply]

/-- **The actual inverse quotient maps cancel on every shifted class.**
For preadditive $C$ with independent worlds and zero object, integer complexes
$K,L$, integers $n,a,n'$ with $n'+a=n$ and $x\in H^{n'}\operatorname{Hom}(K,L[a])$,
one has $S_a(U_a(x))=x$ by the native cocycle equivalence, with actual target shift retained.

Source: derived here. -/
lemma rightShift_rightUnshift {n a n' : ℤ} (hn : n' + a = n)
    (x : CohomologyClass K (L⟦a⟧) n') :
    rightShiftAddHom a n' hn (rightUnshiftAddHom hn x) = x := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  rw [rightUnshiftAddHom_mk, rightShiftAddHom_mk]
  change mk ((Cocycle.rightShiftAddEquiv n a n' hn)
    ((Cocycle.rightShiftAddEquiv n a n' hn).symm z)) = mk z
  rw [AddEquiv.apply_symm_apply]

end CohomologyClass

end CochainComplex.HomComplex
