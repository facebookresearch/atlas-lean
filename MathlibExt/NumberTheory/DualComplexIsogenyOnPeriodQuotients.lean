/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.Homothety
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# Duals between complex period tori

A nonzero complex multiplier carries the source lattice into the target lattice. Its
degree is the index of the image lattice. That index times the target lattice lies in
the image, so division by the original multiplier produces the dual. Multiplicativity
of relative indices and the rank-two index of integer scaling give the dual degree.
-/

namespace MathlibExt.NumberTheory
open Complex
noncomputable section

/-- **Isogeny between complex period tori.** For period pairs `A` and `B` with period lattices
$\Lambda_A$ and $\Lambda_B$, a nonzero complex multiplier $u$ with $u\Lambda_A\subseteq\Lambda_B$,
that is, $uz\in\Lambda_B$ for every $z\in\Lambda_A$. -/
@[ext] public structure PeriodIsogeny (A B : PeriodPair) where
  /-- Nonzero multiplier on the complex plane. -/
  scalar : ℂˣ
  /-- The multiplier descends through the two lattices. -/
  preserves : ∀ z ∈ A.lattice, (scalar:ℂ)*z ∈ B.lattice

namespace PeriodIsogeny
variable {A B C : PeriodPair}
private abbrev mulH (u : ℂˣ) := (LinearMap.mulLeft ℤ (u:ℂ)).toAddMonoidHom
private abbrev lat (A : PeriodPair) := A.lattice.toAddSubgroup
private lemma scaled (A : PeriodPair) (u : ℂˣ) : (lat A).map (mulH u) = lat (A.scale u) := by
  ext z; constructor
  · rintro ⟨x,hx,rfl⟩; obtain ⟨a,b,h⟩ := PeriodPair.mem_lattice.mp hx
    apply PeriodPair.mem_lattice.mpr; refine ⟨a,b,?_⟩; dsimp; rw [← h]; ring
  · intro h; obtain ⟨a,b,h⟩ := PeriodPair.mem_lattice.mp h
    refine ⟨a*A.ω₁+b*A.ω₂,PeriodPair.mem_lattice.mpr ⟨a,b,rfl⟩,?_⟩
    dsimp; rw [← h]; dsimp; ring

/-- **Degree of a period isogeny.** For an isogeny from `A` to `B` with multiplier $u$, the
index $n=[\Lambda_B:u\Lambda_A]$ of the image lattice $u\Lambda_A$ in $\Lambda_B$. -/
public def degree (f : PeriodIsogeny A B) : ℕ := ((lat A).map (mulH f.scalar)).relIndex (lat B)
private lemma leImage (f : PeriodIsogeny A B) : (lat A).map (mulH f.scalar) ≤ lat B := by
  rintro _ ⟨z,h,rfl⟩; exact f.preserves z h
private lemma positive (f : PeriodIsogeny A B) : 0 < f.degree := by
  have h := leImage f; rw [scaled] at h
  have eq := ZLattice.covolume_div_covolume_eq_relIndex' (A.scale f.scalar).lattice B.lattice h
  have pos := div_pos (ZLattice.covolume_pos (A.scale f.scalar).lattice)
    (ZLattice.covolume_pos B.lattice)
  rw [eq] at pos; dsimp [degree]; rw [scaled]; exact_mod_cast pos

/-- **Map on tori.** For an isogeny from `A` to `B` with multiplier $u$, the additive map
$\mathbb C/\Lambda_A\to\mathbb C/\Lambda_B$, $[z]\mapsto[uz]$. -/
public def onTorus (f : PeriodIsogeny A B) :
    ℂ ⧸ A.lattice.toAddSubgroup →+ ℂ ⧸ B.lattice.toAddSubgroup :=
  QuotientAddGroup.map _ _ (mulH f.scalar) (fun z hz ↦ f.preserves z hz)
/-- **Composition of period isogenies.** For `f` from `A` to `B` and `g` from `B` to `C`,
`g.comp f` is the isogeny from `A` to `C` whose multiplier is the multiplier of `g` times the
multiplier of `f` (first `f`, then `g`). -/
public def comp (g : PeriodIsogeny B C) (f : PeriodIsogeny A B) : PeriodIsogeny A C :=
  ⟨g.scalar*f.scalar,fun z hz ↦ by simpa [mul_assoc] using g.preserves _ (f.preserves z hz)⟩
private lemma degreeComp (g : PeriodIsogeny B C) (f : PeriodIsogeny A B) :
    (g.comp f).degree=f.degree*g.degree := by
  let U := (lat A).map (mulH f.scalar); let V := lat B
  have eq : (lat A).map (mulH (g.scalar*f.scalar))=U.map (mulH g.scalar) := by
    dsimp [U]; rw [AddSubgroup.map_map]; congr 1; ext z; exact mul_assoc ..
  rw [degree,show (g.comp f).scalar=g.scalar*f.scalar from rfl,eq]
  have tower := AddSubgroup.relIndex_mul_relIndex _ _ _
    (AddSubgroup.map_mono (f := mulH g.scalar) (leImage f)) (leImage g)
  rw [← tower,AddSubgroup.relIndex_map_map_of_injective _ _ (mul_right_injective₀ g.scalar.ne_zero)]
  rfl

/-- **Dual period isogeny.** For an isogeny `f` from `A` to `B` with multiplier $u$ and degree
$n$, the isogeny from `B` to `A` with multiplier $n/u$. -/
public def dual (f : PeriodIsogeny A B) : PeriodIsogeny B A where
  scalar := Units.mk0 (f.degree / (f.scalar:ℂ))
    (div_ne_zero (by exact_mod_cast (positive f).ne') f.scalar.ne_zero)
  preserves z hz := by
    have h := ((lat A).map (mulH f.scalar)).nsmul_relIndex_mem (show z ∈ lat B from hz)
    obtain ⟨x,hx,e⟩ := h
    change (f.scalar:ℂ)*x = f.degree • z at e
    change f.degree / (f.scalar:ℂ) * z ∈ A.lattice
    rw [show (f.degree:ℂ)/(f.scalar:ℂ)*z = x by
      rw [nsmul_eq_mul] at e; field_simp; linear_combination -e]
    exact hx
private lemma dd (f : PeriodIsogeny A B) : f.dual.degree=f.degree := by
  have h := degreeComp f.dual f
  have scalar : (f.dual.comp f).scalar.val = (f.degree:ℂ) := by change (_ / _)*_=_; field_simp
  have mk : mulH (f.dual.comp f).scalar = nsmulAddMonoidHom (α := ℂ) f.degree := by
    ext x; change (f.dual.comp f).scalar.val*x = f.degree • x; rw [scalar,nsmul_eq_mul]
  let : Module.Free ℤ (lat A).toIntSubmodule := Module.Free.of_basis A.latticeBasis
  let : Module.Finite ℤ (lat A).toIntSubmodule := Module.Finite.of_basis A.latticeBasis
  change ((lat A).map _).relIndex (lat A)=_ at h; rw [mk,AddSubgroup.relIndex_map_nsmul] at h
  change f.degree^Module.finrank ℤ A.lattice = _ at h; rw [A.finrank_lattice,sq] at h
  exact Nat.eq_of_mul_eq_mul_left (positive f) h.symm
end PeriodIsogeny

/-- **Dual complex isogenies have the same degree and reverse composition on period tori.**
Let `f` be an isogeny from `A` to `B` with multiplier $u$ and degree $n$, and `g` an isogeny
from `B` to `C`. Then the dual of `f` has multiplier $n/u$ and degree $n$; the dual of `f` after
`f` acts on $\mathbb C/\Lambda_A$ as multiplication by $n$, and `f` after its dual acts on
$\mathbb C/\Lambda_B$ as multiplication by $n$; the dual of the dual of `f` is `f`; and the dual
of `g` after `f` is the dual of `f` after the dual of `g`.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 7,
Lemmas 7.13 and 7.15, p. 6, <https://math.mit.edu/classes/18.783/2019/LectureNotes7.pdf>.
The complex period model and multiplier formula are the specialization proved here. -/
public theorem dual_complex_isogeny_on_period_quotients {A B C : PeriodPair}
    (f : PeriodIsogeny A B) (g : PeriodIsogeny B C) :
    f.dual.scalar.val = f.degree / (f.scalar:ℂ) ∧ f.dual.degree = f.degree ∧
      (∀ x, f.dual.onTorus (f.onTorus x) = f.degree • x) ∧
      (∀ y, f.onTorus (f.dual.onTorus y) = f.degree • y) ∧ f.dual.dual = f ∧
      (g.comp f).dual = f.dual.comp g.dual := by
  have pos := PeriodIsogeny.positive f
  refine ⟨rfl,PeriodIsogeny.dd f,?_,?_,?_,?_⟩
  · intro x; induction x using QuotientAddGroup.induction_on with
    | _ z => change QuotientAddGroup.mk (f.degree/(f.scalar:ℂ)*((f.scalar:ℂ)*z)) = _
             rw [← QuotientAddGroup.mk_nsmul,nsmul_eq_mul]; congr 1; field_simp
  · intro y; induction y using QuotientAddGroup.induction_on with
    | _ z => change QuotientAddGroup.mk ((f.scalar:ℂ)*(f.degree/(f.scalar:ℂ)*z)) = _
             rw [← QuotientAddGroup.mk_nsmul,nsmul_eq_mul]; congr 1; field_simp
  · apply PeriodIsogeny.ext; apply Units.ext; change f.dual.degree / (f.degree / (f.scalar:ℂ)) = _
    rw [PeriodIsogeny.dd]; field_simp [show (f.degree:ℂ) ≠ 0 by exact_mod_cast pos.ne']
  · apply PeriodIsogeny.ext; apply Units.ext; change (g.comp f).degree / ((g.scalar:ℂ)*f.scalar) = _
    rw [PeriodIsogeny.degreeComp]; push_cast; change _=(_ / _)*(_ / _); ring

end
end MathlibExt.NumberTheory
