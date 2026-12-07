/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.GroupTheory.Finiteness

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Finitely many extensions of a finite group by a lattice

Let `Q` be a finite group acting on a finitely generated, torsion-free commutative group `N`
through `ρ : Q →* MulAut N`. This file proves that the extensions `1 → N → E → Q → 1` inducing the
action `ρ` fall into finitely many equivalence classes
(`GroupExtension.exists_finite_family_equiv`); in particular the groups `E` fall into finitely
many isomorphism classes (`GroupExtension.exists_finite_family_mulEquiv`).

* `GroupExtension.Section.cocycle σ g h`: for a section `σ` of an extension, the element of `N`
  such that `σ g * σ h = inl (σ.cocycle g h) * σ (g * h)`; `GroupExtension.Section.coord σ e`:
  the element of `N` such that `e = inl (σ.coord e) * σ (rightHom e)`. In any extension
  `GroupExtension.Section.cocycle_mul_cocycle_conjAct` is the cocycle identity, twisted by the
  conjugation action `S.conjAct (σ g)`; for an extension inducing the action `ρ` (which forces `N`
  to be commutative) it becomes `GroupExtension.Section.cocycle_mul_cocycle`.
* `GroupExtension.equivOfCocycleEqOfConjAct`: two extensions with sections having the same cocycle,
  along which they conjugate `N` in the same way, are equivalent; `GroupExtension.equivOfCocycleEq`
  is the case of two extensions inducing the same action `ρ`.
* The finiteness comes from an averaging argument. Let `k` be the order of `Q`. Taking the product
  of the cocycle identity over its last variable shows that `σ.cocycle g h ^ k` is the coboundary
  of `P g = ∏ l, σ.cocycle g l`. Write `P g = r g * t g ^ k`, where `r g` is a fixed representative
  of the class of `P g` in the finite group `N ⧸ Nᵏ`, and change the section by `(t g)⁻¹`. The new
  cocycle, raised to the power `k`, only depends on the `r g`, and `k`-th roots are unique in `N`
  as `N` is torsion-free. (The finiteness also holds without torsion-freeness, but the proof here
  uses it.)

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  Springer (background on crystallographic groups, whose finiteness up to isomorphism in each
  dimension is the motivating application).
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, Chapters III
  and IV (extensions with abelian kernel are classified by `H²`, which is annihilated by the
  order of a finite group).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

noncomputable section

namespace GroupExtension

universe u v w

section General

variable {N : Type u} {Q : Type v} {E : Type w} [Group N] [Group Q] [Group E]
  {S : GroupExtension N E Q}

/-! ### Coordinates and cocycles of a section -/

namespace Section

/-- The element of `N` such that `σ g * σ h = inl (σ.cocycle g h) * σ (g * h)`. -/
def cocycle (σ : S.Section) (g h : Q) : N :=
  (MonoidHom.ofInjective S.inl_injective).symm
    ⟨σ g * σ h * (σ (g * h))⁻¹, σ.mul_mul_mul_inv_mem_range_inl g h⟩

theorem inl_cocycle (σ : S.Section) (g h : Q) :
    S.inl (σ.cocycle g h) = σ g * σ h * (σ (g * h))⁻¹ := by
  rw [cocycle, MonoidHom.apply_ofInjective_symm]

theorem mul_eq_inl_cocycle_mul (σ : S.Section) (g h : Q) :
    σ g * σ h = S.inl (σ.cocycle g h) * σ (g * h) := by
  rw [inl_cocycle, inv_mul_cancel_right]

/-- The coordinate of `e` with respect to a section `σ`: `e = inl (σ.coord e) * σ (rightHom e)`. -/
def coord (σ : S.Section) (e : E) : N :=
  (MonoidHom.ofInjective S.inl_injective).symm ⟨e * (σ (S.rightHom e))⁻¹, by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
      rightHom_section, mul_inv_cancel]⟩

theorem inl_coord_mul (σ : S.Section) (e : E) : S.inl (σ.coord e) * σ (S.rightHom e) = e := by
  rw [coord, MonoidHom.apply_ofInjective_symm, inv_mul_cancel_right]

theorem apply_one_eq_inl_cocycle (σ : S.Section) : σ 1 = S.inl (σ.cocycle 1 1) := by
  have h := σ.mul_eq_inl_cocycle_mul 1 1
  rw [mul_one] at h
  exact mul_right_cancel h

theorem coord_inl_mul (σ : S.Section) (n : N) (g : Q) : σ.coord (S.inl n * σ g) = n := by
  apply S.inl_injective
  have h := σ.inl_coord_mul (S.inl n * σ g)
  rw [map_mul, rightHom_inl, one_mul, rightHom_section] at h
  exact mul_right_cancel h

/-- In any extension, `σ g * inl n = inl (S.conjAct (σ g) n) * σ g`. -/
theorem apply_mul_inl_conjAct (σ : S.Section) (g : Q) (n : N) :
    σ g * S.inl n = S.inl (S.conjAct (σ g) n) * σ g := by
  rw [S.inl_conjAct_comm, inv_mul_cancel_right]

variable {ρ : Q →* MulAut N}

/-- If `S` induces the action `ρ`, then `S.conjAct (σ g) = ρ g` for every section `σ`. -/
theorem conjAct_apply_eq (hS : S.conjAct = ρ.comp S.rightHom) (σ : S.Section) (g : Q) :
    S.conjAct (σ g) = ρ g := by
  rw [hS, MonoidHom.comp_apply, rightHom_section]

/-- In an extension inducing the action `ρ`, conjugating `inl n` by `σ g` gives `inl (ρ g n)`. The
hypothesis `hS` can hold only when `N` is commutative; `Section.apply_mul_inl_conjAct` is the
identity for every extension. -/
theorem apply_mul_inl (hS : S.conjAct = ρ.comp S.rightHom) (σ : S.Section) (g : Q) (n : N) :
    σ g * S.inl n = S.inl (ρ g n) * σ g := by
  rw [σ.apply_mul_inl_conjAct, σ.conjAct_apply_eq hS]

end Section

/-- Multiplication in normal form, in any extension: `(inl a * σ g) * (inl b * σ h)` is
`inl (a * S.conjAct (σ g) b * σ.cocycle g h) * σ (g * h)`. -/
theorem inl_mul_mul_inl_mul_conjAct (σ : S.Section) (a b : N) (g h : Q) :
    S.inl a * σ g * (S.inl b * σ h) =
      S.inl (a * S.conjAct (σ g) b * σ.cocycle g h) * σ (g * h) := by
  calc S.inl a * σ g * (S.inl b * σ h) = S.inl a * (σ g * S.inl b) * σ h := by
        simp only [mul_assoc]
    _ = S.inl a * S.inl (S.conjAct (σ g) b) * (σ g * σ h) := by
        rw [σ.apply_mul_inl_conjAct]
        simp only [mul_assoc]
    _ = _ := by
        rw [σ.mul_eq_inl_cocycle_mul, map_mul S.inl, map_mul S.inl]
        simp only [mul_assoc]

variable {ρ : Q →* MulAut N}

/-- Multiplication in normal form, for an extension inducing the action `ρ` (which forces `N` to be
commutative): `(inl a * σ g) * (inl b * σ h)` is `inl (a * ρ g b * σ.cocycle g h) * σ (g * h)`.
`inl_mul_mul_inl_mul_conjAct` is the version for every extension. -/
theorem inl_mul_mul_inl_mul (hS : S.conjAct = ρ.comp S.rightHom) (σ : S.Section) (a b : N)
    (g h : Q) :
    S.inl a * σ g * (S.inl b * σ h) = S.inl (a * ρ g b * σ.cocycle g h) * σ (g * h) := by
  rw [inl_mul_mul_inl_mul_conjAct, σ.conjAct_apply_eq hS]

/-- The cocycle identity, in any extension:
`σ.cocycle g h * σ.cocycle (g * h) l = S.conjAct (σ g) (σ.cocycle h l) * σ.cocycle g (h * l)`. -/
theorem Section.cocycle_mul_cocycle_conjAct (σ : S.Section) (g h l : Q) :
    σ.cocycle g h * σ.cocycle (g * h) l =
      S.conjAct (σ g) (σ.cocycle h l) * σ.cocycle g (h * l) := by
  have h1 : σ g * σ h * σ l = S.inl (σ.cocycle g h * σ.cocycle (g * h) l) * σ (g * h * l) := by
    rw [σ.mul_eq_inl_cocycle_mul g h, mul_assoc, σ.mul_eq_inl_cocycle_mul, ← mul_assoc, ← map_mul]
  have h2 : σ g * σ h * σ l =
      S.inl (S.conjAct (σ g) (σ.cocycle h l) * σ.cocycle g (h * l)) * σ (g * h * l) := by
    rw [mul_assoc, σ.mul_eq_inl_cocycle_mul h l, ← mul_assoc, σ.apply_mul_inl_conjAct, mul_assoc,
      σ.mul_eq_inl_cocycle_mul, ← mul_assoc, ← map_mul, mul_assoc g]
  exact S.inl_injective (mul_right_cancel (h1.symm.trans h2))

/-- The cocycle identity, for an extension inducing the action `ρ` (which forces `N` to be
commutative). `Section.cocycle_mul_cocycle_conjAct` is the version for every extension. -/
theorem Section.cocycle_mul_cocycle (hS : S.conjAct = ρ.comp S.rightHom) (σ : S.Section)
    (g h l : Q) :
    σ.cocycle g h * σ.cocycle (g * h) l = ρ g (σ.cocycle h l) * σ.cocycle g (h * l) := by
  rw [σ.cocycle_mul_cocycle_conjAct, σ.conjAct_apply_eq hS]

/-! ### Extensions with the same cocycle -/

variable {E' : Type*} [Group E'] {S' : GroupExtension N E' Q}

/-- The homomorphism `inl n * σ g ↦ inl n * σ' g` between two extensions, for sections with the
same cocycle along which the two extensions conjugate `N` in the same way. -/
def homOfCocycleEqOfConjAct (σ : S.Section) (σ' : S'.Section)
    (hconj : ∀ g, S.conjAct (σ g) = S'.conjAct (σ' g)) (hσ : σ.cocycle = σ'.cocycle) : E →* E' :=
  MonoidHom.mk' (fun e ↦ S'.inl (σ.coord e) * σ' (S.rightHom e)) fun e f ↦ by
    have hef : e * f = S.inl (σ.coord e * S.conjAct (σ (S.rightHom e)) (σ.coord f) *
        σ.cocycle (S.rightHom e) (S.rightHom f)) * σ (S.rightHom e * S.rightHom f) := by
      conv_lhs => rw [← σ.inl_coord_mul e, ← σ.inl_coord_mul f]
      exact inl_mul_mul_inl_mul_conjAct σ _ _ _ _
    change S'.inl (σ.coord (e * f)) * σ' (S.rightHom (e * f)) = _
    rw [map_mul S.rightHom e f, hef, σ.coord_inl_mul, inl_mul_mul_inl_mul_conjAct, hσ, hconj]

/-- The homomorphism `homOfCocycleEqOfConjAct` sends `inl n * σ g` to `inl n * σ' g`. -/
theorem homOfCocycleEqOfConjAct_inl_mul (σ : S.Section) (σ' : S'.Section)
    (hconj : ∀ g, S.conjAct (σ g) = S'.conjAct (σ' g)) (hσ : σ.cocycle = σ'.cocycle) (n : N)
    (g : Q) : homOfCocycleEqOfConjAct σ σ' hconj hσ (S.inl n * σ g) = S'.inl n * σ' g := by
  change S'.inl (σ.coord (S.inl n * σ g)) * σ' (S.rightHom (S.inl n * σ g)) = _
  rw [σ.coord_inl_mul, map_mul, rightHom_inl, one_mul, Section.rightHom_section]

/-- Two extensions of `Q` by `N` are equivalent if they have sections with the same cocycle along
which they conjugate `N` in the same way. -/
def equivOfCocycleEqOfConjAct (σ : S.Section) (σ' : S'.Section)
    (hconj : ∀ g, S.conjAct (σ g) = S'.conjAct (σ' g)) (hσ : σ.cocycle = σ'.cocycle) :
    S.Equiv S' :=
  Equiv.ofMonoidHom (homOfCocycleEqOfConjAct σ σ' hconj hσ)
    (by
      ext n
      change S'.inl (σ.coord (S.inl n)) * σ' (S.rightHom (S.inl n)) = S'.inl n
      have hn : S.inl n = S.inl (n * (σ.cocycle 1 1)⁻¹) * σ 1 := by
        rw [σ.apply_one_eq_inl_cocycle, ← map_mul, inv_mul_cancel_right]
      rw [rightHom_inl, hn, σ.coord_inl_mul, σ'.apply_one_eq_inl_cocycle, ← map_mul, ← hσ,
        inv_mul_cancel_right])
    (by
      ext e
      change S'.rightHom (S'.inl (σ.coord e) * σ' (S.rightHom e)) = S.rightHom e
      rw [map_mul, rightHom_inl, one_mul, Section.rightHom_section])

/-- The homomorphism `inl n * σ g ↦ inl n * σ' g` between two extensions inducing the same action
`ρ` (which forces `N` to be commutative), for sections with the same cocycle:
`homOfCocycleEqOfConjAct` with the conjugation hypothesis supplied by `ρ`. -/
def homOfCocycleEq (hS : S.conjAct = ρ.comp S.rightHom)
    (hS' : S'.conjAct = ρ.comp S'.rightHom) (σ : S.Section) (σ' : S'.Section)
    (hσ : σ.cocycle = σ'.cocycle) : E →* E' :=
  homOfCocycleEqOfConjAct σ σ' (fun g ↦ by rw [σ.conjAct_apply_eq hS, σ'.conjAct_apply_eq hS'])
    hσ

/-- Two extensions of `Q` by `N` inducing the same action `ρ` (which forces `N` to be commutative)
are equivalent if they have sections with the same cocycle. -/
def equivOfCocycleEq (hS : S.conjAct = ρ.comp S.rightHom)
    (hS' : S'.conjAct = ρ.comp S'.rightHom) (σ : S.Section) (σ' : S'.Section)
    (hσ : σ.cocycle = σ'.cocycle) : S.Equiv S' :=
  equivOfCocycleEqOfConjAct σ σ' (fun g ↦ by rw [σ.conjAct_apply_eq hS, σ'.conjAct_apply_eq hS'])
    hσ

/-- The homomorphism `homOfCocycleEq` sends `inl n * σ g` to `inl n * σ' g`. -/
theorem homOfCocycleEq_inl_mul (hS : S.conjAct = ρ.comp S.rightHom)
    (hS' : S'.conjAct = ρ.comp S'.rightHom) (σ : S.Section) (σ' : S'.Section)
    (hσ : σ.cocycle = σ'.cocycle) (n : N) (g : Q) :
    homOfCocycleEq hS hS' σ σ' hσ (S.inl n * σ g) = S'.inl n * σ' g :=
  homOfCocycleEqOfConjAct_inl_mul σ σ' _ hσ n g

end General

/-! ### Finiteness -/

section Finiteness

variable {N : Type u} {Q : Type v} {E : Type w} [CommGroup N] [Group Q] [Group E]
  {S : GroupExtension N E Q} {E' : Type*} [Group E'] {S' : GroupExtension N E' Q}
  {ρ : Q →* MulAut N} [Fintype Q]

/-- The subgroup of `k`-th powers in `N`, where `k` is the order of `Q`. -/
private abbrev powRange (N : Type u) (Q : Type v) [CommGroup N] [Fintype Q] : Subgroup N :=
  (powMonoidHom (α := N) (Fintype.card Q)).range

/-- The code of a section: the classes modulo `k`-th powers of the products
`∏ l, σ.cocycle g l`. -/
private def sectionCode (σ : S.Section) : Q → N ⧸ powRange N Q :=
  fun g ↦ QuotientGroup.mk (∏ l, σ.cocycle g l)

/-- The `k`-th power of a cocycle is the coboundary of `g ↦ ∏ l, σ.cocycle g l`. -/
private theorem cocycle_pow_card (hS : S.conjAct = ρ.comp S.rightHom)
    (σ : S.Section) (g h : Q) :
    σ.cocycle g h ^ Fintype.card Q * ∏ l, σ.cocycle (g * h) l =
      ρ g (∏ l, σ.cocycle h l) * ∏ l, σ.cocycle g l := by
  have hprod := Finset.prod_congr rfl fun l (_ : l ∈ Finset.univ) ↦
    σ.cocycle_mul_cocycle hS g h l
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← map_prod] at hprod
  rw [hprod, Fintype.prod_equiv (Equiv.mulLeft h) (fun l ↦ σ.cocycle g (h * l))
    (fun l ↦ σ.cocycle g l) fun _ ↦ rfl]

omit [Fintype Q] in
/-- Changing a section by `inl (a g)` changes its cocycle by the coboundary of `a`. -/
private theorem cocycle_inl_mul (hS : S.conjAct = ρ.comp S.rightHom) (σ : S.Section)
    (a : Q → N) (g h : Q) :
    (Section.mk (fun g ↦ S.inl (a g) * σ g) fun g ↦ by
      rw [map_mul, rightHom_inl, one_mul, Section.rightHom_section] : S.Section).cocycle g h =
      a g * ρ g (a h) * σ.cocycle g h * (a (g * h))⁻¹ := by
  set σ' : S.Section := Section.mk (fun g ↦ S.inl (a g) * σ g) fun g ↦ by
    rw [map_mul, rightHom_inl, one_mul, Section.rightHom_section]
  have h1 : σ' g * σ' h = S.inl (a g * ρ g (a h) * σ.cocycle g h * (a (g * h))⁻¹) * σ' (g * h) := by
    change S.inl (a g) * σ g * (S.inl (a h) * σ h) = _ * (S.inl (a (g * h)) * σ (g * h))
    rw [inl_mul_mul_inl_mul hS, ← mul_assoc, ← map_mul, inv_mul_cancel_right]
  apply S.inl_injective
  have h2 := σ'.mul_eq_inl_cocycle_mul g h
  exact mul_right_cancel (h2.symm.trans h1)

/-- Every extension inducing `ρ` has a section whose cocycle, raised to the power `k`, is
determined by the code of a given section. -/
private theorem exists_section_cocycle_pow [IsMulTorsionFree N]
    (hS : S.conjAct = ρ.comp S.rightHom) (σ : S.Section) :
    ∃ τ : S.Section, ∀ g h, τ.cocycle g h ^ Fintype.card Q =
      ρ g (sectionCode σ h).out * (sectionCode σ g).out * ((sectionCode σ (g * h)).out)⁻¹ := by
  classical
  set P : Q → N := fun g ↦ ∏ l, σ.cocycle g l
  have hcode (g : Q) : sectionCode σ g = QuotientGroup.mk (P g) := rfl
  -- Write `P g = (sectionCode σ g).out * t g ^ k`.
  have hmem (g : Q) : ((sectionCode σ g).out)⁻¹ * P g ∈ powRange N Q := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', hcode]
  choose t ht using fun g ↦ hmem g
  have hP (g : Q) : P g = (sectionCode σ g).out * t g ^ Fintype.card Q := by
    rw [show t g ^ Fintype.card Q = ((sectionCode σ g).out)⁻¹ * P g from ht g,
      mul_inv_cancel_left]
  refine ⟨Section.mk (fun g ↦ S.inl ((t g)⁻¹) * σ g) fun g ↦ by
    rw [map_mul, rightHom_inl, one_mul, Section.rightHom_section], fun g h ↦ ?_⟩
  rw [cocycle_inl_mul hS σ (fun g ↦ (t g)⁻¹)]
  have hc := cocycle_pow_card hS σ g h
  change _ * P (g * h) = ρ g (P h) * P g at hc
  rw [hP, hP, hP] at hc
  apply Additive.ofMul.injective
  have hc' := congrArg Additive.ofMul hc
  simp only [ofMul_mul, ofMul_pow, ofMul_inv, map_mul, map_pow, map_inv] at hc' ⊢
  linear_combination (norm := module) hc'

/-- Two extensions inducing `ρ` whose sections have the same code are equivalent. -/
private theorem nonempty_equiv_of_sectionCode_eq [IsMulTorsionFree N]
    (hS : S.conjAct = ρ.comp S.rightHom) (hS' : S'.conjAct = ρ.comp S'.rightHom)
    (σ : S.Section) (σ' : S'.Section) (h : sectionCode σ = sectionCode σ') :
    Nonempty (S.Equiv S') := by
  obtain ⟨τ, hτ⟩ := exists_section_cocycle_pow hS σ
  obtain ⟨τ', hτ'⟩ := exists_section_cocycle_pow hS' σ'
  refine ⟨equivOfCocycleEq hS hS' τ τ' (funext₂ fun g k ↦ ?_)⟩
  refine IsMulTorsionFree.eq_of_pow_eq_pow_of_commute (Fintype.card_ne_zero (α := Q))
    (Commute.all _ _) ?_
  rw [hτ, hτ', h]

end Finiteness

variable {N : Type u} {Q : Type v} [CommGroup N] [Group Q] (ρ : Q →* MulAut N)

/-- An extension of `Q` by `N` inducing `ρ`, with its group in a fixed universe. -/
private structure ExtensionWithAction (N : Type u) (Q : Type v) [CommGroup N] [Group Q]
    (ρ : Q →* MulAut N) :
    Type (max u v (w + 1)) where
  /-- The extension group. -/
  E : Type w
  [group : Group E]
  /-- The extension. -/
  S : GroupExtension N E Q
  /-- The extension induces `ρ`. -/
  hS : S.conjAct = ρ.comp S.rightHom

attribute [instance] ExtensionWithAction.group

/-- **Finitely many extensions of a finite group by a lattice.** Let a finite group `Q` act on a
finitely generated torsion-free commutative group `N` through `ρ`. There is a finite family of
extensions of `Q` by `N` inducing `ρ` such that every extension inducing `ρ` is equivalent to one
of them. -/
theorem exists_finite_family_equiv [Finite Q] [Group.FG N] [IsMulTorsionFree N] :
    ∃ (ι : Type (max u v)) (_ : Finite ι) (E : ι → Type w) (_ : ∀ i, Group (E i))
      (S : ∀ i, GroupExtension N (E i) Q), (∀ i, (S i).conjAct = ρ.comp (S i).rightHom) ∧
      ∀ (E' : Type w) [Group E'] (S' : GroupExtension N E' Q),
        S'.conjAct = ρ.comp S'.rightHom → ∃ i, Nonempty ((S i).Equiv S') := by
  classical
  have := Fintype.ofFinite Q
  have := Subgroup.finiteIndex_range_powMonoidHom_of_fg N (n := Fintype.card Q)
    Fintype.card_ne_zero
  have : Finite (N ⧸ powRange N Q) := Subgroup.finite_quotient_of_finiteIndex
  let c : ExtensionWithAction.{u, v, w} N Q ρ → Q → N ⧸ powRange N Q :=
    fun M ↦ sectionCode M.S.surjInvRightHom
  let M : Set.range c → ExtensionWithAction.{u, v, w} N Q ρ := fun i ↦ Classical.choose i.2
  have hM (i : Set.range c) : c (M i) = i := Classical.choose_spec i.2
  refine ⟨Set.range c, inferInstance, fun i ↦ (M i).E, fun i ↦ (M i).group, fun i ↦ (M i).S,
    fun i ↦ (M i).hS, fun E' _ S' hS' ↦ ?_⟩
  let M' : ExtensionWithAction.{u, v, w} N Q ρ := ⟨E', S', hS'⟩
  exact ⟨⟨c M', M', rfl⟩, nonempty_equiv_of_sectionCode_eq (M _).hS hS'
    (M _).S.surjInvRightHom S'.surjInvRightHom (hM ⟨c M', M', rfl⟩)⟩

/-- **Finitely many groups extending a finite group by a lattice.** Let a finite group `Q` act on
a finitely generated torsion-free commutative group `N` through `ρ`. There is a finite family of
extensions `1 → N → E i → Q → 1` inducing `ρ` such that the group of every extension inducing `ρ`
is isomorphic to one of the groups `E i`. -/
theorem exists_finite_family_mulEquiv [Finite Q] [Group.FG N] [IsMulTorsionFree N] :
    ∃ (ι : Type (max u v)) (_ : Finite ι) (E : ι → Type w) (_ : ∀ i, Group (E i))
      (S : ∀ i, GroupExtension N (E i) Q), (∀ i, (S i).conjAct = ρ.comp (S i).rightHom) ∧
      ∀ (E' : Type w) [Group E'] (S' : GroupExtension N E' Q),
        S'.conjAct = ρ.comp S'.rightHom → ∃ i, Nonempty (E i ≃* E') := by
  obtain ⟨ι, hι, E, hE, S, hSρ, hS⟩ := exists_finite_family_equiv.{u, v, w} ρ
  refine ⟨ι, hι, E, hE, S, hSρ, fun E' _ S' hS' ↦ ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := hS E' S' hS'
  exact ⟨i, ⟨e.toMulEquiv⟩⟩

end GroupExtension
