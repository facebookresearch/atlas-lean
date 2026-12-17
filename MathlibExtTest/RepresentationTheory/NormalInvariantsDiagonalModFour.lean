/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Rep.NormalInvariantsComposition
public import MathlibExt.RepresentationTheory.Rep.NormalInvariantsInjectives
public import MathlibExt.RepresentationTheory.Rep.NormalInvariantsGroupImageIso
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# A proper normal-fixed module and its nontrivial quotient action

Let $R=\mathbb Z/4$, $G=R^\times\times R^\times$ and
$N=\ker(G\to R^\times)$ for the second projection. On $A=R\times R$, let
$(u,v)$ act as $(a,b)\mapsto(ua,vb)$. The vector $(2,1)$ is $N$-fixed,
while $(1,1)$ is not. The quotient element represented by $(1,-1)$ sends the
original $N$-fixed vector to $(2,3)$, and multiplication by $2$ sends it to
$(0,2)$. Both routes in this coefficient/action square give $(0,2)$.

The vector $(2,2)$ is fixed by all of $G$, is nonzero, and is annihilated by the
same nonidentity coefficient map. The successive-invariants comparison and the
inflation counit retain these original coefficient values.

Source: derived here.
-/

@[expose] public section

universe u

namespace Rep.NormalInvariantsDiagonalModFour

open CategoryTheory

noncomputable section

variable (R : Type u) [CommRing R]

/-- **Two units act diagonally on two coefficient coordinates.** For a
commutative ring $R$, $g=(u,v)\in R^\times\times R^\times$ defines the linear
map $(a,b)\mapsto(ua,vb)$ on $R\times R$.

Source: derived here. -/
def diagonalLinear (g : Rˣ × Rˣ) : (R × R) →ₗ[R] (R × R) where
  toFun a := ((g.1 : R) * a.1, (g.2 : R) * a.2)
  map_add' a b := by
    apply Prod.ext <;> simp [mul_add]
  map_smul' r a := by
    apply Prod.ext <;> simp [mul_assoc, mul_left_comm]

/-- **The diagonal unit action is a representation.** On $A=R\times R$, the
linear maps $\rho(u,v)(a,b)=(ua,vb)$ satisfy $\rho(1)=1$ and
$\rho(gh)=\rho(g)\rho(h)$.

Source: derived here. -/
def diagonalRepresentation : Representation R (Rˣ × Rˣ) (R × R) where
  toFun := diagonalLinear R
  map_one' := by
    apply LinearMap.ext
    intro a
    apply Prod.ext <;> simp [diagonalLinear]
  map_mul' g h := by
    apply LinearMap.ext
    intro a
    apply Prod.ext <;> simp [diagonalLinear, mul_assoc]

/-- **The coefficient object carries the original diagonal action.** For
$G=R^\times\times R^\times$, the object $A_R$ of $\operatorname{Rep}_R(G)$
has carrier $R\times R$ and action $\rho(u,v)(a,b)=(ua,vb)$.

Source: derived here. -/
def diagonalRep : Rep R (Rˣ × Rˣ) := Rep.of (diagonalRepresentation R)

/-- **The first-unit subgroup is normal.** The subgroup
$N_R=\ker(R^\times\times R^\times\to R^\times)$ of the second projection
is the original normal subgroup on which the second coordinate is unchanged.

Source: derived here. -/
def firstUnitKernel : Subgroup (Rˣ × Rˣ) := (MonoidHom.snd Rˣ Rˣ).ker

/-- **The kernel subgroup has its quotient group.** For every commutative
$R$, the kernel $N_R$ of the second-unit projection is normal in
$R^\times\times R^\times$.

Source: derived here. -/
instance firstUnitKernel_normal : (firstUnitKernel R).Normal :=
  inferInstanceAs (MonoidHom.snd Rˣ Rˣ).ker.Normal

/-- **The residue coefficient world.** The client coefficient ring is
$R=\mathbb Z/4$, with its usual ring and self-module structures.

Source: derived here. -/
abbrev Z4 := ZMod 4

/-- **The two-unit action group.** The client group is
$G_4=(\mathbb Z/4)^\times\times(\mathbb Z/4)^\times$.

Source: derived here. -/
abbrev G4 := Z4ˣ × Z4ˣ

/-- **Every unit of the residue ring fixes its element two.** For
$u\in(\mathbb Z/4)^\times$, $u\cdot2=2$ in $\mathbb Z/4$.

Source: derived here. -/
lemma unit_fixes_two (u : Z4ˣ) : (u : Z4) * (2 : Z4) = 2 := by
  have h : ∀ u : Z4ˣ, (u : Z4) * (2 : Z4) = 2 := by decide
  exact h u

/-- **The vector two-one lies in the actual normal-fixed submodule.** For
$R=\mathbb Z/4$ and $N_R=\ker(\mathrm{pr}_2)$, the vector $(2,1)$ is fixed
by every element of $N_R$ under the original diagonal action.

Source: derived here. -/
def fixedTwoOne : (quotientToInvariantsFunctor Z4 (firstUnitKernel Z4)).obj
    (diagonalRep Z4) :=
  ⟨((2 : Z4), (1 : Z4)), by
    intro n
    have hn : n.val.2 = 1 := n.property
    change ((n.val.1 : Z4) * 2, (n.val.2 : Z4) * 1) = (2, 1)
    apply Prod.ext
    · exact unit_fixes_two _
    · simp [hn]⟩

/-- **The normal-fixed submodule is proper.** The vector $(1,1)\in A_R$ is
not fixed by $N_R$, since $(-1,1)\in N_R$ changes its first coordinate.

Source: derived here. -/
lemma one_one_not_normalFixed :
    ((1 : Z4), (1 : Z4)) ∉
      Representation.invariants ((diagonalRep Z4).ρ.comp (firstUnitKernel Z4).subtype) := by
  intro h
  have hh := h ⟨((-1 : Z4ˣ), (1 : Z4ˣ)), by rfl⟩
  have hf := congrArg Prod.fst hh
  change (-1 : Z4) * 1 = 1 at hf
  norm_num at hf

/-- **The quotient action changes the second coordinate.** The quotient
class $q(1,-1)\in G_4/N_R$ sends the original fixed vector $(2,1)$ to $(2,3)$.

Source: derived here. -/
lemma quotient_action_two_one :
    ((((quotientToInvariantsFunctor Z4 (firstUnitKernel Z4)).obj (diagonalRep Z4)).ρ
      (((1 : Z4ˣ), (-1 : Z4ˣ)) : G4 ⧸ firstUnitKernel Z4) fixedTwoOne).val) =
        ((2 : Z4), (3 : Z4)) := by
  change ((1 : Z4) * 2, (-1 : Z4) * 1) = (2, 3)
  norm_num

/-- **The original quotient action is nontrivial.** Its element $q(1,-1)$
does not fix $(2,1)$ in $A_R^{N_R}$, since $1\ne3$ in $\mathbb Z/4$.

Source: derived here. -/
lemma quotient_action_ne_identity :
    (((quotientToInvariantsFunctor Z4 (firstUnitKernel Z4)).obj (diagonalRep Z4)).ρ
      (((1 : Z4ˣ), (-1 : Z4ˣ)) : G4 ⧸ firstUnitKernel Z4) fixedTwoOne) ≠
        fixedTwoOne := by
  intro h
  have hh := congrArg (fun a => a.val.2) h
  rw [quotient_action_two_one] at hh
  change (3 : Z4) = 1 at hh
  norm_num at hh

/-- **The nonidentity coefficient map is multiplication by two.** On the
original diagonal representation $A_R$, the map $\alpha=2\operatorname{id}$
is a $G_4$-equivariant coefficient endomorphism.

Source: derived here. -/
def coefficientTwo : diagonalRep Z4 ⟶ diagonalRep Z4 :=
  (2 : Z4) • 𝟙 (diagonalRep Z4)

/-- **The coefficient map has its original normal-fixed value.** On the
proper fixed submodule, $\alpha^{N_R}(2,1)=(0,2)$.

Source: derived here. -/
lemma coefficient_two_fixed_value :
    (((quotientToInvariantsFunctor Z4 (firstUnitKernel Z4)).map coefficientTwo).hom
      fixedTwoOne).val = ((0 : Z4), (2 : Z4)) := by
  change ((2 : Z4) * 2, (2 : Z4) * 1) = (0, 2)
  norm_num

/-- **The normal-fixed coefficient map is nonidentity.** The map
$\alpha^{N_R}$ differs from the identity, as witnessed by its original value
$(2,1)\mapsto(0,2)$.

Source: derived here. -/
lemma coefficient_two_fixed_ne_identity :
    (quotientToInvariantsFunctor Z4 (firstUnitKernel Z4)).map coefficientTwo ≠
      𝟙 ((quotientToInvariantsFunctor Z4 (firstUnitKernel Z4)).obj (diagonalRep Z4)) := by
  intro h
  have hh := congrArg (fun f => (f.hom fixedTwoOne).val.1) h
  rw [coefficient_two_fixed_value] at hh
  change (0 : Z4) = 2 at hh
  norm_num at hh

/-- **Both actual coefficient and quotient-action routes agree.** Let
$s=q(1,-1)$. The square on $A_R^{N_R}$ satisfies
$\alpha^{N_R}(s\cdot(2,1))=s\cdot\alpha^{N_R}(2,1)$ using the original maps.

Source: derived here. -/
lemma coefficient_action_square :
    ((quotientToInvariantsFunctor Z4 (firstUnitKernel Z4)).map coefficientTwo).hom
        ((((quotientToInvariantsFunctor Z4 (firstUnitKernel Z4)).obj (diagonalRep Z4)).ρ
          (((1 : Z4ˣ), (-1 : Z4ˣ)) : G4 ⧸ firstUnitKernel Z4) fixedTwoOne) =
      (((quotientToInvariantsFunctor Z4 (firstUnitKernel Z4)).obj (diagonalRep Z4)).ρ
        (((1 : Z4ˣ), (-1 : Z4ˣ)) : G4 ⧸ firstUnitKernel Z4)
        (((quotientToInvariantsFunctor Z4 (firstUnitKernel Z4)).map coefficientTwo).hom
          fixedTwoOne) :=
  Rep.hom_comm_apply _ _ _

/-- **The two commuting routes both have value zero-two.** In the original
coefficient/action square for $(2,1)$ and $s=q(1,-1)$, both routes have the
same coefficient $(0,2)\in R\times R$.

Source: derived here. -/
lemma coefficient_action_square_value :
    (((quotientToInvariantsFunctor Z4 (firstUnitKernel Z4)).map coefficientTwo).hom
        ((((quotientToInvariantsFunctor Z4 (firstUnitKernel Z4)).obj (diagonalRep Z4)).ρ
          (((1 : Z4ˣ), (-1 : Z4ˣ)) : G4 ⧸ firstUnitKernel Z4) fixedTwoOne)).val =
      ((0 : Z4), (2 : Z4)) := by
  change ((2 : Z4) * ((1 : Z4) * 2), (2 : Z4) * ((-1 : Z4) * 1)) = (0, 2)
  norm_num

/-- **The vector two-two is fixed by the whole group.** Every pair of units
fixes $(2,2)$, so it defines a vector in the original invariant module $A_R^{G_4}$.

Source: derived here. -/
def fixedTwoTwo : Representation.invariants (diagonalRep Z4).ρ :=
  ⟨((2 : Z4), (2 : Z4)), by
    intro g
    change ((g.1 : Z4) * 2, (g.2 : Z4) * 2) = (2, 2)
    exact Prod.ext (unit_fixes_two _) (unit_fixes_two _)⟩

/-- **The original group-fixed vector is nonzero.** In $A_R^{G_4}$,
the vector $(2,2)$ differs from zero because $2\ne0$ in $\mathbb Z/4$.

Source: derived here. -/
lemma fixedTwoTwo_ne_zero : fixedTwoTwo ≠ 0 := by
  intro h
  have hh := congrArg (fun a => a.val.1) h
  change (2 : Z4) = 0 at hh
  norm_num at hh

/-- **The successive-invariants chart retains the nonzero group-fixed vector.**
The inverse chart equips $(2,2)$ with its $N_R$-fixed and $G_4/N_R$-fixed
witnesses, and the original chart sends it back to $(2,2)$.

Source: derived here. -/
lemma successive_invariants_original_two_two :
    normalInvariantsEquiv (firstUnitKernel Z4) (diagonalRep Z4)
      ((normalInvariantsEquiv (firstUnitKernel Z4) (diagonalRep Z4)).symm fixedTwoTwo) =
        fixedTwoTwo :=
  (normalInvariantsEquiv (firstUnitKernel Z4) (diagonalRep Z4)).apply_symm_apply fixedTwoTwo

/-- **The group-fixed coefficient map kills the genuine nonzero vector.**
The original invariant endomorphism satisfies $\alpha^{G_4}(2,2)=0$.

Source: derived here. -/
lemma coefficient_two_kills_two_two :
    ((invariantsFunctor Z4 G4).map coefficientTwo).hom fixedTwoTwo = 0 := by
  apply Subtype.ext
  change ((2 : Z4) * 2, (2 : Z4) * 2) = (0, 0)
  norm_num

/-- **The inflation counit reads the original proper fixed vector.** For
the actual quotient-action module $A_R^{N_R}$, the counit sends $(2,1)$ to
the original coefficient $(2,1)$ in $A_R$.

Source: derived here. -/
lemma counit_original_two_one :
    ((normalInvariantsCounit (firstUnitKernel Z4)).app (diagonalRep Z4)).hom
      fixedTwoOne = ((2 : Z4), (1 : Z4)) := rfl

end

end Rep.NormalInvariantsDiagonalModFour
