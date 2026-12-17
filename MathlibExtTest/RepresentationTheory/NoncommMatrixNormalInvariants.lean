/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Rep.InvariantsRingFunctor
public import MathlibExtTest.RepresentationTheory.NoncommMatrixRightInvolution

/-!
# A noncommutative normal quotient action and coefficient square

Let $R=M_2(\mathbf F_2)$, $T=E_{12}$ and $U=1+T$. Each of the two generators
of $G=C_2\times C_2$ acts by right multiplication by $U$ on its own coordinate
of $R\times R$. The first-factor normal subgroup fixes $(T,1)$, and the second
quotient generator sends it to $(T,U)$. The coefficient map
$\beta(X,Y)=(XT,YT)$ commutes with the action and sends $(T,1)$ to $(0,T)$.
Both actual quotient/coefficient routes have value $(0,T)$.

Source: derived here.
-/

@[expose] public section

namespace Rep.NoncommMatrixNormalInvariants

open CategoryTheory Representation NoncommMatrixRightInvolution

noncomputable section

/-- **The two-element action group.** Write $C_2$ as the multiplicative form
of the additive residue group $\mathbb Z/2$.

Source: derived here. -/
abbrev C2 := Multiplicative (ZMod 2)

/-- **The nonidentity generator.** The element $c$ is the residue $1$ in
the multiplicative form of $\mathbb Z/2$, so $c\ne1$ and $c^2=1$.

Source: derived here. -/
def generator : C2 := Multiplicative.ofAdd (1 : ZMod 2)

/-- **The selected generator is nonidentity.** In $C_2$, $c\ne1$.

Source: derived here. -/
lemma generator_ne_one : generator ≠ 1 := by decide

/-- **The generator acts by a right-linear involution.** The identity of
$C_2$ acts by $1$ on $R$, and $c$ acts by $r_U:X\mapsto XU$.

Source: derived here. -/
def actionLinear (g : C2) : R →ₗ[R] R :=
  if g = 1 then LinearMap.id else rightMul U

/-- **The original action is a representation over the noncommutative ring.**
The two linear maps define $\rho:C_2\to\operatorname{End}_R(R)$ because
$U^2=1$ and $C_2$ has its original two-element multiplication.

Source: derived here. -/
def actionRepresentation : Representation R C2 R where
  toFun := actionLinear
  map_one' := by simp [actionLinear]
  map_mul' g h := by
    apply LinearMap.ext
    intro X
    have hm : ∀ g h : C2, ∀ X : R,
        actionLinear (g * h) X = actionLinear g (actionLinear h X) := by decide
    exact hm g h X

/-- **Every group element fixes the nonzero nilpotent matrix.** For
$g\in C_2$, $\rho(g)T=T$, since $TU=T$.

Source: derived here. -/
lemma actionLinear_T (g : C2) : actionLinear g T = T := by
  by_cases h : g = 1
  · simp [actionLinear, h]
  · simp only [actionLinear, if_neg h]
    exact U_T_and_T_U.2

/-- **The two generators act on their own coefficient coordinates.** For
$g=(g_1,g_2)\in C_2\times C_2$, set
$\rho(g)(X,Y)=(\rho(g_1)X,\rho(g_2)Y)$ as an $R$-linear map.

Source: derived here. -/
def pairActionLinear (g : C2 × C2) : (R × R) →ₗ[R] (R × R) where
  toFun z := (actionLinear g.1 z.1, actionLinear g.2 z.2)
  map_add' z w := Prod.ext ((actionLinear g.1).map_add z.1 w.1)
    ((actionLinear g.2).map_add z.2 w.2)
  map_smul' r z := Prod.ext ((actionLinear g.1).map_smul r z.1)
    ((actionLinear g.2).map_smul r z.2)

/-- **The two-coordinate action is the original group representation.**
The independent $C_2$-actions give a representation of $C_2\times C_2$
on the original left $R$-module $R\times R$.

Source: derived here. -/
def pairRepresentation : Representation R (C2 × C2) (R × R) where
  toFun := pairActionLinear
  map_one' := by
    apply LinearMap.ext
    intro z
    apply Prod.ext <;> simp [pairActionLinear, actionLinear]
  map_mul' g h := by
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · exact congrArg (fun f : R →ₗ[R] R => f z.1)
        (actionRepresentation.map_mul g.1 h.1)
    · exact congrArg (fun f : R →ₗ[R] R => f z.2)
        (actionRepresentation.map_mul g.2 h.2)

/-- **The coefficient object has the original pair action.** The object
$A\in\operatorname{Rep}_R(C_2\times C_2)$ has carrier $R\times R$.

Source: derived here. -/
def A : Rep R (C2 × C2) := Rep.of pairRepresentation

/-- **The first factor is the original normal subgroup.** Set
$N=\ker(C_2\times C_2\xrightarrow{\mathrm{pr}_2}C_2)$.

Source: derived here. -/
def N : Subgroup (C2 × C2) := (MonoidHom.snd C2 C2).ker

/-- **The kernel subgroup is normal.** The original subgroup $N$ admits
the quotient group $(C_2\times C_2)/N$.

Source: derived here. -/
instance N_normal : N.Normal := inferInstanceAs (MonoidHom.snd C2 C2).ker.Normal

/-- **The actual normal-fixed vector is nilpotent-one.** The vector
$(T,1)$ lies in the Ring functor's original kernel-intersection submodule $A^N$.

Source: derived here. -/
def fixedVector : (normalInvariantsRingFunctor R N).obj A :=
  ⟨(T, 1), by
    apply (mem_invariantsRing _ _).2
    intro n
    have hn : n.val.2 = 1 := n.property
    change (actionLinear n.val.1 T, actionLinear n.val.2 1) = (T, 1)
    apply Prod.ext
    · exact actionLinear_T _
    · simp [hn, actionLinear]⟩

/-- **The actual normal-fixed submodule is proper.** The original vector
$(P,1)$ is not fixed by $N$, since its first-coordinate transvection has
$PU\ne P$ while $P\notin\ker(r_T)$.

Source: derived here. -/
lemma normal_fixed_submodule_proper :
    (P, (1 : R)) ∉ invariantsRing (A.ρ.comp N.subtype) := by
  intro h
  have hh := (mem_invariantsRing _ _).1 h
    ⟨(generator, (1 : C2)), by rfl⟩
  have hx : rightMul U P = P := by
    have hp := congrArg Prod.fst hh
    simpa [A, pairRepresentation, pairActionLinear, actionLinear, generator_ne_one] using hp
  exact fixed_submodule_nonzero_and_proper.2.2 ((mem_E_iff_fixed P).2 hx)

/-- **The original quotient generator acts nontrivially on the second coordinate.**
The class $q(1,c)$ sends the actual normal-fixed vector $(T,1)$ to $(T,U)$.

Source: derived here. -/
lemma quotient_generator_value :
    (((normalInvariantsRingFunctor R N).obj A).ρ
      (((1 : C2), generator) : (C2 × C2) ⧸ N) fixedVector).val = (T, U) := by
  rw [normalInvariantsRingFunctor_action_val]
  change (actionLinear 1 T, actionLinear generator 1) = (T, U)
  simp [actionLinear, generator_ne_one, rightMul]

/-- **The actual quotient action is nonidentity.** The class $q(1,c)$
does not fix $(T,1)$, because $U\ne1$ in the original matrix ring.

Source: derived here. -/
lemma quotient_generator_ne_identity :
    ((normalInvariantsRingFunctor R N).obj A).ρ
      (((1 : C2), generator) : (C2 × C2) ⧸ N) fixedVector ≠ fixedVector := by
  intro h
  have hh := congrArg (fun x => x.val.2) h
  rw [quotient_generator_value] at hh
  change U = 1 at hh
  have hu : U ≠ 1 := by decide
  exact hu hh

/-- **The coefficient operator commutes with every group element.** For
$\beta=r_T$ and $g\in C_2$, $\beta\rho(g)=\rho(g)\beta$.

Source: derived here. -/
lemma coefficient_commutes_action (g : C2) :
    (rightMul T).comp (actionLinear g) = (actionLinear g).comp (rightMul T) := by
  by_cases h : g = 1
  · simp [actionLinear, h]
  · simpa only [actionLinear, if_neg h] using coefficient_involution_square.symm

/-- **The original coefficient map is right multiplication on both coordinates.**
The linear map $\beta(X,Y)=(XT,YT)$ is $G$-equivariant, using the original
matrix multiplication and group action.

Source: derived here. -/
def coefficient : A ⟶ A := Rep.ofHom ⟨{
    toFun := fun z => (rightMul T z.1, rightMul T z.2)
    map_add' := fun z w => Prod.ext ((rightMul T).map_add z.1 w.1)
      ((rightMul T).map_add z.2 w.2)
    map_smul' := fun r z => Prod.ext ((rightMul T).map_smul r z.1)
      ((rightMul T).map_smul r z.2) }, fun g => by
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · exact congrArg (fun f : R →ₗ[R] R => f z.1) (coefficient_commutes_action g.1)
    · exact congrArg (fun f : R →ₗ[R] R => f z.2) (coefficient_commutes_action g.2)⟩

/-- **The normal-invariant coefficient map has the actual zero-nilpotent value.**
On the same submodule, $\beta^N(T,1)=(0,T)$.

Source: derived here. -/
lemma coefficient_fixed_value :
    (((normalInvariantsRingFunctor R N).map coefficient).hom fixedVector).val = (0, T) := by
  rw [normalInvariantsRingFunctor_map_val]
  change (T * T, 1 * T) = (0, T)
  exact Prod.ext T_square_zero_and_nonzero.1 (one_mul T)

/-- **The normal-invariant coefficient map is nonidentity.** It changes
the first coordinate of $(T,1)$ from the genuine nonzero $T$ to $0$.

Source: derived here. -/
lemma coefficient_fixed_ne_identity :
    (normalInvariantsRingFunctor R N).map coefficient ≠
      𝟙 ((normalInvariantsRingFunctor R N).obj A) := by
  intro h
  have hh := congrArg (fun f => (f.hom fixedVector).val.1) h
  rw [coefficient_fixed_value] at hh
  change (0 : R) = T at hh
  exact T_square_zero_and_nonzero.2 hh.symm

/-- **The two original quotient and coefficient routes commute.** For
$s=q(1,c)$, the actual Ring normal-invariant maps satisfy
$\beta^N(s\cdot(T,1))=s\cdot\beta^N(T,1)$.

Source: derived here. -/
lemma quotient_coefficient_square :
    ((normalInvariantsRingFunctor R N).map coefficient).hom
        (((normalInvariantsRingFunctor R N).obj A).ρ
          (((1 : C2), generator) : (C2 × C2) ⧸ N) fixedVector) =
      ((normalInvariantsRingFunctor R N).obj A).ρ
        (((1 : C2), generator) : (C2 × C2) ⧸ N)
        (((normalInvariantsRingFunctor R N).map coefficient).hom fixedVector) :=
  Rep.hom_comm_apply _ _ _

/-- **Both commuting routes retain the actual zero-nilpotent vector.**
The original coefficient of either route through $s=q(1,c)$ is $(0,T)$,
since $T^2=0$ and $UT=TU=T$.

Source: derived here. -/
lemma quotient_coefficient_square_value :
    (((normalInvariantsRingFunctor R N).map coefficient).hom
      (((normalInvariantsRingFunctor R N).obj A).ρ
        (((1 : C2), generator) : (C2 × C2) ⧸ N) fixedVector)).val = (0, T) := by
  rw [normalInvariantsRingFunctor_map_val, quotient_generator_value]
  change (T * T, U * T) = (0, T)
  exact Prod.ext T_square_zero_and_nonzero.1 U_T_and_T_U.1

end Rep.NoncommMatrixNormalInvariants
