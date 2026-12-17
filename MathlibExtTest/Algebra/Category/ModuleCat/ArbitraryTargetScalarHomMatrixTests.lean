/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.AdjunctionHomComposition
public import MathlibExtTest.Algebra.Category.ModuleCat.ScalarExtensionPolynomialMatrixChainTests

/-!
**Signed positive Hom classes with a genuine two-term target under nonexact extension.**

Let $R=M_2(\mathbb Z[X])$, $S=M_2((\mathbb Z/4)[X])$ and let $f:R\to S$
reduce coefficients modulo four. Use the original scalar adjunction $E_f\dashv U_f$
and right $S$-coefficient $N=M_2(\mathbb Z/4)$ by evaluation at zero.

The source complex $K$ has the right regular module in degrees $-1,0$,
with differential $\lambda_2$. The target $L$ has $N$ in degrees $0,1$,
with differential $2\operatorname{id}_N$. It is an actual two-term target,
rather than a single-object complex. A degree-one Hom cochain has the
same regular-Hom coefficient in the positions $(-1,0)$ and $(0,1)$.
Its signed differential is the sum of two copies of twice that coefficient,
which vanishes in characteristic four.

The source and target adjoint cochains are built from the original coefficient
and its inverse Hom adjunction before passing to their native cohomology classes.
No mapped augmentation quasi-isomorphism or derived Ext identification is asserted
for the nonregular target scalar $2\in S$.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex.HomComplex MulOpposite

namespace ModuleCat.RegularElement.ArbitraryTargetScalarHomMatrix

open ScalarExtensionPolynomialMatrixChain

/-- **Right scalar extension along the polynomial matrix coefficient reduction.**

Let $R=M_2(\mathbb Z[X])$, $S=M_2((\mathbb Z/4)[X])$ and let $f:R\to S$
reduce coefficients modulo four. Put $E_f(M)=M\otimes_R S$ with its right $S$-module structure.

Source: derived here.
-/
abbrev F := principalScalarExtension.{0, 0, 0} R S f
/-- **Restriction of right modules along the polynomial matrix coefficient reduction.**

For $R=M_2(\mathbb Z[X])$, $S=M_2((\mathbb Z/4)[X])$ and coefficient reduction
$f:R\to S$, let $U_f(N)$ be the same additive right $S$-module
with right $R$-action $n\cdot r=n f(r)$.

Source: derived here.
-/
abbrev G := ModuleCat.restrictScalars f.op
/-- **Scalar extension is left adjoint to right-module restriction.**

For the coefficient reduction $f:M_2(\mathbb Z[X])\to M_2((\mathbb Z/4)[X])$,
the published scalar adjunction is $E_f\dashv U_f$. Its unit is $m\mapsto m\otimes1_S$
and its counit is $n\otimes s\mapsto ns$ for a right $S$-module $N$.

Source: derived here.
-/
abbrev adj := principalScalarExtensionRestrictionAdjunction.{0, 0, 0} R S f

private def sourceObjects (p : ℤ) : ModuleCat.{0} Rᵐᵒᵖ :=
  if p = -1 ∨ p = 0 then rightRegular.{0, 0} R else 0

private def sourceDifferential (p : ℤ) : sourceObjects p ⟶ sourceObjects (p + 1) :=
  if hp : p = -1 then
    eqToHom (by simp [sourceObjects, hp]) ≫ leftMultiplication.{0, 0} R (2 : R) ≫
      eqToHom (by simp [sourceObjects, hp])
  else 0

private theorem sourceDifferential_square (p : ℤ) :
    sourceDifferential p ≫ sourceDifferential (p + 1) = 0 := by
  by_cases hp : p = -1
  · have hp' : p + 1 ≠ -1 := by omega
    rw [sourceDifferential, dif_pos hp, sourceDifferential, dif_neg hp', comp_zero]
  · rw [sourceDifferential, dif_neg hp, zero_comp]

/-- **The original two-term right-regular source complex.**

The complex $K$ is the native integer cochain constructor on right-regular
terms in degrees $-1,0$ with differential $\lambda_2$, and zero terms elsewhere.

Source: derived here.
-/
abbrev K : CochainComplex (ModuleCat.{0} Rᵐᵒᵖ) ℤ :=
  CochainComplex.of sourceObjects sourceDifferential sourceDifferential_square

private def targetObjects (q : ℤ) : ModuleCat.{0} Sᵐᵒᵖ :=
  if q = 0 ∨ q = 1 then N else 0

private def targetDifferential (q : ℤ) : targetObjects q ⟶ targetObjects (q + 1) :=
  if hq : q = 0 then
    eqToHom (by simp [targetObjects, hq]) ≫ ((2 : ℤ) • (𝟙 N)) ≫
      eqToHom (by simp [targetObjects, hq])
  else 0

private theorem targetDifferential_square (q : ℤ) :
    targetDifferential q ≫ targetDifferential (q + 1) = 0 := by
  by_cases hq : q = 0
  · have hq' : q + 1 ≠ 0 := by omega
    rw [targetDifferential, dif_pos hq, targetDifferential, dif_neg hq', comp_zero]
  · rw [targetDifferential, dif_neg hq, zero_comp]

/-- **The genuine two-term characteristic-four target complex.**

The complex $L$ is the native integer cochain constructor with $N$ in
degrees $0,1$, differential $2\operatorname{id}_N$, and zero terms elsewhere.

Source: derived here.
-/
abbrev L : CochainComplex (ModuleCat.{0} Sᵐᵒᵖ) ℤ :=
  CochainComplex.of targetObjects targetDifferential targetDifferential_square

private theorem target_support (p q : ℤ) (hp : p = -1 ∨ p = 0) (hpq : p + 1 = q) :
    q = 0 ∨ q = 1 := by omega

/-- **Original right-regular coefficient map.**

For $x\in M=U_fN$, let $\theta_x:R_R\to M$ be the existing
regular-Hom map with ring-unit value $x$.

Source: derived here.
-/
def coefficient (x : M) : rightRegular.{0, 0} R ⟶ M := regularHomFrom R M x

/-- **Inverse Hom-adjoint coefficient map.**

For $x\in U_fN$, define $\sigma_x:E_f(R_R)\to N$ by the inverse
scalar Hom adjunction of $\theta_x$. This coefficient is defined before its Hom class.

Source: derived here.
-/
def adjointCoefficient (x : M) : F.obj (rightRegular.{0, 0} R) ⟶ N :=
  (adj.homEquiv (rightRegular.{0, 0} R) N).symm (coefficient x)

/-- **Independent positive source Hom cochain with two target positions.**

For $x\in M$, the degree-one cochain $z_x:K\to U_f(L)$ uses
$\theta_x$ at $(-1,0)$ and $(0,1)$, and zero coefficients elsewhere.

Source: derived here.
-/
def sourceCochain (x : M) : Cochain K ((G.mapHomologicalComplex (.up ℤ)).obj L) 1 :=
  Cochain.mk (fun p q hpq => if hp : p = -1 ∨ p = 0 then
    eqToHom (by simp [sourceObjects, hp]) ≫ coefficient x ≫
      G.map (eqToHom (by simp [targetObjects, target_support p q hp hpq]))
    else 0)

/-- **Independent positive target Hom cochain on the extended source.**

For $x\in M$, the degree-one cochain $w_x:E_f(K)\to L$ uses
$\sigma_x$ at $(-1,0)$ and $(0,1)$, and zero coefficients elsewhere.
Its coefficients are constructed by the inverse Hom adjunction before any cochain comparison.

Source: derived here.
-/
def targetCochain (x : M) : Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) L 1 :=
  Cochain.mk (fun p q hpq => if hp : p = -1 ∨ p = 0 then
    F.map (eqToHom (by simp [sourceObjects, hp])) ≫ adjointCoefficient x ≫
      eqToHom (by simp [targetObjects, target_support p q hp hpq])
    else 0)

/-- **The original source cochain has the first regular-Hom coefficient.**

The coefficient of $z_x$ at $(-1,0)$ is precisely $\theta_x$.

Source: derived here.
-/
theorem sourceCochain_first (x : M) : (sourceCochain x).v (-1) 0 (by decide) = coefficient x := by
  simp [sourceCochain, sourceObjects, targetObjects]

/-- **The original source cochain has the second regular-Hom coefficient.**

The coefficient of $z_x$ at $(0,1)$ is precisely $\theta_x$.

Source: derived here.
-/
theorem sourceCochain_second (x : M) : (sourceCochain x).v 0 1 (by decide) = coefficient x := by
  simp [sourceCochain, sourceObjects, targetObjects]

/-- **The target cochain has the first inverse-adjoint coefficient.**

The coefficient of $w_x$ at $(-1,0)$ is the independently constructed $\sigma_x$.

Source: derived here.
-/
theorem targetCochain_first (x : M) : (targetCochain x).v (-1) 0 (by decide) = adjointCoefficient x := by
  simp [targetCochain, sourceObjects, targetObjects]

/-- **The target cochain has the second inverse-adjoint coefficient.**

The coefficient of $w_x$ at $(0,1)$ is the independently constructed $\sigma_x$.

Source: derived here.
-/
theorem targetCochain_second (x : M) : (targetCochain x).v 0 1 (by decide) = adjointCoefficient x := by
  simp [targetCochain, sourceObjects, targetObjects]

/-- **The actual Hom cochain adjunction reads both independently constructed positions.**

For every $x\in M$, the coefficientwise adjunction sends the target
cochain $w_x$ to the original source cochain $z_x$. Both coefficients were
defined before comparison, and the target complex has two nonzero terms.

Source: derived here.
-/
theorem targetCochain_read (x : M) :
    adjunctionHomCochainAddEquiv adj K L 1 (targetCochain x) = sourceCochain x := by
  ext p q hpq : 1
  rw [adjunctionHomCochainAddEquiv_v]
  by_cases hp : p = -1 ∨ p = 0
  · rcases hp with hp | hp
    · subst p
      have hq : q = 0 := by omega
      subst q
      rw [targetCochain_first, sourceCochain_first]
      exact (adj.homEquiv (rightRegular.{0, 0} R) N).apply_symm_apply (coefficient x)
    · subst p
      have hq : q = 1 := by omega
      subst q
      rw [targetCochain_second, sourceCochain_second]
      exact (adj.homEquiv (rightRegular.{0, 0} R) N).apply_symm_apply (coefficient x)
  · simp only [sourceCochain, targetCochain, Cochain.mk_v, dif_neg hp, adj.homAddEquiv_zero]

private theorem source_first_d : K.d (-1) 0 = leftMultiplication.{0, 0} R (2 : R) := by
  simp [K, CochainComplex.of.d, sourceDifferential, sourceObjects]

private theorem source_next_d_zero (p : ℤ) (hp : p ≠ -1) : K.d p (p + 1) = 0 := by
  rw [CochainComplex.of_d]
  simp only [sourceDifferential, dif_neg hp]

private theorem target_first_d : L.d 0 1 = (2 : ℤ) • (𝟙 N) := by
  simp [L, CochainComplex.of.d, targetDifferential, targetObjects]

private theorem target_next_d_zero (q : ℤ) (hq : q ≠ 0) : L.d q (q + 1) = 0 := by
  rw [CochainComplex.of_d]
  simp only [targetDifferential, dif_neg hq]

private theorem sourceCochain_v_zero (x : M) (p q : ℤ) (hpq : p + 1 = q)
    (hp : p ≠ -1) (hp' : p ≠ 0) : (sourceCochain x).v p q hpq = 0 := by
  simp only [sourceCochain, Cochain.mk_v, hp, hp', or_self, dif_neg, not_false_eq_true]

private theorem coefficient_two_plus_two (x : M) :
    coefficient x ≫ ((2 : ℤ) • (𝟙 M)) +
      leftMultiplication.{0, 0} R (2 : R) ≫ coefficient x = 0 := by
  apply (regularHomEquiv R M).injective
  change (2 : ℤ) • x + x * e (f (2 : R)) = 0
  have htwo : e (f (2 : R)) = (2 : M) := by simp
  rw [htwo, mul_two]
  ext i j
  change (2 : ℤ) • x i j + (x i j + x i j) = 0
  calc
    _ = (4 : ZMod 4) * x i j := by rw [zsmul_eq_mul]; ring
    _ = 0 := by norm_num

/-- **The original positive source cochain satisfies the signed cycle equation.**

For every $x\in M$, the only possibly nonzero component of
$\delta^{1,2}z_x$ is $(-1,1)$. It equals twice $\theta_x$ plus
$\theta_x\circ\lambda_2$, hence four times its unit value, which vanishes
in $M_2(\mathbb Z/4)$. The degree-two sign is $+1$.

Source: derived here.
-/
theorem sourceCochain_cycle (x : M) : δ 1 2 (sourceCochain x) = 0 := by
  ext p q hpq : 1
  rw [δ_v 1 2 rfl _ p q hpq (q - 1) (p + 1) rfl rfl, Cochain.zero_v]
  by_cases hp : p = -1
  · subst p
    have hq : q = 1 := by omega
    subst q
    rw [sourceCochain_first, sourceCochain_second]
    change coefficient x ≫ G.map (L.d 0 1) +
      (2 : ℤ).negOnePow • (K.d (-1) 0 ≫ coefficient x) = 0
    have hs : (2 : ℤ).negOnePow = 1 := by simpa using Int.negOnePow_two_mul 1
    rw [target_first_d, Functor.map_zsmul, Functor.map_id, hs, one_smul, source_first_d]
    exact coefficient_two_plus_two x
  · by_cases hp' : p = 0
    · subst p
      have hq : q = 2 := by omega
      subst q
      rw [sourceCochain_second]
      change coefficient x ≫ G.map (L.d 1 2) +
        (2 : ℤ).negOnePow • (K.d 0 1 ≫ (sourceCochain x).v 1 2 (by decide)) = 0
      rw [target_next_d_zero 1 (by decide), Functor.map_zero, comp_zero,
        source_next_d_zero 0 (by decide), zero_comp, smul_zero, add_zero]
    · have hz : (sourceCochain x).v p (q - 1) (by omega) = 0 :=
        sourceCochain_v_zero x p (q - 1) (by omega) hp hp'
      rw [hz, source_next_d_zero p hp, zero_comp, zero_comp, smul_zero, add_zero]

/-- **The independently constructed target cochain satisfies the cycle equation.**

The positive target cochain $w_x$ is closed because its actual Hom-adjoint
cochain is $z_x$, whose signed degree-one cycle equation was proved directly.
The coefficientwise adjunction is injective and commutes with the differential.

Source: derived here.
-/
theorem targetCochain_cycle (x : M) : δ 1 2 (targetCochain x) = 0 := by
  apply (adjunctionHomCochainAddEquiv adj K L 2).injective
  rw [adjunctionHomCochainAddEquiv_δ, targetCochain_read, sourceCochain_cycle, map_zero]

/-- **Actual positive source cocycle.**

For $x\in M$, let $\xi_x$ be the native degree-one cocycle with
underlying cochain $z_x$ and its proved signed cycle equation.

Source: derived here.
-/
def sourceCocycle (x : M) : Cocycle K ((G.mapHomologicalComplex (.up ℤ)).obj L) 1 :=
  Cocycle.mk (sourceCochain x) 2 rfl (sourceCochain_cycle x)

/-- **Actual positive target cocycle on the extended complex.**

For $x\in M$, let $\gamma_x$ be the native degree-one cocycle on
$E_f(K)\to L$ with independently constructed cochain $w_x$ and its proved cycle equation.

Source: derived here.
-/
def targetCocycle (x : M) : Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) L 1 :=
  Cocycle.mk (targetCochain x) 2 rfl (targetCochain_cycle x)

/-- **Actual positive source quotient class.**

The class $[\xi_x]$ is the original native quotient class of the cocycle
$z_x:K\to U_f(L)$ by the actual outgoing Hom differential image.

Source: derived here.
-/
def sourceClass (x : M) : CohomologyClass K ((G.mapHomologicalComplex (.up ℤ)).obj L) 1 :=
  CohomologyClass.mk (sourceCocycle x)

/-- **Actual positive target quotient class.**

The class $[\gamma_x]$ is the native quotient class of the independently
constructed target cocycle $w_x:E_f(K)\to L$ by the outgoing Hom differential image.

Source: derived here.
-/
def targetClass (x : M) : CohomologyClass ((F.mapHomologicalComplex (.up ℤ)).obj K) L 1 :=
  CohomologyClass.mk (targetCocycle x)

/-- **The arbitrary-target class adjunction reads the actual positive classes.**

For every $x\in M$, the native Hom class adjunction maps $[\gamma_x]$
to $[\xi_x]$. Both cocycles and quotient classes were defined before this readout.

Source: derived here.
-/
theorem targetClass_read (x : M) :
    adjunctionHomClassAddEquiv adj K L 1 (targetClass x) = sourceClass x := by
  rw [targetClass, adjunctionHomClassAddEquiv_mk]
  congr 1
  apply Subtype.ext
  exact targetCochain_read x

/-- **Primitive characteristic-four matrix input.**

Let $v=E_{21}$ in the original right coefficient $M=M_2(\mathbb Z/4)$.
Its reduction modulo two has nonzero $(2,1)$ entry.

Source: derived here.
-/
def v : M := Matrix.single 1 0 1

private def reduce₂ : M →+* Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).mapMatrix

private theorem two_matrix_mod_two : (2 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0 := by
  change (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) + 1 = 0
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> norm_num

private theorem reduce₂_two_action_zero (x : M) :
    reduce₂ (coefficientRightAction R (2 : R) M x) = 0 := by
  change reduce₂ (x * e (f (2 : R))) = 0
  have htwo : e (f (2 : R)) = (2 : M) := by simp
  rw [htwo, map_mul, map_ofNat, two_matrix_mod_two, mul_zero]

/-- **Primitive matrix input remains nonzero modulo two.**

The reduction of $v=E_{21}$ in $M_2(\mathbb Z/2)$ has $(2,1)$ entry $1$,
so it is nonzero. This is the input detector used against actual boundary values.

Source: derived here.
-/
theorem v_mod_two_ne_zero : reduce₂ v ≠ 0 := by
  intro h
  have he := congrArg (fun Z : Matrix (Fin 2) (Fin 2) (ZMod 2) => Z 1 0) h
  simpa [reduce₂, v] using he

/-- **The positive source class is nonzero in the genuine Hom quotient.**

For $v=E_{21}$, a boundary representative of the class $[\xi_v]$ would
have leading coefficient $-\theta_y\circ\lambda_2$ for some $y\in M$.
Its ring-unit value reduces to zero modulo two, whereas $v$ does not.
Thus the actual degree-one class in the two-term target is nonzero.

Source: derived here.
-/
theorem sourceClass_v_ne_zero : sourceClass v ≠ 0 := by
  intro h
  have hz : sourceCocycle v ∈ coboundaries K ((G.mapHomologicalComplex (.up ℤ)).obj L) 1 :=
    (CohomologyClass.mk_eq_zero_iff (sourceCocycle v)).1 h
  obtain ⟨β, hβ⟩ := (mem_coboundaries_iff (sourceCocycle v) 0 (by decide)).1 hz
  have hc := congrArg (fun z : Cochain K ((G.mapHomologicalComplex (.up ℤ)).obj L) 1 =>
    z.v (-1) 0 (by decide)) hβ
  change (δ 0 1 β).v (-1) 0 (by decide) = (sourceCochain v).v (-1) 0 (by decide) at hc
  rw [δ_v 0 1 rfl _ (-1) 0 (by decide) (-1) 0 rfl rfl, sourceCochain_first] at hc
  change β.v (-1) (-1) (by decide) ≫ G.map (L.d (-1) 0) +
    (1 : ℤ).negOnePow • (K.d (-1) 0 ≫ β.v 0 0 (by decide)) = coefficient v at hc
  rw [target_next_d_zero (-1) (by decide), Functor.map_zero, comp_zero, zero_add,
    source_first_d, Int.negOnePow_one] at hc
  have hn : -(leftMultiplication.{0, 0} R (2 : R) ≫ β.v 0 0 (by decide)) = coefficient v := by
    simpa [Units.smul_def] using hc
  have he := congrArg (regularHomEquiv R M) hn
  have hv : regularHomEquiv R M (coefficient v) = v := (regularHomEquiv R M).apply_symm_apply v
  rw [map_neg, regularHomEquiv_leftMultiplication, hv] at he
  have hm := congrArg reduce₂ he
  rw [map_neg, reduce₂_two_action_zero, neg_zero] at hm
  exact v_mod_two_ne_zero hm.symm

/-- **The positive target class is nonzero under the arbitrary-target adjunction.**

The independently constructed target class $[\gamma_v]$ has actual
Hom-adjoint class $[\xi_v]\ne0$, with $v=E_{21}$. This comparison is on
the genuine Hom class quotients for the two-term target and assumes no exactness.

Source: derived here.
-/
theorem targetClass_v_ne_zero : targetClass v ≠ 0 := by
  intro h
  have he := targetClass_read v
  rw [h, map_zero] at he
  exact sourceClass_v_ne_zero he.symm

/-- **The target scalar is a nonzero zero divisor.**

In $S=M_2((\mathbb Z/4)[X])$, the scalar $f(2)=2I$ is nonzero:
its constant coefficient in the $(1,1)$ entry is $2\ne0$ modulo four.

Source: derived here.
-/
theorem extended_two_ne_zero : f (2 : R) ≠ 0 := by
  have htwo : f (2 : R) = (2 : S) := by simp
  rw [htwo]
  intro h
  have he := congrArg (fun A : S => (A 0 0).coeff 0) h
  change (2 : ZMod 4) = 0 at he
  norm_num at he

/-- **The nonzero target scalar has square zero.**

The scalar $f(2)=2I$ satisfies $f(2)^2=4I=0$ in the characteristic-four
polynomial matrix ring $S$.

Source: derived here.
-/
theorem extended_two_square_zero : f (2 : R) * f (2 : R) = 0 := by
  have htwo : f (2 : R) = (2 : S) := by simp
  rw [htwo]
  calc
    (2 : S) * 2 = (4 : S) := by norm_num
    _ = 0 := CharP.cast_eq_zero S 4

/-- **The canonical regular-target hypothesis genuinely fails.**

Left multiplication by $f(2)=2I$ sends the nonzero input $2I$ to zero,
so $f(2)$ is not left regular. The raw Hom adjunction and the constructed
positive classes remain valid, without asserting the regular-target Ext identification.

Source: derived here.
-/
theorem extended_two_not_leftRegular : ¬ IsLeftRegular (f (2 : R)) := by
  intro h
  have he : f (2 : R) * f (2 : R) = f (2 : R) * 0 :=
    extended_two_square_zero.trans (mul_zero _).symm
  exact extended_two_ne_zero (h he)

/-- **The zero matrix gives the zero positive source cochain.**

For $x=0$, the regular-Hom coefficient is zero, so both nonzero-support
positions of the original positive source cochain are zero.

Source: derived here.
-/
theorem sourceCochain_zero : sourceCochain 0 = 0 := by
  have hc : coefficient (0 : M) = 0 := (regularHomEquiv R M).symm.map_zero
  ext p q hpq
  by_cases hp : p = -1 ∨ p = 0 <;>
    simp only [sourceCochain, Cochain.mk_v, Cochain.zero_v, hp, dif_pos, dif_neg, hc,
      comp_zero, zero_comp]

/-- **The zero matrix gives the zero actual positive source class.**

The cocycle with input zero has underlying zero source cochain, hence its
original native Hom quotient class is zero.

Source: derived here.
-/
theorem sourceClass_zero : sourceClass 0 = 0 := by
  have hz : sourceCocycle 0 = 0 := by
    apply Subtype.ext
    exact sourceCochain_zero
  rw [sourceClass, hz, CohomologyClass.mk_zero]

/-- **The zero matrix gives the zero actual positive target class.**

The independently constructed target class with input zero has zero actual
Hom-adjoint class. The constructed class bijection reflects its vanishing.

Source: derived here.
-/
theorem targetClass_zero : targetClass 0 = 0 := by
  apply (adjunctionHomClassAddEquiv adj K L 1).injective
  rw [targetClass_read, sourceClass_zero, map_zero]

end ModuleCat.RegularElement.ArbitraryTargetScalarHomMatrix
