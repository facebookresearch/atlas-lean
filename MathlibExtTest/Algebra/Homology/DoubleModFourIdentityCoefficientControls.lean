/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleOriginalArrowKernelCokernelReadout
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Actual mod-four nonmonic coefficient on an identity-differential double

The actual native double has identity differential on Z/4. Its original
coefficient pair is multiplication by two on both terms. Those maps are
noninjective, yet the native cochain map is a
quasi-isomorphism because both actual kernel and cokernel objects of
the original identity differential are zero. No expected model Iso
or weakened coefficient predicate is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace DoubleModFourIdentityCoefficientControls

/-- **Original mod-four integer-module object.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/4$,
$a=2\cdot1_M$ and $K=\operatorname{double}(1_M)$ in degrees $0,1$.
The actual native map $\phi$ has original coefficient pair $(a,a)$, with the identity input square.
Its native kernel/cokernel maps are on the original zero kernel and cokernel of $1_M$.

Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero.
The actual original object is $M=\mathbb Z/4$ as an integer module.

Source: derived here.
-/
def M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 4)

/-- **Actual original multiplication-by-two coefficient.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/4$,
$a=2\cdot1_M$ and $K=\operatorname{double}(1_M)$ in degrees $0,1$.
The actual native map $\phi$ has original coefficient pair $(a,a)$, with the identity input square.
Its native kernel/cokernel maps are on the original zero kernel and cokernel of $1_M$.

Fix $C,M$ as above. The native coefficient is $a=2\cdot1_M:M\to M$.

Source: derived here.
-/
def a : M ⟶ M := (2 : ℕ) • 𝟙 M

/-- **Actual native identity-differential double.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/4$,
$a=2\cdot1_M$ and $K=\operatorname{double}(1_M)$ in degrees $0,1$.
The actual native map $\phi$ has original coefficient pair $(a,a)$, with the identity input square.
Its native kernel/cokernel maps are on the original zero kernel and cokernel of $1_M$.

Fix $C,M$ as above. The actual native integer double is
$K=[M\xrightarrow{1_M}M]$ in degrees $0,1$.

Source: derived here.
-/
def K := double (𝟙 M) (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)

/-- **Actual nonmonic original coefficient gives a native double cochain map.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/4$,
$a=2\cdot1_M$ and $K=\operatorname{double}(1_M)$ in degrees $0,1$.
The actual native map $\phi$ has original coefficient pair $(a,a)$, with the identity input square.
Its native kernel/cokernel maps are on the original zero kernel and cokernel of $1_M$.

Fix $C,M,K,a$ as above. The original identity square $1_M;a=a;1_M$
defines the actual native cochain map $\phi:K\to K$ with original components $(a,a)$.

Source: derived here.
-/
def φ : K ⟶ K := doubleOriginalArrowMap a a (by simp)

/-- **The actual mod-four coefficient kills the genuine nonzero element two.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/4$,
$a=2\cdot1_M$ and $K=\operatorname{double}(1_M)$ in degrees $0,1$.
The actual native map $\phi$ has original coefficient pair $(a,a)$, with the identity input square.
Its native kernel/cokernel maps are on the original zero kernel and cokernel of $1_M$.

Fix $C,M,a$ as above. The actual coefficient satisfies
$\overline2\ne0$ and $a(\overline2)=0$ in $\mathbb Z/4$.

Source: derived here.
-/
theorem a_kills_nonzero_two : (2 : ZMod 4) ≠ 0 ∧ a.hom (2 : ZMod 4) = 0 := by
  constructor
  · norm_num
  · simp only [a, ModuleCat.hom_nsmul, ModuleCat.hom_id, LinearMap.nsmul_apply,
      LinearMap.id_apply]
    norm_num

/-- **The actual original mod-four coefficient is not injective.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/4$,
$a=2\cdot1_M$ and $K=\operatorname{double}(1_M)$ in degrees $0,1$.
The actual native map $\phi$ has original coefficient pair $(a,a)$, with the identity input square.
Its native kernel/cokernel maps are on the original zero kernel and cokernel of $1_M$.

Fix $C,M,a$ as above. The nonzero original element $\overline2$ and its killed image
show that $a$ is not injective as a function on the actual module.

Source: derived here.
-/
theorem a_not_injective : ¬ Function.Injective a.hom := by
  intro ha
  have h : a.hom (2 : ZMod 4) = a.hom 0 := by
    rw [a_kills_nonzero_two.2, map_zero]
  exact a_kills_nonzero_two.1 (ha h)

/-- **The actual native original source reader is the noninjective coefficient.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/4$,
$a=2\cdot1_M$ and $K=\operatorname{double}(1_M)$ in degrees $0,1$.
The actual native map $\phi$ has original coefficient pair $(a,a)$, with the identity input square.
Its native kernel/cokernel maps are on the original zero kernel and cokernel of $1_M$.

Fix $C,M,K,a,\phi$ as above. The actual native reader satisfies $p_\phi=a$,
so it is not injective on the original mod-four object.

Source: derived here.
-/
theorem φ_read_zero_noninjective : doubleReadZero φ = a ∧
    ¬ Function.Injective (doubleReadZero φ).hom := by
  rw [φ, doubleOriginalArrowMap_read_zero]
  exact ⟨rfl, a_not_injective⟩

/-- **The actual native original target reader is the noninjective coefficient.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/4$,
$a=2\cdot1_M$ and $K=\operatorname{double}(1_M)$ in degrees $0,1$.
The actual native map $\phi$ has original coefficient pair $(a,a)$, with the identity input square.
Its native kernel/cokernel maps are on the original zero kernel and cokernel of $1_M$.

Fix $C,M,K,a,\phi$ as above. The actual native reader satisfies $q_\phi=a$,
so it is not injective on the original mod-four object.

Source: derived here.
-/
theorem φ_read_one_noninjective : doubleReadOne φ = a ∧
    ¬ Function.Injective (doubleReadOne φ).hom := by
  rw [φ, doubleOriginalArrowMap_read_one]
  exact ⟨rfl, a_not_injective⟩

/-- **The actual nonmonic original mod-four coefficient map is a native quasi-isomorphism.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/4$,
$a=2\cdot1_M$ and $K=\operatorname{double}(1_M)$ in degrees $0,1$.
The actual native map $\phi$ has original coefficient pair $(a,a)$, with the identity input square.
Its native kernel/cokernel maps are on the original zero kernel and cokernel of $1_M$.

Fix $C,M,K,a,\phi$ as above. The native kernel and cokernel of the identity differential
are zero, so both original reader maps are Isos and the constructed native cochain map
$\phi$ is a quasi-isomorphism. Its original coefficient remains noninjective.

Source: derived here.
-/
theorem φ_quasiIso : QuasiIso φ := by
  rw [φ, doubleOriginalArrowMap_quasiIso_iff]
  constructor
  · exact (isZero_kernel_of_mono (𝟙 M)).isIso (isZero_kernel_of_mono (𝟙 M)) _
  · exact (isZero_cokernel_of_epi (𝟙 M)).isIso (isZero_cokernel_of_epi (𝟙 M)) _

end DoubleModFourIdentityCoefficientControls
