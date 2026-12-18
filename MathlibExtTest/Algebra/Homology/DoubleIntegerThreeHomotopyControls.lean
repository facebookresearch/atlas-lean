/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleOriginalIdentityHomotopy
public import MathlibExt.Algebra.Homology.DoubleOriginalHomotopyComponents
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Omega

/-!
# Genuine integer native double homotopy with non-surjective original components

The original integer double has differential multiplication by two.
Perturbing its native identity by the original degree-one-to-zero identity
gives a native homotopy equivalence. Both actual original-object readers
are multiplication by three, hence are non-surjective over the integers.
Its native kernel/cokernel homology maps remain identities.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace DoubleIntegerThreeHomotopyControls

/-- **Original integer-module object for the native two-term complex.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $Z=\mathbb Z$,
$f=2\cdot1_Z$ and $K=\operatorname{double}(f)$ in degrees $0,1$.
The actual perturbation $e$ uses $H=1_Z$ and the native null-homotopic map; its inverse is $1_K$.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero.
The original module object is $Z=\mathbb Z$.

Source: derived here.
-/
def Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- **Original multiplication-by-two differential.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $Z=\mathbb Z$,
$f=2\cdot1_Z$ and $K=\operatorname{double}(f)$ in degrees $0,1$.
The actual perturbation $e$ uses $H=1_Z$ and the native null-homotopic map; its inverse is $1_K$.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,Z$ as above. The actual differential is $d=2\cdot1_Z:Z\to Z$.

Source: derived here.
-/
def twice : Z ⟶ Z := (2 : ℕ) • 𝟙 Z

/-- **Actual native original integer double.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $Z=\mathbb Z$,
$f=2\cdot1_Z$ and $K=\operatorname{double}(f)$ in degrees $0,1$.
The actual perturbation $e$ uses $H=1_Z$ and the native null-homotopic map; its inverse is $1_K$.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,Z,d$ as above. The actual native integer double $K$ has
$Z\xrightarrow{2}Z$ in degrees $0,1$, with native zero terms elsewhere.

Source: derived here.
-/
def K := double twice (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)

/-- **Actual native integer identity-perturbation equivalence.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $Z=\mathbb Z$,
$f=2\cdot1_Z$ and $K=\operatorname{double}(f)$ in degrees $0,1$.
The actual perturbation $e$ uses $H=1_Z$ and the native null-homotopic map; its inverse is $1_K$.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,Z,d,K$ as above and the original map $H=1_Z:Z\to Z$ of degree $1\to0$.
The actual native perturbation $1_K+N(h_H)$ is the forward map of a constructed
homotopy equivalence $e:K\simeq K$ with inverse $1_K$.

Source: derived here.
-/
def e : HomotopyEquiv K K := doubleOriginalIdentityHomotopyEquiv twice (𝟙 Z)

/-- **The actual original source-object reader is multiplication by three.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $Z=\mathbb Z$,
$f=2\cdot1_Z$ and $K=\operatorname{double}(f)$ in degrees $0,1$.
The actual perturbation $e$ uses $H=1_Z$ and the native null-homotopic map; its inverse is $1_K$.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,Z,d,K,H,e$ as above. The original native reader is
$p_{e.\mathrm{hom}}=1_Z+2\cdot1_Z=3\cdot1_Z$, retaining the integer source object.

Source: derived here.
-/
theorem e_read_zero : doubleReadZero e.hom = (3 : ℕ) • 𝟙 Z := by
  rw [e, doubleOriginalIdentityHomotopyEquiv, doubleOriginalPerturbed_read_zero]
  simp only [doubleReadZero, HomologicalComplex.id_f, Category.id_comp,
    Iso.inv_hom_id, twice, Category.comp_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [ModuleCat.hom_add, ModuleCat.hom_nsmul, ModuleCat.hom_id,
    LinearMap.add_apply, LinearMap.nsmul_apply, LinearMap.id_apply]
  omega

/-- **The actual original target-object reader is multiplication by three.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $Z=\mathbb Z$,
$f=2\cdot1_Z$ and $K=\operatorname{double}(f)$ in degrees $0,1$.
The actual perturbation $e$ uses $H=1_Z$ and the native null-homotopic map; its inverse is $1_K$.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,Z,d,K,H,e$ as above. The actual reader
$q_{e.\mathrm{hom}}=1_Z+1_Z;2=3\cdot1_Z$ has the same original integer target object.

Source: derived here.
-/
theorem e_read_one : doubleReadOne e.hom = (3 : ℕ) • 𝟙 Z := by
  rw [e, doubleOriginalIdentityHomotopyEquiv, doubleOriginalPerturbed_read_one]
  simp only [doubleReadOne, HomologicalComplex.id_f, Category.id_comp,
    Iso.inv_hom_id, twice]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [ModuleCat.hom_add, ModuleCat.hom_nsmul, ModuleCat.hom_id,
    LinearMap.add_apply, LinearMap.nsmul_apply, LinearMap.id_apply]
  omega

/-- **Neither original integer component is surjective.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $Z=\mathbb Z$,
$f=2\cdot1_Z$ and $K=\operatorname{double}(f)$ in degrees $0,1$.
The actual perturbation $e$ uses $H=1_Z$ and the native null-homotopic map; its inverse is $1_K$.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,Z,d,K,H,e$ as above. Both original native readers are multiplication by three,
so neither can hit the integer $1$; this is an actual component obstruction.

Source: derived here.
-/
theorem e_readers_not_surjective :
    ¬ Function.Surjective (doubleReadZero e.hom).hom ∧
      ¬ Function.Surjective (doubleReadOne e.hom).hom := by
  rw [e_read_zero, e_read_one]
  have h : ¬ Function.Surjective ((3 : ℕ) • (𝟙 Z : Z ⟶ Z)).hom := by
    intro hs
    obtain ⟨x, hx⟩ := hs (1 : ℤ)
    simp only [ModuleCat.hom_nsmul, ModuleCat.hom_id, LinearMap.nsmul_apply,
      LinearMap.id_apply] at hx
    omega
  exact ⟨h, h⟩

/-- **The actual non-surjective integer component map is a native quasi-isomorphism.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $Z=\mathbb Z$,
$f=2\cdot1_Z$ and $K=\operatorname{double}(f)$ in degrees $0,1$.
The actual perturbation $e$ uses $H=1_Z$ and the native null-homotopic map; its inverse is $1_K$.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,Z,d,K,H,e$ as above. The actual native cochain map $e.\mathrm{hom}$
is a quasi-isomorphism by its constructed finite native homotopy equivalence.

Source: derived here.
-/
theorem e_quasiIso : QuasiIso e.hom := by infer_instance

/-- **The actual native integer perturbation retains both original homology readers.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $Z=\mathbb Z$,
$f=2\cdot1_Z$ and $K=\operatorname{double}(f)$ in degrees $0,1$.
The actual perturbation $e$ uses $H=1_Z$ and the native null-homotopic map; its inverse is $1_K$.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,Z,d,K,H,e$ as above. Its actual native kernel and cokernel maps equal
the corresponding readers of the original cochain identity.

Source: derived here.
-/
theorem e_kernel_cokernel_identity :
    doubleReadKernel e.hom = doubleReadKernel (𝟙 K) ∧
      doubleReadCokernel e.hom = doubleReadCokernel (𝟙 K) :=
  doubleOriginalPerturbedReaders (𝟙 K) (𝟙 Z)

end DoubleIntegerThreeHomotopyControls
