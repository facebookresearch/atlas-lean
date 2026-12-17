/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.ModuleDirectSumShiftNaturality
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Original semilinear coefficient rows for direct-sum shift towers

Let $R,S,T$ be rings and let $\sigma:R\to S$ and $\rho:S\to T$
be ring homomorphisms. A semilinear coefficient map $f:M\to N$ acts
on every finitely supported coefficient in $\mathbb N\to_0M$.
It retains the original index and commutes with the actual direct-sum shift.

Restriction of scalars identifies this map with a native $R$-linear
morphism. The identification is Mathlib's actual semilinear-map
additive equivalence, and the $R$-action on the target is the native
restricted action $r\cdot n=\sigma(r)n$.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uS uT v w z

namespace CochainComplex.NegativeCyclic

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S] {T : Type uT} [Ring T]
variable (σ : R →+* S) (ρ : S →+* T)
variable {M : Type v} [AddCommGroup M] [Module R M]
  {N : Type w} [AddCommGroup N] [Module S N]
  {P : Type z} [AddCommGroup P] [Module T P]

local instance : RingHomCompTriple σ ρ (ρ.comp σ) := ⟨rfl⟩

/-- **Actual original semilinear direct-sum coefficient map.**

The map $f_*:\bigoplus_iM\to\bigoplus_iN$ applies the original
$\sigma$-semilinear map $f$ to each coefficient, retaining finite support
and every original index.

Source: derived here. -/
def semilinearShiftRows (f : M →ₛₗ[σ] N) : (ℕ →₀ M) →ₛₗ[σ] (ℕ →₀ N) :=
  Finsupp.mapRange.linearMap f

/-- **Original row-coordinate readout of the semilinear coefficient map.**

For every original coefficient index $i$, the row map satisfies
$(f_*x)_i=f(x_i)$. This is the underlying native map-range formula.

Source: derived here. -/
@[simp]
theorem semilinearShiftRows_apply (f : M →ₛₗ[σ] N) (x : ℕ →₀ M) (i : ℕ) :
    semilinearShiftRows σ f x i = f (x i) := rfl

/-- **Original semilinear coefficient map preserves basis vectors.**

The actual row map sends $me_i$ to $f(m)e_i$, with the same original
index and the original semilinear coefficient value.

Source: derived here. -/
@[simp]
theorem semilinearShiftRows_single (f : M →ₛₗ[σ] N) (i : ℕ) (m : M) :
    semilinearShiftRows σ f (Finsupp.single i m) = Finsupp.single i (f m) := by
  simp [semilinearShiftRows]

/-- **Actual semilinear row map commutes with the original shift.**

Applying $f_*$ after the original $R$-module shift is the same as
applying the original $S$-module shift after $f_*$. The equation retains
the original coefficient indices and uses no invertibility of the shift.

Source: derived here. -/
theorem semilinearShiftRows_shift (f : M →ₛₗ[σ] N) (x : ℕ →₀ M) :
    semilinearShiftRows σ f (moduleDirectSumShift R M x) =
      moduleDirectSumShift S N (semilinearShiftRows σ f x) := by
  ext i
  cases i with
  | zero => simp
  | succ i => simp

/-- **Identity law for the original semilinear row map.**

For the identity ring homomorphism and identity coefficient map, the
actual original direct-sum row map is the native identity linear map.

Source: derived here. -/
theorem semilinearShiftRows_id :
    semilinearShiftRows (RingHom.id R) (LinearMap.id : M →ₗ[R] M) = LinearMap.id :=
  Finsupp.mapRange.linearMap_id

/-- **Ordered semilinear row composition over the composed ring map.**

For $f:M\to_\sigma N$ and $g:N\to_\rho P$, the original row map
of $g\circ f$ is $g_*\circ f_*$ and is semilinear over
$\rho\circ\sigma$. The canonical ring-composition witness is equality.

Source: derived here. -/
theorem semilinearShiftRows_comp (f : M →ₛₗ[σ] N) (g : N →ₛₗ[ρ] P) :
    semilinearShiftRows (ρ.comp σ) (g.comp f) =
      (semilinearShiftRows ρ g).comp (semilinearShiftRows σ f) :=
  Finsupp.mapRange.linearMap_comp g f

/-- **Native restricted scalar action on the original coefficient module.**

For $n\in N$, the actual native restricted $R$-action is
$r\cdot n=\sigma(r)n$, using the original $S$-module action.

Source: derived here. -/
theorem semilinearShiftRows_restricted_smul (r : R)
    (n : (ModuleCat.restrictScalars σ).obj (ModuleCat.of S N)) :
    r • n = σ r • (show N from n) :=
  ModuleCat.restrictScalars.smul_def σ r n

/-- **Canonical native linear interpretation of a semilinear coefficient map.**

For coefficients in one fixed carrier universe, Mathlib's actual
semilinear-map equivalence gives the native $R$-linear map
$M\to\operatorname{Res}_\sigma N$. No transport isomorphism is supplied.

Source: derived here. -/
def semilinearCoefficientRestriction
    {A : ModuleCat.{v} R} {B : ModuleCat.{v} S} (f : A →ₛₗ[σ] B) :
    A ⟶ (ModuleCat.restrictScalars σ).obj B :=
  ModuleCat.semilinearMapAddEquiv σ A B f

/-- **Original coefficient readout of the native restricted map.**

The native restricted morphism evaluates at $a$ to the original
semilinear value $f(a)$, with the same underlying target coefficient.

Source: derived here. -/
theorem semilinearCoefficientRestriction_apply
    {A : ModuleCat.{v} R} {B : ModuleCat.{v} S} (f : A →ₛₗ[σ] B) (a : A) :
    semilinearCoefficientRestriction σ f a = f a := rfl

end CochainComplex.NegativeCyclic
