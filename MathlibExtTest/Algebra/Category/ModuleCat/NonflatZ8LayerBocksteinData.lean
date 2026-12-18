/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomLayerBoundaryBounds
public import MathlibExt.CategoryTheory.Preadditive.EndHomLayerLongExactCoordinates
public import MathlibExt.CategoryTheory.Preadditive.EndHomLayerCyclicBoundary
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Actual nonflat ℤ/8 Hom data for graded-layer Bockstein boundaries

The target module is the genuinely nonflat integer module ℤ/8, while the
source Hom probe object is the regular integer module. The primary End value
is actual scalar two. Its native cube is zero, and its Hom operator doubles
every original regular Hom probe.

The explicit probes at one, two and four provide the actual range, kernel,
and quotient representatives for the two nonzero graded-layer connecting
maps. All helpers retain actual native End powers and original module maps.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExt.EndHom MathlibExt.EndHomLayerBockstein

namespace MathlibExtTest.NonflatZ8LayerBocksteinData

/-- **The original nonflat coefficient module.**
The group is \(A=\mathbb Z/8\), with its native integer module structure.

Source: derived here. -/
abbrev A := ZMod 8

/-- **The original regular integer Hom source.**
The source object is \(U=\mathbb Z\) in carrier universe zero.

Source: derived here. -/
abbrev U : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- **The actual coefficient target object.**
The target object is \(V=A\) as an integer module, retaining the original carrier.

Source: derived here. -/
abbrev V : ModuleCat.{0} ℤ := ModuleCat.of ℤ A

/-- **The original coefficient module is genuinely nonflat over the integers.**
One has \(\neg\operatorname{Flat}_{\mathbb Z}(A)\).

**Context.** The original nonzero element one is killed by the nonzero
integer eight. Native flat-to-torsion-free transport contradicts that equation.

Source: derived here. -/
theorem coefficient_not_flat : ¬ Module.Flat ℤ A := by
  intro h
  letI : Module.Flat ℤ A := h
  have hk : (8 : ℤ) • (1 : A) = 0 := by decide
  rcases smul_eq_zero.mp hk with h8 | h1
  · norm_num at h8
  · exact one_ne_zero h1

/-- **The original primary native End value.**
The element is \(p=\operatorname{End.of}(2\,1_V)\), with the native End multiplication order.

Source: derived here. -/
def primary : End V := End.of ((2 : ℤ) • 𝟙 V)

/-- **The actual primary End cube is zero.**
The original map satisfies \(p^3=0\), by multiplication by eight in \(\mathbb Z/8\).

**Context.** Native End powers retain the original target map; each
actual coefficient value verifies the finite arithmetic, not an expected nilpotent outcome.

Source: derived here. -/
theorem primary_cube_zero : primary ^ 3 = 0 := by
  apply End.ext
  change ((2 : ℤ) • 𝟙 V) ≫ (((2 : ℤ) • 𝟙 V) ≫ ((2 : ℤ) • 𝟙 V)) = 0
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : ℤ) • ((2 : ℤ) • ((2 : ℤ) • x)) = 0
  fin_cases x <;> decide

/-- **The actual primary Hom operator is original doubling.**
For every \(f:U\to V\), one has \(P_p(f)=2f\).

**Context.** Native integer-linear postcomposition retains the
original coefficient End map and canonical Hom-group scalar action.

Source: derived here. -/
theorem post_primary (f : U ⟶ V) : postOperator U primary f = (2 : ℤ) • f := by
  change f ≫ ((2 : ℤ) • 𝟙 V) = (2 : ℤ) • f
  rw [CategoryTheory.Linear.comp_smul, Category.comp_id]

/-- **The original primary-square Hom operator is two successive original doublings.**
The relation is \(P_{p^2}(f)=P_p(P_p(f))\).

**Context.** Native End multiplication and actual integer-linear map
composition supply this equation without an expected operator comparison.

Source: derived here. -/
theorem post_primary_square (f : U ⟶ V) :
    postOperator U (primary ^ 2) f = postOperator U primary (postOperator U primary f) := by
  rw [pow_two, postOperator_mul] <;> rfl

/-- **An actual original regular Hom probe.**
For \(a\in A\), the map \(h_a:U\to V\) sends \(r\) to \(ra\)
using the native span-singleton linear map.

Source: derived here. -/
def probe (a : A) : U ⟶ V := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A a)

/-- **The original regular probe retains its value at one.**
One has \(h_a(1)=a\), with the original integer module maps.

Source: derived here. -/
@[simp] theorem probe_one (a : A) : probe a (1 : ℤ) = a :=
  LinearMap.toSpanSingleton_apply_one ℤ A a

/-- **A nonzero original coefficient gives a nonzero regular Hom probe.**
If \(a\ne0\), then \(h_a\ne0\), witnessed by the original integer one.

Source: derived here. -/
theorem probe_nonzero (a : A) (ha : a ≠ 0) : probe a ≠ 0 := by
  intro h
  have hi := congrArg (fun f : U ⟶ V => f (1 : ℤ)) h
  exact ha (by simpa only [probe_one] using hi)

/-- **The actual probe family preserves original integer coefficients.**
For \(z\in\mathbb Z\), one has \(z h_a=h_{za}\).

**Context.** Native integer module scalar commutation gives the
actual linear-map equality; no scalar-linear functor is introduced.

Source: derived here. -/
theorem probe_zsmul (a : A) (z : ℤ) : z • probe a = probe (z • a) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change z • (r • a) = r • (z • a)
  exact smul_comm z r a

/-- **The original one, two and four probes retain the actual primary arithmetic.**
The equations are \(P_p(h_1)=h_2\), \(P_p(h_2)=h_4\), and \(P_p(h_4)=0\).

**Context.** All values are original integer module maps into \(\mathbb Z/8\);
the finite coefficient arithmetic is calculated rather than assumed.

Source: derived here. -/
theorem primary_probe_values :
    postOperator U primary (probe 1) = probe 2 ∧
      postOperator U primary (probe 2) = probe 4 ∧ postOperator U primary (probe 4) = 0 := by
  constructor
  · rw [post_primary, probe_zsmul] <;>
      exact congrArg probe (by decide : (2 : ℤ) • (1 : A) = 2)
  constructor
  · rw [post_primary, probe_zsmul] <;>
      exact congrArg probe (by decide : (2 : ℤ) • (2 : A) = 4)
  · rw [post_primary, probe_zsmul, show (2 : ℤ) • (4 : A) = 0 by decide]
    all_goals
      apply ModuleCat.hom_ext
      exact LinearMap.toSpanSingleton_zero ℤ A

/-- **The original four probe is nonzero.**
One has \(h_4\ne0\), with the actual coefficient four in \(\mathbb Z/8\).

Source: derived here. -/
theorem probe_four_nonzero : probe (4 : A) ≠ 0 := probe_nonzero 4 (by decide)

/-- **Actual scalar two is zero on every original left graded kernel layer.**
For \(L_n=K_{n+1}/K_n\), the original left scalar endomorphism sends
every \(a\in L_n\) to zero.

**Context.** The layer sequence is short exact, its original range
advance is doubling, and its first map is injective. The actual sequence
composite therefore proves this annihilation without a desired-zero premise.

Source: derived here. -/
theorem leftScalarTwo_zero (n : ℕ) (a : (kernelLayerRangeSequence U primary n).X₁) :
    (layerScalarEndomorphism U primary n (2 : ℤ)).τ₁ a = 0 := by
  let S := kernelLayerRangeSequence U primary n
  have hinj : Function.Injective S.f :=
    (kernelLayerRangeSequence_shortExact (X := U) primary n).moduleCat_injective_f
  change (2 : ℤ) • a = 0
  apply hinj
  rw [S.f.hom.map_smul, S.f.hom.map_zero]
  apply Subtype.ext
  have hz := congrArg (fun f : S.X₁ ⟶ S.X₃ => f a) S.zero
  change S.g (S.f a) = 0 at hz
  have hv := congrArg Subtype.val hz
  change postOperator U primary (S.f a : U ⟶ V) = 0 at hv
  exact (post_primary (S.f a : U ⟶ V)).symm.trans hv

/-- **A nonzero left-layer value has a nonzero actual scalar-two quotient class.**
For \(a\ne0\), its class in the original left scalar-range quotient is nonzero.

**Context.** Every actual left scalar-two value is already proved zero,
so a hypothetical quotient-zero witness would force the original value to vanish.

Source: derived here. -/
theorem leftScalarTwo_quotient_nonzero (n : ℕ)
    (a : (kernelLayerRangeSequence U primary n).X₁) (ha : a ≠ 0) :
    (Submodule.Quotient.mk a : (kernelLayerRangeSequence U primary n).X₁ ⧸
      (layerScalarEndomorphism U primary n (2 : ℤ)).τ₁.hom.range) ≠ 0 := by
  intro h
  rcases Submodule.Quotient.mk_eq_zero.mp h with ⟨b, hb⟩
  exact ha (hb.symm.trans (leftScalarTwo_zero n b))

end MathlibExtTest.NonflatZ8LayerBocksteinData
