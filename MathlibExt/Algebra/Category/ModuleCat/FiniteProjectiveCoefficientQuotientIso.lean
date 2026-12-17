/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveCoefficientQuotientComposition

/-!
# Actual isomorphism transport of finite-projective coefficient classes

Given actual isomorphisms of coefficient functors at both endpoints,
precomposition by the source inverse and postcomposition by the target hom
give a linear equivalence of the coefficient class modules. Its inverse
uses the two original inverse maps. The quotient comparison is thus earned
from these inputs and native class-map laws, not supplied as a desired
comparison outcome.

The range chart retains the ordered generator formula. Composition of two
transport steps respects the same source-inverse and target-hom order.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR vM uE vE

namespace MathlibExt.FiniteProjectiveCoefficientQuotient

variable {R : Type uR} [Ring R] [Small.{vM} R]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  {F F' F'' G G' G'' : ModuleCat.{vM} R ⥤ E}
  [F.Additive] [F'.Additive] [F''.Additive]
  [G.Additive] [G'.Additive] [G''.Additive]

/-- **Actual endpoint isomorphisms transport coefficient classes.**
For \(s:F\cong F'\), \(t:G\cong G'\), the linear map sends
\([\alpha]\) to \([s^{-1}\gg\alpha\gg t]\).

**Context.** Both maps are the given coefficient isomorphism maps; all
functors are additive over an arbitrary small ring and target is preadditive.

Source: derived here. -/
def transport (s : F ≅ F') (t : G ≅ G') : Class F G →ₗ[ℤ] Class F' G' :=
  (postcomp t.hom).comp (precomp s.inv)

/-- **The transported class retains its ordered representative.**
For \(\alpha:F\Rightarrow G\), the value is
\([ (s^{-1}\gg\alpha)\gg t ]\) in \(Q(F',G')\).

Source: derived here. -/
@[simp] theorem transport_classProjection (s : F ≅ F') (t : G ≅ G') (α : F ⟶ G) :
    transport s t (classProjection F G α) =
      classProjection F' G' ((s.inv ≫ α) ≫ t.hom) := rfl

/-- **The actual inverse endpoint maps give a left inverse on classes.**
For every \(q\in Q(F,G)\), transport by \(s^{-1},t^{-1}\) after
transport by \(s,t\) returns \(q\).

**Context.** The proof uses the given two inverse laws and surjectivity
of the native quotient projection; no quotient isomorphism is an input.

Source: derived here. -/
theorem transport_symm_transport (s : F ≅ F') (t : G ≅ G') (q : Class F G) :
    transport s.symm t.symm (transport s t q) = q := by
  obtain ⟨α, rfl⟩ := (vanishingKernel F G).mkQ_surjective q
  simp only [transport_classProjection, Iso.symm_inv, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The same original inverse maps give a right inverse on classes.**
For every \(q\in Q(F',G')\), transport by the inverse endpoints then
by the endpoints returns \(q\).

**Context.** This is the previous actual inverse equation applied to
the two inverse coefficient isomorphisms, with no new factory.

Source: derived here. -/
theorem transport_transport_symm (s : F ≅ F') (t : G ≅ G') (q : Class F' G') :
    transport s t (transport s.symm t.symm q) = q := by
  simpa only [Iso.symm_symm] using transport_symm_transport s.symm t.symm q

/-- **Actual endpoint transport is an earned linear equivalence.**
The class modules satisfy \(Q(F,G)\cong Q(F',G')\) via
\([\alpha]\mapsto[s^{-1}\alpha t]\).

**Context.** Its two inverse identities have been proved from the
actual coefficient isomorphisms. No expected quotient comparison is assumed.

Source: derived here. -/
def transportEquiv (s : F ≅ F') (t : G ≅ G') : Class F G ≃ₗ[ℤ] Class F' G' :=
  { transport s t with
    invFun := transport s.symm t.symm
    left_inv := transport_symm_transport s t
    right_inv := transport_transport_symm s t }

/-- **The equivalence has the original ordered transport map.**
For \(q\in Q(F,G)\), its value equals \(\operatorname{transport}_{s,t}(q)\).

Source: derived here. -/
@[simp] theorem transportEquiv_apply (s : F ≅ F') (t : G ≅ G') (q : Class F G) :
    transportEquiv s t q = transport s t q := rfl

/-- **Successive endpoint transports compose with their original order.**
For \(s:F\cong F'\), \(s':F'\cong F''\), and similarly \(t,t'\),
transport by their composites equals the second transport after the first.

**Context.** The source inverse reverses the source isomorphism order,
and the target hom retains its target order in the actual representative.

Source: derived here. -/
theorem transport_trans (s : F ≅ F') (s' : F' ≅ F'')
    (t : G ≅ G') (t' : G' ≅ G'') :
    transport (s ≪≫ s') (t ≪≫ t') = (transport s' t').comp (transport s t) := by
  apply linearMap_ext
  intro α
  simp only [LinearMap.comp_apply, transport_classProjection, Iso.trans_inv,
    Iso.trans_hom, Category.assoc]

/-- **The actual generator range chart retains endpoint transport.**
On the class of \(\alpha\), the transported chart has underlying map
\(s_R^{-1}\gg\alpha_R\gg t_R\).

**Context.** All generator components are the original isomorphism and
coefficient maps; the chart lands in the actual evaluation range.

Source: derived here. -/
theorem rangeChart_transport (s : F ≅ F') (t : G ≅ G') (α : F ⟶ G) :
    (rangeChart F' G' (transport s t (classProjection F G α)) :
      F'.obj (ModuleCat.of R (Shrink.{vM} R)) ⟶
        G'.obj (ModuleCat.of R (Shrink.{vM} R))) =
      (s.inv.app (ModuleCat.of R (Shrink.{vM} R)) ≫
        α.app (ModuleCat.of R (Shrink.{vM} R))) ≫
          t.hom.app (ModuleCat.of R (Shrink.{vM} R)) := rfl

end MathlibExt.FiniteProjectiveCoefficientQuotient
