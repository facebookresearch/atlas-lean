/-
Copyright \(c\) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedRetractCentralizerIntertwiners
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The centralizer quotient of an actual retract

Let \(C\) be preadditive and let \(i:X\to Y\), \(r:Y\to X\) satisfy
\(r\circ i=1_X\). The published compression sends \(a\) to \(r\circ a\circ i\).
On the centralizer of \(p=i\circ r\), it is a ring homomorphism.

Extension sends \(b\in\operatorname{End}(X)\) to \(i\circ b\circ r\), which
commutes with \(p\). Its compression is \(b\), so compression is surjective.
The native quotient by its kernel therefore identifies with
\(\operatorname{End}(X)\), without commutativity of either ring.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {X Y : C} (r : Retract X Y)

/-- **An endomorphism extends through the original retract maps.**
For \(r\circ i=1_X\), extension is \(b\mapsto i\circ b\circ r\).
It is additive and uses the actual inclusion and retraction in \(C\).

Source: derived here.
-/
def retractEndExtension : End X →+ End Y where
  toFun b := End.of (r.r ≫ b.asHom ≫ r.i)
  map_zero' := by
    apply End.ext
    change r.r ≫ (0 : X ⟶ X) ≫ r.i = 0
    rw [zero_comp, comp_zero]
  map_add' b c := by
    apply End.ext
    change r.r ≫ (b.asHom + c.asHom) ≫ r.i =
      (r.r ≫ b.asHom ≫ r.i) + (r.r ≫ c.asHom ≫ r.i)
    rw [Preadditive.add_comp, Preadditive.comp_add]

/-- **Extension retains its original three-arrow formula.**
For \(b\in\operatorname{End}(X)\), the underlying arrow of extension is
\(i\circ b\circ r:Y\to Y\), in ordinary composition notation.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem retractEndExtension_asHom (b : End X) :
    (retractEndExtension r b).asHom = r.r ≫ b.asHom ≫ r.i := rfl

/-- **Extension sends the smaller identity to the actual larger projector.**
For \(p=i\circ r\in\operatorname{End}(Y)\), extension satisfies \(e(1_X)=p\).
Its multiplicative section will consequently be nonunital in general.

Source: derived here.
-/
theorem retractEndExtension_one :
    retractEndExtension r 1 = retractEndProjector r := by
  apply End.ext
  change r.r ≫ 𝟙 X ≫ r.i = r.r ≫ r.i
  rw [Category.id_comp]

/-- **Extension preserves ordered products without a commutation premise.**
For \(b,c\in\operatorname{End}(X)\), \(e(bc)=e(b)e(c)\). Native End
multiplication reverses diagrammatic composition, and \(r\circ i=1_X\)
removes the intermediate pair of original retract maps.

Source: derived here.
-/
theorem retractEndExtension_mul (b c : End X) :
    retractEndExtension r (b * c) = retractEndExtension r b * retractEndExtension r c := by
  apply End.ext
  change r.r ≫ c.asHom ≫ b.asHom ≫ r.i =
    (r.r ≫ c.asHom ≫ r.i) ≫ (r.r ≫ b.asHom ≫ r.i)
  simp only [Category.assoc, Retract.retract_assoc, Category.id_comp]

/-- **The actual projector is a left identity on extended endomorphisms.**
For \(p=i\circ r\) and \(e(b)=i\circ b\circ r\), one has \(pe(b)=e(b)\).
No decomposition of the complementary object is required.

Source: derived here.
-/
theorem retractEndProjector_mul_extension (b : End X) :
    retractEndProjector r * retractEndExtension r b = retractEndExtension r b := by
  apply End.ext
  change (r.r ≫ b.asHom ≫ r.i) ≫ (r.r ≫ r.i) = r.r ≫ b.asHom ≫ r.i
  simp only [Category.assoc, Retract.retract_assoc, Category.id_comp]

/-- **The actual projector is a right identity on extended endomorphisms.**
For the same original retract, \(e(b)p=e(b)\) follows directly from \(r\circ i=1_X\).

Source: derived here.
-/
theorem retractEndExtension_mul_projector (b : End X) :
    retractEndExtension r b * retractEndProjector r = retractEndExtension r b := by
  apply End.ext
  change (r.r ≫ r.i) ≫ (r.r ≫ b.asHom ≫ r.i) = r.r ≫ b.asHom ≫ r.i
  simp only [Category.assoc, Retract.retract_assoc, Category.id_comp]

/-- **Every extended endomorphism belongs to the actual projector centralizer.**
For \(b\in\operatorname{End}(X)\), the two projector identities imply
\(e(b)\in\operatorname{Cent}(p)\). This earns membership before compression.

Source: derived here.
-/
theorem retractEndExtension_mem_centralizer (b : End X) :
    retractEndExtension r b ∈
      Subring.centralizer ({retractEndProjector r} : Set (End Y)) := by
  apply Subring.mem_centralizer_iff.mpr
  intro p hp
  have hp' : p = retractEndProjector r := Set.mem_singleton_iff.mp hp
  subst p
  rw [retractEndProjector_mul_extension, retractEndExtension_mul_projector]

/-- **Extension is a nonunital multiplicative section into the actual centralizer.**
For a retract in preadditive \(C\), \(e:\operatorname{End}(X)\to\operatorname{Cent}(p)\)
preserves addition and multiplication. Its underlying larger identity is \(p\).

Source: derived here.
-/
def retractCentralizerSection :
    End X →ₙ+* Subring.centralizer ({retractEndProjector r} : Set (End Y)) where
  toFun b := ⟨retractEndExtension r b, retractEndExtension_mem_centralizer r b⟩
  map_zero' := Subtype.ext (map_zero (retractEndExtension r))
  map_add' b c := Subtype.ext (map_add (retractEndExtension r) b c)
  map_mul' b c := Subtype.ext (retractEndExtension_mul r b c)

/-- **The published centralizer compression has this actual right inverse.**
For the original retract, \(c(e(b))=b\). The proof uses only \(r\circ i=1_X\)
and the original arrow formulas; surjectivity is consequently earned.

Source: derived here.
-/
theorem retractCentralizerAction_section :
    Function.RightInverse (retractCentralizerSection r) (retractCentralizerAction r) := by
  intro b
  apply End.ext
  change r.i ≫ (r.r ≫ b.asHom ≫ r.i) ≫ r.r = b.asHom
  simp only [Category.assoc, Retract.retract_assoc, Category.id_comp, Category.comp_id]

/-- **Every smaller endomorphism is the compression of an actual centralizer element.**
For \(X\triangleleft Y\), the native ring map \(c:\operatorname{Cent}(p)\to\operatorname{End}(X)\)
is surjective, using the original extension as an explicit preimage.

Source: derived here.
-/
theorem retractCentralizerAction_surjective :
    Function.Surjective (retractCentralizerAction r) := by
  intro b
  exact ⟨retractCentralizerSection r b, retractCentralizerAction_section r b⟩

/-- **The centralizer quotient is the actual smaller endomorphism ring.**
The quotient of \(\operatorname{Cent}(p)\) by the native kernel of compression
identifies with \(\operatorname{End}(X)\). Both rings may be noncommutative;
the native kernel ideal is two-sided because it is the kernel of a ring map.

Source: derived here.
-/
def retractCentralizerQuotientEquiv :
    (Subring.centralizer ({retractEndProjector r} : Set (End Y)) ⧸
      RingHom.ker (retractCentralizerAction r)) ≃+* End X :=
  RingHom.quotientKerEquivOfRightInverse (retractCentralizerAction_section r)

/-- **The quotient chart sends an original centralizer class to its compression.**
For \(a\in\operatorname{Cent}(p)\), the native quotient class maps to \(c(a)\).
This retains the original endomorphism rather than choosing a representative.

Source: derived here.
-/
theorem retractCentralizerQuotientEquiv_mk
    (a : Subring.centralizer ({retractEndProjector r} : Set (End Y))) :
    retractCentralizerQuotientEquiv r
      (Ideal.Quotient.mk (RingHom.ker (retractCentralizerAction r)) a) =
        retractCentralizerAction r a := rfl

/-- **The compression kernel is detected on the original inclusion.**
For \(a\in\operatorname{Cent}(p)\), \(c(a)=0\) exactly when \(a\circ i=0\).
The forward implication uses the earned intertwining equation.

Source: derived here.
-/
theorem mem_retractCentralizerAction_ker_iff_inclusion
    (a : Subring.centralizer ({retractEndProjector r} : Set (End Y))) :
    a ∈ RingHom.ker (retractCentralizerAction r) ↔ r.i ≫ a.val.asHom = 0 := by
  change retractCentralizerAction r a = 0 ↔ _
  constructor
  · intro ha
    have hi : (retractCentralizerAction r a).asHom ≫ r.i = 0 := by
      rw [ha]
      exact zero_comp
    rw [retractCentralizerAction_inclusion] at hi
    exact hi
  · intro ha
    apply End.ext
    change r.i ≫ a.val.asHom ≫ r.r = 0
    rw [← Category.assoc, ha, zero_comp]

/-- **The compression kernel is also detected on the original retraction.**
For \(a\in\operatorname{Cent}(p)\), \(c(a)=0\) exactly when \(r\circ a=0\).
This criterion uses the original projection and needs no faithful Hom functor.

Source: derived here.
-/
theorem mem_retractCentralizerAction_ker_iff_retraction
    (a : Subring.centralizer ({retractEndProjector r} : Set (End Y))) :
    a ∈ RingHom.ker (retractCentralizerAction r) ↔ a.val.asHom ≫ r.r = 0 := by
  change retractCentralizerAction r a = 0 ↔ _
  constructor
  · intro ha
    rw [retractCentralizerAction_retraction, ha]
    exact comp_zero
  · intro ha
    apply End.ext
    change r.i ≫ a.val.asHom ≫ r.r = 0
    rw [ha, comp_zero]

end CategoryTheory.Limits.WeightedKernel
