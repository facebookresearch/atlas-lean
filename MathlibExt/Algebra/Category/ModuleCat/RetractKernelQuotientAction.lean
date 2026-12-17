/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedRetractEndCompression
public import MathlibExt.LinearAlgebra.Quotient.RetractOperatorNaturality
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Native quotient charts for the original retract-centralizer action

Let $R$ be a ring and let $q:X\triangleleft Y$ be an actual retract in the
category of left $R$-modules, with inclusion $s:X\to Y$ and retraction
$t:Y\to X$ satisfying $t\circ s=1_X$. The existing generic compression of
$a\in\operatorname{End}(Y)$ is the original map $t\circ a\circ s$.
When $a$ commutes with the original projector $s\circ t$, its native quotient
operator on $Y/\ker t$ corresponds to that compression under the native
first-isomorphism chart. The existing centralizer ring action therefore has a
literal original quotient reader, rather than a supplied comparison isomorphism.

The categorical endomorphism product follows ordinary function composition.
Every mathematical composition below uses that order. No commutativity of $R$,
global exactness or faithful coefficient functor is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uR vM

variable {R : Type uR} [Ring R]
variable {X Y X' Y' : ModuleCat.{vM} R}

/-- **An original categorical module retract gives the literal linear splitting equation.**
Let $R$ be a ring and $q:X\triangleleft Y$ be a module-category retract in the native common
carrier universe, with original maps $s:X\to Y$ and $t:Y\to X$.
For $q:X\triangleleft Y$ with components $s,t$, the underlying linear maps
satisfy $t\circ s=1_X$. This is obtained from the original categorical retract
identity, without a new module splitting structure.

Source: derived here.
-/
theorem moduleRetract_linear_split (q : Retract X Y) :
    q.r.hom.comp q.i.hom = LinearMap.id := by
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_id] using
    congrArg (fun f : X ⟶ X => f.hom) q.retract

/-- **The existing generic compression has the literal module-map reader.**
Let $R$ be a ring and $q:X\triangleleft Y$ be a module-category retract in the native common
carrier universe, with original maps $s:X\to Y$ and $t:Y\to X$.
For $q:X\triangleleft Y$ and $a\in\operatorname{End}(Y)$, the underlying
linear map of the existing compression is $t\circ a\circ s$.
This identifies the native generic factory with original module maps and defines
no additional compression action.

Source: derived here.
-/
theorem retractEndCompression_module_hom (q : Retract X Y) (a : End Y) :
    (retractEndCompression q a).asHom.hom =
      q.r.hom.comp (a.asHom.hom.comp q.i.hom) := by
  simp only [retractEndCompression_asHom, ModuleCat.hom_comp, LinearMap.comp_assoc]

/-- **Native endomorphism commutation is the original module projector equation.**
Let $R$ be a ring and $q:X\triangleleft Y$ be a module-category retract in the native common
carrier universe, with original maps $s:X\to Y$ and $t:Y\to X$.
For $q:X\triangleleft Y$, let $p=s\circ t$ be its existing projector.
If $a\in\operatorname{End}(Y)$ commutes with $p$, the underlying linear maps
satisfy $a\circ(s\circ t)=(s\circ t)\circ a$.
The endomorphism product and the module-map composition are related explicitly.

Source: derived here.
-/
theorem commute_retractEndProjector_module (q : Retract X Y) (a : End Y)
    (ha : Commute a (retractEndProjector q)) :
    a.asHom.hom.comp (q.i.hom.comp q.r.hom) =
      (q.i.hom.comp q.r.hom).comp a.asHom.hom := by
  simpa only [End.mul_asHom, retractEndProjector, ModuleCat.hom_comp] using
    congrArg (fun b : End Y => b.asHom.hom) ha.eq

/-- **The existing centralizer supplies genuine projector commutation.**
Let $R$ be a ring and $q:X\triangleleft Y$ be a module-category retract in the native common
carrier universe, with original maps $s:X\to Y$ and $t:Y\to X$.
For the original projector $p=s\circ t$, an element
$a\in C_{\operatorname{End}(Y)}(\{p\})$ satisfies $ap=pa$.
This extracts the actual equality from native subring membership, rather than
assuming a separate compressed action or a comparison square.

Source: derived here.
-/
theorem retractCentralizerAction_commutes (q : Retract X Y)
    (a : Subring.centralizer ({retractEndProjector q} : Set (End Y))) :
    Commute a.val (retractEndProjector q) := by
  change a.val * retractEndProjector q = retractEndProjector q * a.val
  exact ((Subring.mem_centralizer_iff.mp a.property)
    (retractEndProjector q) (Set.mem_singleton _)).symm

/-- **The original kernel condition is earned for every projector-commuting operator.**
Let $R$ be a ring and $q:X\triangleleft Y$ be a module-category retract in the native common
carrier universe, with original maps $s:X\to Y$ and $t:Y\to X$.
The original ambient operator is $a\in\operatorname{End}(Y)$.
For $q:X\triangleleft Y$ and an endomorphism $a$ commuting with $s\circ t$,
one has $a(\ker t)\subseteq\ker t$. The inclusion follows from the original
module splitting and projector equation, and supplies the native quotient operator.

Source: derived here.
-/
theorem retractEndCompression_kernel_condition (q : Retract X Y) (a : End Y)
    (ha : Commute a (retractEndProjector q)) :
    LinearMap.ker q.r.hom ≤ (LinearMap.ker q.r.hom).comap a.asHom.hom :=
  LinearMap.ker_le_comap_of_split_projector q.i.hom q.r.hom
    (moduleRetract_linear_split q) a.asHom.hom (commute_retractEndProjector_module q a ha)

/-- **The native original quotient chart reads the existing generic compression.**
Let $R$ be a ring and $q:X\triangleleft Y$ be a module-category retract in the native common
carrier universe, with original maps $s:X\to Y$ and $t:Y\to X$.
The original ambient operator is $a\in\operatorname{End}(Y)$.
For $q:X\triangleleft Y$ and $a$ commuting with $s\circ t$, let
$\chi_t:Y/\ker t\simeq_R X$ be the native first-isomorphism chart and
$\bar a$ the earned quotient operator. Then
$\chi_t\circ\bar a=c_q(a)\circ\chi_t$, where $c_q$ is the existing generic
compression. The chart, surjectivity and kernel inclusion are all native or earned.

Source: derived here.
-/
theorem retractEndCompression_quotient_chart (q : Retract X Y) (a : End Y)
    (ha : Commute a (retractEndProjector q)) :
    (q.r.hom.quotKerEquivOfSurjective
      (LinearMap.surjective_of_comp_eq_id q.i.hom q.r.hom
        (moduleRetract_linear_split q))).toLinearMap.comp
        ((LinearMap.ker q.r.hom).mapQ (LinearMap.ker q.r.hom) a.asHom.hom
          (retractEndCompression_kernel_condition q a ha)) =
      (retractEndCompression q a).asHom.hom.comp
        (q.r.hom.quotKerEquivOfSurjective
          (LinearMap.surjective_of_comp_eq_id q.i.hom q.r.hom
            (moduleRetract_linear_split q))).toLinearMap := by
  simpa only [retractEndCompression_module_hom] using
    LinearMap.quotKerEquivOfSurjective_split_projector q.i.hom q.r.hom
      (moduleRetract_linear_split q) a.asHom.hom (commute_retractEndProjector_module q a ha)

/-- **The native quotient chart reads the existing centralizer ring action.**
Let $R$ be a ring and $q:X\triangleleft Y$ be a module-category retract in the native common
carrier universe, with original maps $s:X\to Y$ and $t:Y\to X$.
For $a\in C_{\operatorname{End}(Y)}(\{s\circ t\})$, the existing ring action
$c_q(a)$ on $X$ satisfies $\chi_t\circ\bar a=c_q(a)\circ\chi_t$.
The quotient action uses the original ambient operator $a$ and the actual kernel
of $t$; no new centralizer factory or expected-equivalence premise is introduced.

Source: derived here.
-/
theorem retractCentralizerAction_quotient_chart (q : Retract X Y)
    (a : Subring.centralizer ({retractEndProjector q} : Set (End Y))) :
    (q.r.hom.quotKerEquivOfSurjective
      (LinearMap.surjective_of_comp_eq_id q.i.hom q.r.hom
        (moduleRetract_linear_split q))).toLinearMap.comp
        ((LinearMap.ker q.r.hom).mapQ (LinearMap.ker q.r.hom) a.val.asHom.hom
          (retractEndCompression_kernel_condition q a.val
            (retractCentralizerAction_commutes q a))) =
      (retractCentralizerAction q a).asHom.hom.comp
        (q.r.hom.quotKerEquivOfSurjective
          (LinearMap.surjective_of_comp_eq_id q.i.hom q.r.hom
            (moduleRetract_linear_split q))).toLinearMap :=
  retractEndCompression_quotient_chart q a.val (retractCentralizerAction_commutes q a)

/-- **Original categorical module squares transport the existing compressed operators.**
Let $R$ be a ring and $q:X\triangleleft Y$, $q':X'\triangleleft Y'$ be module-category retracts
in one native carrier universe.
Their original maps are $s:X\to Y$, $t:Y\to X$, $s':X'\to Y'$ and $t':Y'\to X'$.
Use $u:Y\to Y'$, $v:X\to X'$, $a\in\operatorname{End}(Y)$ and $a'\in\operatorname{End}(Y')$.
For retracts $q:X\triangleleft Y$ and $q':X'\triangleleft Y'$, suppose
$u\circ s=s'\circ v$, $t'\circ u=v\circ t$, and $u\circ a=a'\circ u$.
Then $v\circ c_q(a)=c_{q'}(a')\circ v$. This is a literal original-map
naturality equation and requires no inverse, projector commutation or assumed
natural comparison isomorphism.

Source: derived here.
-/
theorem retractEndCompression_module_naturality (q : Retract X Y) (q' : Retract X' Y')
    (u : Y ⟶ Y') (v : X ⟶ X')
    (hi : q.i ≫ u = v ≫ q'.i) (hr : u ≫ q'.r = q.r ≫ v)
    (a : End Y) (a' : End Y') (ha : a.asHom ≫ u = u ≫ a'.asHom) :
    (retractEndCompression q a).asHom ≫ v =
      v ≫ (retractEndCompression q' a').asHom := by
  apply ModuleCat.hom_ext
  simp only [ModuleCat.hom_comp, retractEndCompression_module_hom]
  refine LinearMap.split_compression_naturality q.i.hom q.r.hom q'.i.hom q'.r.hom
    u.hom v.hom ?_ ?_ a.asHom.hom a'.asHom.hom ?_
  · simpa only [ModuleCat.hom_comp] using congrArg (fun f : X ⟶ Y' => f.hom) hi
  · simpa only [ModuleCat.hom_comp] using congrArg (fun f : Y ⟶ X' => f.hom) hr
  · simpa only [ModuleCat.hom_comp] using congrArg (fun f : Y ⟶ Y' => f.hom) ha

end CategoryTheory.Limits.WeightedKernel
