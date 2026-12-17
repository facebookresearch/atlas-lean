/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Rep.InvariantsRingGlobalAdjunction

/-!
# Additive evaluation of trivial-source maps into original Ring fixed points

For any ring $R$, module $V$, vector $v\in V$ and representation $A$, the global
adjunction evaluates a map $V_{\mathrm{triv}}\to A$ at $v$ as an original vector
of $A^G$. This is additive in the map and natural in both the coefficient
representation and the source module. The construction needs no scalar module
structure on the Hom sets over a noncommutative ring.

Source: derived here.
-/

@[expose] public section

universe w u v

namespace Rep

open CategoryTheory Representation

noncomputable section

variable {R : Type u} [Ring R] {G : Type v} [Group G]

/-- **Trivial-source maps evaluate additively into actual global fixed points.**
For $v\in V$, the global adjunct defines an additive map
$\operatorname{Hom}_G(V_{\mathrm{triv}},A)\to A^G$, $f\mapsto\widehat f(v)$.

Source: derived here. -/
def globalInvariantsRingEvaluation (V : ModuleCat.{w} R) (A : Rep.{w} R G) (v : V) :
    ((trivialFunctor R G).obj V ⟶ A) →+ (invariantsRingFunctor R G).obj A where
  toFun f := (globalInvariantsRingAdjunction.homAddEquiv V A f).hom v
  map_zero' := congrArg
    (fun h : V ⟶ (invariantsRingFunctor R G).obj A => h.hom v)
    (globalInvariantsRingAdjunction.homAddEquiv V A).map_zero
  map_add' f g := congrArg
    (fun h : V ⟶ (invariantsRingFunctor R G).obj A => h.hom v)
    ((globalInvariantsRingAdjunction.homAddEquiv V A).map_add f g)

/-- **The additive evaluator reads the original coefficient vector.** For
$f:V_{\mathrm{triv}}\to A$, the vector underlying its evaluation at $v$ is $f(v)$.

Source: derived here. -/
@[simp] lemma globalInvariantsRingEvaluation_val (V : ModuleCat.{w} R)
    (A : Rep.{w} R G) (v : V) (f : (trivialFunctor R G).obj V ⟶ A) :
    (globalInvariantsRingEvaluation V A v f).val = f.hom v := rfl

/-- **Evaluation commutes with original coefficient maps.** For $g:A\to B$,
the actual values satisfy $\widehat{f\,;\,g}(v)=g^G(\widehat f(v))$.

Source: derived here. -/
lemma globalInvariantsRingEvaluation_coeff (V : ModuleCat.{w} R) (v : V)
    {A B : Rep.{w} R G} (f : (trivialFunctor R G).obj V ⟶ A) (g : A ⟶ B) :
    globalInvariantsRingEvaluation V B v (f ≫ g) =
      ((invariantsRingFunctor R G).map g).hom (globalInvariantsRingEvaluation V A v f) :=
  congrArg (fun h : V ⟶ (invariantsRingFunctor R G).obj B => h.hom v)
    (globalInvariantsRingAdjunction.homEquiv_naturality_right f g)

/-- **Evaluation commutes with original source-module maps.** For
$a:W\to V$ and $w\in W$, the actual fixed values satisfy
$\widehat{a_{\mathrm{triv}}\,;\,f}(w)=\widehat f(a(w))$.

Source: derived here. -/
lemma globalInvariantsRingEvaluation_source {V W : ModuleCat.{w} R}
    (a : W ⟶ V) (w : W) (A : Rep.{w} R G) (f : (trivialFunctor R G).obj V ⟶ A) :
    globalInvariantsRingEvaluation W A w ((trivialFunctor R G).map a ≫ f) =
      globalInvariantsRingEvaluation V A (a.hom w) f :=
  congrArg (fun h : W ⟶ (invariantsRingFunctor R G).obj A => h.hom w)
    (globalInvariantsRingAdjunction.homEquiv_naturality_left a f)

/-- **Source and coefficient evaluation obey the original interchange square.**
For $a:W\to V$, $g:A\to B$ and $w\in W$, the two original routes give
$\widehat{a_{\mathrm{triv}}\,;\,f\,;\,g}(w)=g^G(\widehat f(a(w)))$.

Source: derived here. -/
lemma globalInvariantsRingEvaluation_interchange {V W : ModuleCat.{w} R}
    (a : W ⟶ V) (w : W) {A B : Rep.{w} R G}
    (f : (trivialFunctor R G).obj V ⟶ A) (g : A ⟶ B) :
    globalInvariantsRingEvaluation W B w ((trivialFunctor R G).map a ≫ f ≫ g) =
      ((invariantsRingFunctor R G).map g).hom
        (globalInvariantsRingEvaluation V A (a.hom w) f) := by
  rw [← Category.assoc, globalInvariantsRingEvaluation_coeff,
    globalInvariantsRingEvaluation_source]

end

end Rep
