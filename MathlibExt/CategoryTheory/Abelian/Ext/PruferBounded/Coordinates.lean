/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.PruferBounded.Pushout
public import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic

/-!
# Bounded coefficients as coordinates on Prüfer extensions
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian AddCommGroup
universe w
namespace AddCommGrpCat.PruferBounded

private def atOne (n : ℕ) (B : AddCommGrpCat.{0}) (hB : ∀ b : B, n • b = 0) :
    (of (ZMod n) ⟶ B) ≃+ B := by
  letI : Module (ZMod n) B := AddCommGroup.zmodModule hB
  let f : (of (ZMod n) ⟶ B) →+ B := AddMonoidHom.mk' (fun u => u 1) (fun _ _ => rfl)
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab; apply AddCommGrpCat.hom_ext
    apply (AddMonoidHom.toZModLinearMap_injective n)
    apply LinearMap.ext_ring; exact hab
  · intro b
    refine ⟨ofHom (LinearMap.toSpanSingleton (ZMod n) B b).toAddMonoidHom, ?_⟩
    exact one_smul (ZMod n) b

variable (p r : ℕ) [Fact p.Prime] (B : AddCommGrpCat.{0}) [HasExt.{w} AddCommGrpCat.{0}]

/-- **The first Ext group of the Prüfer group with bounded primary coefficients.**
Let $p$ be prime and $p^r B=0$. The abelian group of extensions of the Prüfer group by $B$
is additively isomorphic to $B$ itself. Its coordinate is the image of $1$ under the unique
map out of $\mathbb Z/p^r$ whose pushout represents the extension.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 6, printed p. 320, for $B=\mathbb Z/p$. The bounded-coefficient isomorphism
with this specified coordinate is derived here. -/
@[no_expose] def boundedEquiv (hB : ∀ b : B, p ^ r • b = 0) :
    Ext.{w} (of (primaryComponent (AddCircle (1 : ℚ)) p)) B 1 ≃+ B :=
  (AddEquiv.ofBijective _ (bijective_push p r B hB)).symm.trans (atOne _ B hB)

lemma read_push (hB : ∀ b : B, p ^ r • b = 0) (f : of (ZMod (p ^ r)) ⟶ B) :
    boundedEquiv.{w} p r B hB (push p r B f) = f 1 := by
  unfold boundedEquiv
  change atOne _ B hB ((AddEquiv.ofBijective _ (bijective_push p r B hB)).symm
    ((AddEquiv.ofBijective _ (bijective_push p r B hB)) f)) = _
  rw [AddEquiv.symm_apply_apply]; rfl

/-- **A coefficient homomorphism carries a Prüfer extension to the image of its coordinate.**
Let $p^r$ kill each of $B$ and $D$. Pushing out an extension of the Prüfer group by $B$
along $g:B\to D$ sends its bounded-coefficient coordinate $b$ to $g(b)$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 6, printed p. 320, for the prime-coefficient Ext computation. This naturality
formula for bounded groups is derived here. -/
lemma natural {B D : AddCommGrpCat.{0}} (hB : ∀ b : B, p ^ r • b = 0)
    (hD : ∀ d : D, p ^ r • d = 0) (g : B ⟶ D)
    (x : Ext.{w} (of (primaryComponent (AddCircle (1 : ℚ)) p)) B 1) :
    boundedEquiv p r D hD (x.comp (Ext.mk₀ g) (add_zero 1)) = g (boundedEquiv p r B hB x) := by
  obtain ⟨f, rfl⟩ := (bijective_push p r B hB).surjective x
  rw [push_natural, read_push, read_push]; rfl

/-- **The multiplication extension has coordinate one in the cyclic kernel.**
For a Prüfer $p$-group, the exact sequence with quotient map multiplication by $p^r$
and kernel $\mathbb Z/p^r$ has coordinate $1\bmod p^r$. The sign is specified by the
embedding of the residue of one as the class of $1/p^r$ in the rational circle.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 6, printed p. 320, for the prime-coefficient group. The marked extension
and its coordinate are derived here. -/
lemma read_extClass : boundedEquiv.{w} p r (of (ZMod (p ^ r)))
    (ZModModule.char_nsmul_eq_zero (p ^ r)) (shortExact p r).extClass = 1 := by
  have h := read_push.{w} p r (of (ZMod (p ^ r)))
    (ZModModule.char_nsmul_eq_zero (p ^ r)) (𝟙 _)
  rwa [push_apply, Ext.comp_mk₀_id] at h

end AddCommGrpCat.PruferBounded
