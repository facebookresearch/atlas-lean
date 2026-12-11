/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TDA.PersistenceCut
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Subquotients associated to an interval of a persistence module

For two cuts `l`, `u`, the interval is the intersection of the upper side of `l` and the lower
side of `u`. At each of its indices the cut filtrations determine nested subspaces `minus ≤ plus`.
The transition map between any two comparable indices carries both subspaces onto the respective
subspaces and induces a linear equivalence on their quotient. Only the descending chain condition
on incoming images at the source fibre is needed for the transport results.

## References

* J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
  [arXiv:1605.09726v4](https://arxiv.org/pdf/1605.09726v4), §4, equation (8) and Lemma 4.1,
  pp. 11–12 (rectangle subspaces of a pointwise finite-dimensional bimodule satisfying (2)).
-/

public section

open CategoryTheory Set
open MathlibExt.Topology.TDA.PersistenceCut

noncomputable section

namespace MathlibExt.Topology.TDA.PersistenceInterval

universe u

variable {T : Type*} [LinearOrder T] {k : Type u} [Field k] (V : T ⥤ ModuleCat.{u} k)
  (l u : LowerSet T)

/-- **Upper interval subspace.** Let $V$ be a persistence module on a linearly ordered set, and
let $I=\ell^+\cap u^-$ be the interval specified by two cuts $\ell,u$. At $t\in I$, the upper
subspace $V^+_{It}$ is $\operatorname{Im}^+_{\ell t}\cap\operatorname{Ker}^+_{ut}$, the
intersection of the upper image for the left cut and the upper kernel for the right cut.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§4, equation (8), p. 11](https://arxiv.org/pdf/1605.09726v4#page=11),
for the upper space of a rectangle. The one-parameter definition uses the left image cut
and right kernel cut of an interval. -/
@[expose] def plus (t : {r : T // r ∉ l ∧ r ∈ u}) : Submodule k (V.obj t.val) :=
  imagePlus V l ⟨t.val, t.2.1⟩ ⊓ kernelPlus V u ⟨t.val, t.2.2⟩

/-- **Lower interval subspace.** Let $V$ be a persistence module on a linearly ordered set, and
let $I=\ell^+\cap u^-$ be the interval specified by two cuts $\ell,u$. At $t\in I$, the lower
subspace $V^-_{It}$ is the sum of two intersections of cut subspaces:

$$
V^-_{It}=(\operatorname{Im}^-_{\ell t}\cap\operatorname{Ker}^+_{ut})
       +(\operatorname{Im}^+_{\ell t}\cap\operatorname{Ker}^-_{ut}).
$$

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§4, equation (8), p. 11](https://arxiv.org/pdf/1605.09726v4#page=11),
for the lower space of a rectangle. The one-parameter definition uses two cuts of a
linearly ordered set. -/
@[expose] def minus (t : {r : T // r ∉ l ∧ r ∈ u}) : Submodule k (V.obj t.val) :=
  (imageMinus V l ⟨t.val, t.2.1⟩ ⊓ kernelPlus V u ⟨t.val, t.2.2⟩) ⊔
    (imagePlus V l ⟨t.val, t.2.1⟩ ⊓ kernelMinus V u ⟨t.val, t.2.2⟩)

/-- **The interval subspaces are nested.** Let $V$ be a persistence module on a linearly ordered
set, and let $I=\ell^+\cap u^-$ be the interval specified by two cuts $\ell,u$. For each $t\in
I$, the lower interval subspace $V^-_{It}$ is contained in the upper interval subspace
$V^+_{It}$ in the fibre $V_t$.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§4, equation (8), p. 11](https://arxiv.org/pdf/1605.09726v4#page=11),
and the inclusion following it, for the lower and upper rectangle spaces. The interval
version for two cuts in an arbitrary linear order is derived here. -/
theorem minus_le_plus (t : {r : T // r ∉ l ∧ r ∈ u}) : minus V l u t ≤ plus V l u t :=
  sup_le (inf_le_inf_right _ (imageMinus_le_imagePlus ..))
    (inf_le_inf_left _ (kernelMinus_le_kernelPlus ..))

private lemma map_inter {M M' : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup M'] [Module k M']
    (f : M →ₗ[k] M') {A B : Submodule k M} {A' B' : Submodule k M'}
    (ha : A.map f = A') (hb : B'.comap f = B) : (A ⊓ B).map f = A' ⊓ B' := by
  rw [← hb, ← Submodule.map_inf_eq_map_inf_comap, ha]

variable (s t : {r : T // r ∉ l ∧ r ∈ u}) (hst : s.val ≤ t.val)

/-- **Transport of upper interval subspaces.** Let $V$ be a persistence module on a linearly
ordered set, and let $I=\ell^+\cap u^-$ be the interval specified by two cuts $\ell,u$. For
indices $s\le t$ in $I$, suppose there is no infinite strictly descending chain of images in
$V_s$ of structure maps from indices at most $s$. The structure map $\rho_{ts}:V_s\to V_t$ sends
$V^+_{Is}$ onto $V^+_{It}$.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§4, Lemma 4.1, pp. 11–12](https://arxiv.org/pdf/1605.09726v4#page=11),
for transport of the upper rectangle spaces
for pointwise finite-dimensional bimodules satisfying the image and kernel identities (2).
Transport on an arbitrary linear order with only the source image-chain hypothesis is
derived here. -/
theorem map_plus
    (hw : (range fun r : Iic s.val ↦ LinearMap.range (V.map (homOfLE r.2)).hom).IsWF) :
    (plus V l u s).map (V.map (homOfLE hst)).hom = plus V l u t :=
  map_inter (V.map (homOfLE hst)).hom
    (map_imagePlus V l ⟨s.val, s.2.1⟩ ⟨t.val, t.2.1⟩ hst hw)
    (comap_kernelPlus V u ⟨s.val, s.2.2⟩ ⟨t.val, t.2.2⟩ hst)

/-- **Transport of lower interval subspaces.** Let $V$ be a persistence module on a linearly
ordered set, and let $I=\ell^+\cap u^-$ be the interval specified by two cuts $\ell,u$. For
indices $s\le t$ in $I$, suppose there is no infinite strictly descending chain of images in
$V_s$ of structure maps from indices at most $s$. The structure map $\rho_{ts}:V_s\to V_t$ sends
$V^-_{Is}$ onto $V^-_{It}$.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§4, Lemma 4.1, pp. 11–12](https://arxiv.org/pdf/1605.09726v4#page=11),
for transport of the lower rectangle spaces
for pointwise finite-dimensional bimodules satisfying the image and kernel identities (2).
Transport on an arbitrary linear order with only the source image-chain hypothesis is
derived here. -/
theorem map_minus
    (hw : (range fun r : Iic s.val ↦ LinearMap.range (V.map (homOfLE r.2)).hom).IsWF) :
    (minus V l u s).map (V.map (homOfLE hst)).hom = minus V l u t := by
  unfold minus
  rw [Submodule.map_sup]
  apply congrArg₂ (· ⊔ ·)
  · exact map_inter _ (map_imageMinus V l ⟨s.val, s.2.1⟩ ⟨t.val, t.2.1⟩ hst)
      (comap_kernelPlus V u ⟨s.val, s.2.2⟩ ⟨t.val, t.2.2⟩ hst)
  · exact map_inter _ (map_imagePlus V l ⟨s.val, s.2.1⟩ ⟨t.val, t.2.1⟩ hst hw)
      (comap_kernelMinus V u ⟨s.val, s.2.2⟩ ⟨t.val, t.2.2⟩ hst)

/-- **Interval subquotient.** Let $V$ be a persistence module on a linearly ordered set, and let
$I=\ell^+\cap u^-$ be the interval specified by two cuts $\ell,u$. At an index $t\in I$, the
interval subquotient is $V^+_{It}/V^-_{It}$, the quotient of the upper interval subspace by the
lower interval subspace. Both subspaces are taken in the same fibre $V_t$.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§4, Lemma 4.1, p. 11](https://arxiv.org/pdf/1605.09726v4#page=11),
for the quotient of the two rectangle spaces at a point. Here the construction uses the
two cut subspaces of a one-parameter interval. -/
abbrev Graded (t : {r : T // r ∉ l ∧ r ∈ u}) :=
  (plus V l u t) ⧸ (minus V l u t).comap (plus V l u t).subtype

private def restrictPlus
    (hw : (range fun r : Iic s.val ↦ LinearMap.range (V.map (homOfLE r.2)).hom).IsWF) :
    plus V l u s →ₗ[k] plus V l u t :=
  ((V.map (homOfLE hst)).hom.comp (plus V l u s).subtype).codRestrict _ fun a ↦
    (map_plus V l u s t hst hw) ▸ Submodule.mem_map_of_mem a.2

private abbrev den (t : {r : T // r ∉ l ∧ r ∈ u}) := (minus V l u t).comap (plus V l u t).subtype

private def projected
    (hw : (range fun r : Iic s.val ↦ LinearMap.range (V.map (homOfLE r.2)).hom).IsWF) :
    plus V l u s →ₗ[k] Graded V l u t :=
  (den V l u t).mkQ.comp (restrictPlus V l u s t hst hw)

private lemma projected_surjective
    (hw : (range fun r : Iic s.val ↦ LinearMap.range (V.map (homOfLE r.2)).hom).IsWF) :
    Function.Surjective (projected V l u s t hst hw) := by
  apply (den V l u t).mkQ_surjective.comp
  intro b
  have hb : b.val ∈ (plus V l u s).map (V.map (homOfLE hst)).hom :=
    (map_plus V l u s t hst hw).ge b.2
  obtain ⟨a, ha, he⟩ := hb
  exact ⟨⟨a, ha⟩, Subtype.ext he⟩

private lemma projected_ker
    (hw : (range fun r : Iic s.val ↦ LinearMap.range (V.map (homOfLE r.2)).hom).IsWF) :
    (projected V l u s t hst hw).ker = den V l u s := by
  ext a
  change (Submodule.Quotient.mk (restrictPlus V l u s t hst hw a) : Graded V l u t) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  change (V.map (homOfLE hst)).hom a.val ∈ minus V l u t ↔ a.val ∈ minus V l u s
  rw [← map_minus V l u s t hst hw]
  constructor
  · rintro ⟨b, hb, hab⟩
    have hp := (plus V l u s).sub_mem a.2 (minus_le_plus V l u s hb)
    have hk : a.val - b ∈ LinearMap.ker (V.map (homOfLE hst)).hom := by
      rw [LinearMap.sub_mem_ker_iff]
      exact hab.symm
    have hk' : a.val - b ∈ kernelMinus V u ⟨s.val, s.2.2⟩ :=
      Submodule.mem_iSup_of_mem (⟨t.val, t.2.2, hst⟩ : {r : T // r ∈ u ∧ s.val ≤ r}) hk
    have hd : a.val - b ∈ minus V l u s :=
      Submodule.mem_sup_right (show a.val - b ∈ imagePlus V l ⟨s.val, s.2.1⟩ ⊓ _ from ⟨hp.1, hk'⟩)
    simpa using (minus V l u s).add_mem hd hb
  · exact Submodule.mem_map_of_mem

/-- **Isomorphism of interval subquotients.** Let $V$ be a persistence module on a linearly
ordered set, and let $I=\ell^+\cap u^-$ be the interval specified by two cuts $\ell,u$. For
indices $s\le t$ in $I$, suppose there is no infinite strictly descending chain of images in
$V_s$ of structure maps from indices at most $s$. The structure map induces a linear isomorphism
$V^+_{Is}/V^-_{Is}\cong V^+_{It}/V^-_{It}$.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§4, Lemma 4.1, pp. 11–12](https://arxiv.org/pdf/1605.09726v4#page=11),
for the isomorphism of rectangle subquotients
for pointwise finite-dimensional bimodules satisfying the image and kernel identities (2).
The interval isomorphism using only the source image-chain hypothesis is derived here. -/
def gradedEquiv
    (hw : (range fun r : Iic s.val ↦ LinearMap.range (V.map (homOfLE r.2)).hom).IsWF) :
    Graded V l u s ≃ₗ[k] Graded V l u t :=
  (Submodule.quotEquivOfEq _ _ (projected_ker V l u s t hst hw).symm).trans
    ((projected V l u s t hst hw).quotKerEquivOfSurjective (projected_surjective V l u s t hst hw))

/-- **The induced isomorphism on classes.** Let $V$ be a persistence module on a linearly
ordered set, and let $I=\ell^+\cap u^-$ be the interval specified by two cuts $\ell,u$. For
indices $s\le t$ in $I$, suppose there is no infinite strictly descending chain of images in
$V_s$ of structure maps from indices at most $s$. If $a\in V^+_{Is}$ and $b\in V^+_{It}$ with
$\rho_{ts}(a)=b$, then the isomorphism of interval subquotients sends the class of $a$ to the
class of $b$.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§4, Lemma 4.1, pp. 11–12](https://arxiv.org/pdf/1605.09726v4#page=11),
for the induced map of quotients in the rectangle setting
for pointwise finite-dimensional bimodules satisfying the image and kernel identities (2).
The representative formula under the one-parameter source image-chain hypothesis is
derived here. -/
theorem gradedEquiv_mk
    (hw : (range fun r : Iic s.val ↦ LinearMap.range (V.map (homOfLE r.2)).hom).IsWF)
    (a : plus V l u s) (b : plus V l u t) (h : (V.map (homOfLE hst)).hom a = (b : V.obj t.val)) :
    gradedEquiv V l u s t hst hw (Submodule.Quotient.mk a) = Submodule.Quotient.mk b := by
  change Submodule.Quotient.mk (restrictPlus V l u s t hst hw a) =
    (Submodule.Quotient.mk b : Graded V l u t)
  exact congrArg Submodule.Quotient.mk (Subtype.ext h)

end MathlibExt.Topology.TDA.PersistenceInterval
