/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TDA.PersistenceModule
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Splitting a persistence module supported on one interval

If the module vanishes off an interval and all structure maps inside the interval are
isomorphisms, a basis at any one point labels copies of the rank-one interval module whose
categorical coproduct recovers the module. The index order need not have a countable dense subset,
the interval need not have an endpoint, and the basis need not be finite.

## References

* M. B. Botnan and W. Crawley-Boevey, *Decomposition of persistence modules*,
  [arXiv:1811.08946v3](https://arxiv.org/pdf/1811.08946v3), §2.1, p. 4 (interval modules).
* J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
  [arXiv:1605.09726v4](https://arxiv.org/pdf/1605.09726v4), §5, Lemma 5.5 and proof, p. 16
  (basis-indexed splitting of the block submodule of an exact pfd bimodule).
-/

public section

open CategoryTheory Limits Set Module

noncomputable section

namespace MathlibExt.Topology.TDA.IntervalCopies

universe u v

variable {k : Type u} [Field k] {T : Type v} [LinearOrder T] (W : T ⥤ ModuleCat.{u} k)
  {I : Set T} (hI : I.OrdConnected) (r : I)
  (hi : ∀ (s t : I) (h : s.val ≤ t.val), IsIso (W.map (homOfLE h)))

private def up (s t : I) (h : s.val ≤ t.val) : W.obj s.val ≅ W.obj t.val :=
  let := hi s t h
  asIso (W.map (homOfLE h))

-- Compare both fibres at their maximum so no endpoint of the interval need be chosen.
private def transport (t : I) : W.obj r.val ≅ W.obj t.val :=
  up W hi r (max r t) (le_max_left r t) ≪≫ (up W hi t (max r t) (le_max_right r t)).symm

private theorem transport_naturality (s t : I) (h : s ≤ t) :
    (transport W r hi s).hom ≫ W.map (homOfLE (show s.val ≤ t.val from h)) =
      (transport W r hi t).hom := by
  have comp (a b c : I) (hab : a ≤ b) (hbc : b ≤ c) :
      (up W hi a b hab).hom ≫ (up W hi b c hbc).hom = (up W hi a c (hab.trans hbc)).hom := by
    change W.map _ ≫ W.map _ = W.map _
    rw [← W.map_comp]
    rfl
  change (transport W r hi s).hom ≫ (up W hi s t h).hom = (transport W r hi t).hom
  apply (cancel_mono (up W hi t (max r t) (le_max_right ..)).hom).mp
  simp only [transport, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [comp, ← comp s (max r s) (max r t) (le_max_right ..) (max_le_max_left r h)]
  rw [Iso.inv_hom_id_assoc, comp]

variable {ι : Type u} (b : Module.Basis ι k (W.obj r.val))

private def basisAt (t : I) : Module.Basis ι k (W.obj t.val) :=
  b.map (transport W r hi t).toLinearEquiv

private lemma basisAt_naturality (s t : I) (h : s.val ≤ t.val) (i : ι) :
    (W.map (homOfLE h)).hom (basisAt W r hi b s i) = basisAt W r hi b t i :=
  congrArg (fun f ↦ f.hom (b i)) (transport_naturality W r hi s t h)

variable (hz : ∀ t ∉ I, Subsingleton (W.obj t))

private def inclApp (i : ι) (t : T) : (intervalModule k I hI).obj t ⟶ W.obj t := by
  classical
  by_cases ht : t ∈ I
  · let eval := LinearMap.proj (R := k) (φ := fun _ : PLift (t ∈ I) ↦ k) ⟨ht⟩
    exact ModuleCat.ofHom (eval.smulRight (basisAt W r hi b ⟨t, ht⟩ i))
  · exact 0

private lemma inclApp_apply (i : ι) (t : T) (ht : t ∈ I) (a : (intervalModule k I hI).obj t) :
    (inclApp W hI r hi b i t).hom a = a ⟨ht⟩ • basisAt W r hi b ⟨t, ht⟩ i := by
  classical
  simp [inclApp, ht]
  rfl

private def incl (i : ι) : intervalModule k I hI ⟶ W where
  app := inclApp W hI r hi b i
  naturality {s t} f := by
    classical
    apply ModuleCat.hom_ext
    ext a : 1
    change (inclApp W hI r hi b i t).hom (((intervalModule k I hI).map f).hom a) =
      (W.map f).hom ((inclApp W hI r hi b i s).hom a)
    by_cases ht : t ∈ I
    · by_cases hs : s ∈ I
      · rw [inclApp_apply _ _ _ _ _ _ _ ht, inclApp_apply _ _ _ _ _ _ _ hs, map_smul]
        have scal : ((intervalModule k I hI).map f).hom a ⟨ht⟩ = a ⟨hs⟩ := by
          change (if h : s ∈ I then a ⟨h⟩ else 0) = a ⟨hs⟩
          simp [hs]
        exact congrArg₂ (fun (z : k) (w : W.obj t) ↦ z • w) scal
          (basisAt_naturality W r hi b ⟨s, hs⟩ ⟨t, ht⟩ (leOfHom f) i).symm
      · have ha : a = 0 := funext fun j ↦ (hs j.down).elim
        simp [ha]
    · have := hz t ht
      exact Subsingleton.elim ..

include hz hi in
/-- **Splitting a persistence module into copies of a single interval.** Let $W$ be a persistence
module of vector spaces over a field $k$, indexed by a linearly ordered set $T$. Let $I$ be a
nonempty interval in $T$: it contains every index between any two of its elements. Suppose
$W_t=0$ for $t\notin I$ and the structure map $W_s\to W_t$ is invertible whenever $s\le t$ in
$I$. Fix $r\in I$ and a basis $(b_i)_{i\in B}$ of $W_r$. There is an isomorphism of persistence
modules

$$
\bigoplus_{i\in B} k_I\;\cong\; W
$$

that sends $1$ in the $i$-th summand at $r$ to $b_i$. Each copy of $k_I$ is $k$ on $I$ with
identity maps there, zero off $I$, and has zero maps across its boundary. The basis may be empty
or infinite.

Source: M. B. Botnan and W. Crawley-Boevey, *Decomposition of persistence modules*,
[arXiv:1811.08946v3, §2.1, p. 4](https://arxiv.org/pdf/1811.08946v3#page=4), for the
definition of the rank-one interval module over a poset.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[arXiv:1605.09726v4, Lemma 5.5 and proof, p. 16](https://arxiv.org/pdf/1605.09726v4#page=16),
for the splitting of their block submodule of an exact pointwise finite-dimensional
bimodule into block summands using a finite basis of its chosen complement. The result for
any linearly ordered index, an arbitrary basis at a prescribed fibre, and the displayed
normalization at that fibre is derived here. -/
theorem exists_intervalCopiesIso :
    let F := fun _ : ι ↦ intervalModule k I hI
    ∃ e : (∐ F) ≅ W, ∀ i, ((Sigma.ι F i ≫ e.hom).app r.val).hom (fun _ ↦ 1) = b i := by
  classical
  let F := fun _ : ι ↦ intervalModule k I hI
  let a : ∐ F ⟶ W := Sigma.desc (incl W hI r hi b hz)
  have hι (t : T) (i : ι) : (Sigma.ι F i).app t ≫ a.app t = inclApp W hI r hi b i t :=
    NatTrans.congr_app (Sigma.ι_comp_desc (incl W hI r hi b hz) i) t
  -- Inside the interval, send a basis vector back to the generator of its summand.
  -- Outside, every summand and the target fibre are zero.
  have : ∀ t, IsIso (a.app t) := by
    intro t
    by_cases ht : t ∈ I
    · let B := basisAt W r hi b ⟨t, ht⟩
      let one : (intervalModule k I hI).obj t := fun _ ↦ (1 : k)
      let v := fun i ↦ ((Sigma.ι F i).app t).hom one
      let g : W.obj t ⟶ (∐ F).obj t := ModuleCat.ofHom (B.constr k v)
      have hv (i : ι) : (a.app t).hom (v i) = B i := by
        exact (congrArg (fun f ↦ f.hom one) (hι t i)).trans
          ((inclApp_apply W hI r hi b i t ht one).trans (one_smul ..))
      have hg (i : ι) : g.hom (B i) = v i := B.constr_basis k v i
      refine ⟨g, ?_, ?_⟩
      · apply colimit_obj_ext (H := Discrete.functor F)
        rintro ⟨i⟩
        apply ModuleCat.hom_ext
        ext x : 1
        change g.hom ((a.app t).hom (((Sigma.ι F i).app t).hom x)) = ((Sigma.ι F i).app t).hom x
        have hx : x = x ⟨ht⟩ • one := funext fun j ↦ (mul_one _).symm
        conv_lhs => rw [hx]
        simp only [map_smul]
        change x ⟨ht⟩ • g.hom ((a.app t).hom (v i)) = _
        rw [hv, hg]
        exact (map_smul ((Sigma.ι F i).app t).hom _ one).symm.trans
          (congrArg ((Sigma.ι F i).app t).hom hx.symm)
      · apply ModuleCat.hom_ext
        apply B.ext
        intro i
        change (a.app t).hom (g.hom (B i)) = B i
        rw [hg, hv]
    · have := hz t ht
      refine ⟨0, ?_, ?_⟩
      · apply colimit_obj_ext (H := Discrete.functor F)
        rintro ⟨i⟩
        apply ModuleCat.hom_ext
        ext x : 1
        have hx : x = 0 := funext fun j ↦ (ht j.down).elim
        simp [hx]
      · apply ModuleCat.hom_ext
        ext
        apply Subsingleton.elim
  have := NatIso.isIso_of_isIso_app a
  refine ⟨asIso a, fun i ↦ ?_⟩
  change ((Sigma.ι F i).app r.val ≫ a.app r.val).hom _ = b i
  rw [hι]
  refine (inclApp_apply W hI r hi b i r.val r.2 (fun _ ↦ 1)).trans ?_
  rw [one_smul]
  have self : (transport W r hi r).hom = 𝟙 (W.obj r.val) :=
    (up W hi r (max r r) (le_max_left ..)).hom_inv_id
  change (transport W r hi r).hom.hom (b i) = b i
  rw [self]
  rfl

end MathlibExt.Topology.TDA.IntervalCopies
