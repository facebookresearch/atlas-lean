/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialShortExactKernelBondingLifts
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Native sequential limit epimorphisms from actual kernel bonding epimorphisms

For a native short exact $R$-module diagram $0\to K\to M\to I\to0$ on
$\mathbb N^{\mathrm{op}}$, assume the actual maps $K_{r+1}\to K_r$ are epic.
The finite-error correction criterion gives compatible middle lifts of every
compatible target family. Mathlib's native type-limit constructor and the native
limit comparison for the forgetful functor realize those same families in the
actual module limits. Consequently the original native map
$\varprojlim M\to\varprojlim I$ is epic.

The actual kernel condition is an input on the diagram maps. No surjectivity of
the limit map, derived-limit vanishing or cochain model is assumed or constructed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

variable {R : Type*} [Ring R]

/-- **Consecutive compatibility gives every original tower square.** Let $R$
be a ring and $F:\mathbb N^{\mathrm{op}}\to R\text{-}\mathrm{Mod}$ a module tower.
If $y_r\in F_r$ satisfy $F(r+1\to r)y_{r+1}=y_r$, then
$F(f)y_r=y_s$ for every original arrow $f:r\to s$.

Source: derived here. -/
lemma originalSequentialValues_compatible_all_arrows
    (F : OrderDual ℕ ⥤ ModuleCat R) (y : ∀ r : ℕ, F.obj (r : OrderDual ℕ))
    (hy : ∀ r, F.map (originalSequentialBondArrow r) (y (r + 1)) = y r) :
    ∀ (r s : OrderDual ℕ) (f : r ⟶ s), F.map f (y (r : ℕ)) = y (s : ℕ) := by
  intro r s f
  have hrs : (s : ℕ) ≤ (r : ℕ) := leOfHom f
  have hall : ∀ t : ℕ, (s : ℕ) ≤ t → ∀ g : (t : OrderDual ℕ) ⟶ s,
      F.map g (y t) = y (s : ℕ) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro g
      have hg : g = 𝟙 s := Subsingleton.elim _ _
      simp only [hg, F.map_id]
    | succ t ht ih =>
      intro g
      let a : (t : OrderDual ℕ) ⟶ s := homOfLE ht
      have hg : originalSequentialBondArrow t ≫ a = g := Subsingleton.elim _ _
      rw [← hg, F.map_comp]
      change F.map a (F.map (originalSequentialBondArrow t) (y (t + 1))) = y (s : ℕ)
      rw [hy t]
      exact ih a
  exact hall (r : ℕ) hrs f

/-- **Original module-limit projections detect element equality.** Let $R$ be
a ring and $F:\mathbb N^{\mathrm{op}}\to R\text{-}\mathrm{Mod}$ a module tower,
with native limit $L$ and original projections $\pi_r:L\to F_r$. For $x,y\in L$,
$(\forall r,\ \pi_r(x)=\pi_r(y))\ \Longrightarrow\ x=y$. The native forgetful
limit comparison supplies this original coordinate criterion.

Source: derived here. -/
lemma nativeModuleSequentialLimit_ext (F : OrderDual ℕ ⥤ ModuleCat R)
    (x y : limit F) (h : ∀ r, limit.π F r x = limit.π F r y) : x = y := by
  let e := preservesLimitIso (forget (ModuleCat R)) F
  have he : e.hom x = e.hom y := by
    apply Types.limit_ext (F ⋙ forget (ModuleCat R))
    intro r
    have hx := congrArg
      (fun f : (forget (ModuleCat R)).obj (limit F) ⟶ (F ⋙ forget (ModuleCat R)).obj r => f x)
      (preservesLimitIso_hom_π (forget (ModuleCat R)) F r)
    have hy := congrArg
      (fun f : (forget (ModuleCat R)).obj (limit F) ⟶ (F ⋙ forget (ModuleCat R)).obj r => f y)
      (preservesLimitIso_hom_π (forget (ModuleCat R)) F r)
    change limit.π (F ⋙ forget (ModuleCat R)) r (e.hom x) = limit.π F r x at hx
    change limit.π (F ⋙ forget (ModuleCat R)) r (e.hom y) = limit.π F r y at hy
    exact hx.trans ((h r).trans hy.symm)
  have hxy := congrArg e.inv he
  have hx : e.inv (e.hom x) = x := congrArg
    (fun f : (forget (ModuleCat R)).obj (limit F) ⟶ (forget (ModuleCat R)).obj (limit F) => f x)
    e.hom_inv_id
  have hy : e.inv (e.hom y) = y := congrArg
    (fun f : (forget (ModuleCat R)).obj (limit F) ⟶ (forget (ModuleCat R)).obj (limit F) => f y)
    e.hom_inv_id
  exact hx.symm.trans (hxy.trans hy)

/-- **Epic actual kernel bonds make the original native limit map epic.** Let
$R$ be a ring and $S=(0\to K\xrightarrow{i}M\xrightarrow{p}I\to0)$ an actual
short exact module tower on $\mathbb N^{\mathrm{op}}$. If every original map
$K_{r+1}\to K_r$ is epic, then
$\operatorname{Epi}(\operatorname{limMap}(S.g):\varprojlim M\to\varprojlim I)$.
No limit-map epimorphism or derived-limit vanishing is an input.

Source: derived here. -/
lemma nativeSequentialLimitMap_epi_of_epi_kernel_bonds
    (S : ShortComplex (OrderDual ℕ ⥤ ModuleCat R)) (hS : S.ShortExact)
    (hkernel : ∀ r, Epi (S.X₁.map (originalSequentialBondArrow r))) :
    Epi (limMap S.g) := by
  apply (ModuleCat.epi_iff_surjective (limMap S.g)).2
  intro x
  let xv (r : ℕ) := limit.π S.X₃ (r : OrderDual ℕ) x
  have hx : ∀ r, S.X₃.map (originalSequentialBondArrow r) (xv (r + 1)) = xv r := by
    intro r
    have h := congrArg
      (fun f : limit S.X₃ ⟶ S.X₃.obj (r : OrderDual ℕ) => f.hom x)
      (limit.w S.X₃ (originalSequentialBondArrow r))
    exact h
  obtain ⟨y, hy, hybond⟩ := originalSequentialShortExact_compatibleLifts S hS xv hx hkernel
  let yt : ∀ r : OrderDual ℕ, (S.X₂ ⋙ forget (ModuleCat R)).obj r := fun r => y (r : ℕ)
  have hyt : ∀ (r s : OrderDual ℕ) (f : r ⟶ s),
      (S.X₂ ⋙ forget (ModuleCat R)).map f (yt r) = yt s :=
    originalSequentialValues_compatible_all_arrows S.X₂ y hybond
  let t := Types.Limit.mk (S.X₂ ⋙ forget (ModuleCat R)) yt hyt
  let e := preservesLimitIso (forget (ModuleCat R)) S.X₂
  let z : limit S.X₂ := e.inv t
  have hz : ∀ r : OrderDual ℕ, limit.π S.X₂ r z = y (r : ℕ) := by
    intro r
    have h := congrArg
      (fun f : limit (S.X₂ ⋙ forget (ModuleCat R)) ⟶ (S.X₂ ⋙ forget (ModuleCat R)).obj r => f t)
      (preservesLimitIso_inv_π (forget (ModuleCat R)) S.X₂ r)
    change limit.π S.X₂ r (e.inv t) =
      limit.π (S.X₂ ⋙ forget (ModuleCat R)) r t at h
    exact h.trans (Types.Limit.π_mk (S.X₂ ⋙ forget (ModuleCat R)) yt hyt r)
  refine ⟨z, ?_⟩
  apply nativeModuleSequentialLimit_ext S.X₃
  intro r
  have h := congrArg
    (fun f : limit S.X₂ ⟶ S.X₃.obj r => f.hom z) (limMap_π S.g r)
  change limit.π S.X₃ r ((limMap S.g) z) =
    (S.g.app r) (limit.π S.X₂ r z) at h
  rw [hz r, hy (r : ℕ)] at h
  exact h

end CategoryTheory.Limits
