/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.TateCohomology.FiniteCyclic
public import Mathlib.RepresentationTheory.FiniteIndex

/-!
# Shapiro's lemma for Tate cohomology in degrees `0` and `-1`

Let `k` be a commutative ring, `G` a finite group, `H ≤ G` a subgroup and `B` a `k`-linear
`H`-representation. This file gives Shapiro's isomorphisms `Ĥ⁰(G, Coind_H^G B) ≅ Ĥ⁰(H, B)` and
`Ĥ⁻¹(G, Coind_H^G B) ≅ Ĥ⁻¹(H, B)` on Mathlib's Tate cohomology `tateCohomology`.

## Main results

* `TateCohomology.coindIsoZero`: the isomorphism in degree `0`. Through
  `TateCohomology.zeroBridge`, `Ĥ⁰` is the quotient of the invariants by the image of the norm map.
  Evaluation at `1` identifies the `G`-invariants of `Coind_H^G B` with the `H`-invariants of `B`,
  and it carries the image of the norm map of `G` onto the image of the norm map of `H`: for
  `f : Coind_H^G B`, the sum `∑ g, f g` is `N_H (∑ f (σ⁻¹))` over representatives `σ` of `G ⧸ H`,
  and `N_H b` is the image of the function supported on `H` sending `h` to `h • b`
  (`Rep.indToCoindAux`).
* `TateCohomology.coindIsoNegOne`: the isomorphism in degree `-1`. Through
  `TateCohomology.negOneBridge`, `Ĥ⁻¹` is the kernel of the norm map modulo the span `I` of the
  elements `g • a - a`. The map `f ↦ ∑ f (σ⁻¹)` and the function supported on `H` above are inverse
  to each other modulo `I` on these kernels.

## Scope

Degrees `0` and `-1` only. Not covered: naturality in `B`, and the compatibility with the
connecting homomorphisms `TateCohomology.δ`. Degrees `≥ 1` are `TateCohomology.coindIso` and degrees
`≤ -2` are `TateCohomology.coindIsoNeg`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic
  edition 2.3: Chapter I, §6, the Remark after Proposition (1.6.4), p. 63 (not read; unverified).
-/

-- The isomorphism is assembled from private helpers, so the definitions here are not exposed.
public section

universe u

open CategoryTheory Rep

namespace TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] {H : Subgroup G}

omit [Fintype G] in
-- `(σ, h) ↦ h * σ.out⁻¹` is a bijection `(G ⧸ H) × H → G`.
private lemma bijective_mul_out_inv :
    Function.Bijective (fun p : (G ⧸ H) × H => (p.2 : G) * (p.1.out : G)⁻¹) := by
  constructor
  · rintro ⟨q, h⟩ ⟨q', h'⟩ hq
    simp only at hq
    have hqq : q = q' := by
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
      have : (q.out : G)⁻¹ * q'.out = (h : G)⁻¹ * h' :=
        calc (q.out : G)⁻¹ * q'.out = (h : G)⁻¹ * ((h : G) * (q.out : G)⁻¹) * q'.out := by group
          _ = (h : G)⁻¹ * ((h' : G) * (q'.out : G)⁻¹) * q'.out := by rw [hq]
          _ = (h : G)⁻¹ * h' := by group
      rw [this]
      exact H.mul_mem (H.inv_mem h.2) h'.2
    subst hqq
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel hq))
  · intro g
    obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
    exact ⟨((g⁻¹ : G), c), by simp [hc]⟩

variable [Fintype H] (B : Rep.{u} k H)

open scoped Classical in
-- For `f : Coind_H^G B`, `∑ g, f g = N_H (∑ σ, f σ.out⁻¹)`.
private lemma sum_coind_eq_norm (f : coind H.subtype B) :
    ∑ g : G, f.1 g = B.ρ.norm (∑ q : G ⧸ H, f.1 (q.out : G)⁻¹) := by
  rw [← Fintype.sum_bijective _ bijective_mul_out_inv
    (fun p : (G ⧸ H) × H => f.1 ((p.2 : G) * (p.1.out : G)⁻¹)) _ (fun _ => rfl),
    Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Representation.norm]
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun h _ => f.2 h _

omit [Fintype H] in
-- The norm of `f : Coind_H^G B` is the constant function `∑ g, f g`.
private lemma coind_norm_apply (f : coind H.subtype B) (x : G) :
    ((coind H.subtype B).ρ.norm f).1 x = ∑ g : G, f.1 g := by
  have : ((coind H.subtype B).ρ.norm f).1 = ∑ g : G, ((coind H.subtype B).ρ g f).1 := by
    simp [Representation.norm]
  rw [this, Finset.sum_apply]
  exact Fintype.sum_equiv (Equiv.mulLeft x) _ (fun g => f.1 g) (fun _ => rfl)

omit [Fintype G] [Fintype H] in
-- A `G`-invariant `f : Coind_H^G B` is constant.
private lemma coind_apply_eq_of_mem_invariants {f : coind H.subtype B}
    (hf : f ∈ (coind H.subtype B).ρ.invariants) (x : G) : f.1 x = f.1 1 := by
  have := congrArg (fun f' : coind H.subtype B => f'.1 1) (hf x)
  rw [← this]
  change f.1 x = f.1 (1 * x)
  rw [one_mul]

omit [Fintype G] [Fintype H] in
-- Evaluation at `1` identifies the `G`-invariants of `Coind_H^G B` with the `H`-invariants of `B`.
private noncomputable def coindInvariantsEquiv :
    (coind H.subtype B).ρ.invariants ≃ₗ[k] B.ρ.invariants where
  toFun f := ⟨f.1.1 1, fun h => by
    have h1 := f.1.2 h 1
    simp only [Subgroup.coe_subtype, mul_one] at h1
    rw [← h1]
    exact coind_apply_eq_of_mem_invariants B f.2 _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun b := ⟨⟨fun _ => b.1, fun h _ => (b.2 h).symm⟩, fun _ => rfl⟩
  left_inv f := Subtype.ext (Subtype.ext (funext fun x =>
    (coind_apply_eq_of_mem_invariants B f.2 x).symm))
  right_inv _ := rfl

omit [Fintype H] in
-- The same identification, on the kernels of the zeroth differentials.
private noncomputable def kerD₀₁CoindEquiv :
    LinearMap.ker (groupCohomology.d₀₁ (coind H.subtype B)).hom ≃ₗ[k]
      LinearMap.ker (groupCohomology.d₀₁ B).hom :=
  (LinearEquiv.ofEq _ _ (groupCohomology.d₀₁_ker_eq_invariants _)).trans
    ((coindInvariantsEquiv B).trans
      (LinearEquiv.ofEq _ _ (groupCohomology.d₀₁_ker_eq_invariants _).symm))

-- The identification carries the image of the norm of `G` onto the image of the norm of `H`.
private lemma map_range_zeroSC :
    (LinearMap.range (zeroSC (coind H.subtype B)).moduleCatToCycles).map
      (kerD₀₁CoindEquiv B).toLinearMap = LinearMap.range (zeroSC B).moduleCatToCycles := by
  classical
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    refine ⟨∑ q : G ⧸ H, f.1 (q.out : G)⁻¹, Subtype.ext ?_⟩
    change B.ρ.norm _ = ((coind H.subtype B).ρ.norm f).1 1
    rw [coind_norm_apply, sum_coind_eq_norm]
  · rintro ⟨b, rfl⟩
    let f : coind H.subtype B := ⟨indToCoindAux B 1 b, fun h x => by simp⟩
    refine ⟨_, ⟨f, rfl⟩, Subtype.ext ?_⟩
    change ((coind H.subtype B).ρ.norm f).1 1 = B.ρ.norm b
    rw [coind_norm_apply, ← Fintype.sum_subtype_add_sum_subtype (· ∈ H),
      Fintype.sum_eq_zero (fun x : {g // g ∉ H} => f.1 x) (fun x => indToCoindAux_of_not_rel _ _ _
        fun hr => x.2 (by simpa using QuotientGroup.rightRel_apply.1 hr)), add_zero]
    simp only [Representation.norm]
    rw [LinearMap.sum_apply]
    have key : ∀ h : H, f.1 h = B.ρ h b := fun h => by
      simpa using indToCoindAux_mul_snd (A := B) 1 1 b h
    simp only [key]
    convert rfl

-- In Lean, the coinduced representation is `Rep.coind H.subtype B`, and the identifications of
-- `Ĥ⁰` with the invariants modulo the image of the norm map are `TateCohomology.zeroBridge`.
variable (H) in
/-- **Shapiro's lemma for Tate cohomology in degree zero.** Let $k$ be a commutative ring, $G$ a
finite group, $H$ a subgroup of $G$ and $B$ a $k$-linear representation of $H$. This is an
isomorphism $\hat{H}^0(G, \operatorname{Coind}_H^G B) \cong \hat{H}^0(H, B)$ of $k$-modules between
Tate cohomology groups, where $\operatorname{Coind}_H^G B$ is the representation of $G$ coinduced
from $B$. Under the identifications of $\hat{H}^0$ with the invariants modulo the image of the norm
map, it is induced by evaluating a $G$-invariant function $f \in \operatorname{Coind}_H^G B$ at $1$.

Source: J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic
edition, version 2.3 (May 2020), Chapter I, §6, the Remark after Proposition (1.6.4),
p. 63 (not read; unverified), which states Shapiro's isomorphism in every degree $n \in \mathbb{Z}$
for finite $G$; the description in degree $0$ through invariants and norms is derived here. -/
noncomputable def coindIsoZero :
    tateCohomology (coind H.subtype B) 0 ≅ tateCohomology B 0 :=
  zeroBridge (coind H.subtype B) ≪≫ (zeroSC _).moduleCatHomologyIso ≪≫
    (Submodule.Quotient.equiv _ _ (kerD₀₁CoindEquiv B) (map_range_zeroSC B)).toModuleIso ≪≫
    (zeroSC B).moduleCatHomologyIso.symm ≪≫ (zeroBridge B).symm

/-! ### Degree `-1` -/

section NegOne

open Representation

open Classical in
-- The projection `Coind_H^G B → B`, `f ↦ ∑ σ, f σ.out⁻¹` over `σ : G ⧸ H`.
private noncomputable def coindProj : coind H.subtype B →ₗ[k] B where
  toFun f := ∑ q : G ⧸ H, f.1 (q.out : G)⁻¹
  map_add' f f' := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum]

omit [Fintype H] in
open Classical in
private lemma coindProj_apply (f : coind H.subtype B) :
    coindProj B f = ∑ q : G ⧸ H, f.1 (q.out : G)⁻¹ :=
  rfl

open Classical in
-- The section `B → Coind_H^G B`, `b ↦ (h ↦ h • b on H, 0 elsewhere)`.
private noncomputable def coindSec : B →ₗ[k] coind H.subtype B :=
  (indToCoindAux B 1).codRestrict _ fun _ _ _ => by simp

omit [Fintype G] [Fintype H] in
open Classical in
private lemma coindSec_apply_mul (h : H) (x : G) (b : B) :
    (coindSec B b).1 (h * x) = B.ρ h ((coindSec B b).1 x) :=
  indToCoindAux_mul_snd _ _ _ _

omit [Fintype G] [Fintype H] in
open Classical in
private lemma coindSec_apply_one (b : B) : (coindSec B b).1 1 = b :=
  indToCoindAux_self _ _

omit [Fintype G] [Fintype H] in
open Classical in
private lemma coindSec_apply_of_notMem {x : G} (hx : x ∉ H) (b : B) :
    (coindSec B b).1 x = 0 :=
  indToCoindAux_of_not_rel _ _ _ fun hr => hx (by simpa using QuotientGroup.rightRel_apply.1 hr)

omit [Fintype G] [Fintype H] in
private lemma coindSec_apply_of_mem (h : H) (b : B) : (coindSec B b).1 h = B.ρ h b := by
  have := coindSec_apply_mul B h 1 b
  rwa [mul_one, coindSec_apply_one] at this

-- `∑ g, (coindSec b) g = N_H b`.
private lemma sum_coindSec (b : B) : ∑ g : G, (coindSec B b).1 g = B.ρ.norm b := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ H),
    Fintype.sum_eq_zero (fun x : {g // g ∉ H} => (coindSec B b).1 x)
      (fun x => coindSec_apply_of_notMem B x.2 b), add_zero]
  simp only [Representation.norm]
  rw [LinearMap.sum_apply]
  simp only [fun h : H => coindSec_apply_of_mem B h b]
  convert rfl

omit [Fintype G] [Fintype H] in
open Classical in
-- `coindSec` intertwines `H` acting on `B` with `H ≤ G` acting on `Coind_H^G B`.
private lemma coindSec_ρ (h : H) (b : B) :
    coindSec B (B.ρ h b) = (coind H.subtype B).ρ h (coindSec B b) := by
  refine Subtype.ext (funext fun x => ?_)
  change indToCoindAux B 1 (B.ρ h b) x = indToCoindAux B 1 b (x * h)
  rw [← indToCoindAux_fst_mul_inv, one_mul, ← indToCoindAux_mul_fst (s := h) (h : G)⁻¹,
    mul_inv_cancel]

omit [Fintype H] in
-- The projection carries `I_G (Coind_H^G B)` into `I_H B`.
private lemma coindProj_ker_le :
    Coinvariants.ker (coind H.subtype B).ρ ≤ (Coinvariants.ker B.ρ).comap (coindProj B) := by
  classical
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun gf => ?_)
  obtain ⟨g, f⟩ := gf
  have hc : ∀ q : G ⧸ H, ∃ c : H, ((g⁻¹ • q).out : G) = g⁻¹ * q.out * c := fun q => by
    have : g⁻¹ • q = ((g⁻¹ * q.out : G) : G ⧸ H) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    rw [this]
    exact QuotientGroup.mk_out_eq_mul H _
  choose c hc using hc
  have key : ∀ q : G ⧸ H, ((coind H.subtype B).ρ g f).1 (q.out : G)⁻¹ =
      B.ρ (c q) (f.1 ((g⁻¹ • q).out : G)⁻¹) := fun q => by
    rw [← f.2 (c q)]
    change f.1 ((q.out : G)⁻¹ * g) = f.1 ((c q : G) * ((g⁻¹ • q).out : G)⁻¹)
    rw [hc q]
    group
  have hperm : ∑ q : G ⧸ H, f.1 ((g⁻¹ • q).out : G)⁻¹ = ∑ q : G ⧸ H, f.1 (q.out : G)⁻¹ :=
    Fintype.sum_equiv (MulAction.toPerm (g⁻¹ : G)) _ _ (fun _ => rfl)
  dsimp only
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, coindProj_apply, coindProj_apply]
  simp only [key]
  rw [← hperm, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun q _ => Coinvariants.mem_ker_of_eq (c q) _ _ rfl

omit [Fintype G] [Fintype H] in
-- The section carries `I_H B` into `I_G (Coind_H^G B)`.
private lemma coindSec_ker_le :
    Coinvariants.ker B.ρ ≤ (Coinvariants.ker (coind H.subtype B).ρ).comap (coindSec B) := by
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun hb => ?_)
  obtain ⟨h, b⟩ := hb
  refine Coinvariants.mem_ker_of_eq (h : G) (coindSec B b) _ ?_
  rw [map_sub, coindSec_ρ]

omit [Fintype H] in
-- `coindProj (coindSec b) ≡ b` modulo `I_H B`.
private lemma coindProj_coindSec_sub_mem (b : B) :
    coindProj B (coindSec B b) - b ∈ Coinvariants.ker B.ρ := by
  classical
  have h1 : ((((1 : G) : G ⧸ H).out : G))⁻¹ ∈ H := by
    simpa using QuotientGroup.eq.1 (QuotientGroup.out_eq' ((1 : G) : G ⧸ H))
  have hsum : coindProj B (coindSec B b) = (coindSec B b).1 (((1 : G) : G ⧸ H).out : G)⁻¹ := by
    rw [coindProj_apply]
    refine Finset.sum_eq_single ((1 : G) : G ⧸ H)
      (fun q _ hq => coindSec_apply_of_notMem B (fun hm => hq ?_) b) (by simp)
    rw [← QuotientGroup.out_eq' q, QuotientGroup.eq]
    simpa using hm
  rw [hsum, coindSec_apply_of_mem B ⟨_, h1⟩ b]
  exact Coinvariants.mem_ker_of_eq (⟨_, h1⟩ : H) b _ rfl

omit [Fintype H] in
open Classical in
-- `f = ∑ σ, σ.out • coindSec (f σ.out⁻¹)` over `σ : G ⧸ H`.
private lemma coind_eq_sum (f : coind H.subtype B) :
    f = ∑ q : G ⧸ H, (coind H.subtype B).ρ (q.out : G) (coindSec B (f.1 (q.out : G)⁻¹)) := by
  refine Subtype.ext (funext fun x => ?_)
  have hval : ∀ q : G ⧸ H,
      ((coind H.subtype B).ρ (q.out : G) (coindSec B (f.1 (q.out : G)⁻¹))).1 x =
        (coindSec B (f.1 (q.out : G)⁻¹)).1 (x * q.out) := fun _ => rfl
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
    Finset.sum_eq_single ((x⁻¹ : G) : G ⧸ H)]
  · obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul H x⁻¹
    rw [hval, hc]
    have hx : x * (x⁻¹ * (c : G)) = (c : G) := by group
    rw [hx, coindSec_apply_of_mem B c, ← f.2 c]
    change f.1 x = f.1 ((c : G) * (x⁻¹ * (c : G))⁻¹)
    group
  · intro q _ hq
    rw [hval]
    refine coindSec_apply_of_notMem B (fun hm => hq ?_) _
    rw [← QuotientGroup.out_eq' q, QuotientGroup.eq]
    simpa [mul_inv_rev] using H.inv_mem hm
  · simp

omit [Fintype H] in
-- `f ≡ coindSec (coindProj f)` modulo `I_G (Coind_H^G B)`.
private lemma sub_coindSec_coindProj_mem (f : coind H.subtype B) :
    f - coindSec B (coindProj B f) ∈ Coinvariants.ker (coind H.subtype B).ρ := by
  classical
  have hs : coindSec B (coindProj B f) = ∑ q : G ⧸ H, coindSec B (f.1 (q.out : G)⁻¹) := by
    rw [coindProj_apply, map_sum]
  have key : f - coindSec B (coindProj B f) = ∑ q : G ⧸ H,
      ((coind H.subtype B).ρ (q.out : G) (coindSec B (f.1 (q.out : G)⁻¹)) -
        coindSec B (f.1 (q.out : G)⁻¹)) := by
    rw [Finset.sum_sub_distrib, ← coind_eq_sum B f, hs]
  rw [key]
  exact Submodule.sum_mem _ fun q _ => Coinvariants.mem_ker_of_eq (q.out : G) _ _ rfl

-- If the norm of `G` vanishes at `f`, the norm of `H` vanishes at `coindProj f`.
private lemma norm_coindProj {f : coind H.subtype B} (hf : (coind H.subtype B).ρ.norm f = 0) :
    B.ρ.norm (coindProj B f) = 0 := by
  have h1 : ((coind H.subtype B).ρ.norm f).1 1 = 0 := by
    rw [hf]
    rfl
  rw [coind_norm_apply, sum_coind_eq_norm] at h1
  rw [coindProj_apply]
  exact h1

private lemma norm_coindSec {b : B} (hb : B.ρ.norm b = 0) :
    (coind H.subtype B).ρ.norm (coindSec B b) = 0 :=
  Subtype.ext (funext fun x => by rw [coind_norm_apply, sum_coindSec, hb]; rfl)

omit [Fintype G] in
-- The cycles of `negOneSC A` that are boundaries are those in the span of the `g • a - a`.
private lemma range_negOneSC_toCycles {G' : Type u} [Group G'] [Fintype G'] (A : Rep.{u} k G') :
    LinearMap.range (negOneSC A).moduleCatToCycles =
      (Coinvariants.ker A.ρ).comap (LinearMap.ker (negOneSC A).g.hom).subtype := by
  rw [← groupHomology.range_d₁₀_eq_coinvariantsKer]
  ext y
  simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩

-- The kernel of the norm of `G` on `Coind_H^G B` maps to the kernel of the norm of `H` on `B`.
private noncomputable def kerNormProj :
    LinearMap.ker (negOneSC (coind H.subtype B)).g.hom →ₗ[k] LinearMap.ker (negOneSC B).g.hom :=
  (coindProj B).restrict fun _ hf =>
    LinearMap.mem_ker.2 (norm_coindProj B (LinearMap.mem_ker.1 hf))

-- The kernel of the norm of `H` on `B` maps to the kernel of the norm of `G` on `Coind_H^G B`.
private noncomputable def kerNormSec :
    LinearMap.ker (negOneSC B).g.hom →ₗ[k] LinearMap.ker (negOneSC (coind H.subtype B)).g.hom :=
  (coindSec B).restrict fun _ hb =>
    LinearMap.mem_ker.2 (norm_coindSec B (LinearMap.mem_ker.1 hb))

private lemma range_le_comap_kerNormProj :
    LinearMap.range (negOneSC (coind H.subtype B)).moduleCatToCycles ≤
      (LinearMap.range (negOneSC B).moduleCatToCycles).comap (kerNormProj B) := by
  rw [range_negOneSC_toCycles, range_negOneSC_toCycles]
  exact fun y hy => coindProj_ker_le B hy

private lemma range_le_comap_kerNormSec :
    LinearMap.range (negOneSC B).moduleCatToCycles ≤
      (LinearMap.range (negOneSC (coind H.subtype B)).moduleCatToCycles).comap (kerNormSec B) := by
  rw [range_negOneSC_toCycles, range_negOneSC_toCycles]
  exact fun y hy => coindSec_ker_le B hy

-- `kerNormProj` and `kerNormSec` induce inverse maps on the quotients by the boundaries.
private noncomputable def negOneQuotEquiv :
    (LinearMap.ker (negOneSC (coind H.subtype B)).g.hom ⧸
        LinearMap.range (negOneSC (coind H.subtype B)).moduleCatToCycles) ≃ₗ[k]
      (LinearMap.ker (negOneSC B).g.hom ⧸ LinearMap.range (negOneSC B).moduleCatToCycles) :=
  LinearEquiv.ofLinearMap
    (Submodule.mapQ _ _ (kerNormProj B) (range_le_comap_kerNormProj B))
    (Submodule.mapQ _ _ (kerNormSec B) (range_le_comap_kerNormSec B))
    (Submodule.linearMap_qext _ (LinearMap.ext fun y => by
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
        Submodule.mapQ_apply, LinearMap.id_comp]
      refine (Submodule.Quotient.eq _).2 ?_
      rw [range_negOneSC_toCycles]
      exact coindProj_coindSec_sub_mem B y.1))
    (Submodule.linearMap_qext _ (LinearMap.ext fun y => by
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
        Submodule.mapQ_apply, LinearMap.id_comp]
      refine (Submodule.Quotient.eq _).2 ?_
      rw [range_negOneSC_toCycles]
      have := Submodule.neg_mem _ (sub_coindSec_coindProj_mem B y.1)
      rw [neg_sub] at this
      exact this))

end NegOne

variable (H) in
/-- **Shapiro's lemma for Tate cohomology in degree `-1`.** Let `k` be a commutative ring, `G` a
finite group, `H` a subgroup and `B` a `k`-linear representation of `H`. This is an isomorphism
`Ĥ⁻¹(G, Coind_H^G B) ≅ Ĥ⁻¹(H, B)` of `k`-modules between Mathlib's Tate cohomology groups, where
`Coind_H^G B` is `Rep.coind H.subtype B`. Under the identifications `TateCohomology.negOneBridge`
of `Ĥ⁻¹` with the kernel of the norm map modulo the span of the elements `g • a - a`, it is induced
by the map `Coind_H^G B → B` sending `f` to `∑ σ, f σ⁻¹`, the sum over a set of representatives
`σ` of the left cosets `G ⧸ H`.

Source: J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic
edition, version 2.3 (May 2020), Chapter I, §6, the Remark after Proposition (1.6.4), p. 63, which
states Shapiro's isomorphism in every degree `n ∈ ℤ` for finite `G`; the description in degree
`-1` through norms and the elements `g • a - a` is derived here. -/
noncomputable def coindIsoNegOne :
    tateCohomology (coind H.subtype B) (-1) ≅ tateCohomology B (-1) :=
  negOneBridge (coind H.subtype B) ≪≫ (negOneSC _).moduleCatHomologyIso ≪≫
    (negOneQuotEquiv B).toModuleIso ≪≫ (negOneSC B).moduleCatHomologyIso.symm ≪≫
    (negOneBridge B).symm

end TateCohomology
