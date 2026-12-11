/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.TorsionFree
import MathlibExt.Algebra.Category.ModuleCat.FlatTensorAcyclic
import MathlibExt.Algebra.Category.ModuleCat.TensorBifunctor.Exact
import MathlibExt.Algebra.Homology.ChainComplex.TensorCoefficient.LongExact
import MathlibExt.CategoryTheory.Abelian.LeftDerived.Exactness
import MathlibExt.CategoryTheory.Abelian.LeftDerived.Isomorphism

/-!
# The torsion subgroups in the universal coefficient Tor term

For abelian groups, the two subgroup inclusions induce an isomorphism from the first Tor of
the torsion subgroups to the first Tor of the full groups. This is an isomorphism of bifunctors,
not a choice of direct-sum complements in the inputs. We prove it for modules over a Dedekind
domain, using the native Tor functor, which resolves its second argument.

## References

* A. Hatcher, *Algebraic Topology*, author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §3.A, Proposition 3A.5(3)–(4), printed
  pp. 265–266, following the universal coefficient sequence of Corollary 3A.4, p. 264.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex

universe u

noncomputable section

namespace ModuleCat.TorTorsion

variable {R : Type u} [CommRing R]

private abbrev tensor (M : (ModuleCat.{u} R)) := (ModuleCat.tensorBifunctorAt.{u, u, u} R).obj M

-- Work with the existing independent-universe tensor lemmas, then transport to Mathlib's Tor.
private def bridge (M : (ModuleCat.{u} R)) (n : ℕ) :
    (tensor M).leftDerived n ≅ (Tor (ModuleCat.{u} R) n).obj M :=
  NatIso.leftDerived ((ModuleCat.tensorBifunctorAtNativeIso R).app M) n

private lemma flat_right (M N : (ModuleCat.{u} R)) [Module.Flat R N] (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj M).obj N) :=
  (ModuleCat.FlatTensorAcyclic.isZero_leftDerived_obj R M N n).of_iso
    ((bridge M (n + 1)).app N).symm

private lemma flat_tensor (M N : (ModuleCat.{u} R)) [Module.Flat R M] (n : ℕ) :
    IsZero (((tensor M).leftDerived (n + 1)).obj N) := by
  have := ModuleCat.tensorBifunctorAt_obj_preservesHomology.{u, u, u} R M
  exact Functor.isZero_leftDerived_obj_succ_of_preservesHomology _ _ n

private lemma flat_left (M N : (ModuleCat.{u} R)) [Module.Flat R M] (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj M).obj N) :=
  (flat_tensor M N n).of_iso ((bridge M (n + 1)).app N).symm

private lemma right_inclusion (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    [Module.Flat R S.X₃]
    (M : (ModuleCat.{u} R)) (n : ℕ) : IsIso (((Tor (ModuleCat.{u} R) (n + 1)).obj M).map S.f) := by
  let T := (tensoringLeft (ModuleCat.{u} R)).obj M
  obtain ⟨_, hm⟩ := LeftDerivedDelta.LDexact_A T (n + 1) S hS
  obtain ⟨_, he⟩ := LeftDerivedDelta.LDexact_B T (n + 1) S hS
  have : Mono ((T.leftDerived (n + 1)).map S.f) :=
    hm.mono_g ((flat_right M S.X₃ (n + 1)).eq_of_src _ _)
  have : Epi ((T.leftDerived (n + 1)).map S.f) :=
    he.epi_f ((flat_right M S.X₃ n).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((T.leftDerived (n + 1)).map S.f)

private lemma coefficient_inclusion (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    [Module.Flat R S.X₃] (N : (ModuleCat.{u} R)) (n : ℕ) :
    IsIso ((NatTrans.leftDerived ((ModuleCat.tensorBifunctorAt R).map S.f) (n + 1)).app N) := by
  let P := projectiveResolution N
  let V := S.map (ChainComplex.TensorCoefficient.functor R P.complex)
  have hs : V.ShortExact := ChainComplex.TensorCoefficient.shortExact R P.complex (fun i ↦ by
    have : Projective (P.complex.X i) := inferInstance; infer_instance) S hS
  have hz (j : ℕ) : IsZero (V.X₃.homology (j + 1)) :=
    (flat_tensor S.X₃ N j).of_iso (P.isoLeftDerivedObj (tensor S.X₃) (j + 1)).symm
  have : Mono (homologyMap V.f (n + 1)) :=
    (hs.homology_exact₁ (n + 2) (n + 1) rfl).mono_g ((hz (n + 1)).eq_of_src _ _)
  have : Epi (homologyMap V.f (n + 1)) := (hs.homology_exact₂ (n + 1)).epi_f ((hz n).eq_of_tgt _ _)
  have hi : IsIso (homologyMap V.f (n + 1)) := isIso_of_mono_of_epi _
  rw [ProjectiveResolution.leftDerived_app_eq _ P]
  let e := P.isoLeftDerivedObj (tensor S.X₁) (n + 1) ≪≫ @asIso _ _ _ _ (homologyMap V.f (n + 1)) hi
    ≪≫ (P.isoLeftDerivedObj (tensor S.X₂) (n + 1)).symm
  exact e.isIso_hom

private lemma left_inclusion (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    [Module.Flat R S.X₃]
    (N : (ModuleCat.{u} R)) (n : ℕ) : IsIso (((Tor (ModuleCat.{u} R) (n + 1)).map S.f).app N) := by
  let e := ModuleCat.tensorBifunctorAtNativeIso R
  let α := (ModuleCat.tensorBifunctorAt R).map S.f
  let β := (tensoringLeft (ModuleCat.{u} R)).map S.f
  have h := NatIso.leftDerived_hom_naturality (e.app S.X₁) (e.app S.X₂) α β
    (e.hom.naturality S.f) (n + 1)
  have h' := NatTrans.congr_app h N
  change (α.leftDerived (n + 1)).app N ≫ ((bridge S.X₂ (n + 1)).app N).hom =
    ((bridge S.X₁ (n + 1)).app N).hom ≫ (β.leftDerived (n + 1)).app N at h'
  have : IsIso ((α.leftDerived (n + 1)).app N) := coefficient_inclusion S hS N n
  have : IsIso (((bridge S.X₁ (n + 1)).app N).hom ≫ (β.leftDerived (n + 1)).app N) :=
    h' ▸ inferInstanceAs (IsIso ((α.leftDerived (n + 1)).app N ≫ ((bridge S.X₂ (n + 1)).app N).hom))
  exact IsIso.of_isIso_comp_left ((bridge S.X₁ (n + 1)).app N).hom ((β.leftDerived (n + 1)).app N)

/-- **Inclusions with flat quotient preserve positive Tor in either argument.**
Suppose $0\to L\xrightarrow{i}M\to Q\to0$ is exact over a commutative ring, with $Q$ flat.
For every module $N$ and $k>0$, the maps $\operatorname{Tor}_k(L,N)\to\operatorname{Tor}_k(M,N)$
and $\operatorname{Tor}_k(N,L)\to\operatorname{Tor}_k(N,M)$ induced by $i$ are isomorphisms.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=275),
author's online edition, §3.A, proof of Proposition 3A.5(4), p. 266, for the integral torsion
subgroup and its torsion-free quotient in first Tor. The flat-quotient criterion in positive
degrees over commutative rings is derived here. -/
public theorem isIso_of_flat_quotient (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    [Module.Flat R S.X₃] (N : (ModuleCat.{u} R)) (n : ℕ) :
    IsIso (((Tor (ModuleCat.{u} R) (n + 1)).map S.f).app N) ∧
      IsIso (((Tor (ModuleCat.{u} R) (n + 1)).obj N).map S.f) :=
  ⟨left_inclusion S hS N n, right_inclusion S hS N n⟩

/-- **Positive Tor vanishes with a torsion-free argument over a Dedekind domain.**
For modules $M,N$ over a Dedekind domain $R$, if either module is torsion-free then
$\operatorname{Tor}^R_k(M,N)=0$ for every $k>0$. In particular this holds for any torsion-free
abelian group over the integers, without a finite-generation or freeness assumption.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=274),
author's online edition, §3.A, Proposition 3A.5(3), pp. 265–266, for first Tor of abelian groups.
The Dedekind-domain formulation in positive degrees is derived here. -/
public theorem isZero_of_torsionFree [IsDedekindDomain R] (M N : (ModuleCat.{u} R))
    (h : Module.IsTorsionFree R M ∨ Module.IsTorsionFree R N) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj M).obj N) := by
  rcases h with hm | hn
  · have : Module.Flat R M := IsDedekindDomain.flat_iff_torsion_eq_bot.mpr
      (Submodule.isTorsionFree_iff_torsion_eq_bot.mp hm)
    exact flat_left M N n
  · have : Module.Flat R N := IsDedekindDomain.flat_iff_torsion_eq_bot.mpr
      (Submodule.isTorsionFree_iff_torsion_eq_bot.mp hn)
    exact flat_right M N n

/-- **The total torsion submodule as a functor.**
For a commutative ring $R$, send each module $M$ to its submodule of elements killed by some
non-zero-divisor of $R$ and each linear map to its restriction. Over $\mathbb Z$ the result is
the subgroup of all elements of finite additive order, not just the part at a single prime.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=274),
author's online edition, §3.A, Proposition 3A.5(4), p. 265, uses the torsion subgroup. The
module-functor presentation over general commutative rings is derived here. -/
@[expose] public def torsionPart (R : Type u) [CommRing R] :
    ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj M := ModuleCat.of R (Submodule.torsion R M)
  map {M N} f := ModuleCat.ofHom ((f.hom.comp (Submodule.torsion R M).subtype).codRestrict _
    fun x ↦ by
      obtain ⟨a, ha⟩ := x.prop
      exact ⟨a, (f.hom.map_smul (a : R) x.val).symm.trans
        ((congrArg f.hom ha).trans f.hom.map_zero)⟩)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)

/-- **Natural inclusion of the total torsion submodule.**
The subgroup inclusions $T(M)\to M$ for abelian groups, or submodule inclusions over a
commutative ring, commute with all module maps. Each component sends an element to itself.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=275),
author's online edition, §3.A, proof of Proposition 3A.5(4), p. 266, for the subgroup inclusion.
Its packaging as a natural transformation of module functors is derived here. -/
@[expose] public def inclusion : torsionPart R ⟶ 𝟭 (ModuleCat.{u} R) where
  app M := ModuleCat.ofHom (Submodule.torsion R M).subtype
  naturality {_ _} _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

private def row (M : (ModuleCat.{u} R)) :=
  ShortComplex.mk (inclusion.app M) (ModuleCat.ofHom (Submodule.torsion R M).mkQ) (by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact (Submodule.Quotient.mk_eq_zero _).mpr x.prop)

private lemma row_exact (M : (ModuleCat.{u} R)) : (row M).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ _) Subtype.val_injective
    (Submodule.mkQ_surjective _)

private def compare (n : ℕ) :
    (torsionPart R).prod (torsionPart R) ⋙ Functor.uncurry.obj (Tor (ModuleCat.{u} R) (n + 1)) ⟶
      Functor.uncurry.obj (Tor (ModuleCat.{u} R) (n + 1)) where
  app V := (Functor.uncurry.obj (Tor (ModuleCat.{u} R) (n + 1))).map
    (inclusion.app V.1, inclusion.app V.2)
  naturality {V W} f := by
    let T := Functor.uncurry.obj (Tor (ModuleCat.{u} R) (n + 1))
    change T.map _ ≫ T.map _ = T.map _ ≫ T.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg; exact Prod.ext (inclusion.naturality f.1) (inclusion.naturality f.2)

/-- **Replacing one argument of positive Tor by its torsion submodule.**
For modules over a Dedekind domain, the inclusion of the torsion submodule of $M$ induces
isomorphisms on $\operatorname{Tor}_k(M,N)$ and $\operatorname{Tor}_k(N,M)$ from the corresponding
groups with $M$ replaced by $T(M)$, for every $k>0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=274),
author's online edition, §3.A, Proposition 3A.5(4) and its proof, pp. 265–266, gives the
first integral Tor comparison induced by the torsion subgroup. The two-variable versions
over Dedekind domains in positive degrees are derived here. -/
public theorem isIso_inclusion [IsDedekindDomain R] (M N : ModuleCat.{u} R) (n : ℕ) :
    IsIso (((Tor (ModuleCat.{u} R) (n + 1)).map (inclusion.app M)).app N) ∧
      IsIso (((Tor (ModuleCat.{u} R) (n + 1)).obj N).map (inclusion.app M)) := by
  have : Module.Flat R (row M).X₃ :=
    IsDedekindDomain.flat_iff_torsion_eq_bot.mpr Submodule.QuotientTorsion.torsion_eq_bot
  exact isIso_of_flat_quotient (row M) (row_exact M) N n

private lemma compare_isIso [IsDedekindDomain R] (n : ℕ) (M N : ModuleCat.{u} R) :
    IsIso ((compare (R := R) n).app (M, N)) := by
  let T := Tor (ModuleCat.{u} R) (n + 1)
  have h₁ := (isIso_inclusion M ((torsionPart R).obj N) n).1
  have h₂ := (isIso_inclusion N M n).2
  change IsIso ((T.map (inclusion.app M)).app ((torsionPart R).obj N) ≫
    (T.obj M).map (inclusion.app N))
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂

/-- **Both torsion inclusions induce a natural isomorphism on positive Tor.**
For $k>0$, the two inclusions give a natural isomorphism
$\operatorname{Tor}^R_k(T(M),T(N))\cong\operatorname{Tor}^R_k(M,N)$ over a Dedekind domain $R$.
In particular, the first integral Tor term in the universal coefficient sequence depends only on
the torsion subgroups of both abelian groups. No splitting of either inclusion is required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=274),
author's online edition, §3.A, Proposition 3A.5(1),(4), pp. 265–266, for symmetry and replacement
of an abelian group by its torsion subgroup in first Tor. The simultaneous bifunctor isomorphism
in positive degrees over a Dedekind domain is derived here. -/
public def torsionPartsIso [IsDedekindDomain R] (n : ℕ) :
    (torsionPart R).prod (torsionPart R) ⋙ Functor.uncurry.obj (Tor (ModuleCat.{u} R) (n + 1)) ≅
      Functor.uncurry.obj (Tor (ModuleCat.{u} R) (n + 1)) := by
  have (V : ModuleCat.{u} R × ModuleCat.{u} R) : IsIso ((compare (R := R) n).app V) :=
    compare_isIso n V.1 V.2
  have := NatIso.isIso_of_isIso_app (compare (R := R) n)
  exact asIso (compare (R := R) n)

/-- **The component of the torsion comparison is induced by the two inclusions.**
At $(M,N)$ the forward comparison on $\operatorname{Tor}^R_k$, for $k>0$ over a Dedekind domain,
first changes the left input along $T(M)\hookrightarrow M$, then the right input along
$T(N)\hookrightarrow N$. It is not an abstract isomorphism between modules of matching rank.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=275),
author's online edition, §3.A, proof of Proposition 3A.5(4), p. 266, for the map from the torsion
subgroup in the integral exact sequence. The formula in both inputs is derived here. -/
public theorem torsionPartsIso_hom_app [IsDedekindDomain R] (n : ℕ) (M N : (ModuleCat.{u} R)) :
    (torsionPartsIso (R := R) n).hom.app (M, N) =
      ((Tor (ModuleCat.{u} R) (n + 1)).map (inclusion.app M)).app ((torsionPart R).obj N) ≫
        ((Tor (ModuleCat.{u} R) (n + 1)).obj M).map (inclusion.app N) := by
  unfold torsionPartsIso; rfl

end ModuleCat.TorTorsion

end
