/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import MathlibExt.CategoryTheory.Abelian.Projective.PresentationComplex

/-!
# Cyclic Tor in the universal coefficient theorem for homology

Resolving the cyclic argument identifies the first Tor group with the subgroup of elements
annihilated by the modulus. We compute the induced maps in both arguments, keeping track of
the difference between the map on residues and the map on the degree-one relation.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.A,
  Lemma 3A.2 and the discussion of functoriality, pp. 263–264, and Proposition 3A.5(5),
  p. 265. Page numbers here are those of that edition.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex ProjectiveResolution

noncomputable section

namespace ModuleCat.CyclicTor

private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev Zn (n : ℕ) := ModuleCat.of ℤ (ZMod n)

private def presentation (n : ℕ) : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (n • 𝟙 Z) (ModuleCat.ofHom (Int.castAddHom (ZMod n)).toIntLinearMap) (by
    apply ConcreteCategory.hom_ext
    intro a
    change ((n • (a : ℤ) : ℤ) : ZMod n) = 0
    simp)

private lemma shortExact (n : ℕ) [NeZero n] : (presentation n).ShortExact where
  exact := by
    apply ((presentation n).moduleCat_exact_iff).mpr
    change ∀ b : ℤ, (b : ZMod n) = 0 → ∃ a : ℤ, n • a = b
    intro b hb
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b n).mp hb
    exact ⟨t, by simpa only [nsmul_eq_mul] using ht.symm⟩
  mono_f := (ModuleCat.mono_iff_injective _).mpr (by
    change Function.Injective (fun a : ℤ ↦ n • a)
    intro a b hab
    simpa only [nsmul_eq_mul, mul_right_inj' (Int.natCast_ne_zero.mpr (NeZero.ne n))] using hab)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr ZMod.intCast_surjective

variable (n : ℕ) [NeZero n]

private def resolution : ProjectiveResolution (Zn n) := by
  letI : Projective (presentation n).X₁ := (inferInstance : Projective Z)
  letI : Projective (presentation n).X₂ := (inferInstance : Projective Z)
  exact ofPresentation (presentation n) (shortExact n)

private abbrev mapped (F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) [F.Additive] :=
  (F.mapHomologicalComplex (.down ℕ)).obj (resolution n).complex

private lemma d10 (F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) [F.Additive] :
    (mapped n F).d 1 0 = n • 𝟙 (F.obj Z) := by
  change F.map ((presentationComplex (presentation n)).d 1 0) = _
  rw [presentationComplex_d_zero]
  change F.map (n • 𝟙 Z) = _
  rw [F.map_nsmul, F.map_id]

private lemma d21 (F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) [F.Additive] :
    (mapped n F).d 2 1 = 0 := by
  change F.map ((presentationComplex (presentation n)).d 2 1) = _
  rw [presentationComplex_d_succ, F.map_zero]
  rfl

-- There are no boundaries in degree one, so a derived class gives an actual cycle.
private def cyclesIso (F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) [F.Additive] :
    (F.leftDerived 1).obj (Zn n) ≅ (mapped n F).cycles 1 :=
  (resolution n).isoLeftDerivedObj F 1 ≪≫ ((mapped n F).isoHomologyπ 2 1 (by simp) (d21 n F)).symm

private def inclusion (F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) [F.Additive] :
    (F.leftDerived 1).obj (Zn n) ⟶ F.obj Z := (cyclesIso n F).hom ≫ (mapped n F).iCycles 1

private lemma inclusion_injective (F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) [F.Additive] :
    Function.Injective (inclusion n F).hom :=
  ((ModuleCat.mono_iff_injective ((mapped n F).iCycles 1)).mp inferInstance).comp
    (cyclesIso n F).toLinearEquiv.injective

private lemma inclusion_image (F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) [F.Additive] (x : F.obj Z) :
    (∃ y, (inclusion n F).hom y = x) ↔ n • x = 0 := by
  let L := mapped n F
  let S := ShortComplex.mk (L.iCycles 1) (L.d 1 0) (L.iCycles_d 1 0)
  have exactS : S.Exact := S.exact_of_f_is_kernel (L.cyclesIsKernel 1 0 (by simp))
  constructor
  · rintro ⟨y, rfl⟩
    have he := ConcreteCategory.congr_hom (L.iCycles_d 1 0) ((cyclesIso n F).hom y)
    change ((mapped n F).d 1 0).hom ((inclusion n F).hom y) = 0 at he
    rw [d10] at he
    exact he
  · intro hx
    have hx' : S.g.hom x = 0 := by change ((mapped n F).d 1 0).hom x = 0; rw [d10]; exact hx
    obtain ⟨z, hz⟩ := S.moduleCat_exact_iff.mp exactS x hx'
    refine ⟨(cyclesIso n F).inv z, ?_⟩
    change (L.iCycles 1).hom ((cyclesIso n F).hom ((cyclesIso n F).inv z)) = x
    rw [Iso.inv_hom_id_apply]
    exact hz

private lemma cycleInclusion_natural {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} (φ : C ⟶ D)
    (hC : C.d 2 1 = 0) (hD : D.d 2 1 = 0) :
    homologyMap φ 1 ≫ (D.isoHomologyπ 2 1 (by simp) hD).inv ≫ D.iCycles 1 =
      (C.isoHomologyπ 2 1 (by simp) hC).inv ≫ C.iCycles 1 ≫ φ.f 1 := by
  apply (cancel_epi (C.homologyπ 1)).mp
  rw [homologyπ_naturality_assoc, isoHomologyπ_hom_inv_id_assoc, isoHomologyπ_hom_inv_id_assoc,
    cyclesMap_i]

set_option backward.isDefEq.respectTransparency false in
private lemma inclusion_natural {F G : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ} [F.Additive] [G.Additive]
    (a : F ⟶ G) :
    (NatTrans.leftDerived a 1).app (Zn n) ≫ inclusion n G = inclusion n F ≫ a.app Z := by
  rw [ProjectiveResolution.leftDerived_app_eq a (resolution n)]
  simp only [inclusion, cyclesIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc]
  apply congrArg (fun k ↦ ((resolution n).isoLeftDerivedObj F 1).hom ≫ k)
  exact cycleInclusion_natural ((NatTrans.mapHomologicalComplex a (.down ℕ)).app _)
    (d21 n F) (d21 n G)

private def torsionEquiv (F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) [F.Additive] {M : ModuleCat ℤ}
    (e : F.obj Z ≅ M) : (F.leftDerived 1).obj (Zn n) ≃+ (nsmulAddMonoidHom (α := M) n).ker := by
  let ι := inclusion n F ≫ e.hom
  have hι (x) : ι.hom x ∈ (nsmulAddMonoidHom (α := M) n).ker := by
    change n • e.hom.hom ((inclusion n F).hom x) = 0
    rw [← map_nsmul, (inclusion_image n F _).mp ⟨x, rfl⟩, map_zero]
  apply AddEquiv.ofBijective (ι.hom.toAddMonoidHom.codRestrict _ hι)
  constructor
  · intro x y h
    exact inclusion_injective n F (e.toLinearEquiv.injective (congrArg Subtype.val h))
  · rintro ⟨y, hy⟩
    change n • y = 0 at hy
    have hv : n • e.inv.hom y = 0 := by rw [← map_nsmul, hy, map_zero]
    obtain ⟨x, hx⟩ := (inclusion_image n F _).mpr hv
    refine ⟨x, Subtype.ext ?_⟩
    change e.hom.hom ((inclusion n F).hom x) = y
    rw [hx]
    exact e.inv_hom_id_apply y

/-- **Cyclic coefficients in the first Tor group.** For $n>0$ and an abelian group $A$,
$\operatorname{Tor}^{\mathbb Z}_1(\mathbb Z/n,A)$ is isomorphic as an abelian group to the
subgroup $A[n]=\{x\in A:nx=0\}$. The cyclic argument is the one resolved in forming Tor.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=274),
online edition, §3.A, Proposition 3A.5(5), p. 265. -/
public def equivTorsion (M : ModuleCat.{0} ℤ) :
    (((Tor' (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ZMod n))).obj M) ≃+
      (nsmulAddMonoidHom (α := M) n).ker :=
  torsionEquiv n ((tensoringRight (ModuleCat ℤ)).obj M) (λ_ M)

/-- **Changing the abelian group in the cyclic Tor calculation.** Fix $n>0$. Under the
identifications of $\operatorname{Tor}^{\mathbb Z}_1(\mathbb Z/n,A)$ and
$\operatorname{Tor}^{\mathbb Z}_1(\mathbb Z/n,B)$ with the respective subgroups killed by $n$,
the map induced by $f:A\to B$ sends $x$ to $f(x)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=274),
online edition, §3.A, p. 264 for functoriality in the coefficient group and Proposition 3A.5(5),
p. 265 for the kernel calculation. The formula in these coordinates is derived here. -/
public theorem equivTorsion_natural {M N : ModuleCat.{0} ℤ} (f : M ⟶ N)
    (x : (((Tor' (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ZMod n))).obj M)) :
    (equivTorsion n N ((((Tor' (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ZMod n))).map f).hom x)).val =
      f.hom (equivTorsion n M x).val := by
  let F := (tensoringRight (ModuleCat ℤ)).obj M
  let G := (tensoringRight (ModuleCat ℤ)).obj N
  let a := (tensoringRight (ModuleCat ℤ)).map f
  have h : (NatTrans.leftDerived a 1).app (Zn n) ≫ inclusion n G ≫ (λ_ N).hom =
      inclusion n F ≫ (λ_ M).hom ≫ f := by
    rw [← Category.assoc, inclusion_natural, Category.assoc]
    exact congrArg (fun k ↦ inclusion n F ≫ k) (leftUnitor_naturality f)
  exact ConcreteCategory.congr_hom h x

-- The lift of a map of cyclic groups has multiplier a on generators and b on relations.
set_option backward.isDefEq.respectTransparency false in
private def presentationMap (m : ℕ) [NeZero m] (a b : ℤ) (hab : (n : ℤ) * a = (m : ℤ) * b) :
    (resolution n).complex ⟶ (resolution m).complex := by
  let v : (i : ℕ) → (resolution n).complex.X i ⟶ (resolution m).complex.X i
    | 0 => a • 𝟙 Z
    | 1 => b • 𝟙 Z
    | _ + 2 => 0
  refine ChainComplex.ofHom v ?_
  intro i
  cases i with
  | zero =>
    change (b • 𝟙 Z) ≫ (presentationComplex (presentation m)).d 1 0 =
      (presentationComplex (presentation n)).d 1 0 ≫ (a • 𝟙 Z)
    rw [presentationComplex_d_zero, presentationComplex_d_zero]
    apply ConcreteCategory.hom_ext
    change ∀ t : ℤ, m • (b • t) = a • (n • t)
    intro t
    simp only [nsmul_eq_mul, zsmul_eq_mul, Int.cast_id, ← mul_assoc]
    rw [← hab, mul_comm (n : ℤ) a]
  | succ i =>
    change _ ≫ (presentationComplex (presentation m)).d (i + 2) (i + 1) =
      (presentationComplex (presentation n)).d (i + 2) (i + 1) ≫ _
    rw [presentationComplex_d_succ, presentationComplex_d_succ, comp_zero, zero_comp]

set_option backward.isDefEq.respectTransparency false in
private lemma inclusion_modulus (m : ℕ) [NeZero m] (a b : ℤ) (hab : (n : ℤ) * a = (m : ℤ) * b)
    (u : Zn n ⟶ Zn m) (hu : u.hom 1 = (a : ZMod m)) (F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ)
    [F.Additive] : (F.leftDerived 1).map u ≫ inclusion m F = inclusion n F ≫ (b • 𝟙 (F.obj Z)) := by
  let d := presentationMap n m a b hab
  let φ := (F.mapHomologicalComplex (.down ℕ)).map d
  have com : d.f 0 ≫ (resolution m).π.f 0 = (resolution n).π.f 0 ≫ u := by
    apply ConcreteCategory.hom_ext
    change ∀ t : ℤ, ((a • t : ℤ) : ZMod m) = u.hom (t : ZMod n)
    intro t
    have ht : (t : ZMod n) = t • (1 : ZMod n) := by simp
    rw [ht, map_zsmul, hu]
    simp [zsmul_eq_mul, mul_comm]
  have nat := ProjectiveResolution.isoLeftDerivedObj_hom_naturality u (resolution n)
    (resolution m) d com F 1
  change _ = ((resolution n).isoLeftDerivedObj F 1).hom ≫ homologyMap φ 1 at nat
  have hφ : φ.f 1 = b • 𝟙 (F.obj Z) := by change F.map (b • 𝟙 Z) = _; rw [F.map_zsmul, F.map_id]
  simp only [inclusion, cyclesIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc, nat, Category.assoc]
  apply congrArg (fun k ↦ ((resolution n).isoLeftDerivedObj F 1).hom ≫ k)
  rw [← hφ]
  exact cycleInclusion_natural φ (d21 n F) (d21 m F)

/-- **Changing the modulus in cyclic Tor multiplies by the relation coefficient.** Let $n,m>0$,
let $u:\mathbb Z/n\to\mathbb Z/m$ send $1$ to the residue of an integer $a$, and write
$na=mb$. Under the identifications with $A[n]$ and $A[m]$, the induced map on first Tor
sends $x$ to $bx$ for every abelian group $A$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=272),
online edition, §3.A, Lemma 3A.2 and its proof, p. 263, for the map induced by a lift between
free resolutions; Proposition 3A.5(5), p. 265 for the cyclic calculation. The explicit
change-of-modulus formula is derived here. -/
public theorem equivTorsion_map_cyclic (m : ℕ) [NeZero m] (a b : ℤ)
    (hab : (n : ℤ) * a = (m : ℤ) * b)
    (u : ModuleCat.of ℤ (ZMod n) ⟶ ModuleCat.of ℤ (ZMod m)) (hu : u.hom 1 = (a : ZMod m))
    (M : ModuleCat.{0} ℤ) (x : (((Tor' (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ZMod n))).obj M)) :
    (equivTorsion m M ((((Tor' (ModuleCat ℤ) 1).map u).app M).hom x)).val =
      b • (equivTorsion n M x).val := by
  let F := (tensoringRight (ModuleCat ℤ)).obj M
  have h := ConcreteCategory.congr_hom (inclusion_modulus n m a b hab u hu F) x
  change (inclusion m F).hom (((F.leftDerived 1).map u).hom x) = b • (inclusion n F).hom x at h
  change (λ_ M).hom.hom ((inclusion m F).hom (((F.leftDerived 1).map u).hom x)) =
    b • (λ_ M).hom.hom ((inclusion n F).hom x)
  rw [h, map_zsmul]

end ModuleCat.CyclicTor

end
