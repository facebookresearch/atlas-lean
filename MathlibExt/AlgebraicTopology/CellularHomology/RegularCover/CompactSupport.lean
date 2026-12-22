/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.RegularCover.Cochains
public import MathlibExt.Topology.Covering.CharacteristicDiskLifts

/-!
# Group-ring coefficients and compactly supported cellular cohomology

On a finite-type CW base, choose one lift of each characteristic disk and use the resulting
marked free chain modules. A scalar cochain is admitted exactly when one compact set upstairs
meets every disk on which it is nonzero. Its differential is ordinary precomposition with
the cellular boundary. The construction is for the supplied cellular chain model; it does
not assume that singular simplices themselves have finitely many orbits.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex Topology Set

universe u
namespace CoverCochains.CW

variable {G E X : Type u} [Group G] [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
variable [CX : CWComplex (univ : Set X)] [ft : RelCWComplex.FiniteType (univ : Set X)]
variable [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G)
variable (K : DeckComplex G) (b : ∀ n, K.X n ≃ₗ[A G] Chains G (Label X n))
variable (a : ∀ n (i : Label X n), DiskLift p i)

local instance labelsFinite (n : ℕ) : Finite (Label X n) := ft.finite_cell n

abbrev integerCochain (n : ℕ) := K.X n →+ ℤ

def values (n : ℕ) (f : integerCochain K n) (x : Label X n × G) : ℤ :=
  f ((b n).symm (lifted x.1 x.2))

-- A scalar cochain is supported near a compact subset of the actual covering space.
def NearCompact (n : ℕ) (f : integerCochain K n) : Prop :=
  ∃ C : Set E, IsCompact C ∧ ∀ i g, values K b n f (i,g) ≠ 0 →
    (range (liftEquiv hp (a n i) g).val ∩ C).Nonempty

lemma near_iff (n : ℕ) (f : integerCochain K n) : NearCompact hp K b a n f ↔
    (Function.support (values K b n f)).Finite := (disk_support hp (a n) _).symm

/-- **Compactly supported scalar cellular cochains inside the full dual.** On a quotient
cover of a Hausdorff CW base of finite type, take a chain model free over $\mathbb Z[G]$
on the marked characteristic-disk lifts. The additive subgroup in degree $n$ consists of
the ordinary integer functionals whose nonzero lifted cells all meet one compact set upstairs.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Proposition 3H.5, printed pp. 334–335, for finite cellular
cochains in the universal cover; the compact-carrier formulation is derived here. -/
def compactGroup (n : ℕ) : AddSubgroup (integerCochain K n) where
  carrier := {f | NearCompact hp K b a n f}
  zero_mem' := (near_iff hp K b a n 0).mpr (by
    apply finite_empty.subset; rintro z hz; exact (hz rfl).elim)
  add_mem' := by
    intro f h hf hh; apply (near_iff ..).mpr
    apply (((near_iff ..).mp hf).union ((near_iff ..).mp hh)).subset
    intro z hz; by_cases H : values K b n f z = 0
    · exact Or.inr fun e => hz (show values K b n f z + values K b n h z = 0 by
        rw [H,zero_add]; exact e)
    · exact Or.inl H
  neg_mem' := by
    intro f hf; apply (near_iff ..).mpr
    simpa [values, Function.support] using (near_iff hp K b a n f).mp hf

omit [T2Space X] ft in
private lemma eq_of_values (n : ℕ) {f h : integerCochain K n}
    (he : ∀ z, values K b n f z = values K b n h z) : f = h := by
  have H : f.comp (b n).symm.toAddMonoidHom = h.comp (b n).symm.toAddMonoidHom :=
    scalar_ext fun i g => he (i,g)
  ext x; obtain ⟨z,rfl⟩ := (b n).symm.surjective x; exact DFunLike.congr_fun H z

/-- **Finite tables and compact scalar cochains have the same cell values.** On a regular
cover of a finite-type Hausdorff CW base, a finite table on the translated cells evaluates
on the integral chains to give a compactly supported functional. Conversely, evaluating
such a functional on the translates of the chosen cell lifts recovers the finite table.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, proof of Proposition 3H.5, printed p. 335, for the equivalence
of finite cellular cochains and supported functionals on lifted cells. -/
def compactTable (n : ℕ) : FiniteCochains G (Label X n) ≃+ compactGroup hp K b a n where
  toFun w := ⟨(evaluate w).comp (b n).toAddMonoidHom, (near_iff ..).mpr (by
    have H : values K b n ((evaluate w).comp (b n).toAddMonoidHom) = w := by
      funext z; change evaluate w ((b n) ((b n).symm _)) = _
      rw [LinearEquiv.apply_symm_apply]; exact evaluate_lifted ..
    rw [H]; simp)⟩
  invFun z := Finsupp.ofSupportFinite _ ((near_iff ..).mp z.property)
  left_inv w := by
    ext ⟨i,g⟩; change evaluate w ((b n) ((b n).symm _)) = _
    rw [LinearEquiv.apply_symm_apply]; exact evaluate_lifted ..
  right_inv z := by
    apply Subtype.ext; apply eq_of_values K b n; intro x
    change evaluate _ ((b n) ((b n).symm _)) = _
    rw [LinearEquiv.apply_symm_apply, evaluate_lifted]; rfl
  map_add' v w := by
    apply Subtype.ext; apply eq_of_values K b n; intro x
    change evaluate (v+w) ((b n) ((b n).symm _)) = evaluate v ((b n) ((b n).symm _)) +
      evaluate w ((b n) ((b n).symm _))
    rw [LinearEquiv.apply_symm_apply, evaluate_lifted, evaluate_lifted, evaluate_lifted]; rfl

lemma compactTable_apply (n : ℕ) (w : FiniteCochains G (Label X n)) (x : K.X n) :
    (compactTable hp K b a n w).val x = evaluate w (b n x) := by rfl

def cob (n : ℕ) : compactGroup hp K b a n →ₗ[ℤ] compactGroup hp K b a (n+1) :=
  (compactTable hp K b a (n+1)).toIntLinearEquiv.toLinearMap.comp
    ((transpose (coordD K b n)).comp (compactTable hp K b a n).symm.toIntLinearEquiv.toLinearMap)

lemma cob_read (n : ℕ) (f : compactGroup hp K b a n) (x : K.X (n + 1)) :
    (cob hp K b a n f).val x = f.val (K.d (n+1) n x) := by
  obtain ⟨w,rfl⟩ := (compactTable hp K b a n).surjective f
  change (compactTable _ _ _ _ _ (transpose _ ((compactTable _ _ _ _ _).symm _))).val _ = _
  rw [AddEquiv.symm_apply_apply, compactTable_apply, evaluate_transpose, compactTable_apply]
  change evaluate w (b n (K.d _ _ ((b (n+1)).symm (b (n+1) x)))) = _
  rw [LinearEquiv.symm_apply_apply]

abbrev compactComplex := CochainComplex.of (fun n => ModuleCat.of ℤ (compactGroup hp K b a n))
  (fun n => ModuleCat.ofHom (cob hp K b a n)) (fun n => by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro f; apply Subtype.ext; ext x
    change (cob _ _ _ _ _ (cob _ _ _ _ _ f)).val x = 0; rw [cob_read, cob_read,
      ← ModuleCat.comp_apply, d_comp_d]; exact map_zero _)

lemma compact_d (n : ℕ) : (compactComplex hp K b a).d n (n+1) =
    ModuleCat.ofHom (cob hp K b a n) := CochainComplex.of_d
      (fun j => ModuleCat.of ℤ (compactGroup hp K b a j))
      (fun j => ModuleCat.ofHom (cob hp K b a j)) n

private lemma cob_table (n : ℕ) (w : FiniteCochains G (Label X n)) :
    cob hp K b a n (compactTable hp K b a n w) =
      compactTable hp K b a (n+1) (transpose (coordD K b n) w) := by
  change compactTable hp K b a (n+1) (transpose _ ((compactTable hp K b a n).symm _)) = _
  rw [AddEquiv.symm_apply_apply]

def fromFinite : finiteComplex K b ≅ compactComplex hp K b a := Hom.isoOfComponents
  (fun n => (compactTable hp K b a n).toIntLinearEquiv.toModuleIso) (by
    intro i j h; obtain rfl : j = i+1 := h.symm
    rw [compact_d, finite_d]; apply ModuleCat.hom_ext; apply LinearMap.ext
    exact cob_table hp K b a i)

/-- **Regular coefficients versus compact support upstairs in the cellular model.** On a
quotient cover of a Hausdorff finite-type CW base, suppose the lifted chain complex is
given with free left group-ring bases marked by lifts of the characteristic disks. In every
degree its regular-coefficient cohomology is isomorphic to the cohomology of integer
functionals supported near compact subsets of the total space, with ordinary coboundary.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Proposition 3H.5, printed pp. 334–335, for a finite CW complex
and its universal cover. The version for quotient covers of finite-type Hausdorff CW bases,
with explicit cellular bases, is derived here. -/
def compactCohomology (n : ℕ) : (equivariant K).homology n ≅ (compactComplex hp K b a).homology n :=
  homologyMapIso (comparison K b ≪≫ fromFinite hp K b a) n

/-- **The compact comparison on arbitrary cellular chains.** For a quotient cover of a
Hausdorff finite-type CW base, fix a free cellular chain model over the integral group ring
and lifts of its characteristic disks. Applying the compact-cochain comparison to a regular
cochain and evaluating at any chain gives the coefficient of the identity in its original
value on that chain.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, proof of Proposition 3H.5, printed p. 335, for recovery of
the integer functional by the identity coefficient. -/
lemma compact_read (n : ℕ) (F : (equivariant K).X n) (x : K.X n) :
    ((comparison K b ≪≫ fromFinite hp K b a).hom.f n F).val x = (F.hom x).coeff 1 := by
  change (compactTable hp K b a n ((comparison K b).hom.f n F)).val x = _
  rw [comparison_table]
  rw [compactTable_apply, pairing, extract_apply]; change (F.hom ((b n).symm (b n x))).coeff 1 = _
  rw [LinearEquiv.symm_apply_apply]

/-- **The compact cellular dual does not depend on the marked lifts.** For a quotient
cover of a Hausdorff finite-type CW base and a based free cellular chain model, the compact
scalar cochains in degree $n$ form exactly the subgroup of integer functionals finite along
all group translates of each chain. This equality holds inside the full integer dual; the
subgroup on the right uses neither a basis nor a reference disk lift.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, proof of Proposition 3H.5, printed p. 335, for the support
condition on translated cells. The equality of these subgroups is derived here. -/
theorem compact_eq_orbit (n : ℕ) : compactGroup hp K b a n = orbitDual G (K.X n) := by
  let e := comparison K b ≪≫ fromFinite hp K b a
  ext f; constructor
  · intro hf
    obtain ⟨F,hF⟩ := (ModuleCat.epi_iff_surjective (e.hom.f n)).mp
      (inferInstanceAs (Epi (((HomologicalComplex.eval _ _ n).mapIso e).hom)))
      (⟨f,hf⟩ : compactGroup hp K b a n)
    have he : f = extract F.hom := by
      ext x; exact (congrArg (fun u : compactGroup hp K b a n => u.val x) hF).symm.trans
        ((compact_read hp K b a n F x).trans (extract_apply ..).symm)
    rw [he]; exact extract_finite _
  · intro hf
    let F := identityCoeff.symm (⟨f,hf⟩ : orbitDual G (K.X n))
    let φ : (equivariant K).X n := ModuleCat.ofHom F
    have he : (e.hom.f n φ).val = f := by
      ext x; change ((comparison K b ≪≫ fromFinite hp K b a).hom.f n φ).val x = _
      rw [compact_read]; change (F x).coeff 1 = _; rw [reconstruct_coeff]
      change f (unitAt (1 : G)⁻¹ • x) = f x
      rw [inv_one, show unitAt (1 : G) = 1 from map_one _, one_smul]
    exact he ▸ (e.hom.f n φ).property

lemma compactCohomology_class (n : ℕ) (z : (equivariant K).cycles n) :
    (compactCohomology hp K b a n).hom ((equivariant K).homologyπ n z) =
      (compactComplex hp K b a).homologyπ n (cyclesMap
        (comparison K b ≪≫ fromFinite hp K b a).hom n z) := by
  change (homologyMap (comparison K b ≪≫ fromFinite hp K b a).hom n).hom _ = _
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, homologyπ_naturality]

end CoverCochains.CW
