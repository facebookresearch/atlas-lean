/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.FiniteAdeleDensity
public import MathlibExt.NumberTheory.NumberField.AdeleLocallyCompact
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Tactic

/-!
# Integral lattices and finite-adelic lattices

In rational coordinates, a full lattice is an additive subgroup commensurable with the
standard integral lattice. In adelic coordinates we use the compact open characterization
of lattices. The extension map below is the actual span over the integral finite adeles;
its additive group also equals the closure of the diagonal lattice.

## References

* Brian Conrad, Math 248B, *K-structures*, Lemma 2.2 and Example 2.4, pp. 2–4,
  <https://math.stanford.edu/~conrad/248BPage/handouts/Kstructure.pdf>.
-/

namespace MathlibExt.NumberTheory

open IsDedekindDomain NumberField Set Function Topology
open scoped RestrictedProduct Topology

private abbrev A := FiniteAdeleRing (𝓞 ℚ) ℚ
/-- **The integral finite adeles of the rationals.** -/
public def integralFiniteAdeles : Subring (FiniteAdeleRing (𝓞 ℚ) ℚ) where
  carrier := {x | ∀ v, x v ∈ v.adicCompletionIntegers ℚ}
  zero_mem' := fun _ ↦ zero_mem _
  one_mem' := fun _ ↦ one_mem _
  add_mem' hx hy := fun v ↦ add_mem (hx v) (hy v)
  neg_mem' hx := fun v ↦ neg_mem (hx v)
  mul_mem' hx hy := fun v ↦ mul_mem (hx v) (hy v)
private abbrev O := integralFiniteAdeles
private abbrev Q (n : ℕ) := Fin n → ℚ
private abbrev V (n : ℕ) := Fin n → A
private noncomputable def diag (n : ℕ) : Q n →+ V n :=
  AddMonoidHom.pi (fun i ↦ (algebraMap ℚ A).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i))
private noncomputable def std {n : ℕ} : AddSubgroup (V n) :=
  AddSubgroup.pi Set.univ (fun _ ↦ O.toAddSubgroup)
private lemma oopen : IsOpen (O : Set A) := RestrictedProduct.isOpen_forall_mem
  (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Valued.isOpen_valuationSubring (v.adicCompletion ℚ))
private lemma ocomp : IsCompact (O : Set A) := by
  let R (v : HeightOneSpectrum (𝓞 ℚ)) := v.adicCompletion ℚ
  let B (v : HeightOneSpectrum (𝓞 ℚ)) := (v.adicCompletionIntegers ℚ : Set (R v))
  let (v : HeightOneSpectrum (𝓞 ℚ)) : CompactSpace (B v) :=
    isCompact_iff_compactSpace.mp (HeightOneSpectrum.isCompact_adicCompletionIntegers ℚ v)
  have c := isCompact_range (RestrictedProduct.isEmbedding_structureMap (R := R) (A := B)
    (𝓕 := Filter.cofinite)).continuous
  rw [RestrictedProduct.range_structureMap] at c; exact c
private lemma stdOpen (n : ℕ) : IsOpen (std (n := n) : Set (V n)) :=
  isOpen_set_pi Set.finite_univ (fun _ _ ↦ oopen)
private lemma stdComp (n : ℕ) : IsCompact (std (n := n) : Set (V n)) :=
  isCompact_univ_pi (fun _ ↦ ocomp)
private lemma diagInt (x : ℚ) : algebraMap ℚ A x ∈ O ↔ ∃ a : ℤ, (a:ℚ)=x := by
  constructor
  · intro h
    have H := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 ℚ) ℚ x (fun v ↦ by
      have hv := h v; change Valued.v (algebraMap ℚ (v.adicCompletion ℚ) x) ≤ 1 at hv
      exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x) ▸ hv)
    obtain ⟨b,rfl⟩ := H; exact IsIntegrallyClosed.isIntegral_iff.mp b.isIntegral_coe
  · rintro ⟨a,rfl⟩; rw [map_intCast]; exact intCast_mem O a
private lemma memStd {n : ℕ} (x : Q n) : diag n x ∈ std ↔ ∀ i, ∃ a : ℤ, (a:ℚ)=x i := by
  change (∀ i ∈ Set.univ, algebraMap ℚ A (x i) ∈ O) ↔ _; simp [diagInt]
private lemma denseDiag (n : ℕ) : DenseRange (diag n) :=
  DenseRange.piMap (fun _ ↦ denseRange_algebraMap_finiteAdeleRing ℚ)
private noncomputable def box (n d : ℕ) := (std (n := n)).map (nsmulAddMonoidHom (α := V n) d)
private noncomputable def dil (n d : ℕ) (hd : d ≠ 0) : V n ≃ₜ V n where
  toFun x := d • x
  invFun x i := (algebraMap ℚ A (d:ℚ)⁻¹) * x i
  left_inv x := by
    ext i : 1; change (algebraMap ℚ A (d:ℚ)⁻¹) * (d • x i)=_
    rw [nsmul_eq_mul,← mul_assoc,← map_natCast (algebraMap ℚ A) d,← map_mul]; simp [hd]
  right_inv x := by
    ext i : 1; change d • ((algebraMap ℚ A (d:ℚ)⁻¹) * x i)=_
    rw [nsmul_eq_mul,← mul_assoc,← map_natCast (algebraMap ℚ A) d,← map_mul]; simp [hd]
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
private lemma boxOpen (n d : ℕ) (hd : d ≠ 0) : IsOpen (box n d : Set (V n)) :=
  (dil n d hd).isOpenMap _ (stdOpen n)
private lemma indexBound {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    (U H : AddSubgroup X) (c : IsCompact (U : Set X)) (o : IsOpen (H : Set X)) :
    ∃ d : ℕ, 0<d ∧ ∀ x ∈ U, d • x ∈ H := by
  let D := H.addSubgroupOf U
  let : CompactSpace U := isCompact_iff_compactSpace.mp c
  let : Finite (U ⧸ D) := D.quotient_finite_of_isOpen (U.addSubgroupOf_isOpen H o)
  let : D.FiniteIndex := D.finiteIndex_of_finite_quotient
  exact ⟨D.index,D.index_pos,fun x hx ↦ D.nsmul_index_mem (⟨x,hx⟩ : U)⟩

/-- **A full rational lattice in coordinates.** It contains a positive integral multiple
of the standard lattice and lies in a fractional multiple of it. -/
public def IsFullRationalLattice {n : ℕ} (L : AddSubgroup (Fin n → ℚ)) : Prop :=
  (∃ d : ℕ, 0 < d ∧ ∀ x : Fin n → ℚ, (∀ i, ∃ a : ℤ, (a : ℚ) = x i) → d • x ∈ L) ∧
  (∃ e : ℕ, 0 < e ∧ ∀ x ∈ L, ∀ i, ∃ a : ℤ, (a : ℚ) = (e • x) i)
private def fullOpen {n : ℕ} (H : AddSubgroup (V n)) :=
  IsCompact (H : Set (V n)) ∧ IsOpen (H : Set (V n))
private lemma rational {n : ℕ} (H : AddSubgroup (V n)) (h : fullOpen H) :
    IsFullRationalLattice (H.comap (diag n)) := by
  obtain ⟨d,hd,lo⟩ := indexBound std H (stdComp n) h.2
  obtain ⟨e,he,hi⟩ := indexBound H std h.1 (stdOpen n)
  refine ⟨⟨d,hd,fun x hx ↦ ?_⟩,⟨e,he,fun x hx ↦ ?_⟩⟩
  · change diag n (d • x) ∈ H; rw [map_nsmul]; exact lo _ ((memStd x).mpr hx)
  · apply (memStd _).mp; rw [map_nsmul]; exact hi _ hx
private noncomputable def extendL {n} (L : AddSubgroup (Q n)) : AddSubgroup (V n) :=
  (L.map (diag n)).topologicalClosure
private lemma recoverOpen {n} (H : AddSubgroup (V n)) (h : IsOpen (H : Set (V n))) :
    extendL (H.comap (diag n))=H := by
  apply le_antisymm
  · exact AddSubgroup.topologicalClosure_minimal _ (AddSubgroup.map_comap_le ..)
      (H.isClosed_of_isOpen h)
  · intro x hx
    have hu := h.inter_closure ⟨hx,denseDiag n x⟩
    apply closure_mono _ hu; rintro z ⟨hz,⟨y,rfl⟩⟩; exact ⟨y,hz,rfl⟩
private lemma diagScale {n d} (hd : d ≠ 0) (x : Q n) :
    diag n x ∈ box n d ↔ ∃ w : Q n, (∀ i, ∃ a : ℤ, (a:ℚ)=w i) ∧ d • w=x := by
  let w : Q n := (d:ℚ)⁻¹ • x
  have eq : d • w=x := by
    ext i; change d • ((d:ℚ)⁻¹*x i)=_; rw [nsmul_eq_mul,← mul_assoc]; simp [hd]
  constructor
  · rintro ⟨z,hz,e⟩; refine ⟨w,(memStd w).mp ?_,eq⟩
    suffices h : diag n w=z by rwa [h]
    apply (dil n d hd).injective; change d • diag n w=d • z
    rw [← map_nsmul,eq]; exact e.symm
  · rintro ⟨z,hz,he⟩; exact ⟨diag n z,(memStd z).mpr hz,by rw [← he,map_nsmul]; rfl⟩
private lemma descend {n} (L : AddSubgroup (Q n)) (h : IsFullRationalLattice L) :
    fullOpen (extendL L) ∧ (extendL L).comap (diag n)=L := by
  obtain ⟨⟨d,hd,lo⟩,⟨e,he,hi⟩⟩ := h
  have low : box n d ≤ extendL L := by
    rw [← recoverOpen (box n d) (boxOpen n d hd.ne')]
    apply closure_mono; rintro y ⟨x,hx,rfl⟩
    obtain ⟨w,hw,rfl⟩ := (diagScale hd.ne' x).mp hx; exact ⟨_,lo w hw,rfl⟩
  have op := AddSubgroup.isOpen_mono low (boxOpen n d hd.ne')
  let U : AddSubgroup (V n) := (std (n := n)).comap (nsmulAddMonoidHom (α := V n) e)
  have Ueq : (U : Set (V n)) = (dil n e he.ne') ⁻¹' ((std (n := n)) : Set (V n)) := rfl
  have uc : IsCompact (U : Set (V n)) := Ueq ▸ (dil n e he.ne').isCompact_preimage.mpr (stdComp n)
  have high : extendL L ≤ U := by
    apply AddSubgroup.topologicalClosure_minimal
    · rintro _ ⟨x,hx,rfl⟩; change e • diag n x ∈ std; rw [← map_nsmul]
      exact (memStd _).mpr (hi x hx)
    · exact uc.isClosed
  refine ⟨⟨uc.of_isClosed_subset ((extendL L).isClosed_of_isOpen op) high,op⟩,
    le_antisymm ?_ (fun x hx ↦ (L.map (diag n)).le_topologicalClosure ⟨x,hx,rfl⟩)⟩
  intro x hx
  let W := {y : V n | y-diag n x ∈ box n d}
  have ow : IsOpen W := (boxOpen n d hd.ne').preimage (continuous_id.sub continuous_const)
  have mem : diag n x ∈ W := by
    change diag n x-diag n x ∈ box n d; rw [sub_self]; exact (box n d).zero_mem
  obtain ⟨_,hW,y,hy,rfl⟩ := mem_closure_iff.mp hx W ow mem
  have boxmem : diag n (y-x)∈box n d := by rw [map_sub]; exact hW
  obtain ⟨w,hw,ew⟩ := (diagScale hd.ne' _).mp boxmem
  have memL : y-x ∈ L := ew ▸ lo w hw
  simpa using L.sub_mem hy memL
private lemma extendedSpan {n} (L : AddSubgroup (Q n)) (h : IsFullRationalLattice L) :
    extendL L=(Submodule.span O ((diag n) '' (L : Set (Q n)))).toAddSubgroup := by
  classical
  let S := Submodule.span O ((diag n) '' (L : Set (Q n)))
  obtain ⟨d,hd,lo⟩ := h.1
  have low : box n d ≤ S.toAddSubgroup := by
    rintro _ ⟨w,hw,rfl⟩
    have hx (i : Fin n) : Pi.single i (d:A) ∈ S := by
      have H := lo (Pi.single i 1)
        (fun j ↦ ⟨(Pi.single i 1 : Fin n → ℤ) j,by by_cases he : j=i <;> simp [he]⟩)
      apply Submodule.subset_span; refine ⟨_,H,?_⟩; ext j : 1
      change algebraMap ℚ A (d • (Pi.single i 1 : Q n) j)=(Pi.single i (d:A) : V n) j
      by_cases he : j=i <;> simp [he,nsmul_eq_mul]
    have eq : d • w=∑ i, (⟨w i,hw i (mem_univ _)⟩ : O) • (Pi.single i (d:A) : V n) := by
      ext j : 1; simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,nsmul_eq_mul,mul_comm]; rfl
    change d • w ∈ S; rw [eq]; exact S.sum_mem fun i _ ↦ S.smul_mem _ (hx i)
  apply le_antisymm
  · apply AddSubgroup.topologicalClosure_minimal
    · rintro _ ⟨x,hx,rfl⟩; exact Submodule.subset_span ⟨_,hx,rfl⟩
    · exact S.toAddSubgroup.isClosed_of_isOpen (AddSubgroup.isOpen_mono low (boxOpen n d hd.ne'))
  · have Oden : (O : Set A) ⊆ closure ((algebraMap ℤ A).range : Set A) := by
      intro u hu; have H := oopen.inter_closure ⟨hu,denseRange_algebraMap_finiteAdeleRing ℚ u⟩
      apply closure_mono _ H; rintro z ⟨hz,⟨r,rfl⟩⟩
      obtain ⟨i,rfl⟩ := (diagInt r).mp hz; exact ⟨i,by simp⟩
    intro x hx; apply Submodule.span_induction (p := fun y _ ↦ y ∈ extendL L) _ _ _ _ hx
    · rintro _ ⟨v,hv,rfl⟩; exact subset_closure ⟨_,hv,rfl⟩
    · exact (extendL L).zero_mem
    · intro x y _ _ hx hy; exact (extendL L).add_mem hx hy
    · intro u v _ hv
      have c : Continuous (fun s : A ↦ s • v) := continuous_pi fun i ↦ continuous_id.mul_const _
      apply (extendL L).isClosed_of_isOpen (descend L h).1.2 |>.preimage c
        |>.closure_subset_iff.mpr _ (Oden u.prop)
      rintro _ ⟨i,rfl⟩; simpa [Int.cast_smul_eq_zsmul] using (extendL L).zsmul_mem hv i

/-- **Full rational lattices and compact open finite-adelic lattices correspond in order.**
In rational coordinates, extending scalars to the integral finite adeles and intersecting
with the diagonal rational space are mutually inverse. The correspondence is an order
isomorphism, so in particular preserves intersections in both directions.

Source: Brian Conrad, Math 248B, *K-structures*, Example 2.4, pp. 3–4, using the compact
open characterization from Lemma 2.2, pp. 2–3,
<https://math.stanford.edu/~conrad/248BPage/handouts/Kstructure.pdf>. -/
public theorem adelic_lattice_descent (n : ℕ) :
    let f : (Fin n → ℚ) →+ (Fin n → FiniteAdeleRing (𝓞 ℚ) ℚ) :=
      AddMonoidHom.pi (fun i ↦ (algebraMap ℚ _).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i))
    ∃ e : {L : AddSubgroup (Fin n → ℚ) // IsFullRationalLattice L} ≃o
        {H : AddSubgroup (Fin n → FiniteAdeleRing (𝓞 ℚ) ℚ) //
          IsCompact (H : Set (Fin n → FiniteAdeleRing (𝓞 ℚ) ℚ)) ∧
          IsOpen (H : Set (Fin n → FiniteAdeleRing (𝓞 ℚ) ℚ))},
      (∀ L, (e L).val=(Submodule.span integralFiniteAdeles (f '' (L.val : Set _))).toAddSubgroup) ∧
      (∀ H, (e.symm H).val=H.val.comap f) ∧
      ∀ L M, ∃ P, P.val=L.val ⊓ M.val ∧ (e P).val=(e L).val ⊓ (e M).val := by
  intro f
  let e : {L : AddSubgroup (Q n) // IsFullRationalLattice L} ≃o
      {H : AddSubgroup (V n) // fullOpen H} :=
    { toFun := fun L ↦ ⟨extendL L.val,(descend L.val L.prop).1⟩
      invFun := fun H ↦ ⟨H.val.comap (diag n),rational H.val H.prop⟩
      left_inv := fun L ↦ Subtype.ext (descend L.val L.prop).2
      right_inv := fun H ↦ Subtype.ext (recoverOpen H.val H.prop.2)
      map_rel_iff' := by
        intro L M; constructor
        · intro h; change L.val ≤ M.val
          rw [← (descend L.val L.prop).2,← (descend M.val M.prop).2]; exact AddSubgroup.comap_mono h
        · intro h; apply closure_mono; exact AddSubgroup.map_mono h }
  refine ⟨e,fun L ↦ extendedSpan L.val L.prop,fun _ ↦ rfl,?_⟩
  intro L M
  let H := e L; let J := e M
  have ho : fullOpen (H.val ⊓ J.val) :=
    ⟨H.prop.1.inter_right (J.val.isClosed_of_isOpen J.prop.2),H.prop.2.inter J.prop.2⟩
  let U : {H : AddSubgroup (V n) // fullOpen H} := ⟨H.val ⊓ J.val,ho⟩
  refine ⟨e.symm U,?_,congrArg Subtype.val (e.apply_symm_apply U)⟩
  change (extendL L.val).comap (diag n) ⊓ (extendL M.val).comap (diag n)=_
  rw [(descend L.val L.prop).2,(descend M.val M.prop).2]

end MathlibExt.NumberTheory
