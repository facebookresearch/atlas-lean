/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.FiniteAdeleDensity
public import MathlibExt.NumberTheory.NumberField.AdeleLocallyCompact
public import MathlibExt.NumberTheory.NumberField.AdelicBox
public import Mathlib.Algebra.Module.Lattice.Full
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
/-- **The integral finite adeles of the rationals.** The subring of the finite adele ring of
$\mathbb Q$ whose carrier is `NumberField.AdelicBox.integralFiniteAdeles (𝓞 ℚ) ℚ`, the finite
adeles $x$ with $x_v$ in the $v$-adic integers for every finite place $v$. -/
public def integralFiniteAdeles : Subring (FiniteAdeleRing (𝓞 ℚ) ℚ) where
  carrier := NumberField.AdelicBox.integralFiniteAdeles (𝓞 ℚ) ℚ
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
private lemma oopen : IsOpen (O : Set A) := NumberField.AdelicBox.isOpen_integralFiniteAdeles ℚ
private lemma ocomp : IsCompact (O : Set A) :=
  NumberField.AdelicBox.isCompact_integralFiniteAdeles ℚ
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

/-- **A full rational lattice in coordinates.** An additive subgroup $L$ of $\mathbb Q^n$ is a
full rational lattice when $d\mathbb Z^n\subseteq L$ for some integer $d>0$ and
$eL\subseteq\mathbb Z^n$ for some integer $e>0$. -/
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
Fix $n$, let $\mathbb A_f$ be the finite adele ring of $\mathbb Q$, and let
$f:\mathbb Q^n\to\mathbb A_f^n$ be the diagonal embedding, coordinate by coordinate. There is
an order isomorphism $e$ from the additive subgroups $L\subseteq\mathbb Q^n$ satisfying
`IsFullRationalLattice` (equivalently, full lattices; see `isFullRationalLattice_iff`) onto the
compact open additive subgroups of $\mathbb A_f^n$, such that $e(L)$ is the span of $f(L)$ over
the integral finite adeles, $e^{-1}(H)=f^{-1}(H)$, and for all $L,M$ the intersection
$L\cap M$ is again such a lattice, with $e(L\cap M)=e(L)\cap e(M)$. This is the coordinate,
image-level form of the correspondence: $e(L)$ is a span inside $\mathbb A_f^n$.

Source: Brian Conrad, Math 248B, *K-structures*, Example 2.4, pp. 3–4, using the compact
open characterization from Lemma 2.2, pp. 2–3,
<https://math.stanford.edu/~conrad/248BPage/handouts/Kstructure.pdf>. The injectivity of the
canonical tensor map asserted in Example 2.4 is not stated here. -/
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

private lemma den_clear (q : ℚ) (N : ℕ) (h : q.den ∣ N) : ∃ a : ℤ, (a : ℚ) = N * q := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k * q.num, by push_cast; rw [← Rat.mul_den_eq_num]; ring⟩

/-- **Full rational lattices are Mathlib's full lattices.** An additive subgroup $L$ of
$\mathbb Q^n$ satisfies `IsFullRationalLattice` (it contains $d\mathbb Z^n$ for some integer
$d>0$, and $eL\subseteq\mathbb Z^n$ for some integer $e>0$) if and only if, as a
$\mathbb Z$-submodule, it is a full lattice in the sense of `Submodule.IsFullLattice ℚ`: it is
finitely generated and spans $\mathbb Q^n$ over $\mathbb Q$. -/
public theorem isFullRationalLattice_iff {n : ℕ} (L : AddSubgroup (Fin n → ℚ)) :
    IsFullRationalLattice L ↔ Submodule.IsFullLattice ℚ L.toIntSubmodule := by
  classical
  constructor
  · rintro ⟨⟨d, hd, lo⟩, ⟨e, he, hi⟩⟩
    have hfg : L.toIntSubmodule.FG := by
      let v : Fin n → (Fin n → ℚ) := fun i => ((e : ℚ)⁻¹) • Pi.single i 1
      refine Submodule.FG.of_le (Submodule.fg_span (Set.finite_range v)) ?_
      intro x hx
      have hx' : x ∈ L := hx
      choose a ha using hi x hx'
      have eq : x = ∑ i, a i • v i := by
        ext j
        have h := ha j
        rw [Pi.smul_apply, nsmul_eq_mul] at h
        simp [v, Finset.sum_apply, Pi.single_apply, h]
        field_simp
      rw [eq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have : Submodule.IsLattice ℚ L.toIntSubmodule := (Submodule.IsLattice.iff_fg ℚ).mpr hfg
    refine ⟨?_⟩
    rw [eq_top_iff]
    intro v _
    have single (i : Fin n) : (Pi.single i 1 : Fin n → ℚ) ∈
        Submodule.span ℚ (L.toIntSubmodule : Set (Fin n → ℚ)) := by
      have h := lo (Pi.single i 1)
        (fun j => ⟨(Pi.single i 1 : Fin n → ℤ) j, by by_cases hj : j = i <;> simp [hj]⟩)
      have eq : (Pi.single i 1 : Fin n → ℚ) = ((d : ℚ)⁻¹) • (d • Pi.single i 1) := by
        rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      rw [eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span h)
    have eq : v = ∑ i, v i • (Pi.single i 1 : Fin n → ℚ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (single i)
  · intro hL
    obtain ⟨S, hS⟩ := hL.fg
    have memS : ∀ s ∈ S, s ∈ L := fun s hs => by
      have : s ∈ L.toIntSubmodule := hS ▸ Submodule.subset_span hs
      exact this
    refine ⟨?_, ?_⟩
    · -- clear the denominators of the vectors appearing in the span
      have span : ∀ i, (Pi.single i 1 : Fin n → ℚ) ∈ Submodule.span ℚ (S : Set (Fin n → ℚ)) := by
        intro i
        have h : (Pi.single i 1 : Fin n → ℚ) ∈
            Submodule.span ℚ (L.toIntSubmodule : Set (Fin n → ℚ)) := by
          rw [hL.span_eq_top]; trivial
        rwa [← hS, Submodule.span_span_of_tower] at h
      choose c hc using fun i => (Submodule.mem_span_finset).mp (span i)
      let d : ℕ := ∏ i, ∏ s ∈ S, (c i s).den
      have dpos : 0 < d := Finset.prod_pos fun i _ => Finset.prod_pos fun s _ => (c i s).den_pos
      have dsingle (i : Fin n) : d • (Pi.single i 1 : Fin n → ℚ) ∈ L := by
        have hdvd (s) (hs : s ∈ S) : (c i s).den ∣ d :=
          (Finset.dvd_prod_of_mem (fun s => (c i s).den) hs).trans
            (Finset.dvd_prod_of_mem (fun i => ∏ s ∈ S, (c i s).den) (Finset.mem_univ i))
        choose! a ha using fun s hs => den_clear (c i s) d (hdvd s hs)
        have eq : d • (Pi.single i 1 : Fin n → ℚ) = ∑ s ∈ S, a s • s := by
          rw [← (hc i).2, Finset.smul_sum]
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [← Int.cast_smul_eq_zsmul ℚ, ha s hs, ← smul_smul, Nat.cast_smul_eq_nsmul]
        rw [eq]
        exact L.sum_mem fun s hs => L.zsmul_mem (memS s hs) _
      refine ⟨d, dpos, fun x hx => ?_⟩
      choose a ha using hx
      have eq : d • x = ∑ i, a i • (d • (Pi.single i 1 : Fin n → ℚ)) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply, ha j, mul_comm]
      rw [eq]
      exact L.sum_mem fun i _ => L.zsmul_mem (dsingle i) _
    · let e : ℕ := ∏ s ∈ S, ∏ i, (s i).den
      have epos : 0 < e := Finset.prod_pos fun s _ => Finset.prod_pos fun i _ => (s i).den_pos
      have key : ∀ x ∈ Submodule.span ℤ (S : Set (Fin n → ℚ)),
          ∀ i, ∃ a : ℤ, (a : ℚ) = (e • x) i := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem s hs =>
          intro i
          obtain ⟨a, ha⟩ := den_clear (s i) e
            ((Finset.dvd_prod_of_mem (fun i => (s i).den) (Finset.mem_univ i)).trans
              (Finset.dvd_prod_of_mem (fun s : Fin n → ℚ => ∏ i, (s i).den) hs))
          exact ⟨a, by simp [ha, nsmul_eq_mul]⟩
        | zero => intro i; exact ⟨0, by simp⟩
        | add x y _ _ hx hy =>
          intro i
          obtain ⟨a, ha⟩ := hx i
          obtain ⟨b, hb⟩ := hy i
          exact ⟨a + b, by simp only [Int.cast_add, ha, hb, smul_add, Pi.add_apply]⟩
        | smul k x _ hx =>
          intro i
          obtain ⟨a, ha⟩ := hx i
          refine ⟨k * a, ?_⟩
          rw [Int.cast_mul, ha]
          simp only [Pi.smul_apply, zsmul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply]
          ring
      exact ⟨e, epos, fun x hx => key x (hS ▸ hx)⟩

end MathlibExt.NumberTheory
