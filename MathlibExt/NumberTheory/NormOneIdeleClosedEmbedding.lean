/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.IdeleNorm
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic

/-!
# The norm-one ideles inside the additive adele space

On a bounded adelic neighborhood, a norm-one idele can have a nonunit integral component
only at a prime of bounded norm, apart from the finitely many places exempted by the
neighborhood. On the resulting fixed chart, the norm equation is a finite product and
inversion in each coordinate is continuous.

## References

* Brian Conrad, Math 248A, *A compactness theorem for the idele group*, Lemma 3.1, pp. 3–4,
  <https://math.stanford.edu/~conrad/248APage/handouts/compactidele.pdf>.
-/

namespace MathlibExt.NumberTheory

open NumberField IsDedekindDomain Topology Filter Set Function NumberField.TopologicalIdeleGroup
open scoped RestrictedProduct Topology

variable {K : Type*} [Field K] [NumberField K]
private abbrev P (K : Type*) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)
private abbrev A (K : Type*) [Field K] [NumberField K] := AdeleRing (𝓞 K) K
private abbrev I (K : Type*) [Field K] [NumberField K] := TopologicalIdeleGroup (𝓞 K) K
private noncomputable def val (y : I K) : A K := ((unitsEquiv (𝓞 K) K).symm y).val
private noncomputable def F (x : A K) (v : P K) : ℝ := ‖x.2 v‖
private noncomputable def arch (x : A K) := ∏ w : InfinitePlace K, ‖x.1 w‖ ^ w.mult
private noncomputable def mass (S : Finset (P K)) (x : A K) := arch x * ∏ v ∈ S, F x v
private lemma unit_iff (v : P K) (u : (v.adicCompletion K)ˣ) :
    u ∈ localIntegralUnitSubgroup (𝓞 K) K v ↔ ‖(u.val)‖=1 := by
  rw [mem_localIntegralUnitSubgroup]
  change (Valued.v u.val≤1 ∧ Valued.v (u⁻¹).val≤1) ↔ _
  rw [← Valued.toNormedField.norm_le_one_iff,← Valued.toNormedField.norm_le_one_iff]
  simp only [Units.val_inv_eq_inv_val,norm_inv]; have hn := norm_pos_iff.mpr u.ne_zero
  rw [inv_le_one₀ hn]; exact le_antisymm_iff.symm
private lemma gap (v : P K) {x : v.adicCompletion K} (h : ‖x‖ < 1) :
    ‖x‖ ≤ (v.asIdeal.absNorm:ℝ)⁻¹ := by
  by_cases hz : x=0
  · simp [hz]
  have eq : ‖x‖=(v.asIdeal.absNorm:ℝ)^WithZero.log (Valued.v x) := by
    rw [FinitePlace.norm_def,WithZeroMulInt.toNNReal_neg_apply _ (Valued.v.ne_zero_iff.mpr hz)]; rfl
  have q : (1:ℝ)<v.asIdeal.absNorm := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  rw [eq] at h ⊢; have hn : WithZero.log (Valued.v x)<0 := by
    by_contra! e; exact h.not_ge (one_le_zpow₀ q.le e)
  rw [← zpow_neg_one]; exact zpow_le_zpow_right₀ q.le (by omega)

private lemma contMass (S : Finset (P K)) : Continuous (mass S) := by
  apply Continuous.mul
  · apply continuous_finsetProd; intro w _
    exact ((continuous_apply w).comp continuous_fst).norm.pow _
  · apply continuous_finsetProd; intro v _
    exact ((RestrictedProduct.continuous_eval v).comp continuous_snd).norm
private lemma val_cont : Continuous (val (K := K)) := by
  apply Continuous.prodMk
  · exact continuous_pi fun w ↦ Units.continuous_val.comp ((continuous_apply w).comp continuous_fst)
  · let R₁ (v : P K) := (v.adicCompletion K)ˣ
    let R₂ (v : P K) := v.adicCompletion K
    let A₁ (v : P K) := (localIntegralUnitSubgroup (𝓞 K) K v : Set (R₁ v))
    let A₂ (v : P K) := (v.adicCompletionIntegers K : Set (R₂ v))
    have ok : ∀ᶠ v in cofinite, MapsTo (Units.val : R₁ v → R₂ v) (A₁ v) (A₂ v) :=
      .of_forall fun v u h ↦ (mem_localIntegralUnitSubgroup (𝓞 K) K).mp h |>.1
    have cf := RestrictedProduct.mapAlong_continuous (A₁ := A₁) (A₂ := A₂) R₁ R₂ id
      (tendsto_id (x := cofinite)) (fun v ↦ (Units.val : R₁ v → R₂ v)) ok
      (fun _ ↦ Units.continuous_val)
    exact cf.comp (continuous_snd (X := InfiniteIdeleGroup K))

private def cell (S : Finset (P K)) : Set (A K) := {x | mass S x=1 ∧ ∀ v ∉ S, F x v=1}
private lemma closedCell (S : Finset (P K)) : IsClosed (cell S) := by
  have eq : cell S = {x : A K | mass S x=1} ∩
      ⋂ v ∈ (S : Set (P K))ᶜ, {x : A K | F x v=1} := by ext y; simp [cell]
  rw [eq]; apply (isClosed_eq (contMass S) continuous_const).inter
  apply isClosed_biInter; intro v _
  exact isClosed_eq (((RestrictedProduct.continuous_eval v).comp continuous_snd).norm)
    continuous_const
private lemma eqMass (y : I K) (S : Finset (P K)) (h : ∀ v ∉ S, F (val y) v = 1) :
    adelicNorm K y=mass S (val y) := by
  rw [adelicNorm_apply]; congr 1
  exact finprod_eq_prod_of_mulSupport_subset _ (fun v hv ↦ by by_contra nh; exact hv (h v nh))

private noncomputable def liftCell (S : Finset (P K)) (x : cell S) : normOneIdeles K := by
  classical
  have H := x.prop.1; change arch x.val * (∏ v ∈ S, F x.val v)=1 at H
  have a0 : arch x.val≠0 := left_ne_zero_of_mul (H ▸ one_ne_zero)
  have f0 : ∀ v, F x.val v≠0 := by
    intro v; by_cases hv : v∈S
    · exact (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (H ▸ one_ne_zero))) v hv
    · rw [x.prop.2 v hv]; exact one_ne_zero
  let a (w : InfinitePlace K) := Units.mk0 (x.val.1 w) (by
    intro eq; apply a0
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [eq,InfinitePlace.mult_ne_zero]))
  let b (v : P K) := Units.mk0 (x.val.2 v) (norm_ne_zero_iff.mp (f0 v))
  have ev : ∀ᶠ v in cofinite, b v ∈ localIntegralUnitSubgroup (𝓞 K) K v :=
    S.eventually_cofinite_notMem.mono (fun v hv ↦ (unit_iff v _).mpr (x.prop.2 v hv))
  let y : I K := (a,⟨b,ev⟩)
  exact ⟨y,(mem_normOneIdeles K).mpr ((eqMass y S x.prop.2).trans x.prop.1)⟩
private lemma lift_val (S : Finset (P K)) (x : cell S) : val (liftCell S x).val=x.val := rfl
private lemma lift_cont (S : Finset (P K)) : Continuous (liftCell S) := by
  apply Continuous.subtype_mk; apply Continuous.prodMk
  · apply continuous_pi; intro w; apply Units.isEmbedding_val₀.continuous_iff.mpr
    exact ((continuous_apply w).comp continuous_fst).comp continuous_subtype_val
  · let D := (S : Set (P K))ᶜ
    have hD : cofinite ≤ 𝓟 D := le_principal_iff.mpr S.finite_toSet.compl_mem_cofinite
    let g (x : cell S) :
        Πʳ v : P K, [(v.adicCompletion K)ˣ,localIntegralUnitSubgroup (𝓞 K) K v]_[𝓟 D] :=
      ⟨(liftCell S x).val.2,by
        rw [eventually_principal]; intro v hv; exact (unit_iff v _).mpr (x.prop.2 v hv)⟩
    suffices cg : Continuous g from (RestrictedProduct.continuous_inclusion hD).comp cg
    apply RestrictedProduct.continuous_rng_of_principal.mpr; apply continuous_pi; intro v
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    exact ((RestrictedProduct.continuous_eval v).comp continuous_snd).comp continuous_subtype_val

private lemma cover (x : A K) : ∃ (U : Set (A K)) (T : Finset (P K)), IsOpen U ∧ x∈U ∧
    ∀ y : normOneIdeles K, val y.val ∈ U → val y.val ∈ cell T := by
  classical
  obtain ⟨S,hS⟩ : ∃ S : Finset (P K), ∀ v ∉ S, x.2 v ∈ v.adicCompletionIntegers K := by
    have ev : ∀ᶠ v in cofinite, x.2 v ∈ v.adicCompletionIntegers K := x.2.prop
    let s := (eventually_cofinite.mp ev).toFinset
    exact ⟨s,fun v h ↦ by by_contra no; exact h ((eventually_cofinite.mp ev).mem_toFinset.mpr no)⟩
  obtain ⟨C,hC⟩ := exists_nat_gt (mass S x)
  let small := (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) C).preimage
    (show Injective (fun v : P K ↦ v.asIdeal) from fun _ _ h ↦ HeightOneSpectrum.ext h).injOn
  let T := S ∪ small.toFinset
  let U : Set (A K) := {y | mass S y<C} ∩ {y | ∀ v ∉ S, y.2 v ∈ v.adicCompletionIntegers K}
  refine ⟨U,T,(isOpen_lt (contMass S) continuous_const).inter ?_,⟨hC,hS⟩,?_⟩
  · exact (RestrictedProduct.isOpen_forall_imp_mem
      (fun v : P K ↦ Valued.isOpen_valuationSubring (v.adicCompletion K))).preimage continuous_snd
  intro y hy; let a := val y.val
  have finite : (mulSupport (F a)).Finite := by
    apply (eventually_cofinite.mp y.val.2.prop).subset; intro v h hv; exact h ((unit_iff v _).mp hv)
  have eq : adelicNorm K y.val=1 := y.prop
  have one (v : P K) (hv : v∉T) : F a v=1 := by
    have vS : v∉S := fun h ↦ hv (Finset.mem_union_left _ h)
    have vbig : (C:ℝ)<v.asIdeal.absNorm := by
      exact_mod_cast (lt_of_not_ge (fun h ↦
        hv (Finset.mem_union_right _ (small.mem_toFinset.mpr h))))
    have integ (w : P K) (hw : w∉S) : F a w ≤ 1 :=
      Valued.toNormedField.norm_le_one_iff.mpr (hy.2 w hw)
    refine (integ v vS).eq_of_not_lt ?_; intro lt
    let J := insert v (finite.toFinset ∪ S)
    have ej := eqMass y.val J (fun w hw ↦ notMem_mulSupport.mp (by
      intro h; exact hw (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (finite.mem_toFinset.mpr h)))))
    have subset : insert v S ⊆ J := Finset.insert_subset_insert _ Finset.subset_union_right
    have le : (∏ w ∈ J, F a w) ≤ ∏ w ∈ insert v S, F a w := by
      rw [← Finset.prod_sdiff subset]
      apply mul_le_of_le_one_left (Finset.prod_nonneg (fun w _ ↦ norm_nonneg (a.2 w)))
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun w hw ↦ integ w
        (fun h ↦ (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem h)))
    rw [Finset.prod_insert vS] at le
    have aux : 1 ≤ mass S a * F a v := by
      rw [← eq,ej]; change arch a * _ ≤ arch a * _ * _
      rw [mul_right_comm (arch a),mul_assoc]
      exact mul_le_mul_of_nonneg_left le (by dsimp [arch]; positivity)
    have bound := gap v lt
    have nonneg : 0 ≤ mass S a := by dsimp [mass,arch,F]; positivity
    have hb : 1 ≤ mass S a * (v.asIdeal.absNorm:ℝ)⁻¹ :=
      aux.trans (mul_le_mul_of_nonneg_left bound nonneg)
    rw [← div_eq_mul_inv,le_div_iff₀ (by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).trans' Nat.zero_lt_one),one_mul] at hb
    exact (hy.1.trans vbig).not_ge hb
  exact ⟨(eqMass y.val T one).symm.trans eq,one⟩

/-- **The norm-one ideles embed as a closed subspace of the additive adeles.**
For a number field, forgetting the inverses gives a closed topological embedding of the
norm-one idele subgroup into its adele ring. Thus the idele and adele topologies agree
on this subgroup; the whole idele group need not have this property.

Source: Brian Conrad, Math 248A, *A compactness theorem for the idele group*, Lemma 3.1,
pp. 3–4, <https://math.stanford.edu/~conrad/248APage/handouts/compactidele.pdf>.
This is the number-field specialization of the global-field statement. -/
public theorem norm_one_idele_closed_embedding (K : Type*) [Field K] [NumberField K] :
    IsClosedEmbedding (fun a : normOneIdeles K ↦ ((unitsEquiv (𝓞 K) K).symm a.val).val) := by
  let f : normOneIdeles K → A K := fun a ↦ val a.val
  have hf : Injective f := fun _ _ h ↦
    Subtype.ext ((unitsEquiv (𝓞 K) K).symm.injective (Units.ext h))
  apply IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
  refine ⟨val_cont.comp continuous_subtype_val,hf,?_⟩
  intro s hs; rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  intro x hx; obtain ⟨U,T,ho,mem,cover⟩ := cover x
  let Z := Subtype.val '' (liftCell T ⁻¹' s)
  have closed : IsClosed Z :=
    (closedCell T).isClosedEmbedding_subtypeVal.isClosedMap _ (hs.preimage (lift_cont T))
  have hZ : x ∉ Z := by rintro ⟨y,hy,rfl⟩; exact hx ⟨_,hy,lift_val T y⟩
  refine ⟨U ∩ Zᶜ,?_,ho.inter closed.isOpen_compl,mem,hZ⟩
  rintro z ⟨hU,hnot⟩ ⟨w,hw,rfl⟩; apply hnot
  let y : cell T := ⟨f w,cover w hU⟩
  exact ⟨y,(show liftCell T y∈s by rw [show liftCell T y=w from hf (lift_val T y)]; exact hw),rfl⟩

end MathlibExt.NumberTheory
