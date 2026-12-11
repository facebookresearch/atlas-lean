/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.IdeleLocallyCompact
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.Tactic

/-!
# When the diagonal in the finite ideles is discrete

## References

* J. S. Milne, *Class Field Theory*, Chapter V, Aside 4.5.
-/

namespace NumberField.FiniteIdeleGroup
open IsDedekindDomain Filter Topology NumberField.TopologicalIdeleGroup
open scoped RestrictedProduct
variable (K : Type*) [Field K] [NumberField K]
private abbrev V := HeightOneSpectrum (𝓞 K)
private noncomputable abbrev U (v : V K) := localIntegralUnitSubgroup (𝓞 K) K v
private noncomputable abbrev d := finitePrincipalEmbedding (𝓞 K) K
private noncomputable abbrev gu := _root_.Units.map (algebraMap (𝓞 K) K).toMonoidHom
private noncomputable abbrev inc := RestrictedProduct.structureMap
  (fun v : V K => (v.adicCompletion K)ˣ)
  (fun v => (U K v : Set _)) cofinite
private lemma emb : Topology.IsOpenEmbedding (inc K) :=
  RestrictedProduct.isOpenEmbedding_structureMap (fun v =>
    isOpen_localIntegralUnitSubgroup (𝓞 K) K v)
private lemma diagInj : Function.Injective (d K) := by
  intro x y h
  let P : Ideal ℤ := Ideal.span {(2:ℤ)}
  have : P.IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  obtain ⟨Q,m,o⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) P
  let := o; let := m; let v : V K := ⟨Q,m.isPrime,by
    intro eq; have t := Q.over_def P; rw [eq] at t
    have : (2:ℤ)∈P := Ideal.subset_span (by simp); rw [t] at this
    simp [Ideal.under,Ideal.mem_comap] at this⟩
  have e := congrArg (fun a : FiniteIdeleGroup (𝓞 K) K => (a v).val) h
  exact _root_.Units.ext ((algebraMap K (v.adicCompletion K)).injective e)
private lemma inU (u : (𝓞 K)ˣ) (v : V K) : d K (gu K u) v ∈ U K v := by
  have inside (a : 𝓞 K) : algebraMap K (v.adicCompletion K) (a:K) ∈ v.adicCompletionIntegers K := by
    rw [←IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K)]
    exact v.coe_mem_adicCompletionIntegers a
  exact ⟨inside u.val,inside u⁻¹.val⟩
private lemma fromU (x : Kˣ) (h : ∀ v, d K x v ∈ U K v) : ∃ u : (𝓞 K)ˣ, gu K u=x := by
  have lift (a : Kˣ) (m : ∀ v, d K a v ∈ U K v) : ∃ t : 𝓞 K, (t:K)=a := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one K (a:K)
    intro v; have w := (m v).1
    change Valued.v (algebraMap K (v.adicCompletion K) (a:K)) ≤ 1 at w
    rw [show algebraMap K (v.adicCompletion K) (a:K)=((a:K):v.adicCompletion K) by
      rw [congrFun (HeightOneSpectrum.algebraMap_adicCompletion (𝓞 K) K v) (a:K)]; simp,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (a:K)] at w; exact w
  obtain ⟨a,ha⟩ := lift x h
  obtain ⟨b,hb⟩ := lift x⁻¹ (fun v => by
    rw [finitePrincipalEmbedding_apply,map_inv]; exact (U K v).inv_mem (h v))
  have ab : a*b=1 := Subtype.ext (by change (a:K)*b=1; rw [ha,hb]; exact x.val_inv)
  exact ⟨⟨a,b,ab,(mul_comm b a).trans ab⟩,_root_.Units.ext ha⟩
private lemma localLimit (v : V K) (u : U K v) :
    Tendsto (fun n : ℕ => u^n.factorial) atTop (𝓝 1) := by
  let X := v.adicCompletion K
  let ι := fun z : U K v => (z.val.val:X)
  have em : Topology.IsEmbedding ι :=
    _root_.Units.isEmbedding_val₀.comp Topology.IsEmbedding.subtypeVal
  have := (isCompact_iff_compactSpace.mp (isCompact_localIntegralUnitSubgroup K v))
  rw [em.tendsto_nhds_iff]; apply Metric.tendsto_nhds.mpr; intro ε hε
  let W := ι ⁻¹' Metric.ball 1 ε
  have c : IsClopen W := (IsUltrametricDist.isClopen_ball _ _).preimage em.continuous
  obtain ⟨H,sub⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one c
    (show (1:U K v)∈W from Metric.mem_ball_self hε)
  have : H.toSubgroup.FiniteIndex := H.toSubgroup.finiteIndex_of_finite_quotient
  filter_upwards [eventually_ge_atTop H.toSubgroup.index] with n hn
  obtain ⟨m,hm⟩ := Nat.dvd_factorial (Subgroup.index_pos (H := H.toSubgroup)) hn
  exact sub (by
    change u^n.factorial∈H; rw [hm,pow_mul]
    exact H.pow_mem (H.toSubgroup.pow_index_mem u) m)
private lemma limit (u : (𝓞 K)ˣ) :
    Tendsto (fun n : ℕ => d K (gu K (u^n.factorial))) atTop (𝓝 1) := by
  let w := fun v => (⟨_,inU K u v⟩ : U K v)
  have h : Tendsto (fun n : ℕ => fun v => (w v)^n.factorial) atTop (𝓝 1) :=
    tendsto_pi_nhds.mpr (fun v => localLimit K v _)
  exact ((emb K).continuous.tendsto (1 : ∀ v, U K v)).comp h |>.congr (fun n => by
    apply DFunLike.ext; intro v; rw [map_pow,map_pow]; rfl)

/-- **The diagonal of a number field is discrete in its finite ideles exactly in unit rank zero.**
In positive unit rank, factorial powers of each infinite-order integral unit tend to one,
but never equal one. Here rational and imaginary quadratic fields are described by degree
and the number of real places; no archimedean factor is included in the idele group.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, V, Aside 4.5, p. 171. The discreteness criterion is stated; the explicit convergent
sequence is derived by taking powers through finite quotients of the local unit groups. -/
public theorem finite_idele_diagonal_discrete_iff_finite_units :
    let d := finitePrincipalEmbedding (𝓞 K) K
    let j := _root_.Units.map (algebraMap (𝓞 K) K).toMonoidHom
    (DiscreteTopology d.range ↔ Finite (𝓞 K)ˣ) ∧
      (Finite (𝓞 K)ˣ ↔ Module.finrank ℚ K=1 ∨
        Module.finrank ℚ K=2 ∧ InfinitePlace.nrRealPlaces K=0) ∧
      ∀ u : (𝓞 K)ˣ, ¬IsOfFinOrder u →
        Tendsto (fun n : ℕ => d (j (u^n.factorial))) atTop (𝓝 1) ∧
          ∀ n : ℕ, d (j (u^n.factorial))≠1 := by
  classical
  intro D j
  have inj := (diagInj K).comp
    (_root_.Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K))
  have ne (u : (𝓞 K)ˣ) (inf : ¬IsOfFinOrder u) (n : ℕ) : D (j (u^n.factorial))≠1 := by
    intro eq; apply inf; exact isOfFinOrder_iff_pow_eq_one.mpr
      ⟨_,Nat.factorial_pos n,inj (eq.trans (by simp))⟩
  have tf : (∀ u : (𝓞 K)ˣ, IsOfFinOrder u) → Finite (𝓞 K)ˣ := fun all =>
    Finite.of_injective (fun x => (⟨x,all x⟩ : Units.torsion K))
      (fun _ _ e => congrArg Subtype.val e)
  refine ⟨⟨?_,?_⟩,?_,fun u h => ⟨limit K u,ne u h⟩⟩
  · intro disc; apply tf; intro u; by_contra inf
    have seq : Tendsto (fun n : ℕ => (⟨D (j (u^n.factorial)),_,rfl⟩ : D.range)) atTop (𝓝 1) :=
      tendsto_subtype_rng.mpr (limit K u)
    have ev' : ∀ᶠ n : ℕ in atTop, (⟨D (j (u^n.factorial)),_,rfl⟩ : D.range)=1 :=
      seq ((isOpen_discrete ({1}:Set D.range)).mem_nhds (Set.mem_singleton 1))
    have ev := ev'.mono (fun n h => congrArg Subtype.val h)
    obtain ⟨n,hn⟩ := ev.exists
    exact ne u inf n hn
  · intro fin; rw [discreteTopology_iff_isOpen_singleton_one,isOpen_induced_iff]
    let bad := (Set.range (D ∘ j)) \ {1}
    have closed : IsClosed bad := ((Set.finite_range (D ∘ j)).subset Set.sdiff_subset).isClosed
    refine ⟨Set.range (inc K) ∩ badᶜ,(emb K).isOpen_range.inter closed.isOpen_compl,?_⟩
    ext x; constructor
    · rintro ⟨⟨u,eu⟩,ok⟩; obtain ⟨b,hb⟩ := x.2
      obtain ⟨a,ha⟩ := fromU K b (fun v => by rw [show d K b=x.val from hb,←eu]; exact (u v).2)
      apply Subtype.ext; by_contra e; exact ok ⟨⟨a,by change D (j a)=_; rw [ha,hb]⟩,e⟩
    · rintro rfl; exact ⟨⟨1,rfl⟩,fun z => z.2 rfl⟩
  · have h1 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
    have h2 := InfinitePlace.card_add_two_mul_card_eq_rank K
    have hp := Fintype.card_pos (α := InfinitePlace K)
    have eq : Finite (𝓞 K)ˣ ↔ Units.rank K=0 := by
      constructor
      · intro hi; by_contra n
        let i : Fin (Units.rank K) := ⟨0,Nat.pos_of_ne_zero n⟩
        let u := Units.fundSystem K i
        obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite u)
        let f := fun j : Fin (Units.rank K) => if j=i then (n:ℤ) else 0
        have eq : ((1:Units.torsion K), f)=(1,0) := (Units.exist_unique_eq_mul_prod K 1).unique (by
          simp only [OneMemClass.coe_one,one_mul]
          simpa [f] using he.symm) (by simp)
        have := congrArg (fun z : Units.torsion K × (Fin (Units.rank K) → ℤ) => z.2 i) eq
        simp [f] at this; omega
      · intro hr; apply tf; intro x; obtain ⟨⟨t,f⟩,he,_⟩ := Units.exist_unique_eq_mul_prod K x
        have : IsEmpty (Fin (Units.rank K)) := hr ▸ inferInstanceAs (IsEmpty (Fin 0))
        have ex : x=t.val := by simpa using he
        exact ex ▸ t.2
    rw [eq]; unfold Units.rank; omega

end NumberField.FiniteIdeleGroup
