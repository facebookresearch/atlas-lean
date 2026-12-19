/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.DirichletDensity
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.Unramified.Locus
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.RamificationInertia.Basic
import MathlibExt.NumberTheory.NumberField.AbsNormSummable
import Mathlib.Tactic

/-!
# Density of relative-degree-one primes in the upper field

At primes of higher residue degree the absolute norm is at least the square of the lower
norm. The resulting convergent majorant, together with the finitely many ramified primes,
contributes zero after normalization by the diverging sum over all upper primes.

## References

* Brian Conrad, Math 249B, *L-functions and Dirichlet density for global fields*,
  Lemma 3.2, p. 5 and Example 3.3, p. 6,
  <https://math.stanford.edu/~conrad/249BW09Page/handouts/dirdensity.pdf>.
-/

namespace MathlibExt.NumberTheory

open NumberField IsDedekindDomain Ideal UniqueFactorizationMonoid Filter
open scoped Topology BigOperators

private abbrev Pl (F : Type*) [Field F] [NumberField F] := HeightOneSpectrum (𝓞 F)
private noncomputable def weight {F : Type*} [Field F] [NumberField F] (s : ℝ) (I : Ideal (𝓞 F)) :=
  (I.absNorm:ℝ)^(-s)
private noncomputable def total (F : Type*) [Field F] [NumberField F] (s : ℝ) :=
  ∑' v : Pl F, weight s v.asIdeal

private lemma geomBound (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hh : x ≤ 1 / 2) :
    ∑ i : Fin (n+1), x ^ (i:ℕ) ≤ Real.exp (2*x) := by
  have lt : x<1 := by linarith
  calc _ = ∑ i ∈ Finset.range (n+1), x^i := Fin.sum_univ_eq_sum_range ..
       _ ≤ ∑' i : ℕ, x^i :=
         (summable_geometric_of_lt_one hx lt).sum_le_tsum _ (fun _ _ ↦ pow_nonneg hx _)
       _ = (1-x)⁻¹ := tsum_geometric_of_lt_one hx lt
       _ ≤ 1+2*x  := by
         rw [← one_div]; apply (div_le_iff₀ (by linarith)).mpr
         nlinarith [mul_nonneg hx (show 0≤1-2*x by linarith)]
       _ ≤ _ := by linarith [Real.add_one_le_exp (2*x)]

private lemma partialBound {F : Type*} [Field F] [NumberField F] (s : ℝ) (hs : 1 < s)
    (T : Finset (Ideal (𝓞 F))) (hT : ∀ I ∈ T, I ≠ ⊥) :
    ∑ I ∈ T, weight s I ≤ Real.exp (2*total F s) := by
  classical
  let S := T.biUnion (fun I ↦ (normalizedFactors I).toFinset)
  let n := T.sup (fun I ↦ (normalizedFactors I).card)
  let cnt (I : T) (P : S) : Fin (n+1) := ⟨(normalizedFactors I.val).count P.val,
    Nat.lt_succ_of_le ((Multiset.count_le_card ..).trans
      (Finset.le_sup (f := fun J : Ideal (𝓞 F) ↦ (normalizedFactors J).card) I.prop))⟩
  have dec (I : T) : (∏ P : S, P.val^(cnt I P).val) = I.val := by
    change ∏ P : S, P.val^(normalizedFactors I.val).count P.val = I.val
    rw [Finset.prod_coe_sort S (fun J ↦ J ^ (normalizedFactors I.val).count J)]
    refine (Finset.prod_multiset_count_of_subset _ S ?_).symm.trans
      (Ideal.prod_normalizedFactors_eq_self (hT _ I.prop))
    intro j hj; exact Finset.mem_biUnion.mpr ⟨I.val,I.prop,hj⟩
  have inj : Function.Injective cnt := fun i j e ↦ Subtype.ext <| (dec i).symm.trans
    ((congrArg (fun r : S → Fin (n+1) ↦ ∏ P : S, P.val^(r P).val) e).trans (dec j))
  have prime (P : S) : Prime P.val := by
    obtain ⟨I,_,hp⟩ := Finset.mem_biUnion.mp P.prop
    exact prime_of_normalized_factor _ (Multiset.mem_toFinset.mp hp)
  let v (P : S) : Pl F := ⟨P.val,isPrime_of_prime (prime P),(prime P).ne_zero⟩
  have sm := NumberField.summable_heightOneSpectrum_absNorm_rpow_neg_of_one_lt F hs
  have compare (P : S) : ∑ i : Fin (n+1), weight s P.val ^ (i:ℕ) ≤ Real.exp (2*weight s P.val) := by
    apply geomBound
    · exact Real.rpow_nonneg (by positivity) _
    have two : 2 ≤ P.val.absNorm := by
      have h1 : P.val.absNorm ≠ 1 := fun h ↦ (v P).isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
      have h2 : P.val.absNorm ≠ 0 := fun h ↦ (v P).ne_bot (Ideal.absNorm_eq_zero_iff.mp h); omega
    calc _ ≤ (P.val.absNorm:ℝ)^(-(1:ℝ)) :=
           Real.rpow_le_rpow_of_exponent_le
             (by exact_mod_cast (by omega : 1≤P.val.absNorm)) (by linarith)
         _ ≤ _ := by
           rw [Real.rpow_neg_one,one_div]
           exact inv_anti₀ (by norm_num : (0:ℝ)<2) (by exact_mod_cast two)
  have wdec (I : T) : weight s I.val=∏ P : S, weight s P.val^(cnt I P).val := by
    conv_lhs => rw [← dec I]; dsimp only [weight]
    rw [map_prod,Nat.cast_prod,← Real.finsetProd_rpow _ _ (by intros; positivity)]
    apply Finset.prod_congr rfl; intro j _
    rw [map_pow,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
      mul_comm,Real.rpow_mul (by positivity),Real.rpow_natCast]; rfl
  rw [← Finset.sum_coe_sort T (weight s),Finset.sum_congr rfl (fun i _ ↦ wdec i)]
  calc _ ≤ ∑ f : S → Fin (n+1), ∏ P : S, weight s P.val^(f P).val := by
         rw [← Finset.sum_image (g := cnt)
           (f := fun f : S → Fin (n+1) ↦ ∏ P : S, weight s P.val^(f P).val) inj.injOn]
         exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
           (by intros; dsimp only [weight]; positivity)
       _ = ∏ P : S, ∑ i : Fin (n+1), weight s P.val^(i:ℕ) :=
         (Fintype.prod_sum (fun (P : S) (i : Fin (n+1)) ↦ weight s P.val^(i:ℕ))).symm
       _ ≤ ∏ P : S, Real.exp (2*weight s P.val) :=
         Finset.prod_le_prod₀ (by intros; dsimp only [weight]; positivity) (fun i _ ↦ compare i)
       _ = Real.exp (2*∑ P : S, weight s P.val) := by rw [Finset.mul_sum,Real.exp_sum]
       _ ≤ _ := by
         apply Real.exp_monotone; apply mul_le_mul_of_nonneg_left _ (by norm_num)
         have hv : Function.Injective v := fun a b h ↦
           Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)
         exact (sm.comp_injective hv).sum_le_tsum Finset.univ
           (fun i _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) |>.trans
           (tsum_comp_le_tsum_of_inj sm (fun _ ↦ by positivity) hv)

private lemma divergence (F : Type*) [Field F] [NumberField F] :
    Tendsto (total F) (𝓝[>] 1) atTop := by
  classical
  let num (n : ℕ) := Nat.card {I : Ideal (𝓞 F) // absNorm I=n}
  have bound (s : ℝ) (hs : 1 < s) : ‖dedekindZeta F s‖ ≤ Real.exp (2*total F s) := by
    let f := LSeries.term (fun n ↦ (num n:ℂ)) s
    have sums (T : Finset ℕ) : ∑ n ∈ T, ‖f n‖ ≤ Real.exp (2*total F s) := by
      let S (n : ℕ) := (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 F) n).toFinset
      let T' := T.erase 0
      have eq (n : ℕ) (hn : n≠0) : ‖f n‖ = ∑ I ∈ S n, weight s I := by
        have h (I : Ideal (𝓞 F)) (hI : I∈S n) : weight s I=(n:ℝ)^(-s) := by
          have e : absNorm I=n := (Set.Finite.mem_toFinset _).mp hI; simp [weight,e]
        rw [Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul,LSeries.norm_term_eq,
          ite_eq_right_iff.mpr (fun h ↦ (hn h).elim)]
        simp only [S,← Set.ncard_eq_toFinset_card,num,Complex.ofReal_re,Complex.norm_natCast]
        rw [Real.rpow_neg (by positivity),div_eq_mul_inv]; rfl
      have e0 : ∑ n ∈ T, ‖f n‖ = ∑ n ∈ T', ‖f n‖ := by
        by_cases h : 0 ∈ T
        · dsimp only [T']; rw [Finset.sum_erase_eq_sub h]; simp [f]
        · dsimp only [T']; rw [Finset.erase_eq_of_notMem h]
      rw [e0]; trans ∑ I ∈ T'.biUnion S, weight s I
      · apply le_of_eq; rw [Finset.sum_biUnion (by
          intro i hi j hj hij; apply Finset.disjoint_left.mpr
          intro I h1 h2
          exact hij (((Set.Finite.mem_toFinset _).mp h1 : absNorm I=i).symm.trans
            ((Set.Finite.mem_toFinset _).mp h2)))]
        exact Finset.sum_congr rfl (fun i hi ↦ eq i (Finset.mem_erase.mp hi).1)
      · apply partialBound s hs; intro I hI h; obtain ⟨n,hn,hIn⟩ := Finset.mem_biUnion.mp hI
        exact (Finset.mem_erase.mp hn).1 (by
          simpa [h] using ((Set.Finite.mem_toFinset _).mp hIn : absNorm I=n).symm)
    exact (norm_tsum_le_tsum_norm (summable_of_sum_le (fun _ ↦ norm_nonneg _) sums)).trans
      (Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) sums)
  have pole := (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT F).norm
  apply tendsto_atTop.mpr; intro b
  let r := dedekindZeta_residue F
  have hr : 0<r := dedekindZeta_residue_pos F
  have hnear : ∀ᶠ s : ℝ in 𝓝[>] 1, s<1+(r/2)/Real.exp (2*b) :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds
      (lt_add_of_pos_right _ (div_pos (half_pos hr) (Real.exp_pos _))))
  have lim : Tendsto (fun s : ℝ ↦ ‖((s:ℂ)-1)*dedekindZeta F s‖) (𝓝[>] 1) (𝓝 r) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,r] using pole
  filter_upwards [lim.eventually_const_lt (show r/2<r by linarith),
    hnear,self_mem_nhdsWithin] with s h near hs
  have hs' : 1<s := hs
  have nn : ‖((s:ℂ)-1)‖=s-1 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hs')]
  rw [norm_mul,nn] at h
  have hsmall := (lt_div_iff₀ (Real.exp_pos _)).mp (show s-1<(r/2)/Real.exp (2*b) by linarith)
  by_contra! bad
  have hl := (bound s hs').trans (Real.exp_monotone (by linarith : 2*total F s ≤ 2*b))
  nlinarith [mul_le_mul_of_nonneg_left hl (sub_pos.mpr hs').le]

private lemma badBound (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] :
    let good : Set (Pl L) := {v |
       Algebra.IsUnramifiedAt (𝓞 K) v.asIdeal ∧ v.asIdeal.inertiaDeg (𝓞 K)=1}
    ∃ C : ℝ, ∀ s : ℝ, 1<s → NumberField.Set.primeIdealZetaSum goodᶜ s ≤ C := by
  classical
  intro good
  let A := 𝓞 K; let B := 𝓞 L
  let d := Module.finrank A B
  let U (v : Pl L) : Pl K := ⟨v.asIdeal.under A,v.isPrime.under A,Ideal.under_ne_bot A v.ne_bot⟩
  let ram : Set (Pl L) := {v | ¬Algebra.IsUnramifiedAt A v.asIdeal}
  let := FractionRing.liftAlgebra A (FractionRing B)
  have fin : ram.Finite := by
    let D := differentIdeal A B
    have nz : D≠⊥ := differentIdeal_ne_bot
    have bnd := (Ring.HasFiniteQuotients.finite_absNorm_le (S := B) D.absNorm).preimage
      (show Function.Injective (fun v : Pl L ↦ v.asIdeal) from
        fun _ _ h ↦ HeightOneSpectrum.ext h).injOn
    apply bnd.subset; intro v h; change v.asIdeal.absNorm ≤ D.absNorm
    have dvd : v.asIdeal ∣ D  := by
      by_contra no; exact h ((not_dvd_differentIdeal_iff (A := A) (B := B)).mp no)
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr nz))
      (map_dvd Ideal.absNorm dvd)
  let w (v : Pl K) := weight 2 v.asIdeal
  have summ := NumberField.summable_heightOneSpectrum_absNorm_rpow_neg_of_one_lt K
    (by norm_num : (1:ℝ)<2)
  have fiber (T : Finset (Pl L)) (v : Pl K) : (T.filter (U · = v)).card ≤ d := by
    let X := v.asIdeal.primesOver B
    let := (Algebra.QuasiFinite.finite_primesOver (S := B) v.asIdeal).fintype
    have cmp : Fintype.card X ≤ d := by
      change Fintype.card (v.asIdeal.primesOver B) ≤ Module.finrank (𝓞 K) B
      rw [← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal B, Fintype.card_eq_sum_ones]
      apply Finset.sum_le_sum; intro q _; let := q.prop.1; let := q.prop.2
      exact Nat.mul_pos (Ideal.ramificationIdx_pos_of_isDedekindDomain' q.val v.ne_bot)
        (Ideal.inertiaDeg_pos q.val A)
    apply le_trans _ cmp; rw [← Fintype.card_coe]; apply Fintype.card_le_of_injective
      (fun t : T.filter (U · = v) ↦ (⟨t.val.asIdeal,t.val.isPrime,⟨by
        have eq := congrArg HeightOneSpectrum.asIdeal (Finset.mem_filter.mp t.prop).2
        exact eq.symm⟩⟩ : X))
    exact fun _ _ h ↦ Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h))
  have posW (s : ℝ) (v : Pl L) : 0 ≤ weight s v.asIdeal := Real.rpow_nonneg (by positivity) _
  have high (s : ℝ) (hs : 1 < s) (v : Pl L) (hv : v.asIdeal.inertiaDeg A ≠ 1) :
      weight s v.asIdeal ≤ w (U v) := by
    have hf := Ideal.inertiaDeg_pos v.asIdeal A
    have low : 1 ≤ ((U v).asIdeal.absNorm:ℝ) := by
      exact_mod_cast (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (U v).ne_bot))
    have eq := Ideal.absNorm_pow_inertiaDeg (U v).asIdeal v.asIdeal
    dsimp only [w,weight]; rw [← eq,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le low
    have e : (2:ℝ)≤v.asIdeal.inertiaDeg A := by
      exact_mod_cast (show 2≤v.asIdeal.inertiaDeg A by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) (show (0:ℝ)≤v.asIdeal.inertiaDeg A by positivity)]
  refine ⟨ram.ncard+d*∑' v, w v,fun s hs ↦ ?_⟩
  rw [NumberField.Set.primeIdealZetaSum_def]
  apply Real.tsum_le_of_sum_le (fun (v : ↥(goodᶜ)) ↦ posW s v.val); intro T
  let V := T.image Subtype.val
  let H := V.filter (fun v ↦ v.asIdeal.inertiaDeg A ≠ 1)
  let R := V.filter (fun v ↦ v.asIdeal.inertiaDeg A = 1)
  have part : (∑ v ∈ H, weight s v.asIdeal) + ∑ v ∈ R, weight s v.asIdeal =
      ∑ v ∈ V, weight s v.asIdeal := by
    simpa only [H,R,not_not] using Finset.sum_filter_add_sum_filter_not V
      (fun v ↦ v.asIdeal.inertiaDeg A ≠ 1) (fun v ↦ weight s v.asIdeal)
  change ∑ v ∈ T, weight s v.val.asIdeal ≤ _
  rw [← Finset.sum_image (g := Subtype.val) (f := fun v : Pl L ↦ weight s v.asIdeal)
    Subtype.val_injective.injOn]
  change ∑ v ∈ V, _ ≤ _; rw [← part,add_comm]; apply add_le_add
  · calc _ ≤ ∑ _v ∈ R, (1:ℝ) :=
           Finset.sum_le_sum fun v _ ↦ Real.rpow_le_one_of_one_le_of_nonpos
             (by exact_mod_cast (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)))
             (by linarith)
         _ = R.card := by simp
         _ ≤ _ := by exact_mod_cast (show R.card ≤ ram.ncard by
                       rw [Set.ncard_eq_toFinset_card _ fin]; apply Finset.card_le_card
                       intro v h; obtain ⟨vm,eq⟩ := Finset.mem_filter.mp h
                       obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp vm
                       exact fin.mem_toFinset.mpr (fun hu ↦ x.prop ⟨hu,eq⟩))
  · calc _ ≤ ∑ v ∈ H, w (U v) := Finset.sum_le_sum fun v h ↦ high s hs v (Finset.mem_filter.mp h).2
         _ = ∑ v ∈ H.image U, ∑ _i ∈ H.filter (U · = v), w v :=
           (Finset.sum_fiberwise_of_maps_to (fun v hv ↦ Finset.mem_image_of_mem U hv)
             (fun i ↦ w (U i))).symm.trans (by
               apply Finset.sum_congr rfl; intro v _
               apply Finset.sum_congr rfl; intro j hj
               rw [(Finset.mem_filter.mp hj).2])
         _ ≤ ∑ v ∈ H.image U, d*w v := by
           apply Finset.sum_le_sum; intro v _
           rw [Finset.sum_const,nsmul_eq_mul]
           exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (fiber H v))
             (Real.rpow_nonneg (by positivity) _)
         _ ≤ _ := by
           rw [← Finset.mul_sum]
           exact mul_le_mul_of_nonneg_left
             (summ.sum_le_tsum _ (fun i _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _))
             (Nat.cast_nonneg _)

/-- **Unramified primes of relative residue degree one have Dirichlet density one upstairs.**
For a finite extension of number fields $L/K$, count primes of the upper field, weighted by
their absolute norms. The unramified primes of residue degree one over $K$ have density one.
This does not assert density one for their images in the lower field.

Source: Brian Conrad, Math 249B, *L-functions and Dirichlet density for global fields*,
Example 3.3, p. 6, <https://math.stanford.edu/~conrad/249BW09Page/handouts/dirdensity.pdf>.
This is the number-field specialization of the statement for global fields. -/
public theorem degree_one_upstairs_density (K L : Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] :
    let S := {v : HeightOneSpectrum (𝓞 L) |
      Algebra.IsUnramifiedAt (𝓞 K) v.asIdeal ∧ v.asIdeal.inertiaDeg (𝓞 K) = 1}
    Tendsto (fun s : ℝ ↦ NumberField.Set.primeIdealZetaSum S s /
      NumberField.Set.primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 L))) s)
      (𝓝[>] 1) (𝓝 1) := by
  classical
  let G : Set (Pl L) := {v | Algebra.IsUnramifiedAt (𝓞 K) v.asIdeal ∧ v.asIdeal.inertiaDeg (𝓞 K)=1}
  obtain ⟨C,hC⟩ := badBound K L
  have U (s : ℝ) : NumberField.Set.primeIdealZetaSum (Set.univ : Set (Pl L)) s=total L s := by
    rw [NumberField.Set.primeIdealZetaSum_def]
    exact (Equiv.Set.univ (Pl L)).tsum_eq (fun v ↦ weight s v.asIdeal)
  have lim : Tendsto (fun s ↦ NumberField.Set.primeIdealZetaSum Gᶜ s/total L s) (𝓝[>] 1) (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (Eventually.of_forall fun s ↦ NumberField.Set.primeIdealZetaSum_nonneg Gᶜ s)
      (Filter.mem_of_superset self_mem_nhdsWithin (fun s hs ↦ hC s hs)) (divergence L)
  change Tendsto (fun s ↦ NumberField.Set.primeIdealZetaSum G s/_) _ _
  apply (show Tendsto (fun s ↦ 1-NumberField.Set.primeIdealZetaSum Gᶜ s/total L s)
      (𝓝[>] 1) (𝓝 1) by
    simpa using tendsto_const_nhds.sub lim).congr'
  filter_upwards [self_mem_nhdsWithin,(divergence L).eventually_gt_atTop 0] with s hs hn
  have E :=
    (NumberField.summable_heightOneSpectrum_absNorm_rpow_neg_of_one_lt L hs)
      |>.tsum_subtype_add_tsum_subtype_compl G
  rw [U]; change 1-_/total L s=_/total L s
  have add : NumberField.Set.primeIdealZetaSum G s + NumberField.Set.primeIdealZetaSum Gᶜ s =
      total L s := by
    simp only [NumberField.Set.primeIdealZetaSum_def,total,weight]; exact E
  conv_lhs => lhs; rw [← div_self hn.ne']
  rw [← sub_div]; congr 1; linarith

end MathlibExt.NumberTheory
