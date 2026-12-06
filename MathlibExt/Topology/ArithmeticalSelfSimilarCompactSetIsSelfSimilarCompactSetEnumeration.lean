/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSet
import Mathlib.SetTheory.Ordinal.Topology
import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetUnionLayers

/-!
# Order type of a self-similar compact set

For a self-similar compact set with positive natural-number module, the theorem
`isSelfSimilarCompactSet_enumeration` constructs a strictly decreasing enumeration on
`Set.Iic (ω ^ ω)`. Compactness identifies the derived sets of an ordinal enumeration;
self-similarity forces its final index to be `ω ^ ω`, with final value zero and a positive
first value bounding the set.

Source: J. Arias de Reyna, *Arithmetical Self-Similar Compact Sets*, INTEGERS 24
(2024), Article A21, Proposition 1.
-/

namespace MetaMathlibExt

@[expose] public section

open Ordinal Set Order Topology
open scoped Pointwise

private theorem embedding_mem_derivedSet {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsEmbedding f) (s : Set X) (x : X) :
    x ∈ derivedSet s ↔ f x ∈ derivedSet (f '' s) := by
  simp only [mem_derivedSet, accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt]
  rw [hf.closure_eq_preimage_closure_image, mem_preimage, ← image_singleton,
    ← image_sdiff hf.injective]

private noncomputable def enumerationOrderIso {K : Set ℝ}
    {a : Ordinal.{0}} {f : Ordinal.{0} → ℝ} (hf : StrictAntiOn f (Iic a))
    (hfK : f '' Iic a = K) : Iic a ≃o Kᵒᵈ :=
  StrictMono.orderIsoOfSurjective
    (fun b => ⟨f b, hfK ▸ mem_image_of_mem f b.property⟩)
    (fun b c hbc => hf b.property c.property hbc)
    (by
      intro y
      have hy : (OrderDual.ofDual y).val ∈ f '' Iic a :=
        hfK.symm ▸ (OrderDual.ofDual y).property
      obtain ⟨b, hb, hby⟩ := hy
      exact ⟨⟨b, hb⟩, Subtype.ext hby⟩)

private theorem same_enumeration_domain {K : Set ℝ} {a b : Ordinal.{0}}
    {f g : Ordinal.{0} → ℝ} (hf : StrictAntiOn f (Iic a)) (hfK : f '' Iic a = K)
    (hg : StrictAntiOn g (Iic b)) (hgK : g '' Iic b = K) : a = b := by
  let e := (enumerationOrderIso hf hfK).trans (enumerationOrderIso hg hgK).symm
  have ht := e.ordinalType_congr
  have hIic (c : Ordinal.{0}) : Iic c = Iio (succ c) := by ext x; simp
  change typeLT (Iic a) = typeLT (Iic b) at ht
  rw [hIic a, hIic b, type_lt_Iio, type_lt_Iio] at ht
  exact succ_injective (lift_inj.mp ht)

private theorem derived_real_interval {K : Set ℝ} (hK : IsCompact K)
    {a : Ordinal.{0}} {f : Ordinal.{0} → ℝ} (hf : StrictAntiOn f (Iic a))
    (hfK : f '' Iic a = K) : derivedSet K = f '' derivedSet (Iic a) := by
  let e := enumerationOrderIso hf hfK
  have he : Continuous e.symm := by
    refine OrderTopology.continuous_iff.mpr fun b => ⟨?_, ?_⟩
    · have h : e.symm ⁻¹' Ioi b = Ioi (e b) := by ext c; simp
      rw [h]
      change IsOpen (Subtype.val ⁻¹' Iio (OrderDual.ofDual (e b)).val)
      exact isOpen_Iio.preimage continuous_subtype_val
    · have h : e.symm ⁻¹' Iio b = Iio (e b) := by ext c; simp
      rw [h]
      change IsOpen (Subtype.val ⁻¹' Ioi (OrderDual.ofDual (e b)).val)
      exact isOpen_Ioi.preimage continuous_subtype_val
  let : CompactSpace Kᵒᵈ := isCompact_iff_compactSpace.mp hK
  let H : Kᵒᵈ ≃ₜ Iic a :=
    e.symm.toEquiv.toHomeomorphOfContinuousClosed he he.isClosedMap
  have hreal : Topology.IsClosedEmbedding (fun b : Iic a => f b) :=
    hK.isClosed.isClosedEmbedding_subtypeVal.comp H.symm.isClosedEmbedding
  have hordinal := (isClosed_Iic (a := a)).isClosedEmbedding_subtypeVal
  have hsubset : derivedSet (Iic a) ⊆ Iic a :=
    (isClosed_iff_derivedSet_subset _).mp isClosed_Iic
  apply Subset.antisymm
  · intro x hx
    have hxK := (isClosed_iff_derivedSet_subset _).mp hK.isClosed hx
    obtain ⟨b, hb, rfl⟩ := hfK.symm ▸ hxK
    refine ⟨b, ?_, rfl⟩
    have himage : (fun c : Iic a => f c) '' univ = K := by
      rw [image_univ, ← hfK]
      exact range_domRestrict f _
    have hb' : (⟨b, hb⟩ : Iic a) ∈ derivedSet univ := by
      apply (embedding_mem_derivedSet hreal.isEmbedding univ ⟨b, hb⟩).mpr
      rwa [himage]
    have hordinal_image : Subtype.val '' (univ : Set (Iic a)) = Iic a := by
      rw [image_univ, Subtype.range_coe_subtype, ofPred_mem_eq]
    exact hordinal_image ▸
      (embedding_mem_derivedSet hordinal.isEmbedding univ ⟨b, hb⟩).mp hb'
  · rintro x ⟨b, hb, rfl⟩
    have hb' : (⟨b, hsubset hb⟩ : Iic a) ∈ derivedSet univ := by
      apply (embedding_mem_derivedSet hordinal.isEmbedding univ ⟨b, hsubset hb⟩).mpr
      simpa only [image_univ, Subtype.range_coe_subtype, ofPred_mem_eq] using hb
    have himage : (fun c : Iic a => f c) '' univ = K := by
      rw [image_univ, ← hfK]
      exact range_domRestrict f _
    exact himage ▸
      (embedding_mem_derivedSet hreal.isEmbedding univ ⟨b, hsubset hb⟩).mp hb'

private theorem derived_ordinal_interval {a : Ordinal.{0}}
    (ha : a ∈ derivedSet (Iic a)) :
    ∃ b : Ordinal.{0}, a = ω * (1 + b) ∧
      derivedSet (Iic a) = (fun c => ω * (1 + c)) '' Iic b := by
  have hlim := (mem_derivedSet.mp ha).isSuccLimit
  obtain ⟨d, hd⟩ := isSuccPrelimit_iff_omega0_dvd.mp hlim.isSuccPrelimit
  have hdpos : 0 < d := by
    by_contra! h
    exact hlim.bot_lt.ne' (by simpa [le_zero_iff.mp h] using hd)
  have hdeq : ω * (1 + (d - 1)) = a := by
    rw [Ordinal.add_sub_cancel_of_le (one_le_iff_pos.mpr hdpos), ← hd]
  have hmono : StrictMono fun c : Ordinal.{0} => ω * (1 + c) :=
    (isNormal_mul_right omega0_pos).strictMono.comp add_right_strictMono
  refine ⟨d - 1, hdeq.symm, ?_⟩
  ext c
  constructor
  · intro hc
    have hclim := (mem_derivedSet.mp hc).isSuccLimit
    have hcle : c ≤ a := (isClosed_iff_derivedSet_subset _).mp isClosed_Iic hc
    obtain ⟨e, he⟩ := isSuccPrelimit_iff_omega0_dvd.mp hclim.isSuccPrelimit
    have hepos : 0 < e := by
      by_contra! h
      exact hclim.bot_lt.ne' (by simpa [le_zero_iff.mp h] using he)
    have heeq : ω * (1 + (e - 1)) = c := by
      rw [Ordinal.add_sub_cancel_of_le (one_le_iff_pos.mpr hepos), ← he]
    refine ⟨e - 1, hmono.le_iff_le.mp ?_, heeq⟩
    rwa [heeq, hdeq]
  · rintro ⟨c, hc, rfl⟩
    have hclim : IsSuccLimit (ω * (1 + c)) :=
      isSuccLimit_mul_left isSuccLimit_omega0 (zero_lt_one.trans_le le_self_add)
    have hcle : ω * (1 + c) ≤ a := (hmono.monotone hc).trans_eq hdeq
    rw [mem_derivedSet, SuccOrder.accPt_principal]
    refine ⟨hclim.not_isMin, fun e he => ?_⟩
    obtain ⟨d, hd⟩ := (hclim.lt_iff_nonempty_Ioo).mp he
    exact ⟨d, hd.2.le.trans hcle, hd⟩

private theorem derived_enumeration_one {K : Set ℝ} (hK : IsCompact K)
    {a : Ordinal.{0}} {f : Ordinal.{0} → ℝ} (hf : StrictAntiOn f (Iic a))
    (hfK : f '' Iic a = K) (hfa : f a = 0) (hzero : 0 ∈ derivedSet K) :
    ∃ b : Ordinal.{0}, a = ω * (1 + b) ∧
      StrictAntiOn (fun c => f (ω * (1 + c))) (Iic b) ∧
      (fun c => f (ω * (1 + c))) '' Iic b = derivedSet K ∧
      f (ω * (1 + b)) = 0 := by
  have hderived := derived_real_interval hK hf hfK
  have ha : a ∈ derivedSet (Iic a) := by
    obtain ⟨b, hb, hfb⟩ := hderived ▸ hzero
    have hbmem : b ∈ Iic a := (isClosed_iff_derivedSet_subset _).mp isClosed_Iic hb
    have hba : b = a := hf.injOn hbmem (mem_Iic.mpr le_rfl) (hfb.trans hfa.symm)
    rwa [hba] at hb
  obtain ⟨b, hab, hdb⟩ := derived_ordinal_interval ha
  have hmono : StrictMono fun c : Ordinal.{0} => ω * (1 + c) :=
    (isNormal_mul_right omega0_pos).strictMono.comp add_right_strictMono
  have hmaps : MapsTo (fun c => ω * (1 + c)) (Iic b) (Iic a) :=
    fun c hc => (hmono.monotone hc).trans_eq hab.symm
  refine ⟨b, hab, hf.comp_strictMonoOn (hmono.strictMonoOn _) hmaps, ?_, ?_⟩
  · rw [← image_image, ← hdb, ← hderived]
  · rwa [← hab]

private theorem derived_enumeration_iterate {K : Set ℝ} (hK : IsCompact K)
    {a : Ordinal.{0}} {f : Ordinal.{0} → ℝ} (hf : StrictAntiOn f (Iic a))
    (hfK : f '' Iic a = K) (hfa : f a = 0) {n : ℕ} (hn : 1 ≤ n)
    (hzero : 0 ∈ derivedSet^[n] K) :
    ∃ b : Ordinal.{0}, a = ω ^ (n : Ordinal) * (1 + b) ∧
      StrictAntiOn (fun c => f (ω ^ (n : Ordinal) * (1 + c))) (Iic b) ∧
      (fun c => f (ω ^ (n : Ordinal) * (1 + c))) '' Iic b = derivedSet^[n] K ∧
      f (ω ^ (n : Ordinal) * (1 + b)) = 0 := by
  have hcompact (m : ℕ) : IsCompact (derivedSet^[m] K) := by
    induction m with
    | zero => exact hK
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.of_isClosed_subset (isClosed_derivedSet _)
        ((isClosed_iff_derivedSet_subset _).mp ih.isClosed)
  induction n, hn using Nat.le_induction with
  | base =>
    simpa only [Nat.cast_one, opow_one, Function.iterate_one] using
      derived_enumeration_one hK hf hfK hfa hzero
  | succ m hm ih =>
    have hzero_m : 0 ∈ derivedSet^[m] K := by
      rw [Function.iterate_succ_apply'] at hzero
      exact (isClosed_iff_derivedSet_subset _).mp (hcompact m).isClosed hzero
    obtain ⟨b, hab, hfb, hfKb, hfb0⟩ := ih hzero_m
    obtain ⟨c, hbc, hfc, hfKc, hfc0⟩ :=
      derived_enumeration_one (hcompact m) hfb hfKb hfb0
        (by simpa only [Function.iterate_succ_apply'] using hzero)
    have hindex (d : Ordinal.{0}) :
        ω ^ (m : Ordinal) * (1 + ω * (1 + d)) = ω ^ ((m + 1 : ℕ) : Ordinal) * (1 + d) := by
      have hω : ω ≤ ω * (1 + d) := le_mul_left _ (zero_lt_one.trans_le le_self_add)
      rw [one_add_of_omega0_le hω, Nat.cast_add, Nat.cast_one, opow_add_one, mul_assoc]
    refine ⟨c, ?_, ?_, ?_, ?_⟩
    · rw [hab, hbc, hindex]
    · simpa only [hindex] using hfc
    · simpa only [hindex, Function.iterate_succ_apply'] using hfKc
    · simpa only [hindex] using hfc0

private theorem ordinal_enumeration {K : Set ℝ} {μ : ℕ} {ρ : ℝ}
    (hK : IsSelfSimilarCompactSet K μ ρ) :
    ∃ a : Ordinal.{0}, ∃ f : Ordinal.{0} → ℝ,
      StrictAntiOn f (Iic a) ∧ f '' Iic a = K ∧ f a = 0 ∧ K ⊆ Icc 0 (f 0) := by
  classical
  have hzero : (0 : ℝ) ∈ K := by
    rw [isSelfSimilarCompactSet_eq_union_layers hK]
    exact Or.inl (mem_singleton 0)
  let z : Kᵒᵈ := ⟨0, hzero⟩
  let : WellFoundedLT Kᵒᵈ := hK.2.2.2.2.1
  let a := typein (α := Kᵒᵈ) (· < ·) z
  let f : Ordinal.{0} → ℝ := fun b =>
    if hb : b < typeLT Kᵒᵈ then (enum (· < ·) ⟨b, hb⟩ : Kᵒᵈ).val else 0
  have ha : a < typeLT Kᵒᵈ := typein_lt_type (· < ·) z
  have hvalue (b : Ordinal.{0}) (hb : b < typeLT Kᵒᵈ) :
      f b = (enum (· < ·) ⟨b, hb⟩ : Kᵒᵈ).val := dite_eq_left hb
  have hanti : StrictAntiOn f (Iic a) := by
    intro b hb c hc hbc
    rw [hvalue b (hb.trans_lt ha), hvalue c (hc.trans_lt ha)]
    exact (enum_lt_enum (r := (· < ·))
      (o₁ := ⟨b, hb.trans_lt ha⟩) (o₂ := ⟨c, hc.trans_lt ha⟩)).mpr hbc
  have himage : f '' Iic a = K := by
    apply Subset.antisymm
    · rintro x ⟨b, hb, rfl⟩
      rw [hvalue b (hb.trans_lt ha)]
      exact (enum (· < ·) ⟨b, hb.trans_lt ha⟩ : Kᵒᵈ).property
    · intro x hx
      let y : Kᵒᵈ := ⟨x, hx⟩
      refine ⟨typein (α := Kᵒᵈ) (· < ·) y, ?_, ?_⟩
      · exact (typein_le_typein (α := Kᵒᵈ) (· < ·) (a := y) (b := z)).mpr
          (not_lt.mpr (hK.2.2.2.1 hx))
      · rw [hvalue _ (typein_lt_type (· < ·) y), enum_typein]
  refine ⟨a, f, hanti, himage, ?_, ?_⟩
  · rw [hvalue a ha, enum_typein]
  · intro x hx
    refine ⟨hK.2.2.2.1 hx, ?_⟩
    obtain ⟨b, hb, rfl⟩ := himage.symm ▸ hx
    exact hanti.antitoneOn (by change 0 ≤ a; exact zero_le) hb zero_le

/-- **Order type of a self-similar compact set.** Let $K$ be a self-similar compact set of module
$\mu \ge 1$ and ratio $\rho$. Then there is a strictly decreasing map $\alpha \mapsto K[\alpha]$
from the ordinals $\alpha \le \omega^\omega$ onto $K$ (so $K$ has order type $\omega^\omega + 1$
under the reverse order) with $K[\omega^\omega] = 0$, $K[0] > 0$ and $K \subseteq [0, K[0]]$.

The hypothesis $\mu \ge 1$ is the paper's convention that $\mu$ is a natural number; for
$\mu = 0$ the set $\{0\}$ would satisfy the definition.

Source: J. Arias de Reyna, *Arithmetical Self-Similar Compact Sets*, INTEGERS 24
(2024), Article A21, Proposition 1. -/
public theorem isSelfSimilarCompactSet_enumeration {K : Set ℝ} {μ : ℕ} {ρ : ℝ}
    (hμ : 0 < μ) (hK : IsSelfSimilarCompactSet K μ ρ) :
    ∃ f : Ordinal.{0} → ℝ, StrictAntiOn f (Set.Iic (ω ^ ω)) ∧ f '' Set.Iic (ω ^ ω) = K ∧
      f (ω ^ ω) = 0 ∧ 0 < f 0 ∧ K ⊆ Set.Icc 0 (f 0) := by
  obtain ⟨a, f, hf, hfK, hfa, hbound⟩ := ordinal_enumeration hK
  have hzero : (0 : ℝ) ∈ K := by
    rw [← hfa, ← hfK]
    exact mem_image_of_mem f (mem_Iic.mpr le_rfl)
  have hzero_derived : (0 : ℝ) ∈ derivedSet^[μ] K := by
    have hmem : (0 : ℝ) ∈ ρ • derivedSet^[μ] K := hK.smul_derivedSet_iterate.symm ▸ hzero
    obtain ⟨x, hx, hρx⟩ := hmem
    have hρ0 : ρ ≠ 0 := (zero_lt_one.trans hK.1).ne'
    have hx0 : x = 0 := (mul_eq_zero.mp (by simpa using hρx)).resolve_left hρ0
    rwa [hx0] at hx
  obtain ⟨b, hab, hg, hgK, hg0⟩ :=
    derived_enumeration_iterate hK.2.2.1 hf hfK hfa hμ hzero_derived
  let g : Ordinal.{0} → ℝ := fun c => ρ * f (ω ^ (μ : Ordinal) * (1 + c))
  have hρpos : 0 < ρ := zero_lt_one.trans hK.1
  have hganti : StrictAntiOn g (Iic b) := fun c hc d hd hcd =>
    mul_lt_mul_of_pos_left (hg hc hd hcd) hρpos
  have hgimage : g '' Iic b = K := by
    rw [← hK.smul_derivedSet_iterate, ← hgK]
    ext x
    simp only [g, mem_image, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨f (ω ^ (μ : Ordinal) * (1 + c)), ⟨c, hc, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨c, hc, rfl⟩
  have hba : a = b := same_enumeration_domain hf hfK hganti hgimage
  subst b
  have hωμ : ω ≤ ω ^ (μ : Ordinal.{0}) := by
    have hμ' : (1 : Ordinal.{0}) ≤ μ := by exact_mod_cast Nat.succ_le_iff.mpr hμ
    simpa only [opow_one] using
      opow_le_opow_right omega0_pos hμ'
  have hωa : ω ≤ a := by
    rw [hab]
    exact hωμ.trans (le_mul_left _ (zero_lt_one.trans_le le_self_add))
  have hafixed : a = ω ^ (μ : Ordinal) * a := by
    simpa only [one_add_of_omega0_le hωa] using hab
  have hpow (n : ℕ) : ω ^ (n : Ordinal.{0}) ≤ a := by
    induction n with
    | zero => exact (by simpa using (one_le_iff_pos.mpr (omega0_pos.trans_le hωa)))
    | succ n ih =>
      have hindex : ω ^ ((n + 1 : ℕ) : Ordinal.{0}) = ω * ω ^ (n : Ordinal) := by
        calc
          ω ^ ((n + 1 : ℕ) : Ordinal.{0}) = ω ^ (1 + (n : Ordinal)) := by
            congr 1
            norm_cast
            exact Nat.add_comm n 1
          _ = ω * ω ^ (n : Ordinal) := by rw [opow_add, opow_one]
      rw [hindex]
      exact (mul_le_mul_right ih ω).trans
        ((mul_le_mul_left hωμ a).trans_eq hafixed.symm)
  have htop : ω ^ ω ≤ a := by
    apply (opow_le_of_isSuccLimit omega0_pos.ne' isSuccLimit_omega0).mpr
    intro c hc
    obtain ⟨n, rfl⟩ := lt_omega0.mp hc
    exact hpow n
  have heq : f (ω ^ ω) = g (ω ^ ω) := by
    let f' : Iic a → ℝᵒᵈ := fun c => OrderDual.toDual (f c)
    let g' : Iic a → ℝᵒᵈ := fun c => OrderDual.toDual (g c)
    have hf' : StrictMono f' := fun c d hcd => hf c.property d.property hcd
    have hg' : StrictMono g' := fun c d hcd => hganti c.property d.property hcd
    have hrange : range f' = range g' := by
      change range ((Iic a).domRestrict f) = range ((Iic a).domRestrict g)
      rw [range_domRestrict, range_domRestrict, hfK, hgimage]
    exact congrFun ((hf'.range_inj_of_wellFoundedLT hg').mp hrange) ⟨ω ^ ω, htop⟩
  have hindex_top : ω ^ (μ : Ordinal.{0}) * (1 + ω ^ ω) = ω ^ ω := by
    have hω : ω ≤ (ω ^ ω : Ordinal.{0}) := by
      simpa only [opow_one] using opow_le_opow_right omega0_pos one_lt_omega0.le
    rw [one_add_of_omega0_le hω, ← opow_add, natCast_add_omega0]
  have hfzero : f (ω ^ ω) = 0 := by
    change f (ω ^ ω) = ρ * f (ω ^ (μ : Ordinal) * (1 + ω ^ ω)) at heq
    rw [hindex_top] at heq
    have hmul : (ρ - 1) * f (ω ^ ω) = 0 := by
      rw [sub_mul, one_mul, ← heq, _root_.sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hK.1.ne')
  have haeq : a = ω ^ ω := hf.injOn (mem_Iic.mpr le_rfl) htop (hfa.trans hfzero.symm)
  subst a
  refine ⟨f, hf, hfK, hfa, ?_, hbound⟩
  rw [← hfa]
  exact hf (mem_Iic.mpr zero_le) (mem_Iic.mpr le_rfl) (opow_pos _ omega0_pos)

end

end MetaMathlibExt
