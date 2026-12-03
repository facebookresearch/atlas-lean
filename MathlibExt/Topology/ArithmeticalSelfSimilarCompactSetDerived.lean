/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSet
import Mathlib.SetTheory.Ordinal.Topology
import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetIsArithmeticalCompactSetDerivedSetIterate

/-!
# Enumerating the derived sets of a self-similar compact set

The decreasing enumeration of the `n`-th derived set is obtained from the original enumeration
by reindexing with ordinal multiplication. When $K$ is a self-similar compact set and $K$ and its
zeroth layer have decreasing enumerations on $[0, \omega^\omega]$ and $[0, \omega^\omega)$,
respectively, the zeroth-layer enumeration keeps each finite index and takes the successor of
each infinite index. For a layer of index $u \ge 1$ with a decreasing enumeration on
$[0, \omega^\omega)$, taking the isolated points of the $u$-th derived set gives the reindexing
$\alpha \mapsto \omega^u(\alpha + 1)$ in the enumeration of $K$.

## References

* J. Arias de Reyna, *Arithmetical Self-Similar Compact Sets*, INTEGERS 24 (2024), Article A21,
  pp. 1–22, Proposition 3 (p. 4). https://math.colgate.edu/~integers/y21/y21.pdf
-/

namespace MetaMathlibExt

open Ordinal Order Set

namespace isSelfSimilarCompactSet_derivedSet_enum

private theorem image_derivedSet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsClosedEmbedding f) (s : Set X) :
    derivedSet (f '' s) = f '' derivedSet s := by
  apply Subset.antisymm _ (hf.continuous.image_derivedSet hf.injective)
  intro y hy
  have hy_range : y ∈ range f :=
    hf.isClosed_range.closure_subset
      (closure_mono (image_subset_range f s) (derivedSet_subset_closure _ hy))
  obtain ⟨x, rfl⟩ := hy_range
  refine ⟨x, ?_, rfl⟩
  simp only [mem_derivedSet, accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt] at hy ⊢
  rwa [← Set.image_singleton, ← Set.image_sdiff hf.injective, hf.closure_image_eq,
    hf.injective.mem_set_image] at hy

private theorem index_strictMono (m : ℕ) :
    StrictMono fun α : Ordinal.{0} => ω ^ (m : Ordinal) * (1 + α) :=
  (isNormal_mul_right (opow_pos _ omega0_pos)).strictMono.comp add_right_strictMono

private theorem index_top (m : ℕ) :
    ω ^ (m : Ordinal) * (1 + (ω ^ ω : Ordinal.{0})) = ω ^ ω := by
  have hω : ω ≤ (ω ^ ω : Ordinal.{0}) := by
    calc
      ω = ω ^ (1 : Ordinal) := (opow_one _).symm
      _ ≤ ω ^ ω := opow_le_opow_right omega0_pos one_lt_omega0.le
  rw [one_add_of_omega0_le hω, ← opow_add, natCast_add_omega0]

private theorem index_mapsTo (m : ℕ) :
    MapsTo (fun α : Ordinal.{0} => ω ^ (m : Ordinal) * (1 + α)) (Iic (ω ^ ω)) (Iic (ω ^ ω)) :=
  fun _ hα => ((index_strictMono m).monotone hα).trans (index_top m).le

private theorem mem_derivedSet_Iic_iff {β b : Ordinal.{0}} :
    β ∈ derivedSet (Iic b) ↔ β ≤ b ∧ IsSuccLimit β := by
  constructor
  · intro h
    exact ⟨(isClosed_iff_derivedSet_subset _).mp isClosed_Iic h, (mem_derivedSet.mp h).isSuccLimit⟩
  · rintro ⟨hle, hlim⟩
    rw [mem_derivedSet, SuccOrder.accPt_principal]
    refine ⟨hlim.not_isMin, fun γ hγ => ?_⟩
    obtain ⟨δ, hδ⟩ := (hlim.lt_iff_nonempty_Ioo).mp hγ
    exact ⟨δ, hδ.2.le.trans hle, hδ⟩

private theorem ordinal_derivedSet :
    derivedSet (Iic (ω ^ ω : Ordinal.{0})) = (fun α => ω * (1 + α)) '' Iic (ω ^ ω) := by
  ext β
  rw [mem_derivedSet_Iic_iff]
  constructor
  · rintro ⟨hle, hlim⟩
    obtain ⟨γ, hγ⟩ := isSuccPrelimit_iff_omega0_dvd.mp hlim.isSuccPrelimit
    have hγpos : 0 < γ := by
      by_contra! h
      exact hlim.bot_lt.ne' (by simpa [le_zero_iff.mp h] using hγ)
    have heq : ω * (1 + (γ - 1)) = β := by
      rw [Ordinal.add_sub_cancel_of_le (one_le_iff_pos.mpr hγpos), ← hγ]
    refine ⟨γ - 1, ?_, heq⟩
    have hmono : StrictMono fun α : Ordinal.{0} => ω * (1 + α) := by
      simpa only [Nat.cast_one, opow_one] using index_strictMono 1
    have htop : ω * (1 + (ω ^ ω : Ordinal.{0})) = ω ^ ω := by
      simpa only [Nat.cast_one, opow_one] using index_top 1
    exact hmono.le_iff_le.mp (by rwa [heq, htop])
  · rintro ⟨α, hα, rfl⟩
    have hlim : IsSuccLimit (ω * (1 + α)) :=
      isSuccLimit_mul_left isSuccLimit_omega0 (zero_lt_one.trans_le le_self_add)
    have hle : ω * (1 + α) ≤ ω ^ ω := by
      simpa only [Nat.cast_one, opow_one, mem_Iic] using index_mapsTo 1 hα
    exact ⟨hle, hlim⟩

private theorem derivedSet_image_index_one {K : Set ℝ} (hK : IsCompact K)
    {f : Ordinal.{0} → ℝ} (hf : StrictAntiOn f (Iic (ω ^ ω))) (hfK : f '' Iic (ω ^ ω) = K) :
    derivedSet K = (fun α => f (ω * (1 + α))) '' Iic (ω ^ ω) := by
  let e : Iic (ω ^ ω : Ordinal.{0}) ≃o Kᵒᵈ :=
    StrictMono.orderIsoOfSurjective
      (fun a => ⟨f a, hfK ▸ mem_image_of_mem f a.property⟩)
      (fun a b hab => hf a.property b.property hab)
      (by
        intro y
        have hy : (OrderDual.ofDual y).val ∈ f '' Iic (ω ^ ω) :=
          hfK.symm ▸ (OrderDual.ofDual y).property
        obtain ⟨a, ha, h⟩ := hy
        exact ⟨⟨a, ha⟩, Subtype.ext h⟩)
  -- The inverse is continuous because it pulls ordinal rays back to open rays in the subtype.
  have he : Continuous e.symm := by
    refine OrderTopology.continuous_iff.mpr fun a => ⟨?_, ?_⟩
    · have h : e.symm ⁻¹' Ioi a = Ioi (e a) := by ext b; simp
      rw [h]
      change IsOpen (Subtype.val ⁻¹' Iio (OrderDual.ofDual (e a)).val)
      exact isOpen_Iio.preimage continuous_subtype_val
    · have h : e.symm ⁻¹' Iio a = Iio (e a) := by ext b; simp
      rw [h]
      change IsOpen (Subtype.val ⁻¹' Ioi (OrderDual.ofDual (e a)).val)
      exact isOpen_Ioi.preimage continuous_subtype_val
  let : CompactSpace Kᵒᵈ := isCompact_iff_compactSpace.mp hK
  let H : Kᵒᵈ ≃ₜ Iic (ω ^ ω : Ordinal.{0}) :=
    e.symm.toEquiv.toHomeomorphOfContinuousClosed he he.isClosedMap
  have hreal : Topology.IsClosedEmbedding (fun a : Iic (ω ^ ω : Ordinal.{0}) => f a) :=
    hK.isClosed.isClosedEmbedding_subtypeVal.comp H.symm.isClosedEmbedding
  have hord := image_derivedSet
    (isClosed_Iic (a := (ω ^ ω : Ordinal.{0}))).isClosedEmbedding_subtypeVal univ
  rw [image_univ, Subtype.range_coe_subtype] at hord
  change derivedSet (Iic (ω ^ ω : Ordinal.{0})) = _ at hord
  rw [ordinal_derivedSet] at hord
  have hreal_image : (fun a : Iic (ω ^ ω : Ordinal.{0}) => f a) '' univ = K := by
    rw [image_univ, ← hfK]
    exact Set.range_domRestrict f _
  rw [← hreal_image, image_derivedSet hreal, ← image_image f Subtype.val, ← hord, image_image]

private noncomputable def layerZeroIndex (β : Ordinal.{0}) : Ordinal.{0} :=
  if β < ω then β else succ β

private theorem layerZeroIndex_strictMono : StrictMono layerZeroIndex := by
  intro a b hab
  by_cases hb : b < ω
  · simpa only [layerZeroIndex, ite_eq_left (hab.trans hb), ite_eq_left hb] using hab
  · by_cases ha : a < ω
    · simpa only [layerZeroIndex, ite_eq_left ha, ite_eq_right hb] using hab.trans_le (le_succ b)
    · simpa only [layerZeroIndex, ite_eq_right ha, ite_eq_right hb] using succ_lt_succ_iff.mpr hab

private theorem layerZeroIndex_lt {β : Ordinal.{0}} (hβ : β < ω ^ ω) :
    layerZeroIndex β < ω ^ ω := by
  unfold layerZeroIndex
  split
  · exact hβ
  · exact (isSuccLimit_opow one_lt_omega0 isSuccLimit_omega0).succ_lt hβ

private theorem image_layerZeroIndex :
    layerZeroIndex '' Iio (ω ^ ω) = Iic (ω ^ ω) \ derivedSet (Iic (ω ^ ω)) := by
  ext β
  constructor
  · rintro ⟨α, hα, rfl⟩
    refine ⟨(layerZeroIndex_lt hα).le, fun h => ?_⟩
    have hlim := (mem_derivedSet_Iic_iff.mp h).2
    by_cases ha : α < ω
    · rw [layerZeroIndex, ite_eq_left ha] at hlim
      exact ha.not_ge (omega0_le_of_isSuccLimit hlim)
    · rw [layerZeroIndex, ite_eq_right ha] at hlim
      exact not_isSuccLimit_succ _ hlim
  · rintro ⟨hle, hnot⟩
    have hnlim : ¬ IsSuccLimit β := fun hl => hnot (mem_derivedSet_Iic_iff.mpr ⟨hle, hl⟩)
    have hlt : β < ω ^ ω := lt_of_le_of_ne hle (fun heq =>
      hnlim (heq ▸ isSuccLimit_opow one_lt_omega0 isSuccLimit_omega0))
    rcases lt_or_ge β ω with hβ | hβ
    · exact ⟨β, hlt, ite_eq_left hβ⟩
    · have hpos : 0 < β := omega0_pos.trans_le hβ
      have hnpre : ¬ IsSuccPrelimit β := fun hp =>
        hnlim (Ordinal.isSuccLimit_iff.mpr ⟨hpos.ne', hp⟩)
      obtain ⟨γ, rfl⟩ := mem_range_succ_of_not_isSuccPrelimit hnpre
      have hγ : ¬ γ < ω := fun hh => (isSuccLimit_omega0.succ_lt hh).not_ge hβ
      exact ⟨γ, (le_succ γ).trans_lt hlt, ite_eq_right hγ⟩

private theorem image_iterate_derivedSet_index {K : Set ℝ} {μ : ℕ} {ρ : ℝ}
    (hK : IsSelfSimilarCompactSet K μ ρ) {f : Ordinal.{0} → ℝ}
    (hf : StrictAntiOn f (Iic (ω ^ ω))) (hfK : f '' Iic (ω ^ ω) = K)
    {m : ℕ} (hm : 1 ≤ m) :
    (fun β => f (ω ^ (m : Ordinal) * (1 + β))) '' Iic (ω ^ ω) = derivedSet^[m] K := by
  induction m, hm using Nat.le_induction with
  | base =>
    simpa only [Nat.cast_one, opow_one, Function.iterate_one] using
      (derivedSet_image_index_one (K := K) (hK.isCompact_iterate_derivedSet 0) hf hfK).symm
  | succ m _ ih =>
    rw [Function.iterate_succ_apply']
    rw [derivedSet_image_index_one (hK.isCompact_iterate_derivedSet m)
      (hf.comp_strictMonoOn ((index_strictMono m).strictMonoOn _) (index_mapsTo m)) ih]
    congr 1
    funext β
    have hω : ω ≤ ω * (1 + β) := le_mul_left _ (zero_lt_one.trans_le le_self_add)
    rw [Function.comp_apply, one_add_of_omega0_le hω, Nat.cast_succ, opow_add_one, mul_assoc]

private theorem layer_zero_eq_index {K : Set ℝ} (hK : IsCompact K) {f t : Ordinal.{0} → ℝ}
    (hf : StrictAntiOn f (Iic (ω ^ ω))) (hfK : f '' Iic (ω ^ ω) = K)
    (ht : StrictAntiOn t (Iio (ω ^ ω))) (htK : t '' Iio (ω ^ ω) = K \ derivedSet K)
    {α : Ordinal.{0}} (hα : α < ω ^ ω) : t α = f (layerZeroIndex α) := by
  let s := Iio (ω ^ ω : Ordinal.{0})
  let f' : s → ℝᵒᵈ := fun β => OrderDual.toDual (f (layerZeroIndex β))
  let t' : s → ℝᵒᵈ := fun β => OrderDual.toDual (t β)
  have hf' : StrictMono f' := fun a b hab =>
    hf (layerZeroIndex_lt a.property).le (layerZeroIndex_lt b.property).le
      (layerZeroIndex_strictMono hab)
  have ht' : StrictMono t' := fun a b hab => ht a.property b.property hab
  have hrange : range t' = range f' := by
    change range (s.domRestrict t) = range (s.domRestrict (f ∘ layerZeroIndex))
    rw [Set.range_domRestrict, Set.range_domRestrict, htK, derivedSet_image_index_one hK hf hfK,
      ← image_image f, ← ordinal_derivedSet,
      ← hfK, ← hf.injOn.image_sdiff_subset ((isClosed_iff_derivedSet_subset _).mp isClosed_Iic),
      ← image_layerZeroIndex, image_image]
    rfl
  exact congrFun ((ht'.range_inj_of_wellFoundedLT hf').mp hrange) ⟨α, hα⟩

private theorem one_add_layerZeroIndex (α : Ordinal.{0}) : 1 + layerZeroIndex α = α + 1 := by
  rcases lt_or_ge α ω with hα | hα
  · rw [layerZeroIndex, ite_eq_left hα]
    obtain ⟨n, rfl⟩ := lt_omega0.mp hα
    exact_mod_cast Nat.add_comm 1 n
  · rw [layerZeroIndex, ite_eq_right hα.not_gt, succ_eq_add_one,
      one_add_of_omega0_le (hα.trans (lt_add_one α).le)]

end isSelfSimilarCompactSet_derivedSet_enum

open isSelfSimilarCompactSet_derivedSet_enum in
/-- **Enumerating the derived sets of a self-similar compact set.** Let $K$ be a self-similar
compact set of module $\mu$ and ratio $\rho$, let $n \ge 1$, and write $K^{(n)}$ for the $n$-th
derived set of $K$. Let $\alpha \mapsto K[\alpha]$ and $\alpha \mapsto K^{(n)}[\alpha]$ be
strictly decreasing maps from the ordinals $\alpha \le \omega^\omega$ onto $K$ and onto
$K^{(n)}$, respectively. Then $K^{(n)}[\alpha] = K[\omega^n (1 + \alpha)]$ (ordinal
arithmetic) for every ordinal $\alpha \le \omega^\omega$.

Source: J. Arias de Reyna, *Arithmetical Self-Similar Compact Sets*, INTEGERS 24
(2024), Article A21, Proposition 3. -/
public theorem isSelfSimilarCompactSet_derivedSet_enum {K : Set ℝ} {μ : ℕ} {ρ : ℝ}
    (hK : IsSelfSimilarCompactSet K μ ρ) {n : ℕ} (hn : 1 ≤ n) {f g : Ordinal.{0} → ℝ}
    (hf : StrictAntiOn f (Set.Iic (ω ^ ω))) (hfK : f '' Set.Iic (ω ^ ω) = K)
    (hg : StrictAntiOn g (Set.Iic (ω ^ ω))) (hgK : g '' Set.Iic (ω ^ ω) = derivedSet^[n] K)
    {α : Ordinal.{0}} (hα : α ≤ ω ^ ω) :
    g α = f (ω ^ (n : Ordinal) * (1 + α)) := by
  let s := Iic (ω ^ ω : Ordinal.{0})
  let g' : s → ℝᵒᵈ := fun β => OrderDual.toDual (g β)
  let f' : s → ℝᵒᵈ := fun β => OrderDual.toDual (f (ω ^ (n : Ordinal) * (1 + β)))
  have hg' : StrictMono g' := fun a b hab => hg a.property b.property hab
  have hf' : StrictMono f' := fun a b hab =>
    hf (index_mapsTo n a.property) (index_mapsTo n b.property) (index_strictMono n hab)
  have hrange : range g' = range f' := by
    change range (s.domRestrict g) = range (s.domRestrict fun β => f (ω ^ (n : Ordinal) * (1 + β)))
    rw [Set.range_domRestrict, Set.range_domRestrict, hgK,
      image_iterate_derivedSet_index hK hf hfK hn]
  exact congrFun ((hg'.range_inj_of_wellFoundedLT hf').mp hrange) ⟨α, hα⟩

open isSelfSimilarCompactSet_derivedSet_enum in
/-- **Enumerating the isolated points of a self-similar compact set.** Let $K$ be a self-similar
compact set of module $\mu$ and ratio $\rho$, and let $T_0 = K \setminus K'$ be the set of
isolated points of $K$, where $K'$ is the derived set of $K$. Let $\alpha \mapsto K[\alpha]$ be a
strictly decreasing map from the ordinals $\alpha \le \omega^\omega$ onto $K$, and
$\alpha \mapsto T_0[\alpha]$ a strictly decreasing map from the ordinals $\alpha < \omega^\omega$
onto $T_0$. Then for every ordinal $\alpha < \omega^\omega$, $T_0[\alpha] = K[\alpha]$ if
$\alpha < \omega$, and $T_0[\alpha] = K[\alpha + 1]$ if $\omega \le \alpha$.

The paper writes $0 \le \alpha \le \omega^\omega$; the layer has order type $\omega^\omega$ (its
indices in $K$ are $0$ and the successor ordinals below $\omega^\omega$), so $T_0[\omega^\omega]$
is undefined and the range here is $\alpha < \omega^\omega$.

Source: J. Arias de Reyna, *Arithmetical Self-Similar Compact Sets*, INTEGERS 24
(2024), Article A21, Proposition 3. -/
public theorem isSelfSimilarCompactSet_layer_zero_enum {K : Set ℝ} {μ : ℕ} {ρ : ℝ}
    (hK : IsSelfSimilarCompactSet K μ ρ) {f t : Ordinal.{0} → ℝ}
    (hf : StrictAntiOn f (Set.Iic (ω ^ ω))) (hfK : f '' Set.Iic (ω ^ ω) = K)
    (ht : StrictAntiOn t (Set.Iio (ω ^ ω))) (htK : t '' Set.Iio (ω ^ ω) = selfSimilarLayer K 0)
    {α : Ordinal.{0}} (hα : α < ω ^ ω) :
    (α < ω → t α = f α) ∧ (ω ≤ α → t α = f (α + 1)) := by
  have heq := layer_zero_eq_index (hK.isCompact_iterate_derivedSet 0) hf hfK ht
    ((selfSimilarLayer_zero K) ▸ htK) hα
  exact ⟨fun h => by simpa only [layerZeroIndex, ite_eq_left h] using heq,
    fun h => by simpa only [layerZeroIndex, ite_eq_right h.not_gt, succ_eq_add_one] using heq⟩

open isSelfSimilarCompactSet_derivedSet_enum in
/-- **Enumerating the higher layers of a self-similar compact set.** Let $K$ be a self-similar
compact set of module $\mu$ and ratio $\rho$, let $u \ge 1$, and let
$T_u = K^{(u)} \setminus K^{(u+1)}$, where $K^{(u)}$ is the $u$-th derived set of $K$. Let
$\alpha \mapsto K[\alpha]$ be a strictly decreasing map from the ordinals $\alpha \le \omega^\omega$
onto $K$, and $\alpha \mapsto T_u[\alpha]$ a strictly decreasing map from the ordinals
$\alpha < \omega^\omega$ onto $T_u$. Then $T_u[\alpha] = K[\omega^u (\alpha + 1)]$ (ordinal
arithmetic) for every ordinal $\alpha < \omega^\omega$.

The paper writes $0 \le \alpha \le \omega^\omega$; the layer has order type $\omega^\omega$, so the
range here is $\alpha < \omega^\omega$.

Source: J. Arias de Reyna, *Arithmetical Self-Similar Compact Sets*, INTEGERS 24
(2024), Article A21, Proposition 3. -/
public theorem isSelfSimilarCompactSet_layer_enum {K : Set ℝ} {μ : ℕ} {ρ : ℝ}
    (hK : IsSelfSimilarCompactSet K μ ρ) {u : ℕ} (hu : 1 ≤ u) {f t : Ordinal.{0} → ℝ}
    (hf : StrictAntiOn f (Set.Iic (ω ^ ω))) (hfK : f '' Set.Iic (ω ^ ω) = K)
    (ht : StrictAntiOn t (Set.Iio (ω ^ ω))) (htK : t '' Set.Iio (ω ^ ω) = selfSimilarLayer K u)
    {α : Ordinal.{0}} (hα : α < ω ^ ω) :
    t α = f (ω ^ (u : Ordinal) * (α + 1)) := by
  have hg : StrictAntiOn (fun β => f (ω ^ (u : Ordinal) * (1 + β))) (Iic (ω ^ ω)) :=
    hf.comp_strictMonoOn ((index_strictMono u).strictMonoOn _) (index_mapsTo u)
  have hshift : selfSimilarLayer (derivedSet^[u] K) 0 = selfSimilarLayer K u := by
    simpa only [Nat.zero_add] using selfSimilarLayer_iterate_derivedSet (K := K) u 0
  have ht' : t '' Iio (ω ^ ω) = derivedSet^[u] K \ derivedSet (derivedSet^[u] K) := by
    rw [htK, ← hshift, selfSimilarLayer_zero]
  simpa only [one_add_layerZeroIndex] using
    layer_zero_eq_index (hK.isCompact_iterate_derivedSet u) hg
      (image_iterate_derivedSet_index hK hf hfK hu) ht ht' hα

end MetaMathlibExt
