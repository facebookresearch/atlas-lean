/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.LeafLawGraph

/-!
# The neighbourhood count

A regular phylogeny `T` within blow-up distance `D` of `T₀` keeps `|E| - B` edges of `T₀`
(`B ≤ D`) and adds `B` more. Renaming the vertices of `T` back along the kept edges, and the
remaining ones to fresh names, turns its edge list into the kept edges plus `B` edges from a
pool of `O(n²)` unordered weighted edges. Since the leaf law is determined by this multiset
(`leafLaw_eq_of_relabel`), at most `(100 L n³)^D` distinct leaf laws arise, `L = ⌊g/Δ⌋ + 1`.
This proves `BlowupCount` with `C = 100 L` and `p = 3` (Roch–Sly's Claim 5.1 has `p = 2`; any
fixed `p` serves the logarithmic regime).
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {n : ℕ}

/- A fresh internal vertex name, longer than every vertex name of a tree on `n` labels. -/
def freshV (n k : ℕ) : BVert n := Sum.inr (List.replicate (n + 1 + k) false)

theorem freshV_injective (n : ℕ) : Function.Injective (freshV n) := by
  intro k k' h
  simp only [freshV, Sum.inr.injEq] at h
  have := congrArg List.length h
  simp at this; omega

open Classical in
/- The vertex names available to a code: the vertices of `T₀`, the leaves, and `2n` fresh
names. -/
noncomputable def poolV (T₀ : UTree (Fin n)) : Finset (BVert n) :=
  (vertsU T₀).toFinset ∪ Finset.univ.image Sum.inl ∪ (Finset.range (2 * n)).image (freshV n)

open Classical in
/- The unordered weighted edges available to a code. -/
noncomputable def poolE (T₀ : UTree (Fin n)) (g Δ : ℝ) : Finset (Sym2 (BVert n) × ℝ) :=
  ((poolV T₀ ×ˢ poolV T₀).image fun uv => s(uv.1, uv.2)) ×ˢ lengthSet g Δ

open Classical in
/- The codes of trees at blow-up distance `B` from `T₀`: the unordered kept edges plus `B`
edges from the pool. -/
noncomputable def cand (T₀ : UTree (Fin n)) (g Δ : ℝ) (B : ℕ) :
    Finset (Multiset (Sym2 (BVert n) × ℝ)) :=
  ((List.sublistsLen ((uEdgesG T₀).length - B) (uEdgesG T₀)).toFinset ×ˢ
      Fintype.piFinset (fun _ : Fin B => poolE T₀ g Δ)).image
    fun x => ((x.1.map nz : List _) : Multiset _) + ((List.ofFn x.2 : List _) : Multiset _)

/-! ### Sizes -/

theorem card_poolV_le {T₀ : UTree (Fin n)} (hn : T₀.labels.length = n) :
    (poolV T₀).card ≤ 5 * n := by
  classical
  unfold poolV
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
  have h1 : (vertsU T₀).toFinset.card ≤ 2 * n :=
    (List.toFinset_card_le _).trans ((length_vertsU_le T₀).trans (by rw [hn]))
  have h2 : (Finset.univ.image (Sum.inl : Fin n → BVert n)).card ≤ n :=
    Finset.card_image_le.trans (by simp)
  have h3 : ((Finset.range (2 * n)).image (freshV n)).card ≤ 2 * n :=
    Finset.card_image_le.trans (by simp)
  omega

theorem card_poolE_le {T₀ : UTree (Fin n)} (hn : T₀.labels.length = n) (g Δ : ℝ) :
    (poolE T₀ g Δ).card ≤ 25 * n ^ 2 * (⌊g / Δ⌋₊ + 1) := by
  classical
  unfold poolE
  rw [Finset.card_product]
  have h1 : ((poolV T₀ ×ˢ poolV T₀).image fun uv => s(uv.1, uv.2)).card ≤ 25 * n ^ 2 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    have := card_poolV_le hn
    nlinarith
  exact Nat.mul_le_mul h1 (card_lengthSet_le g Δ)

theorem length_utreeEdges (T : UTree (Fin n)) :
    (utreeEdges T).length = 2 * T.labels.length - 3 := by
  have hl := length_leaves_pos T.left
  have hr := length_leaves_pos T.right
  simp only [utreeEdges, List.length_cons, List.length_append, length_rtreeEdges, UTree.labels,
    List.length_map]
  omega

theorem length_uEdgesG {T : UTree (Fin n)} (hnd : T.labels.Nodup) :
    (uEdgesG T).length = 2 * T.labels.length - 3 := by
  rw [(forall₂_uEdgesG hnd).length_eq, length_utreeEdges]

theorem card_cand_le {T₀ : UTree (Fin n)} (hnd : T₀.labels.Nodup) (hn : T₀.labels.length = n)
    (hn2 : 2 ≤ n) (g Δ : ℝ) (B : ℕ) :
    (cand T₀ g Δ B).card ≤ (50 * (⌊g / Δ⌋₊ + 1) * n ^ 3) ^ B := by
  classical
  unfold cand
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  set m := (uEdgesG T₀).length
  have hm : m ≤ 2 * n := by simp only [m, length_uEdgesG hnd, hn]; omega
  have hm1 : 1 ≤ m := by simp only [m, length_uEdgesG hnd, hn]; omega
  have h1 : (List.sublistsLen (m - B) (uEdgesG T₀)).toFinset.card ≤ (2 * n) ^ B := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_sublistsLen]
    by_cases hB : B ≤ m
    · rw [Nat.choose_symm hB]
      exact (Nat.choose_le_pow m B).trans (Nat.pow_le_pow_left hm B)
    · rw [show m - B = 0 by omega, Nat.choose_zero_right]
      exact Nat.one_le_pow _ _ (by omega)
  have h2 := Nat.pow_le_pow_left (card_poolE_le hn g Δ) B
  calc (List.sublistsLen (m - B) (uEdgesG T₀)).toFinset.card * (poolE T₀ g Δ).card ^ B
      ≤ (2 * n) ^ B * (25 * n ^ 2 * (⌊g / Δ⌋₊ + 1)) ^ B := Nat.mul_le_mul h1 h2
    _ = (50 * (⌊g / Δ⌋₊ + 1) * n ^ 3) ^ B := by rw [← mul_pow]; ring_nf

theorem sum_range_pow_le {x : ℕ} (hx : 1 ≤ x) (D : ℕ) :
    ∑ B ∈ Finset.range (D + 1), x ^ B ≤ (2 * x) ^ D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ]
    have h1 : x ^ D ≤ (2 * x) ^ D := Nat.pow_le_pow_left (by omega) D
    calc ∑ B ∈ Finset.range (D + 1), x ^ B + x ^ (D + 1) ≤ (2 * x) ^ D + x ^ (D + 1) :=
          Nat.add_le_add_right ih _
      _ ≤ (2 * x) ^ (D + 1) := by
          rw [pow_succ, pow_succ]
          have h2 := Nat.mul_le_mul_right x h1
          have h3 := Nat.mul_le_mul_left ((2 * x) ^ D) hx
          nlinarith

theorem exists_ofFn_of_card {α : Type*} {R : Multiset α} {B : ℕ} (hR : R.card = B) (P : Finset α)
    (hP : ∀ x ∈ R, x ∈ P) : ∃ fR : Fin B → α, (∀ i, fR i ∈ P) ∧
      ((List.ofFn fR : List α) : Multiset α) = R := by
  have hl : R.toList.length = B := by rw [Multiset.length_toList, hR]
  refine ⟨fun i => R.toList.get (i.cast hl.symm), fun i => hP _ ?_, ?_⟩
  · exact Multiset.mem_toList.mp (List.get_mem _ _)
  · have : List.ofFn (fun i : Fin B => R.toList.get (i.cast hl.symm)) = R.toList := by
      refine List.ext_get (by simp [hl]) fun k h1 h2 => ?_
      simp
    rw [this, Multiset.coe_toList]

theorem edgeVerts_mono {F E : List (BVert n × BVert n × ℝ)} (h : F.Sublist E) :
    edgeVerts F ⊆ edgeVerts E := by
  rintro v ⟨e, he, hv⟩
  exact ⟨e, h.subset he, hv⟩

/-! ### The code of a nearby tree -/

/- **The code of a tree at blow-up distance `B`.** For regular `T₀`, `T` with `T` arising from
`T₀` by a `B`-blowup, some vertex renaming of `T`, injective on its vertices and fixing the
leaves, turns its edge list into a code in `cand T₀ g Δ B`. -/
theorem exists_code {f g Δ : ℝ} (hΔ : 0 < Δ) {T₀ T : UTree (Fin n)}
    (h₀ : T₀ ∈ regPhylo f g Δ n) (h : T ∈ regPhylo f g Δ n) {B : ℕ} (hB : BlowupLE T₀ T B) :
    ∃ ψ : BVert n → BVert n, Set.InjOn ψ (Set.range Sum.inl ∪ edgeVerts (uEdgesG T)) ∧
      (∀ i, ψ (.inl i) = .inl i) ∧
      (((uEdgesG T).map (relabel ψ)).map nz : Multiset (Sym2 (BVert n) × ℝ)) ∈
        cand T₀ g Δ B := by
  classical
  obtain ⟨F, φ, hsub, hlen, hleaf, hinj, hmap⟩ := hB
  set D₀ : Set (BVert n) := Set.range Sum.inl ∪ edgeVerts F
  set ψ : BVert n → BVert n := fun v =>
    if v ∈ φ '' D₀ then Function.invFunOn φ D₀ v else freshV n ((vertsU T).idxOf v)
  have hψimg : ∀ v ∈ φ '' D₀, ψ v ∈ D₀ ∧ φ (ψ v) = v := fun v hv => by
    simp only [ψ, hv, ite_true]
    exact ⟨Function.invFunOn_mem hv, Function.invFunOn_eq hv⟩
  have hψout : ∀ v ∉ φ '' D₀, ψ v = freshV n ((vertsU T).idxOf v) := fun v hv => by
    simp only [ψ, hv, ite_false]
  have hψφ : ∀ d ∈ D₀, ψ (φ d) = d := fun d hd => by
    obtain ⟨h1, h2⟩ := hψimg (φ d) ⟨d, hd, rfl⟩
    exact hinj h1 hd h2
  have hψleaf : ∀ i, ψ (.inl i) = .inl i := fun i => by
    have := hψφ (.inl i) (Or.inl ⟨i, rfl⟩); rwa [hleaf] at this
  have hD₀ : ∀ d ∈ D₀, (∃ i, d = .inl i) ∨ d ∈ vertsU T₀ := by
    rintro d (⟨i, rfl⟩ | hd)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (edgeVerts_uEdgesG_subset T₀ (edgeVerts_mono hsub hd))
  have hfresh_not : ∀ k, freshV n k ∉ D₀ := by
    intro k hk
    rcases hD₀ _ hk with ⟨i, hi⟩ | hv
    · simp [freshV] at hi
    · have := length_le_of_inr_mem_vertsU h₀.1.1 h₀.1.2 hv
      simp only [List.length_replicate] at this
      omega
  have hEV := edgeVerts_uEdgesG_subset T
  have hrange : Set.range Sum.inl ⊆ φ '' D₀ := by
    rintro _ ⟨i, rfl⟩; exact ⟨.inl i, Or.inl ⟨i, rfl⟩, hleaf i⟩
  have hmemT : ∀ v ∈ Set.range Sum.inl ∪ edgeVerts (uEdgesG T), v ∉ φ '' D₀ → v ∈ vertsU T := by
    rintro v (hv | hv) hv'
    · exact absurd (hrange hv) hv'
    · exact hEV hv
  have hinjψ : Set.InjOn ψ (Set.range Sum.inl ∪ edgeVerts (uEdgesG T)) := by
    intro u hu v hv huv
    by_cases hu' : u ∈ φ '' D₀ <;> by_cases hv' : v ∈ φ '' D₀
    · rw [← (hψimg u hu').2, ← (hψimg v hv').2, huv]
    · exfalso
      have h1 := (hψimg u hu').1
      rw [huv, hψout v hv'] at h1
      exact hfresh_not _ h1
    · exfalso
      have h1 := (hψimg v hv').1
      rw [← huv, hψout u hu'] at h1
      exact hfresh_not _ h1
    · rw [hψout u hu', hψout v hv'] at huv
      exact (List.idxOf_inj (hmemT u hu hu')).mp (freshV_injective n huv)
  refine ⟨ψ, hinjψ, hψleaf, ?_⟩
  set M : Multiset (Sym2 (BVert n) × ℝ) :=
    (((uEdgesG T).map (relabel ψ)).map nz : Multiset (Sym2 (BVert n) × ℝ))
  have hFle : ((F.map nz : List _) : Multiset (Sym2 (BVert n) × ℝ)) ≤ M := by
    rw [Multiset.le_iff_subset (Multiset.coe_nodup.mpr
      ((hsub.map nz).nodup (nodup_map_nz_uEdgesG h₀.1.1)))]
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hx)
    have he1 : e.1 ∈ D₀ := Or.inr ⟨e, he, Or.inl rfl⟩
    have he2 : e.2.1 ∈ D₀ := Or.inr ⟨e, he, Or.inr rfl⟩
    rcases hmap e he with ht | ht
    · refine Multiset.mem_coe.mpr (List.mem_map.mpr ⟨_, List.mem_map_of_mem ht, ?_⟩)
      simp [relabel, nz, hψφ _ he1, hψφ _ he2]
    · refine Multiset.mem_coe.mpr (List.mem_map.mpr ⟨_, List.mem_map_of_mem ht, ?_⟩)
      simp [relabel, nz, hψφ _ he1, hψφ _ he2, Sym2.eq_swap]
  have hcardM : M.card = (uEdgesG T₀).length := by
    simp only [M, Multiset.coe_card, List.length_map, length_uEdgesG h.1.1,
      length_uEdgesG h₀.1.1, labels_length_eq h.1, labels_length_eq h₀.1]
  set R := M - ((F.map nz : List _) : Multiset (Sym2 (BVert n) × ℝ))
  have hRcard : R.card = B := by
    rw [Multiset.card_sub hFle, hcardM, Multiset.coe_card, List.length_map]; omega
  have hpool : ∀ v ∈ vertsU T, ψ v ∈ poolV T₀ := by
    intro v hv
    unfold poolV
    by_cases hv' : v ∈ φ '' D₀
    · rcases hD₀ _ (hψimg v hv').1 with ⟨i, hi⟩ | hi
      · rw [hi]; simp
      · simp [hi]
    · rw [hψout v hv']
      have hlt : (vertsU T).idxOf v < 2 * n :=
        lt_of_lt_of_le (List.idxOf_lt_length_of_mem hv)
          ((length_vertsU_le T).trans (by rw [labels_length_eq h.1]))
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
      exact Or.inr ⟨_, hlt, rfl⟩
  have hRP : ∀ x ∈ R, x ∈ poolE T₀ g Δ := by
    intro x hx
    have hxM : x ∈ M := Multiset.mem_of_le (Multiset.sub_le_self _ _) hx
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hxM)
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    obtain ⟨s, hs, hw, -⟩ := forall₂_exists_right (forall₂_uEdgesG h.1.1) ht
    have hwl : t.2.2 ∈ lengthSet g Δ :=
      mem_lengthSet hΔ (h.2 _ (hw ▸ mem_edgeLengths_of_mem_utreeEdges hs))
    simp only [poolE, relabel, nz, Finset.mem_product, Finset.mem_image]
    exact ⟨⟨(ψ t.1, ψ t.2.1), ⟨hpool _ (hEV ⟨t, ht, Or.inl rfl⟩),
      hpool _ (hEV ⟨t, ht, Or.inr rfl⟩)⟩, rfl⟩, hwl⟩
  obtain ⟨fR, hfR, hfReq⟩ := exists_ofFn_of_card hRcard (poolE T₀ g Δ) hRP
  simp only [cand, Finset.mem_image, Finset.mem_product, List.mem_toFinset,
    List.mem_sublistsLen, Fintype.mem_piFinset]
  refine ⟨(F, fR), ⟨⟨hsub, by dsimp only; omega⟩, hfR⟩, ?_⟩
  simp only
  rw [hfReq]
  exact add_tsub_cancel_of_le hFle

/-- **The neighbourhood count** (`BlowupCount`, with `C = 100 (⌊g/Δ⌋ + 1)` and `p = 3`): for
`0 < Δ` and `0 < f`, every `n ≥ 2`, every regular phylogeny `T₀` on `n` taxa and every `D`, at most
`(C n³)^D` distinct leaf laws come from regular phylogenies within blow-up distance `D` of `T₀`.
Roch–Sly, Claim 5.1, bound the number of phylogenies obtained from a phylogeny by a `D`-blowup by
`(12 (g / Δ) n²)^D`; the bound here, with `p = 3`, counts leaf laws rather than phylogenies, for
this formalization's blow-up relation.

Source: [S. Roch and A. Sly, *Phase transition in the sample complexity of likelihood-based
phylogeny inference* (Claim 5.1)][roch2017phase]. -/
theorem blowupCount {f g Δ : ℝ} (hΔ : 0 < Δ) (hf : 0 < f) :
    BlowupCount f g Δ (100 * (⌊g / Δ⌋₊ + 1)) 3 := by
  intro n hn T₀ h₀ D
  classical
  set S := {T : UTree (Fin n) | T ∈ regPhylo f g Δ n ∧ blowupDist T₀ T ≤ D}
  set AllCand := (Finset.range (D + 1)).biUnion (cand T₀ g Δ)
  have hset : {ℓ : PMF (Fin n → Bool) | ∃ T ∈ regPhylo f g Δ n, leafLaw T = ℓ ∧
      blowupDist T₀ T ≤ D} = leafLaw '' S := by
    ext ℓ
    simp only [Set.mem_ofPred_eq, Set.mem_image, S]
    constructor
    · rintro ⟨T, hT, rfl, hD⟩; exact ⟨T, ⟨hT, hD⟩, rfl⟩
    · rintro ⟨T, ⟨hT, hD⟩, rfl⟩; exact ⟨T, hT, rfl, hD⟩
  have hcode : ∀ T ∈ S, ∃ ψ : BVert n → BVert n,
      Set.InjOn ψ (Set.range Sum.inl ∪ edgeVerts (uEdgesG T)) ∧ (∀ i, ψ (.inl i) = .inl i) ∧
      (((uEdgesG T).map (relabel ψ)).map nz : Multiset (Sym2 (BVert n) × ℝ)) ∈ AllCand := by
    rintro T ⟨hT, hD⟩
    obtain ⟨ψ, h1, h2, h3⟩ := exists_code hΔ h₀ hT (blowupLE_blowupDist T₀ T)
    exact ⟨ψ, h1, h2, Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr (by omega), h3⟩⟩
  set code : UTree (Fin n) → Multiset (Sym2 (BVert n) × ℝ) := fun T =>
    if h : T ∈ S then
      (((uEdgesG T).map (relabel (hcode T h).choose)).map nz : Multiset (Sym2 (BVert n) × ℝ))
    else 0
  have hi₀ : 0 < n := by omega
  have hlaw : ∀ T ∈ S, ∀ T' ∈ S, code T = code T' → leafLaw T = leafLaw T' := by
    intro T hT T' hT' hc
    simp only [code, hT, hT', dite_true] at hc
    obtain ⟨hinj, hleaf, -⟩ := (hcode T hT).choose_spec
    obtain ⟨hinj', hleaf', -⟩ := (hcode T' hT').choose_spec
    have hnn : ∀ {U : UTree (Fin n)}, U ∈ regPhylo f g Δ n → ∀ w ∈ utreeEdgeLengths U, 0 ≤ w :=
      fun hU w hw => hf.le.trans (hU.2 w hw).1
    exact leafLaw_eq_of_relabel ⟨0, hi₀⟩ (hnn hT.1) (hnn hT'.1) hT.1.1.1 hT'.1.1.1 hT.1.1.2
      hT'.1.1.2 hinj hinj' hleaf hleaf' hc
  set lawOf : Multiset (Sym2 (BVert n) × ℝ) → PMF (Fin n → Bool) := fun M =>
    if h : ∃ T ∈ S, code T = M then leafLaw h.choose else leafLaw T₀
  have hsub : leafLaw '' S ⊆ lawOf '' (AllCand : Set (Multiset (Sym2 (BVert n) × ℝ))) := by
    rintro _ ⟨T, hT, rfl⟩
    have hmem : code T ∈ AllCand := by
      simp only [code, hT, dite_true]; exact ((hcode T hT).choose_spec).2.2
    have hex : ∃ T' ∈ S, code T' = code T := ⟨T, hT, rfl⟩
    refine ⟨code T, hmem, ?_⟩
    simp only [lawOf, hex, dite_true]
    exact hlaw _ hex.choose_spec.1 _ hT hex.choose_spec.2
  rw [hset]
  refine (Set.encard_le_encard hsub).trans ((Set.encard_image_le _ _).trans ?_)
  rw [Set.encard_coe_eq_coe_finsetCard]
  have hn' : T₀.labels.length = n := labels_length_eq h₀.1
  set W := ⌊g / Δ⌋₊ + 1
  have hx : 1 ≤ 50 * W * n ^ 3 := by
    have : 0 < 50 * W * n ^ 3 := by positivity
    omega
  have hcard : AllCand.card ≤ (100 * W * n ^ 3) ^ D := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ B ∈ Finset.range (D + 1), (cand T₀ g Δ B).card
        ≤ ∑ B ∈ Finset.range (D + 1), (50 * W * n ^ 3) ^ B :=
          Finset.sum_le_sum fun B _ => card_cand_le h₀.1.1 hn' hn g Δ B
      _ ≤ (2 * (50 * W * n ^ 3)) ^ D := sum_range_pow_le hx D
      _ = (100 * W * n ^ 3) ^ D := by ring_nf
  exact_mod_cast hcard

/-- **The phase transition from the distance-dependent test.** Let `ΨML` be a maximum-likelihood
estimator over `𝕐_{f,g}[Δ]` with `0 < Δ < f ≤ g` and `0 < δ < 1`. If the distance-dependent test
(`BlowupTest f g Δ C₁ C₂` for some `C₁ ≥ 0` and `C₂ > 0`) holds whenever `g` is below the
Kesten–Stigum threshold, then: when `g` is below the threshold, some `κ` has `⌈κ log n⌉₊` sites
solve the reconstruction problem at every `n ≥ 2`; when `g` is at or above it, some `K` has `n^K`
sites do so. The neighbourhood count and the positivity of the blow-up distance, which the argument
also needs, are proved here; the polynomial regime follows the source's polynomial bound (§2.3),
with a quartet test derived here.

Source: [S. Roch and A. Sly, *Phase transition in the sample complexity of likelihood-based
phylogeny inference* (proof of Theorem 3, and §2.3)][roch2017phase]. -/
theorem mlSeqLength_kestenStigum_of_test
    (Δ f g δ : ℝ) (hΔ : 0 < Δ) (hf : Δ < f)
    (hfg : f ≤ g) (hδ : 0 < δ) (hδ1 : δ < 1)
    (ΨML : ReconMethod) (hML : IsMaxLikelihood ΨML f g Δ)
    (htest : g < kestenStigumThreshold →
      ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 < C₂ ∧ BlowupTest f g Δ C₁ C₂) :
    (g < kestenStigumThreshold →
      ∃ κ : ℝ, ∀ n : ℕ, 2 ≤ n →
        SolvesWith ΨML f g Δ δ n ⌈κ * Real.log (n : ℝ)⌉₊) ∧
    (kestenStigumThreshold ≤ g →
      ∃ K : ℕ, ∀ n : ℕ, 2 ≤ n →
        SolvesWith ΨML f g Δ δ n (n ^ K)) :=
  mlSeqLength_kestenStigum_of_blowup Δ f g δ hΔ hf hfg hδ hδ1 ΨML hML
    ⟨_, _, blowupCount hΔ (hΔ.trans hf)⟩ (blowupPos f g Δ) htest

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
