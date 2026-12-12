/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyReisner.ReisnerCochains
public import MathlibExt.Combinatorics.CohenMacaulayPartitionability
import Mathlib.Tactic.LinearCombination

/-!
# The combinatorial pieces of the Čech complex of a face ring

Let `K` be a finite simplicial complex on `ℕ` and let `F, H` be disjoint finite sets. The
multidegree-`a` piece of the Čech complex of the face ring of `K`, where `F` is the set of
variables with negative exponent in `a` and `H` the set with positive exponent, is the cochain
complex of the family `Δ(F, H) = {S | F ⊆ S, S ∪ H ∈ K}` with the Čech differential
`(δ f)(T) = ∑_{v ∈ T} (-1)^{#{w ∈ T | w < v}} f(T \ {v})`.

* `MathlibExt.Combinatorics.StanleyReisner.exists_cechCoboundary_of_mem`: if `H ≠ ∅` this complex
  is a cone, so every cocycle is a coboundary.
* `MathlibExt.Combinatorics.StanleyReisner.exists_cechCoboundary_link`: if `H = ∅` and the reduced
  Betti number of `lk_K F` in the matching index vanishes, cocycles are coboundaries.
* `MathlibExt.Combinatorics.StanleyReisner.exists_cechCoboundary`: if `K` is Cohen–Macaulay over
  `ℚ` in the sense of Reisner's link condition and pure with facets of `d` elements, every cocycle
  with `i < d` elements per set is a coboundary. This is the combinatorial content of Hochster's
  formula for the local cohomology of a face ring in degrees below `d`.

## References

* R. P. Stanley, *Combinatorics and Commutative Algebra*, 2nd ed., Progress in Mathematics 41,
  Birkhäuser, 1996, Chapter II.
* W. Bruns, J. Herzog, *Cohen–Macaulay Rings*, revised ed., Cambridge Stud. Adv. Math. 39,
  Cambridge University Press, 1998, Chapter 5.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.StanleyReisner

open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open MathlibExt.Combinatorics.CohenMacaulayPartitionabilityAMR156Problem0005Wanted
open MathlibExt.RingTheory.CechComplex

section Signs

/-- The square of a Čech sign is `1`. -/
theorem sign_cast_mul_self (v : ℕ) (T : Finset ℕ) : (sign v T : ℚ) * sign v T = 1 := by
  rw [← Int.cast_mul, sign, ← pow_add, ← two_mul, pow_mul]
  simp

/-- Removing `u ∈ T` changes the Čech sign of `w` by `-1` exactly when `u < w` (in `ℚ`). -/
theorem sign_erase_cast {u w : ℕ} {T : Finset ℕ} (hu : u ∈ T) :
    (sign w (T.erase u) : ℚ) = if u < w then -(sign w T : ℚ) else sign w T := by
  rw [sign_erase hu]
  split_ifs <;> simp

/-- The sign of `v` in a disjoint union `G ∪ F`, for `v ∉ F`. -/
theorem sign_union (v : ℕ) (G F : Finset ℕ) (hGF : Disjoint G F) :
    (sign v (G ∪ F) : ℚ) = sign v G * (-1) ^ (F.filter (· < v)).card := by
  rw [sign, sign, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hGF), pow_add]
  push_cast
  ring

/-- **Sign twist.** For finite sets `F, G ⊆ ℕ`, the sign
`(-1)^{∑_{g ∈ G} #{f ∈ F | f < g}} ∈ ℚ`. -/
def twist (F G : Finset ℕ) : ℚ :=
  (-1) ^ ∑ g ∈ G, (F.filter (· < g)).card

/-- The square of a sign twist is `1`. -/
theorem twist_mul_self (F G : Finset ℕ) : twist F G * twist F G = 1 := by
  rw [twist, ← pow_add, ← two_mul, pow_mul]
  simp

/-- Removing `v ∈ G` from `G` divides the twist by `(-1)^{#{f ∈ F | f < v}}`. -/
theorem twist_erase (F : Finset ℕ) {G : Finset ℕ} {v : ℕ} (hv : v ∈ G) :
    twist F G = twist F (G.erase v) * (-1) ^ (F.filter (· < v)).card := by
  rw [twist, twist, ← pow_add, ← Finset.sum_erase_add _ _ hv]

/-- For disjoint `G, F` and `v ∈ G`:
`sign(v, G ∪ F) · twist(F, G \ {v}) = sign(v, G) · twist(F, G)`. -/
theorem sign_union_twist (F : Finset ℕ) {G : Finset ℕ} (hGF : Disjoint G F) {v : ℕ}
    (hv : v ∈ G) :
    (sign v (G ∪ F) : ℚ) * twist F (G.erase v) = sign v G * twist F G := by
  rw [sign_union v G F hGF, twist_erase F hv]
  ring

/-- For disjoint `G, F` and `v ∈ G`:
`sign(v, G) · twist(F, G \ {v}) = twist(F, G) · sign(v, G ∪ F)`. -/
theorem sign_mul_twist_erase (F : Finset ℕ) {G : Finset ℕ} (hGF : Disjoint G F) {v : ℕ}
    (hv : v ∈ G) :
    (sign v G : ℚ) * twist F (G.erase v) = twist F G * sign v (G ∪ F) := by
  have h1 := sign_union_twist F hGF hv
  have h2 := twist_mul_self F (G.erase v)
  have h3 := twist_mul_self F G
  linear_combination (-(twist F (G.erase v) * twist F G)) * h1 +
    twist F G * (sign v (G ∪ F) : ℚ) * h2 - (sign v G : ℚ) * twist F (G.erase v) * h3

end Signs

section Faces

variable {K : Finset (Finset ℕ)}

/-- Every member of a finite family `K` lies in a facet of `K`. -/
theorem exists_facet_superset (σ : Finset ℕ) (hσ : σ ∈ K) : ∃ M, IsFacet K M ∧ σ ⊆ M := by
  classical
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image (K.filter (σ ⊆ ·)) Finset.card
    ⟨σ, Finset.mem_filter.mpr ⟨hσ, subset_rfl⟩⟩
  have hM' := Finset.mem_filter.mp hM
  refine ⟨M, ⟨hM'.1, fun G hG hMG => ?_⟩, hM'.2⟩
  exact (Finset.eq_of_subset_of_card_le hMG
    (hmax G (Finset.mem_filter.mpr ⟨hG, hM'.2.trans hMG⟩))).symm

/-- The link of any finite set in a simplicial complex is a simplicial complex. -/
theorem isSimplicialComplex_link (hK : IsSimplicialComplex K) (F : Finset ℕ) :
    IsSimplicialComplex (link K F) := by
  intro σ hσ τ hτσ
  have hσ' := Finset.mem_filter.mp hσ
  refine Finset.mem_filter.mpr ⟨hK _ hσ'.1 _ hτσ, hσ'.2.1.mono_left hτσ, ?_⟩
  exact hK _ hσ'.2.2 _ (Finset.union_subset_union hτσ subset_rfl)

/-- In a pure complex whose facets have `d` elements, the link of a face `F` has largest face
size `d - #F`. -/
theorem topCard_link (hK : IsSimplicialComplex K) {d : ℕ}
    (hpure : ∀ F, IsFacet K F → F.card = d) {F : Finset ℕ} (hF : F ∈ K) :
    topCard (link K F) = d - F.card := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun G hG => ?_
    have hG' := Finset.mem_filter.mp hG
    obtain ⟨M, hM, hsub⟩ := exists_facet_superset _ hG'.2.2
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hG'.2.1, hpure M hM] at h1
    omega
  · obtain ⟨M, hM, hsub⟩ := exists_facet_superset F hF
    have hmem : M \ F ∈ link K F := by
      refine Finset.mem_filter.mpr ⟨hK _ hM.1 _ Finset.sdiff_subset, Finset.sdiff_disjoint, ?_⟩
      rw [Finset.sdiff_union_of_subset hsub]
      exact hM.1
    have := Finset.le_sup (f := Finset.card) hmem
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    rw [hpure M hM] at hc
    unfold topCard
    omega

end Faces

section Cone

variable {K : Finset (Finset ℕ)}

/-- **The cone case.** Let `K` be a finite family of finite subsets of `ℕ`, let `F, H` be finite
sets and `h ∈ H \ F`. Every function `f` on finite sets vanishing off
`Δ = {S | F ⊆ S, S ∪ H ∈ K}` and off the sets with `i` elements, with
`∑_{v ∈ T} (-1)^{#{w ∈ T | w < v}} f(T \ {v}) = 0` for all `T ∈ Δ`, is of the form
`f(T) = ∑_{v ∈ T} (-1)^{#{w ∈ T | w < v}} g(T \ {v})` on `Δ` for a function `g` vanishing off `Δ`
and off the sets with `i - 1` elements. -/
theorem exists_cechCoboundary_of_mem {F H : Finset ℕ} {h : ℕ} (hH : h ∈ H) (hF : h ∉ F)
    {i : ℕ} (f : Finset ℕ → ℚ) (hf : ∀ S, f S ≠ 0 → (F ⊆ S ∧ S ∪ H ∈ K) ∧ S.card = i)
    (hcoc : ∀ T, F ⊆ T → T ∪ H ∈ K → ∑ v ∈ T, (sign v T : ℚ) * f (T.erase v) = 0) :
    ∃ g : Finset ℕ → ℚ, (∀ S, g S ≠ 0 → (F ⊆ S ∧ S ∪ H ∈ K) ∧ S.card + 1 = i) ∧
      ∀ T, F ⊆ T → T ∪ H ∈ K → ∑ v ∈ T, (sign v T : ℚ) * g (T.erase v) = f T := by
  classical
  let g : Finset ℕ → ℚ := fun S => if h ∈ S then 0 else sign h (insert h S) * f (insert h S)
  refine ⟨g, fun S hS => ?_, fun T hFT hTH => ?_⟩
  · simp only [g] at hS
    split_ifs at hS with hhS
    · exact absurd rfl hS
    · have hfS := hf _ (right_ne_zero_of_mul hS)
      refine ⟨⟨fun v hv => ?_, ?_⟩, ?_⟩
      · have := hfS.1.1 hv
        rcases Finset.mem_insert.mp this with rfl | h'
        · exact absurd hv hF
        · exact h'
      · have := hfS.1.2
        rwa [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right _ hH)] at this
      · rw [← hfS.2, Finset.card_insert_of_notMem hhS]
  · by_cases hhT : h ∈ T
    · rw [Finset.sum_eq_single h]
      · simp only [g, Finset.notMem_erase, ite_false, Finset.insert_erase hhT]
        rw [← mul_assoc, sign_cast_mul_self, one_mul]
      · intro v _ hvh
        simp [g, Finset.mem_erase, Ne.symm hvh, hhT]
      · intro h'; exact absurd hhT h'
    · -- use the cocycle condition on `T ∪ {h}`
      have hT' : ∑ v ∈ insert h T, (sign v (insert h T) : ℚ) * f ((insert h T).erase v) = 0 :=
        hcoc _ (hFT.trans (Finset.subset_insert _ _)) (by
          rwa [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right _ hH)])
      rw [Finset.sum_insert hhT, Finset.erase_insert hhT] at hT'
      have hterm : ∀ v ∈ T, (sign v T : ℚ) * g (T.erase v) =
          -(sign h (insert h T) : ℚ) *
            ((sign v (insert h T) : ℚ) * f ((insert h T).erase v)) := by
        intro v hv
        have hvh : v ≠ h := fun e => hhT (e ▸ hv)
        have hins : insert h (T.erase v) = (insert h T).erase v := by
          rw [Finset.erase_insert_of_ne (Ne.symm hvh)]
        simp only [g, Finset.mem_erase, hhT, and_false, ite_false, hins]
        have e1 : (sign v T : ℚ) = sign v ((insert h T).erase h) := by
          rw [Finset.erase_insert hhT]
        rw [e1, sign_erase_cast (Finset.mem_insert_self h T),
          sign_erase_cast (Finset.mem_insert_of_mem hv)]
        rcases lt_or_gt_of_ne hvh with hlt | hlt
        · simp [hlt, not_lt.mpr hlt.le]
          ring
        · simp [hlt, not_lt.mpr hlt.le]
          ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have : ∑ v ∈ T, (sign v (insert h T) : ℚ) * f ((insert h T).erase v) =
          -((sign h (insert h T) : ℚ) * f T) := by linarith
      rw [this]
      have := sign_cast_mul_self h (insert h T)
      linear_combination f T * this

end Cone

section Link

variable {K : Finset (Finset ℕ)}

/-- **The link case.** Let `K` be a finite simplicial complex on `ℕ`, `F` a finite subset of `ℕ`
and `i ∈ ℕ` such that `reducedBetti (link K F) (i - #F) = 0` when `#F ≤ i`. Every function `f`
on finite sets vanishing off `Δ = {S | F ⊆ S, S ∈ K}` and off the sets with `i` elements, with
`∑_{v ∈ T} (-1)^{#{w ∈ T | w < v}} f(T \ {v}) = 0` for all `T ∈ Δ`, is of the form
`f(T) = ∑_{v ∈ T} (-1)^{#{w ∈ T | w < v}} g(T \ {v})` on `Δ` for a function `g` vanishing off `Δ`
and off the sets with `i - 1` elements. -/
theorem exists_cechCoboundary_link (hK : IsSimplicialComplex K) {F : Finset ℕ} {i : ℕ}
    (hβ : F.card ≤ i → reducedBetti (link K F) (i - F.card) = 0)
    (f : Finset ℕ → ℚ) (hf : ∀ S, f S ≠ 0 → (F ⊆ S ∧ S ∈ K) ∧ S.card = i)
    (hcoc : ∀ T, F ⊆ T → T ∈ K → ∑ v ∈ T, (sign v T : ℚ) * f (T.erase v) = 0) :
    ∃ g : Finset ℕ → ℚ, (∀ S, g S ≠ 0 → (F ⊆ S ∧ S ∈ K) ∧ S.card + 1 = i) ∧
      ∀ T, F ⊆ T → T ∈ K → ∑ v ∈ T, (sign v T : ℚ) * g (T.erase v) = f T := by
  classical
  by_cases hFi : F.card ≤ i
  swap
  · -- no set containing `F` has `i` elements, so `f = 0`
    refine ⟨0, by simp, fun T hFT _ => ?_⟩
    have hfT : f T = 0 := by
      by_contra hne
      have := Finset.card_le_card (hf T hne).1.1
      have := (hf T hne).2
      omega
    simp [hfT]
  replace hβ := hβ hFi
  set k := i - F.card with hk
  -- a sum over `T ⊇ F` reduces to the vertices of `T \ F` when the terms at `F` vanish
  have hsplit : ∀ (T : Finset ℕ) (φ : Finset ℕ → ℚ), (∀ v ∈ F, φ (T.erase v) = 0) →
      ∑ v ∈ T, (sign v T : ℚ) * φ (T.erase v) =
        ∑ v ∈ T \ F, (sign v T : ℚ) * φ (T.erase v) := by
    intro T φ hφ
    refine (Finset.sum_subset Finset.sdiff_subset fun v hvT hv => ?_).symm
    have : v ∈ F := by
      by_contra hvF
      exact hv (Finset.mem_sdiff.mpr ⟨hvT, hvF⟩)
    rw [hφ v this, mul_zero]
  have herase : ∀ {T : Finset ℕ} {v : ℕ}, F ⊆ T → v ∈ T \ F →
      T.erase v = (T \ F).erase v ∪ F := by
    intro T v hFT hv
    have hvF := (Finset.mem_sdiff.mp hv).2
    ext x
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hxv, hxT⟩
      by_cases hxF : x ∈ F
      · exact Or.inr hxF
      · exact Or.inl ⟨hxv, hxT, hxF⟩
    · rintro (⟨hxv, hxT, -⟩ | hxF)
      · exact ⟨hxv, hxT⟩
      · exact ⟨fun e => hvF (e ▸ hxF), hFT hxF⟩
  by_cases hFK : F ∈ K
  swap
  · have hf0 : ∀ S, f S = 0 := fun S => by
      by_contra hS
      have := hf S hS
      exact hFK (hK _ this.1.2 _ this.1.1)
    refine ⟨0, by simp, fun T hFT hT => absurd (hK _ hT _ hFT) hFK⟩
  let f' : Finset ℕ → ℚ := fun G => if Disjoint G F then twist F G * f (G ∪ F) else 0
  have hf' : ∀ G, f' G ≠ 0 → G ∈ link K F ∧ G.card = k := by
    intro G hG
    simp only [f'] at hG
    split_ifs at hG with hGF
    · have := hf _ (right_ne_zero_of_mul hG)
      refine ⟨Finset.mem_filter.mpr ⟨hK _ this.1.2 _ Finset.subset_union_left, hGF, this.1.2⟩, ?_⟩
      have hc := Finset.card_union_of_disjoint hGF
      omega
    · exact absurd rfl hG
  have hcoc' : ∀ H' ∈ link K F, H'.card = k + 1 →
      ∑ v ∈ H', (sign v H' : ℚ) * f' (H'.erase v) = 0 := by
    intro H' hH' _
    have hH'' := Finset.mem_filter.mp hH'
    have hdisj := hH''.2.1
    have hT := hcoc (H' ∪ F) Finset.subset_union_right hH''.2.2
    rw [hsplit _ f fun v hv => by
      by_contra hne
      exact Finset.notMem_erase v _ ((hf _ hne).1.1 hv)] at hT
    rw [Finset.union_sdiff_cancel_right hdisj] at hT
    have hterm : ∀ v ∈ H', (sign v H' : ℚ) * f' (H'.erase v) =
        twist F H' * ((sign v (H' ∪ F) : ℚ) * f ((H' ∪ F).erase v)) := by
      intro v hv
      have hv' : v ∈ (H' ∪ F) \ F := by rwa [Finset.union_sdiff_cancel_right hdisj]
      rw [herase Finset.subset_union_right hv', Finset.union_sdiff_cancel_right hdisj]
      simp only [f', ite_eq_left (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj)]
      rw [← mul_assoc, sign_mul_twist_erase F hdisj hv]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hT, mul_zero]
  obtain ⟨g', hg'supp, hg'⟩ :=
    exists_coboundary_of_reducedBetti_eq_zero (isSimplicialComplex_link hK F) hβ f' hf' hcoc'
  let g : Finset ℕ → ℚ := fun S => if F ⊆ S then twist F (S \ F) * g' (S \ F) else 0
  refine ⟨g, fun S hS => ?_, fun T hFT hT => ?_⟩
  · simp only [g] at hS
    split_ifs at hS with hFS
    · have := hg'supp _ (right_ne_zero_of_mul hS)
      have hmem := Finset.mem_filter.mp this.1
      have hSK : S ∈ K := by
        have := hmem.2.2
        rwa [Finset.sdiff_union_of_subset hFS] at this
      refine ⟨⟨hFS, hSK⟩, ?_⟩
      have hc := Finset.card_sdiff_add_card_eq_card hFS
      omega
    · exact absurd rfl hS
  · set G := T \ F with hG
    have hGF : Disjoint G F := Finset.sdiff_disjoint
    have hGT : G ∪ F = T := Finset.sdiff_union_of_subset hFT
    have hGL : G ∈ link K F :=
      Finset.mem_filter.mpr ⟨hK _ hT _ Finset.sdiff_subset, hGF, hGT ▸ hT⟩
    rw [hsplit _ g fun v hv => by
      simp only [g]
      rw [ite_eq_right fun h => Finset.notMem_erase v _ (h hv)]]
    have hterm : ∀ v ∈ G, (sign v T : ℚ) * g (T.erase v) =
        twist F G * ((sign v G : ℚ) * g' (G.erase v)) := by
      intro v hv
      have hsub : F ⊆ G.erase v ∪ F := Finset.subset_union_right
      have hdisj : Disjoint (G.erase v) F :=
        Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hGF
      rw [herase hFT hv, ← hG]
      simp only [g, ite_eq_left hsub, Finset.union_sdiff_cancel_right hdisj]
      have := sign_union_twist F hGF hv
      rw [hGT] at this
      rw [← mul_assoc, this]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hcT : G.card + F.card = T.card := Finset.card_sdiff_add_card_eq_card hFT
    by_cases hGk : G.card = k
    · rw [hg' G hGL hGk]
      simp only [f', ite_eq_left hGF, hGT, ← mul_assoc, twist_mul_self, one_mul]
    · have h0 : ∑ v ∈ G, (sign v G : ℚ) * g' (G.erase v) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        by_cases hg0 : g' (G.erase v) = 0
        · rw [hg0, mul_zero]
        · have := (hg'supp _ hg0).2
          rw [Finset.card_erase_of_mem hv] at this
          have : 0 < G.card := Finset.card_pos.mpr ⟨v, hv⟩
          omega
      have hfT : f T = 0 := by
        by_contra hne
        have := (hf T hne).2
        omega
      rw [h0, mul_zero, hfT]

end Link


section Main

variable {K : Finset (Finset ℕ)}

/-- **Acyclicity of the combinatorial pieces below the dimension.** Let `K` be a finite
simplicial complex on `ℕ` that is Cohen–Macaulay over `ℚ` (Reisner's link condition) and pure
with all facets of `d` elements. Let `F, H` be disjoint finite subsets of `ℕ` and `i < d`. Every
function `f` on finite sets vanishing off `Δ = {S | F ⊆ S, S ∪ H ∈ K}` and off the sets with `i`
elements, with `∑_{v ∈ T} (-1)^{#{w ∈ T | w < v}} f(T \ {v}) = 0` for all `T ∈ Δ`, is of the form
`f(T) = ∑_{v ∈ T} (-1)^{#{w ∈ T | w < v}} g(T \ {v})` on `Δ` for a function `g` vanishing off `Δ`
and off the sets with `i - 1` elements (so `g = 0` when `i = 0`). -/
theorem exists_cechCoboundary (hK : IsSimplicialComplex K) (hCM : IsCohenMacaulayOverRat K)
    {d : ℕ} (hpure : ∀ F, IsFacet K F → F.card = d) {F H : Finset ℕ} (hFH : Disjoint F H)
    {i : ℕ} (hi : i < d) (f : Finset ℕ → ℚ)
    (hf : ∀ S, f S ≠ 0 → (F ⊆ S ∧ S ∪ H ∈ K) ∧ S.card = i)
    (hcoc : ∀ T, F ⊆ T → T ∪ H ∈ K → ∑ v ∈ T, (sign v T : ℚ) * f (T.erase v) = 0) :
    ∃ g : Finset ℕ → ℚ, (∀ S, g S ≠ 0 → (F ⊆ S ∧ S ∪ H ∈ K) ∧ S.card + 1 = i) ∧
      ∀ T, F ⊆ T → T ∪ H ∈ K → ∑ v ∈ T, (sign v T : ℚ) * g (T.erase v) = f T := by
  have htriv : (∀ S, f S = 0) → ∃ g : Finset ℕ → ℚ,
      (∀ S, g S ≠ 0 → (F ⊆ S ∧ S ∪ H ∈ K) ∧ S.card + 1 = i) ∧
        ∀ T, F ⊆ T → T ∪ H ∈ K → ∑ v ∈ T, (sign v T : ℚ) * g (T.erase v) = f T :=
    fun h0 => ⟨0, by simp, fun T _ _ => by simp [h0 T]⟩
  rcases H.eq_empty_or_nonempty with rfl | ⟨h, hH⟩
  · simp only [Finset.union_empty] at hf hcoc htriv ⊢
    by_cases hFK : F ∈ K
    · refine exists_cechCoboundary_link hK (fun hFi => hCM F hFK _ ?_) f hf hcoc
      rw [topCard_link hK hpure hFK]
      omega
    · refine htriv fun S => ?_
      by_contra hS
      have := hf S hS
      exact hFK (hK _ this.1.2 _ this.1.1)
  · exact exists_cechCoboundary_of_mem hH (Finset.disjoint_right.mp hFH hH) f hf hcoc

end Main

end MathlibExt.Combinatorics.StanleyReisner
