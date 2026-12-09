/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import MathlibExt.Combinatorics.SimpleGraph.VectorColoring

/-!
# Bounds on the vector chromatic numbers

For a finite simple graph with an edge, the clique number, the vector and strict vector
chromatic numbers, and the chromatic number satisfy `ω(G) ≤ χ_v(G) ≤ χ_sv(G) ≤ χ(G)`.

## Main results

* `SimpleGraph.vectorChromaticNumber_bounds`: for a finite simple graph with at least one
  edge, `(G.cliqueNum : ℝ) ≤ G.vectorChromaticNumber ∧ G.vectorChromaticNumber ≤
  G.strictVectorChromaticNumber ∧ G.strictVectorChromaticNumber ≤ (G.chromaticNumber.toNat : ℝ)`.

## References

* D. Karger, R. Motwani, M. Sudan, "Approximate Graph Coloring by Semidefinite
  Programming", Journal of the ACM 45 (1998), https://arxiv.org/abs/cs/9812008.
-/

@[expose] public section

namespace SimpleGraph

open scoped Classical in
private theorem exists_strictVectorColoring_of_coloring {V : Type*} [Fintype V]
    (G : SimpleGraph V) {n : ℕ} (hn2 : 2 ≤ n) (hnN : n ≤ Fintype.card V)
    (C : G.Coloring (Fin n)) :
    ∃ u, G.IsStrictVectorColoring (n : ℝ) u := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le one_lt_two hn2)
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hnR)
  have hn1 : (n : ℝ) ≠ 1 := ne_of_gt hnR
  set ι : Fin n ↪ Fin (Fintype.card V) := Fin.castLEEmb hnN
  set e : Fin n → EuclideanSpace ℝ (Fin (Fintype.card V)) :=
    fun c => EuclideanSpace.single (ι c) 1 with he
  have hortho : ∀ c d : Fin n, inner ℝ (e c) (e d) = if c = d then (1 : ℝ) else 0 := by
    intro c d
    have h := (orthonormal_iff_ite.mp
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (Fintype.card V)))) (ι c) (ι d)
    simp only [he]
    rw [h]
    by_cases hcd : c = d
    · subst hcd
      simp
    · have hne : ι c ≠ ι d := fun heq => hcd (ι.injective heq)
      simp [hcd, hne]
  set s : EuclideanSpace ℝ (Fin (Fintype.card V)) := ∑ c, e c with hs
  have hes : ∀ c, inner ℝ (e c) s = 1 := by
    intro c
    rw [hs, inner_sum]
    simp only [hortho, Fintype.sum_ite_eq]
  have h2 : ∀ d, inner ℝ s (e d) = 1 := by
    intro d
    rw [hs, sum_inner]
    simp only [hortho, Fintype.sum_ite_eq']
  have hss : inner ℝ s s = n := by
    rw [hs, sum_inner]
    simp only [inner_sum, hortho, Fintype.sum_ite_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  set w : Fin n → EuclideanSpace ℝ (Fin (Fintype.card V)) :=
    fun c => e c - (n : ℝ)⁻¹ • s with hw
  have hww : ∀ c d, inner ℝ (w c) (w d) = (if c = d then (1 : ℝ) else 0) - (n : ℝ)⁻¹ := by
    intro c d
    simp only [hw]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hortho c d, hes c,
      h2 d, hss]
    have han : (n : ℝ)⁻¹ * n = 1 := inv_mul_cancel₀ hn0
    linear_combination (n : ℝ)⁻¹ * han
  set t : ℝ := ((n : ℝ) - 1) / n with ht
  have htpos : 0 < t := by
    rw [ht]
    exact div_pos (sub_pos.mpr hnR) (lt_trans zero_lt_one hnR)
  have hnorm2 : ∀ c, ‖w c‖ ^ 2 = t := by
    intro c
    rw [← real_inner_self_eq_norm_sq, hww c c, ite_eq_left rfl, ht, eq_div_iff hn0, sub_mul,
      one_mul, inv_mul_cancel₀ hn0]
  have hwnorm : ∀ c, ‖w c‖ = Real.sqrt t := by
    intro c
    rw [← Real.sqrt_sq (norm_nonneg (w c)), hnorm2 c]
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
  have hsqrt_ne : Real.sqrt t ≠ 0 := ne_of_gt hsqrt_pos
  have hinv : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (le_of_lt htpos)]
  refine ⟨fun v => (Real.sqrt t)⁻¹ • w (C v), hnR, ?_, ?_⟩
  · intro v
    change ‖(Real.sqrt t)⁻¹ • w (C v)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos), hwnorm]
    exact inv_mul_cancel₀ hsqrt_ne
  · intro i j hij
    have hCij : C i ≠ C j := C.valid hij
    change inner ℝ ((Real.sqrt t)⁻¹ • w (C i)) ((Real.sqrt t)⁻¹ • w (C j)) = -1 / (↑n - 1)
    rw [real_inner_smul_left, real_inner_smul_right, hww (C i) (C j), ite_eq_right hCij,
      ← mul_assoc, hinv, ht, inv_div]
    have h1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hn1
    field_simp
    ring

open scoped Classical in
private theorem cliqueNum_le_of_isVectorColoring {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hE : ∃ i j, G.Adj i j) {k : ℝ}
    {u : V → EuclideanSpace ℝ (Fin (Fintype.card V))} (h : G.IsVectorColoring k u) :
    (G.cliqueNum : ℝ) ≤ k := by
  obtain ⟨hk1, hnorm, hadj⟩ := h
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨i0, j0, h0adj⟩ := hE
  have hω2 : 2 ≤ G.cliqueNum := by
    have hcl : G.IsClique (↑({i0, j0} : Finset V)) := by
      rw [Finset.coe_insert, Finset.coe_singleton]
      exact SimpleGraph.isClique_pair.mpr (fun _ => h0adj)
    have hle := hcl.card_le_cliqueNum
    rwa [Finset.card_pair (G.ne_of_adj h0adj)] at hle
  set ω : ℕ := G.cliqueNum
  set S : EuclideanSpace ℝ (Fin (Fintype.card V)) := ∑ v ∈ s, u v with hS
  have hSq : (0 : ℝ) ≤ ‖S‖ ^ 2 := sq_nonneg _
  have hexpand : ‖S‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, inner ℝ (u i) (u j) := by
    rw [hS, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [inner_sum]
  have hdiag : ∀ i ∈ s, inner ℝ (u i) (u i) = 1 := by
    intro i _
    rw [real_inner_self_eq_norm_sq, hnorm i, one_pow]
  have hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℝ (u i) (u j) ≤ -1 / (k - 1) := by
    intro i hi j hj hne
    exact hadj i j (hs.isClique (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) hne)
  have hsplit : ∀ i ∈ s, ∑ j ∈ s, inner ℝ (u i) (u j)
      = 1 + ∑ j ∈ s.erase i, inner ℝ (u i) (u j) := by
    intro i hi
    have h : inner ℝ (u i) (u i) + ∑ j ∈ s.erase i, inner ℝ (u i) (u j)
        = ∑ j ∈ s, inner ℝ (u i) (u j) :=
      Finset.add_sum_erase s (fun j => inner ℝ (u i) (u j)) hi
    rw [hdiag i hi] at h
    exact h.symm
  have hoff : ∀ i ∈ s, ∑ j ∈ s.erase i, inner ℝ (u i) (u j)
      ≤ (((ω - 1 : ℕ) : ℝ) * (-1 / (k - 1))) := by
    intro i hi
    calc ∑ j ∈ s.erase i, inner ℝ (u i) (u j)
        ≤ ∑ _j ∈ s.erase i, (-1 / (k - 1)) :=
          Finset.sum_le_sum (fun j hj => hpair i hi j (Finset.mem_of_mem_erase hj)
            (Finset.ne_of_mem_erase hj).symm)
      _ = (((ω - 1 : ℕ) : ℝ) * (-1 / (k - 1))) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hi, hs.card_eq, nsmul_eq_mul]
  have htotal : ‖S‖ ^ 2 ≤ (ω : ℝ) + (ω : ℝ) * ((((ω - 1 : ℕ) : ℝ)) * (-1 / (k - 1))) := by
    calc ‖S‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, inner ℝ (u i) (u j) := hexpand
      _ = ∑ i ∈ s, (1 + ∑ j ∈ s.erase i, inner ℝ (u i) (u j)) :=
          Finset.sum_congr rfl (fun i hi => hsplit i hi)
      _ = ∑ i ∈ s, 1 + ∑ i ∈ s, ∑ j ∈ s.erase i, inner ℝ (u i) (u j) :=
          Finset.sum_add_distrib
      _ ≤ (ω : ℝ) + (ω : ℝ) * ((((ω - 1 : ℕ) : ℝ)) * (-1 / (k - 1))) := by
          have h1 : ∑ i ∈ s, (1 : ℝ) = ω := by
            rw [Finset.sum_const, hs.card_eq, nsmul_eq_mul, mul_one]
          rw [h1]
          refine add_le_add_right ?_ _
          calc ∑ i ∈ s, ∑ j ∈ s.erase i, inner ℝ (u i) (u j)
              ≤ ∑ _i ∈ s, ((((ω - 1 : ℕ) : ℝ)) * (-1 / (k - 1))) :=
                Finset.sum_le_sum (fun i hi => hoff i hi)
            _ = (ω : ℝ) * ((((ω - 1 : ℕ) : ℝ)) * (-1 / (k - 1))) := by
                rw [Finset.sum_const, hs.card_eq, nsmul_eq_mul]
  have hsub : (((ω - 1 : ℕ)) : ℝ) = (ω : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ ω by omega)]
    simp
  have hfin : (0 : ℝ) ≤ (ω : ℝ) + (ω : ℝ) * (((ω : ℝ) - 1) * (-1 / (k - 1))) := by
    have h := le_trans hSq htotal
    rwa [hsub] at h
  have hk1' : (0 : ℝ) < k - 1 := sub_pos.mpr hk1
  have hkne : k - 1 ≠ 0 := ne_of_gt hk1'
  have hA : (0 : ℝ) < ω := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hω2)
  have h2 : (0 : ℝ) ≤ (ω : ℝ) * (k - 1) - (ω : ℝ) * ((ω : ℝ) - 1) := by
    have hmul := mul_nonneg (le_of_lt hk1') hfin
    have e : (k - 1) * ((ω : ℝ) + (ω : ℝ) * (((ω : ℝ) - 1) * (-1 / (k - 1))))
        = (ω : ℝ) * (k - 1) - (ω : ℝ) * ((ω : ℝ) - 1) := by
      field_simp
      ring
    rwa [e] at hmul
  have h3 : (ω : ℝ) - 1 ≤ k - 1 := by
    have e2 : (ω : ℝ) * (k - 1) - (ω : ℝ) * ((ω : ℝ) - 1)
        = (ω : ℝ) * ((k - 1) - ((ω : ℝ) - 1)) := by ring
    rw [e2] at h2
    have hnonneg := nonneg_of_mul_nonneg_right h2 hA
    linarith
  have hfin2 : (ω : ℝ) ≤ k := by linarith
  exact hfin2

/-- For a finite simple graph with at least one edge, the clique number, the vector and
strict vector chromatic numbers, and the chromatic number satisfy
`ω(G) ≤ χ_v(G) ≤ χ_sv(G) ≤ χ(G)`. The chromatic number is Mathlib's `chromaticNumber`
(in `ℕ∞`), finite for a finite graph, read here via `ENat.toNat`.

Source: D. Karger, R. Motwani, M. Sudan, "Approximate Graph Coloring by Semidefinite
Programming", Journal of the ACM 45 (1998), https://arxiv.org/abs/cs/9812008. -/
public theorem vectorChromaticNumber_bounds {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hE : ∃ i j, G.Adj i j) :
    (G.cliqueNum : ℝ) ≤ G.vectorChromaticNumber ∧
      G.vectorChromaticNumber ≤ G.strictVectorChromaticNumber ∧
      G.strictVectorChromaticNumber ≤ (G.chromaticNumber.toNat : ℝ) := by
  have hχne : G.chromaticNumber ≠ ⊤ :=
    SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_, SimpleGraph.colorable_of_fintype G⟩
  obtain ⟨i0, j0, h0adj⟩ := hE
  have h2χ : (2 : ℕ∞) ≤ G.chromaticNumber :=
    SimpleGraph.two_le_chromaticNumber_of_adj h0adj
  have hn2 : 2 ≤ G.chromaticNumber.toNat := by
    have h := ENat.toNat_le_toNat h2χ hχne
    simpa using h
  have hnN : G.chromaticNumber.toNat ≤ Fintype.card V := by
    have hle : G.chromaticNumber ≤ ((Fintype.card V : ℕ) : ℕ∞) :=
      SimpleGraph.chromaticNumber_le_card
    have h := ENat.toNat_le_toNat hle (by simp)
    simpa using h
  obtain ⟨C⟩ := SimpleGraph.colorable_of_chromaticNumber_ne_top hχne
  obtain ⟨uS, huS⟩ := exists_strictVectorColoring_of_coloring G hn2 hnN C
  have huV : G.IsVectorColoring (G.chromaticNumber.toNat : ℝ) uS := by
    obtain ⟨hk1, hnorm, hadj⟩ := huS
    exact ⟨hk1, hnorm, fun i j h => (hadj i j h).le⟩
  have hVne : {k : ℝ | ∃ u, G.IsVectorColoring k u}.Nonempty := ⟨_, uS, huV⟩
  have hSne : {k : ℝ | ∃ u, G.IsStrictVectorColoring k u}.Nonempty := ⟨_, uS, huS⟩
  have hVb : BddBelow {k : ℝ | ∃ u, G.IsVectorColoring k u} := by
    refine ⟨1, ?_⟩
    rintro k ⟨u, hk1, _, _⟩
    exact le_of_lt hk1
  have hSb : BddBelow {k : ℝ | ∃ u, G.IsStrictVectorColoring k u} := by
    refine ⟨1, ?_⟩
    rintro k ⟨u, hk1, _, _⟩
    exact le_of_lt hk1
  refine ⟨?_, ?_, ?_⟩
  · exact le_csInf hVne
      (fun k ⟨u, hku⟩ => cliqueNum_le_of_isVectorColoring G ⟨i0, j0, h0adj⟩ hku)
  · exact csInf_le_csInf hVb hSne (fun k ⟨u, hk1, hnorm, hadj⟩ =>
      ⟨u, hk1, hnorm, fun i j h => (hadj i j h).le⟩)
  · exact csInf_le hSb ⟨uS, huS⟩

end SimpleGraph
