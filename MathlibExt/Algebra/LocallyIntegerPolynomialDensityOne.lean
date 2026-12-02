/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import MathlibExt.Algebra.Polynomial.LocallyIntegerPolynomial
import all MathlibExt.Algebra.LocallyIntegerPolynomialCircuitCoeffDen

/-!
# Gluing locally integer polynomial functions on density-one subsets of the integers

In a symmetric interval, two density-one sets miss fewer points than a nonconstant arithmetic
progression contributes. Their intersection thus contains infinitely many points of that
progression, as required by the two-set gluing lemma.

## References

* Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025), A41,
  Theorem 9 (p. 13), Definition 9 and Corollary 4 (p. 14).
  https://math.colgate.edu/~integers/z41/z41.pdf
-/

open Filter Topology

namespace MetaMathlibExt

private theorem ncard_symmetricInterval (x : ℕ) :
    (Set.Icc (-(x : ℤ)) x).ncard = 2 * x + 1 := by
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
  omega

-- In windows of radius `K * n`, a density-one set eventually misses at most `n / 4` points.
private theorem densityOne_few_missing {W : Set ℤ}
    (hW : Tendsto (fun x : ℕ => ((W ∩ Set.Icc (-(x : ℤ)) x).ncard : ℝ) / (2 * x + 1))
      atTop (𝓝 1)) {K : ℕ} (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, 4 * (Set.Icc (-((K * n : ℕ) : ℤ)) (K * n : ℕ) \ W).ncard ≤ n := by
  have hk : (0 : ℝ) < 8 * K := by positivity
  obtain ⟨N, hN⟩ :=
    (hW.eventually_const_lt (sub_lt_self 1 (one_div_pos.mpr hk))).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop N] with n hn
  let x := K * n
  let I := Set.Icc (-(x : ℤ)) x
  have hx : N ≤ x := hn.trans (Nat.le_mul_of_pos_left n hK)
  have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * x + 1)).mp (hN x hx)
  have hsum : ((W ∩ I).ncard : ℝ) + (I \ W).ncard = 2 * x + 1 := by
    exact_mod_cast (Set.inter_comm W I ▸ Set.ncard_inter_add_ncard_sdiff_eq_ncard I W
      (Set.finite_Icc ..)).trans (ncard_symmetricInterval x)
  change (1 - 1 / (8 * (K : ℝ))) * (2 * (x : ℝ) + 1) < ((W ∩ I).ncard : ℝ) at hlt
  have hmiss : (8 * K : ℝ) * (I \ W).ncard < 2 * x + 1 := by
    rw [mul_comm]
    apply (lt_div_iff₀ hk).mp
    rw [sub_mul, one_mul, one_div_mul_eq_div] at hlt
    linarith
  have hnat : 8 * K * (I \ W).ncard ≤ 2 * (K * n) := by
    have : 8 * K * (I \ W).ncard < 2 * x + 1 := by exact_mod_cast hmiss
    omega
  change 4 * (I \ W).ncard ≤ n
  apply Nat.le_of_mul_le_mul_left (c := 2 * K) _ (by omega)
  convert hnat using 1 <;> ring

private theorem infinite_densityOne_inter_progression {A B : Set ℤ}
    (hA : Tendsto (fun x : ℕ => ((A ∩ Set.Icc (-(x : ℤ)) x).ncard : ℝ) / (2 * x + 1))
      atTop (𝓝 1))
    (hB : Tendsto (fun x : ℕ => ((B ∩ Set.Icc (-(x : ℤ)) x).ncard : ℝ) / (2 * x + 1))
      atTop (𝓝 1)) (a d : ℤ) (hd : d ≠ 0) :
    (A ∩ B ∩ {z | ∃ m : ℤ, z = a + d * m}).Infinite := by
  intro hfin
  let F := A ∩ B ∩ {z | ∃ m : ℤ, z = a + d * m}
  let K := a.natAbs + d.natAbs + 1
  have hK : 0 < K := Nat.zero_lt_succ _
  obtain ⟨n, hA', hB', hn⟩ := ((densityOne_few_missing hA hK).and
    ((densityOne_few_missing hB hK).and (eventually_gt_atTop (2 * F.ncard + 1)))).exists
  let I := Set.Icc (-((K * n : ℕ) : ℤ)) (K * n : ℕ)
  have hI : I.Finite := Set.finite_Icc ..
  have inside (i : ℕ) (hi : i < n) : a + d * i ∈ I := by
    apply abs_le.mp
    calc |a + d * (i : ℤ)| ≤ |a| + |d| * i := by
            simpa only [abs_mul, Nat.abs_cast] using abs_add_le a (d * i)
         _ ≤ ((K * n : ℕ) : ℤ) := by
            simp only [K, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Int.natCast_natAbs]
            nlinarith [mul_nonneg (abs_nonneg a) (show (0 : ℤ) ≤ n - 1 by omega),
              mul_nonneg (abs_nonneg d) (show (0 : ℤ) ≤ n - i by omega)]
  have cover : n ≤ (F ∪ ((I \ A) ∪ (I \ B))).ncard := by
    apply Set.le_ncard_of_inj_on_range (fun i : ℕ ↦ a + d * i) _ _
      (hfin.union (hI.sdiff.union hI.sdiff))
    · intro i hi
      by_cases h₁ : a + d * i ∈ A
      · by_cases h₂ : a + d * i ∈ B
        · exact Or.inl ⟨⟨h₁, h₂⟩, i, rfl⟩
        · exact Or.inr (.inr ⟨inside i hi, h₂⟩)
      · exact Or.inr (.inl ⟨inside i hi, h₁⟩)
    · intro i _ j _ hij
      exact_mod_cast mul_left_cancel₀ hd (add_left_cancel hij)
  have hbound := cover.trans ((Set.ncard_union_le ..).trans
    (Nat.add_le_add_left (Set.ncard_union_le ..) _))
  change 4 * (I \ A).ncard ≤ n at hA'
  change 4 * (I \ B).ncard ≤ n at hB'
  omega

/-- **Locally integer polynomial functions on density one subsets of the integers.** Say that
$S \subseteq \mathbb{Z}$ has density one if $\#(S \cap [-x, x]) / (2x + 1) \to 1$ as the natural
number $x$ tends to infinity, and write $\mathrm{LIP}(S)$ for the ring of locally integer
polynomial (LIP) functions $S \to \mathbb{Z}$. Let $U \subseteq \mathbb{Z}$ have density one and
let $f : \mathbb{Z} \to \mathbb{Z}$. Then the restriction of $f$ to $U$ lies in $\mathrm{LIP}(U)$
if and only if every $a \in U$ lies in some $W \subseteq U$ of density one such that the
restriction of $f$ to $W$ lies in $\mathrm{LIP}(W)$.

In the density one topology on $\mathbb{Z}$ the nonempty open sets are the sets of density one,
so this says that a function which is LIP on an open neighbourhood of each point of a nonempty
open set $U$ is LIP on $U$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Corollary 4 (`integers-2025-A41-cor-4`). -/
public theorem lip_sheaf_densityOne_int (U : Set ℤ)
    (hU : Tendsto (fun x : ℕ => ((U ∩ Set.Icc (-(x : ℤ)) x).ncard : ℝ) / (2 * x + 1)) atTop
      (𝓝 1))
    (f : ℤ → ℤ) :
    (∀ a ∈ U, ∃ W ⊆ U, a ∈ W ∧
      Tendsto (fun x : ℕ => ((W ∩ Set.Icc (-(x : ℤ)) x).ncard : ℝ) / (2 * x + 1)) atTop
        (𝓝 1) ∧
      W.domRestrict f ∈ lipSubring W) ↔ U.domRestrict f ∈ lipSubring U := by
  constructor
  · intro hlocal
    classical
    apply mem_lipSubring_iff.mpr
    intro S
    obtain hS | ⟨s, _⟩ := S.eq_empty_or_nonempty
    · subst S
      exact ⟨0, by simp⟩
    obtain ⟨A, _, _, hA, hfA⟩ := hlocal s s.property
    -- Keep one density-one patch in every union; it supplies witnesses for the next gluing.
    have cover (T : Finset U) : ∃ V : Set ℤ, A ⊆ V ∧
        (∀ t ∈ T, (t : ℤ) ∈ V) ∧ V.domRestrict f ∈ lipSubring V := by
      induction T using Finset.induction_on with
      | empty => exact ⟨A, Set.Subset.rfl, by simp, hfA⟩
      | @insert b T _ ih =>
        obtain ⟨V, hAV, hT, hfV⟩ := ih
        obtain ⟨B, _, hb, hB, hfB⟩ := hlocal b b.property
        refine ⟨V ∪ B, hAV.trans Set.subset_union_left, ?_,
          lip_union_of_infinite_progression_intersections f hfV hfB ?_⟩
        · intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact Or.inr hb
          · exact Or.inl (hT t ht)
        · intro a _ b _ hab
          have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
          have hinf := infinite_densityOne_inter_progression hA hB a (b - a) hd
          exact hinf.mono (Set.inter_subset_inter_left _ (Set.inter_subset_inter_left _ hAV))
    obtain ⟨V, _, hSV, hfV⟩ := cover S
    let lift (t : S) : V := ⟨(t.val : ℤ), hSV t.val t.property⟩
    obtain ⟨p, hp⟩ := mem_lipSubring_iff.mp hfV (S.attach.image lift)
    exact ⟨p, fun t ht ↦ hp (lift ⟨t, ht⟩) (Finset.mem_image_of_mem _ (S.mem_attach _))⟩
  · intro hf a ha
    exact ⟨U, Set.Subset.rfl, ha, hU, hf⟩

end MetaMathlibExt
