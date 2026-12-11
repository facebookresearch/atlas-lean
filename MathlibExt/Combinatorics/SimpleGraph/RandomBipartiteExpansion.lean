/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Simultaneous small-set expansion of a random labeled bipartite multigraph

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.4, pp. 82–83: a uniform left-regular labeled bipartite multigraph expands all
sufficiently small sets by D−2 with probability at least one half. Here containment counts yield
a finite test and an explicit density for D≥3 and N>0. -/

public section

namespace MathlibExt.Combinatorics.RandomBipartite

open Finset Fintype
open scoped ENNReal

variable {N D : ℕ}

/-- **Right neighborhood of a left set in a labeled bipartite graph.**
There are $N$ vertices on each side and $D$ labels at each left vertex. The table $G$ sends
each left vertex and label to one right endpoint. Its neighborhood on a left set $S$ consists
of all endpoints obtained from $S$ and all labels; repeated endpoints count only once.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Definition 4.3 and Theorem 4.4, p. 82: Bip(N,D) numbers D neighbors per left vertex,
chosen with replacement. Here the endpoint table keeps repeated labels while its set-valued
neighborhood counts each reached vertex only once. -/
@[expose] def neighbors (G : Fin N → Fin D → Fin N) (S : Finset (Fin N)) : Finset (Fin N) :=
  S.biUnion fun v ↦ univ.image (G v)

private abbrev Table (N D : ℕ) := Fin N → Fin D → Fin N

private def box (D : ℕ) (S T : Finset (Fin N)) : Finset (Table N D) :=
  piFinset fun v ↦ if v ∈ S then piFinset (fun _ : Fin D ↦ T) else univ

private lemma in_box {G : Table N D} {S T : Finset (Fin N)} :
    G ∈ box D S T ↔ neighbors G S ⊆ T := by
  classical
  simp only [box, mem_piFinset, neighbors, biUnion_subset_iff_forall_subset, image_subset_iff,
    mem_univ, forall_const]
  constructor
  · intro h i hi; simpa [hi] using h i
  · intro h i; by_cases hi : i ∈ S <;> simp [hi, h]

private lemma box_count (D : ℕ) (S T : Finset (Fin N)) :
    (box D S T).card = (T.card ^ D) ^ S.card * (N ^ D) ^ (N - S.card) := by
  rw [box, card_piFinset, ← prod_mul_prod_compl S]
  congr 1
  · apply Eq.trans (prod_congr rfl fun i hi ↦ by rw [ite_eq_left hi, card_piFinset, prod_const,
      card_univ, Fintype.card_fin]); simp
  · apply Eq.trans (prod_congr rfl fun i hi ↦ by rw [ite_eq_right (mem_compl.mp hi), card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]); simp [card_compl]

private def sizeBoxes (N D k m : ℕ) : Finset (Table N D) :=
  ((univ : Finset (Fin N)).powersetCard k).biUnion fun S ↦
    ((univ : Finset (Fin N)).powersetCard m).biUnion (box D S)

private lemma size_count (N D k m : ℕ) :
    (sizeBoxes N D k m).card ≤ N.choose k * N.choose m * (m ^ D) ^ k * (N ^ D) ^ (N - k) := by
  unfold sizeBoxes
  let A := (m ^ D) ^ k * (N ^ D) ^ (N - k)
  calc _ ≤ _ := card_biUnion_le
       _ ≤ ∑ _ ∈ (univ : Finset (Fin N)).powersetCard k,
           (∑ _ ∈ (univ : Finset (Fin N)).powersetCard m, A) := by
             apply sum_le_sum; intro S hS
             refine card_biUnion_le.trans (sum_le_sum fun T hT ↦ ?_)
             rw [box_count, (mem_powersetCard.mp hT).2, (mem_powersetCard.mp hS).2]
       _ = _ := by simp [A]; ring

private def cutoff (D k : ℕ) := (D - 2) * k - 1

/-- **A finite half-probability criterion for simultaneous bipartite expansion.**
Let $N>0$, $D\ge3$ and let $K$ be a natural cutoff with $(D-2)K\le N$. Sample the entire
labeled table uniformly: the $ND$ endpoints are independent uniform right vertices, with
replacement. Put $m_k=(D-2)k-1$ for $1\le k\le K$. If twice the sum over these $k$ of
$\binom Nk\binom N{m_k}(m_k^D)^k(N^D)^{N-k}$ is at most $(N^D)^N$, then with probability
at least one half **every** left set with at most $K$ members reaches at least $(D-2)|S|$ distinct
neighbors. A failed $k$-set fits inside some right set of exactly $m_k$ vertices. The bounds
ensure $1\le(D-2)k$ and $k\le N$ in this sum, so the differences are nonnegative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.4 and proof, pp. 82–83: Vadhan bounds failures by counting repeats. Here a
different sufficient finite criterion counts tables whose k rows land within a fixed target of
size (D−2)k−1, then unions over rows, targets and k; the differences are nonnegative in the
stated range. -/
theorem half_expansion (N D K : ℕ) [NeZero N] (hd : 3 ≤ D) (hfit : (D - 2) * K ≤ N)
    (hcount : 2 * (∑ k ∈ Icc 1 K, let m := (D - 2) * k - 1
      N.choose k * N.choose m * (m ^ D) ^ k * (N ^ D) ^ (N - k)) ≤ (N ^ D) ^ N) :
    (1 / 2 : ℝ) ≤ ((PMF.uniformFintype (Fin N → Fin D → Fin N)).toOuterMeasure
      {G | ∀ S : Finset (Fin N), S.card ≤ K → (D - 2) * S.card ≤ (neighbors G S).card}).toReal := by
  classical
  let good (G : Table N D) := ∀ S : Finset (Fin N), S.card ≤ K →
    (D - 2) * S.card ≤ (neighbors G S).card
  let B := (Icc 1 K).biUnion (fun k ↦ sizeBoxes N D k (cutoff D k))
  have cover : univ.filter (fun G ↦ ¬good G) ⊆ B := by
    intro G hG
    obtain ⟨S, hn⟩ := not_forall.mp (mem_filter.mp hG).2
    obtain ⟨hs, hbad⟩ := Classical.not_imp.mp hn
    let k := S.card
    have hlt : (neighbors G S).card < (D - 2) * k := lt_of_not_ge hbad
    have hk : 1 ≤ k := by
      by_contra! h
      have hk0 : k = 0 := by omega
      simp [hk0] at hlt
    have hmk : cutoff D k ≤ N := by
      have h := (Nat.mul_le_mul_left (D - 2) (show k ≤ K from hs)).trans hfit
      exact (Nat.sub_lt (Nat.mul_pos (Nat.sub_pos_of_lt hd) hk) (by decide : 0 < 1)).le.trans h
    obtain ⟨T, hST, hT⟩ := (neighbors G S).exists_superset_card_eq
      (show (neighbors G S).card ≤ cutoff D k by dsimp [cutoff]; omega) (by simpa using hmk)
    exact mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk, hs⟩, mem_biUnion.mpr
      ⟨S, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, mem_biUnion.mpr
        ⟨T, mem_powersetCard.mpr ⟨subset_univ _, hT⟩, in_box.mpr hST⟩⟩⟩
  have bound := (card_le_card cover).trans (card_biUnion_le.trans
    (sum_le_sum (s := Icc 1 K) fun k _ ↦ size_count N D k (cutoff D k)))
  have htotal : Fintype.card (Table N D) = (N ^ D) ^ N := by simp
  have add := card_filter_add_card_filter_not (s := univ) good
  rw [card_univ, htotal] at add
  have h2 := (Nat.mul_le_mul_left 2 bound).trans hcount
  have hgood : (N ^ D) ^ N ≤ 2 * (univ.filter good).card := by omega
  change (1 / 2 : ℝ) ≤ ((PMF.uniformFintype (Table N D)).toOuterMeasure {G | good G}).toReal
  rw [PMF.toOuterMeasure_uniformFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, htotal, show Fintype.card {G // G ∈ {G | good G}} = _ from
      Fintype.card_subtype _]
  rw [le_div_iff₀ (Nat.cast_pos.mpr (pow_pos (pow_pos (Nat.pos_of_ne_zero (NeZero.ne N)) D) N))]
  change 1 / 2 * (((N ^ D) ^ N : ℕ) : ℝ) ≤ ((univ.filter good).card : ℝ)
  have hh : (((N ^ D) ^ N : ℕ) : ℝ) ≤ 2 * ((univ.filter good).card : ℝ) := by exact_mod_cast hgood
  linarith


-- A single exponential-series bound works for both the left and the right binomial factors:
-- the exponent r is arbitrary and the tilt k/N is chosen from the left-set size.
private lemma tilted_choose (N k r : ℕ) (hk : 0 < k) :
    (N.choose r : ℝ) ≤ (3 : ℝ) ^ k * ((N : ℝ) / k) ^ r := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hexp : Real.exp (k : ℝ) ≤ (3 : ℝ) ^ k := by
    rw [← one_mul (k : ℝ), mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  calc _ ≤ (N : ℝ) ^ r / r.factorial := Nat.choose_le_pow_div r N
       _ = ((k : ℝ) ^ r / r.factorial) * ((N : ℝ) / k) ^ r := by rw [div_pow]; field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.pow_div_factorial_le_exp _ hkr.le r).trans hexp)
         (by positivity)

private lemma density_term (N D k : ℕ) (hk : 0 < k) (hkn : k ≤ N) (hd : 3 ≤ D)
    (hsmall : 36 * D ^ D * k ≤ N) :
    let m := (D - 2) * k - 1
    (N.choose k : ℝ) * N.choose m * ((m : ℝ) / N) ^ (D * k) ≤ (1 / 4 : ℝ) ^ k := by
  intro m
  let c := D - 2
  let a := (N : ℝ) / k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn : (0 : ℝ) < N := by exact_mod_cast hk.trans_le hkn
  have ha : 1 ≤ a := (one_le_div₀ hk').mpr (by exact_mod_cast hkn)
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hm : m ≤ c * k := Nat.sub_le ..
  have hm' : (m : ℝ) / N ≤ D / a := by
    dsimp [a]; rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right hn]
    exact_mod_cast hm.trans (Nat.mul_le_mul_right k (Nat.sub_le D 2))
  have hD : D = c + 2 := by dsimp [c]; omega
  have hcancel : a ^ D = a ^ c * a ^ 2 := by conv_lhs => rw [hD, pow_add]
  have hb : 9 * (D : ℝ) ^ D / a ≤ 1 / 4 := by
    dsimp [a]; rw [div_div_eq_mul_div, div_le_div_iff₀ hn (by norm_num)]
    have h : 36 * (D : ℝ) ^ D * k ≤ N := by exact_mod_cast hsmall
    linarith
  calc _ ≤ (3 ^ k * a ^ k) * (3 ^ k * a ^ (c * k)) * ((D : ℝ) / a) ^ (D * k) := by
           gcongr
           · exact tilted_choose N k k hk
           · exact (tilted_choose N k m hk).trans
               (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha hm) (by positivity))
       _ = (9 * (D : ℝ) ^ D / a) ^ k := by
         rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow,
           div_pow (D : ℝ) a D, hcancel]
         congr 1; field_simp; ring
       _ ≤ _ := pow_le_pow_left₀ (by positivity) hb _

/-- **Positive density for random bipartite expansion, uniformly in graph size.**
Fix an integer $D\ge3$. For every positive integer $N$, draw a uniform table of $D$ right
neighbors for each of $N$ left vertices, independently with replacement and with $N$ right
vertices. With probability at least $1/2$, every set $S$ containing no more than
$\lfloor N/(36D^D)\rfloor$ left vertices reaches at least $(D-2)|S|$ distinct right neighbors.
The density $1/(36D^D)$ is independent of $N$. This explicit constant comes from a containment
union bound; no restriction on the right degrees or distinctness of labels is imposed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.4, pp. 82–83, states existence of some α>0; its repeat-count proof takes
α=1/(e³D⁴). The explicit density 1/(36D^D) is proved here by containment counting for D≥3, all
N>0, with simultaneous expansion up to floor(αN). -/
theorem uniform_density (N D : ℕ) [NeZero N] (hd : 3 ≤ D) :
    (1 / 2 : ℝ) ≤ ((PMF.uniformFintype (Fin N → Fin D → Fin N)).toOuterMeasure
      {G | ∀ S : Finset (Fin N), S.card ≤ N / (36 * D ^ D) →
        (D - 2) * S.card ≤ (neighbors G S).card}).toReal := by
  let K := N / (36 * D ^ D)
  have hK : 36 * D ^ D * K ≤ N := by
    simpa [K, Nat.mul_comm] using Nat.div_mul_le_self N (36 * D ^ D)
  have hD : 1 ≤ D ^ D := Nat.one_le_pow _ _ (by omega)
  have hdD : D ≤ D ^ D := by simpa using Nat.pow_le_pow_right (by omega : 0 < D) (by omega : 1 ≤ D)
  apply half_expansion N D K hd ((Nat.mul_le_mul_right K (by omega : D - 2 ≤ 36 * D ^ D)).trans hK)
  let B := (N ^ D) ^ N
  let C (k : ℕ) := N.choose k * N.choose (cutoff D k) * (cutoff D k ^ D) ^ k * (N ^ D) ^ (N - k)
  change 2 * (∑ k ∈ Icc 1 K, C k) ≤ B
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ht (k : ℕ) (hk : k ∈ Icc 1 K) : (C k : ℝ) ≤ (1 / 4 : ℝ) ^ k * B := by
    have hsmall := (Nat.mul_le_mul_left (36 * D ^ D) (mem_Icc.mp hk).2).trans hK
    have hkn : k ≤ N := (Nat.le_mul_of_pos_left k (by omega : 0 < 36 * D ^ D)).trans hsmall
    let m := cutoff D k
    have he : (B : ℝ) = ((N : ℝ) ^ D) ^ k * ((N : ℝ) ^ D) ^ (N - k) := by
      simp [B, ← pow_add, Nat.add_sub_of_le hkn]
    calc (C k : ℝ) = ((N.choose k : ℝ) * N.choose m * ((m : ℝ) / N) ^ (D * k)) * B := by
           rw [he, pow_mul, div_pow, div_pow]; dsimp [C, m]; push_cast; field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_right (density_term N D k (mem_Icc.mp hk).1 hkn hd hsmall)
           (Nat.cast_nonneg _)
  have hg : (∑ k ∈ Icc 1 K, (1 / 4 : ℝ) ^ k) ≤ 1 / 2 := by
    rw [← Ico_succ_right_eq_Icc]
    change (∑ k ∈ Ico 1 (K + 1), (1 / 4 : ℝ) ^ k) ≤ _
    rw [geom_sum_Ico (by norm_num) (Nat.succ_le_succ (Nat.zero_le K)), pow_one]
    apply (div_le_iff_of_neg (by norm_num : (1 / 4 : ℝ) - 1 < 0)).mpr
    calc (1 / 2 : ℝ) * (1 / 4 - 1) ≤ 0 - 1 / 4 := by norm_num
         _ ≤ _ := sub_le_sub_right (pow_nonneg (by norm_num) _) _
  have hb := sum_le_sum ht
  rw [← sum_mul] at hb
  have h := hb.trans (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg B))
  exact_mod_cast (show (2 : ℝ) * ↑(∑ k ∈ Icc 1 K, C k) ≤ B by push_cast; linarith)

end MathlibExt.Combinatorics.RandomBipartite
