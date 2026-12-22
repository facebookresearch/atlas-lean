/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set

private def chord (k : ℕ) (θ q : ℝ) := q^k*(1-θ+θ*q)

private theorem supportLine (k j : ℕ) (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 1) :
    let L := fun n : ℕ => q^k+((n:ℝ)-k)*(q^(k+1)-q^k)
    L j≤q^j ∧ (L j=q^j ↔ j=k ∨ j=k+1) := by
  intro L; let f := fun n : ℕ => q^n-L n
  have zero : f k=0 := by simp [f,L]
  have next : f (k+1)=0 := by
    dsimp only [f,L]; push_cast; ring
  have step n : f (n+1)-f n=(1-q)*(q^k-q^n) := by
    dsimp only [f,L]; push_cast; simp only [pow_succ]; ring
  have lows : StrictAntiOn f (Set.Icc 0 k) := strictAntiOn_of_succ_lt inferInstance (fun n _ _ hn =>
    sub_neg.mp ((step n) ▸ mul_neg_of_pos_of_neg (sub_pos.mpr hq.2)
      (sub_neg.mpr (pow_right_strictAnti₀ hq.1 hq.2 (show n<k from hn.2)))))
  have highs : StrictMonoOn f (Ici (k+1)) := strictMonoOn_of_lt_succ inferInstance (fun n _ hn _ =>
    sub_pos.mp ((step n) ▸ mul_pos (sub_pos.mpr hq.2)
      (sub_pos.mpr (pow_right_strictAnti₀ hq.1 hq.2 (show k<n from hn)))))
  have pos (h : j≠k ∧ j≠k+1) : 0<f j := by
    rcases lt_or_gt_of_ne h.1 with lt|gt
    · rw [←zero]; exact lows ⟨by omega,lt.le⟩ ⟨by omega,le_rfl⟩ lt
    · rw [←next]; exact highs (show k+1∈Ici (k+1) from Nat.le_refl _) gt (by omega)
  by_cases hit : j=k ∨ j=k+1
  · have eq : L j=q^j := by
      rcases hit with h|h <;> subst j <;> dsimp only [L] <;> push_cast <;> ring
    exact ⟨eq.le,iff_of_true eq hit⟩
  · have p := sub_pos.mp (pos (not_or.mp hit)); exact ⟨p.le,iff_of_false p.ne hit⟩

private theorem price (k : ℕ) (pk : 0 < k) (θ : ℝ) (ht : θ ∈ Ico (0 : ℝ) 1) :
    let m := (k:ℝ)+θ; let L := fun q : ℝ => 1/(1-q)
    ∃ B>1,∃ u∈Ioo (0:ℝ) 1,(B-L u)*chord k θ u=m ∧
      ∀ q∈Ioo (0:ℝ) 1,(B-L q)*chord k θ q≤m := by
  intro m L; have pm : 0<m := add_pos_of_pos_of_nonneg (by exact_mod_cast pk) ht.1
  let V := fun q => L q+m/chord k θ q
  have live q (h : q∈Ioo (0:ℝ) 1) : 0<chord k θ q := mul_pos (pow_pos h.1 _)
    (add_pos_of_pos_of_nonneg (sub_pos.mpr ht.2) (mul_nonneg ht.1 h.1.le))
  have bound q (h : q∈Ioo (0:ℝ) 1) : chord k θ q≤q := by
    have a := mul_le_mul_of_nonneg_left h.2.le ht.1
    have b := pow_le_pow_of_le_one h.1.le h.2.le (show 1≤k from pk)
    dsimp only [chord]
    exact (mul_le_of_le_one_right (pow_nonneg h.1.le _) (by linarith only [a])).trans
      (by simpa using b)
  let M := V (1/2); have mid : (1/2:ℝ)∈Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have pM : 0<M := add_pos (by norm_num [L]) (div_pos pm (live _ mid))
  let δ := min (1/4:ℝ) (min (m/(M+1)) (1/(M+1)))
  have pd : 0<δ := lt_min (by norm_num)
    (lt_min (div_pos pm (by linarith)) (div_pos (by norm_num) (by linarith)))
  have du : δ≤1/4 := min_le_left ..
  let K := Set.Icc δ (1-δ)
  have inside q (h : q∈K) : q∈Ioo (0:ℝ) 1 := ⟨pd.trans_le h.1,by linarith [h.2]⟩
  have half : (1/2:ℝ)∈K := ⟨by linarith,by linarith⟩
  have cont : ContinuousOn V K := by
    intro q h; have b := inside q h
    have cL : ContinuousAt L q := continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (sub_pos.mpr b.2).ne'
    exact (cL.add
      (continuousAt_const.div (show ContinuousAt (chord k θ) q by unfold chord; fun_prop)
        (live q b).ne')).continuousWithinAt
  obtain ⟨u,hu,least⟩ := isCompact_Icc.exists_isMinOn ⟨_,half⟩ cont
  have global q (h : q∈Ioo (0:ℝ) 1) : V u≤V q := by
    by_cases ok : q∈K
    · exact least ok
    apply (least half).trans; change M≤V q
    have lp : 0<L q := div_pos (by norm_num) (sub_pos.mpr h.2)
    have rp := div_pos pm (live q h); have mp : 0<M+1 := by linarith
    rcases lt_or_ge q δ with low|high
    · have le : δ≤m/(M+1) := (min_le_right ..).trans (min_le_left ..)
      have r := (le_div_iff₀ mp).mp ((bound q h).trans (low.le.trans le))
      have b : M+1≤m/chord k θ q := (le_div_iff₀ (live q h)).mpr (by linarith only [r])
      dsimp only [V]; linarith
    · have hq : 1-q≤δ := by by_contra! ha; exact ok ⟨high,by linarith⟩
      have le : δ≤1/(M+1) := (min_le_right ..).trans (min_le_right ..)
      have r := (le_div_iff₀ mp).mp (hq.trans le)
      have b : M+1≤L q := (le_div_iff₀ (sub_pos.mpr h.2)).mpr (by linarith only [r])
      dsimp only [V]; linarith
  have iu := inside u hu
  have lu : 1<L u := (lt_div_iff₀ (sub_pos.mpr iu.2)).mpr (by linarith [iu.1])
  refine ⟨V u,lu.trans (lt_add_of_pos_right _ (div_pos pm (live u iu))),u,iu,?_,?_⟩
  · dsimp only [V]; rw [add_sub_cancel_left,div_mul_cancel₀ _ (live u iu).ne']
  · intro q h; have p := global q h
    exact (le_div_iff₀ (live q h)).mp (by dsimp only [V] at p ⊢; linarith only [p])

-- Rental reading (not formalized here): rent costs one per day; after each paid day the
-- customer continues independently with an unknown fixed probability $q$, possibly
-- permanently; a buyout after $j$ rental days costs $B$ if the rental has not ended; a
-- benchmark knowing $q$ pays the smaller of $B$ and the mean rental duration. The expected
-- excess of buy day $j$ over always renting is then $(B - 1/(1 - q))q^j$, the excess over
-- buying at $0 < q < 1$ is at most the permanent excess $j$, and $q = 0$ adds no stricter
-- constraint, so `covers v` reads as "the lottery's worst-case excess is at most $v$". In
-- the proof the permanent case gives $\mu \le k + t$ and the interior tangency rate gives
-- the reverse inequality and rules out every other support. The price is not unique.
/-- **A buyout price for which the lotteries on days $k, k + 1$ with mean $k + t$ are
exactly the covering ones.** For every natural number $k \ge 1$ and real $t$ with
$0 \le t < 1$ there is a real $B > 1$ with the following property. Take any finite family
of positive weights $w_i$ summing to $1$ and days $j_i \in \mathbb{N}$, let
$\mu = \sum_i w_i j_i$, and say that a real $v$ covers $(w, j)$ when $\mu \le v$ and
$(B - \frac{1}{1 - q})\sum_i w_i q^{j_i} \le v$ for all $0 < q < 1$. Then every $v$ that
covers $(w, j)$ satisfies $v \ge k + t$, and $k + t$ covers $(w, j)$ if and only if
$\mu = k + t$ and every $j_i$ is $k$ or $k + 1$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the independent daily continuation
trials. The buyout price and the characterization of the covering lotteries are derived
here. -/
theorem geometric_rental_buy_days (k : ℕ) (pk : 0 < k) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    let m := (k:ℝ)+t
    ∃ B>1,∀ {I : Type} [Fintype I] (w : I → ℝ) (j : I → ℕ),(∀ i,0<w i) → (∑ i,w i)=1 →
      let mean := ∑ i,w i*(j i:ℝ)
      let covers := fun v => mean≤v ∧ ∀ q∈Ioo (0:ℝ) 1,(B-1/(1-q))*(∑ i,w i*q^(j i))≤v
      (∀ v,covers v → m≤v) ∧ (covers m ↔ mean=m ∧ ∀ i,j i=k ∨ j i=k+1) := by
  classical
  intro m; obtain ⟨B,pB,u,pu,hit,safe⟩ := price k pk t ht
  refine ⟨B,pB,?_⟩; intro I _ w j pos unit mean covers
  let L := fun q : ℝ => fun n : ℕ => q^k+((n:ℝ)-k)*(q^(k+1)-q^k)
  have affine q : (∑ i,w i*L q (j i))=q^k+(mean-k)*(q^(k+1)-q^k) := by
    let g := q^(k+1)-q^k
    have term i : w i*L q (j i)=w i*q^k+(w i*(j i:ℝ)-w i*k)*g := by dsimp [L,g]; ring
    simp_rw [term]; rw [sum_add_distrib,←sum_mul,←sum_mul,sum_sub_distrib,←sum_mul,unit]
    dsimp only [mean,g]; ring
  have target q : q^k+(m-k)*(q^(k+1)-q^k)=chord k t q := by dsimp [m,chord]; rw [pow_succ]; ring
  have dec := pow_right_strictAnti₀ pu.1 pu.2 (Nat.lt_succ_self k)
  change u^(k+1)<u^k at dec
  have pm : 0<m := add_pos_of_pos_of_nonneg (by exact_mod_cast pk) ht.1
  change (B-1/(1-u))*chord k t u=m at hit
  have live : 0<chord k t u := mul_pos (pow_pos pu.1 _)
    (by nlinarith only [ht.2,mul_nonneg ht.1 pu.1.le])
  have pb : 0<B-1/(1-u) := pos_of_mul_pos_left (hit.symm ▸ pm) live.le
  have lower (le : mean≤m) : chord k t u≤∑ i,w i*u^(j i) := by
    calc _≤∑ i,w i*L u (j i) := by
              rw [affine,←target]; apply add_le_add_right
              exact mul_le_mul_of_nonpos_right (sub_le_sub_right le _) (sub_nonpos.mpr dec.le)
         _≤_ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (supportLine k _ u pu).1 (pos i).le
  constructor
  · intro v h; by_contra! lt
    have cap := mul_le_mul_of_nonneg_left (lower (h.1.trans lt.le)) pb.le
    linarith only [cap,hit,h.2 u pu,lt]
  · constructor
    · intro h; have z := h.2 u pu; rw [←hit] at z
      have upper := (mul_le_mul_iff_right₀ pb).mp z
      have eq := le_antisymm upper (lower h.1)
      have a := sum_le_sum (s:=univ) (fun i _ =>
        mul_le_mul_of_nonneg_left (supportLine k (j i) u pu).1 (pos i).le)
      change (∑ i,w i*L u (j i))≤_ at a; rw [affine,eq,←target] at a
      have mm : mean=m := by
        by_contra! ne; have lt := lt_of_le_of_ne h.1 ne
        nlinarith only [a,mul_pos (sub_pos.mpr lt) (sub_pos.mpr dec)]
      refine ⟨mm,?_⟩; intro i
      have zero : (∑ i,w i*(u^(j i)-L u (j i)))=0 := by
        simp_rw [mul_sub]; rw [sum_sub_distrib,eq,affine,mm,target,sub_self]
      have s := single_le_sum (s:=univ) (fun i _ =>
        mul_nonneg (pos i).le (sub_nonneg.mpr (supportLine k (j i) u pu).1)) (mem_univ i)
      rw [zero] at s; have t := nonpos_of_mul_nonpos_right s (pos i)
      exact (supportLine k (j i) u pu).2.mp
        (le_antisymm (supportLine k (j i) u pu).1 (sub_nonpos.mp t))
    · rintro ⟨mm,pair⟩; refine ⟨mm.le,?_⟩; intro q pq
      have eq : (∑ i,w i*q^(j i))=∑ i,w i*L q (j i) := sum_congr rfl fun i _ =>
        congrArg (fun x => w i*x) ((supportLine k _ q pq).2.mpr (pair i)).symm
      rw [eq,affine,mm,target]; exact safe q pq

end MathlibExt.Probability
