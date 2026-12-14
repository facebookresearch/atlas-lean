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

private theorem endpoints (P Q : ℝ) (u v : ℝ) (hp : 0 < P) (pq : P < Q) (hq : Q < 1)
    (pu : 0 < u) (m j : ℕ) (j0 : 0 < j) (jm : j < m) :
    let f := fun h : ℕ => u*P^h-v*Q^h
    f j<max (f 0) (f m) := by
  intro f; have qp := hp.trans pq
  let r := P/Q; have rp : 0<r := div_pos hp qp; have ru : r<1 := (div_lt_one qp).mpr pq
  let s := fun n : ℕ => v*(1-Q)-u*(1-P)*r^n
  have rate : 0<u*(1-P) := mul_pos pu (sub_pos.mpr (pq.trans hq))
  have inc : StrictMono s := by
    intro i k ik; dsimp only [s]; exact sub_lt_sub_left (mul_lt_mul_of_pos_left
      (pow_right_strictAnti₀ rp ru ik) rate) _
  have diff n : f (n+1)-f n=Q^n*s n := by
    dsimp only [f,s,r]; rw [div_pow,pow_succ,pow_succ]; field_simp [(pow_pos qp n).ne']; ring
  by_cases pos : 0≤s (j-1)
  · have step k (jk : j≤k) : f k<f (k+1) := by
      have gt := pos.trans_lt (inc (show j-1<k by omega))
      exact sub_pos.mp ((diff k) ▸ mul_pos (pow_pos qp _) gt)
    have high n (hn : j<n) : f j<f n := by
      induction n,hn using Nat.le_induction with
      | base => exact step j le_rfl
      | succ k hk ih => exact ih.trans (step k (by omega))
    exact (high m jm).trans_le (le_max_right ..)
  · have step k (kj : k<j) : f (k+1)<f k := by
      have neg := (inc.monotone (show k≤j-1 by omega)).trans_lt (lt_of_not_ge pos)
      exact sub_neg.mp ((diff k) ▸ mul_neg_of_pos_of_neg (pow_pos qp _) neg)
    have down n (pn : 0<n) (nj : n≤j) : f n<f 0 := by
      induction n,pn using Nat.le_induction with
      | base => exact step 0 j0
      | succ k hk ih => exact (step k (by omega)).trans (ih (by omega))
    exact (down j j0 le_rfl).trans_le (le_max_left ..)

/-- **Patient jobs must form one block even when their service takes a different time.**
Two classes of jobs reserve $a,b$ ticks per job whether or not its deadline has already
expired (zero impatient service time is allowed algebraically). At start time $t$ an
impatient job earns $w$ with probability $p^t$; a patient
job earns one with probability $q^t$, where $0<p<q<1$. For a fixed roster, let $h_i$ be
the number of patient jobs already served before impatient job $i$, starting at zero.
It is a nondecreasing integer list between zero and the patient count $m$. Relative to
putting all patient jobs first, the gain at $i$ divides into its own earlier reward and
the loss for the patient jobs it delays. After discarding layout-independent terms this
is $F_i(h_i)$ below. The optimal schedule puts each impatient job before *all* patient
jobs if the displayed gain difference $G_i$ is positive, and after all if negative.
At equality either end is allowed, but never an interior position. The rule is feasible
simultaneously for all jobs: its ratio is nonincreasing with $i$. Thus every optimum has a single
unbroken patient block, which need not be at either end of the service calendar.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent per-tick patience
decisions. The all-optima block rule for unequal service times is proved here. -/
theorem patient_job_block (p q w : ℝ) (hp : 0 < p) (pq : p < q) (hq : q < 1)
    (pw : 0 < w) (a b k m : ℕ) (pb : 0 < b) (room : 0 < m) :
    let P := p^b; let Q := q^b; let D := (1-q^a)/(1-Q)
    let F := fun (i h : ℕ) => w*p^(a*i)*P^h-D*q^(a*i)*Q^h
    let G := fun i : ℕ => w*(p/q)^(a*i)*(1-P^m)-D*(1-Q^m)
    let v := fun i => if 0≤G i then 0 else m
    let loss := fun h : ℕ → ℕ => ∑ i∈range k,F i (h i)
    let ok := fun h : ℕ → ℕ => Monotone h ∧ ∀ i<k,h i≤m
    ok v ∧ ∀ h,(∀ i<k,h i≤m) → loss h≤loss v ∧ (loss h=loss v ↔ ∀ i<k,
      (h i=0 ∧ 0≤G i) ∨ (h i=m ∧ G i≤0)) := by
  classical
  intro P Q D F G v loss ok
  have p0 := pow_pos hp b; have q0 := pow_pos (hp.trans pq) b
  have ab : P<Q := pow_lt_pow_left₀ pq hp.le pb.ne'
  have uq : Q<1 := pow_lt_one₀ (hp.trans pq).le hq pb.ne'
  have u : 0<1-P^m := sub_pos.mpr (pow_lt_one₀ p0.le (ab.trans uq) room.ne')
  have r0 : 0<p/q := div_pos hp (hp.trans pq); have r1 : p/q<1 := (div_lt_one (hp.trans pq)).mpr pq
  have dec : Antitone G := by
    intro i j le; dsimp only [G]; apply sub_le_sub_right
    apply mul_le_mul_of_nonneg_right _ u.le; apply mul_le_mul_of_nonneg_left _ pw.le
    exact (pow_right_strictAnti₀ r0 r1).antitone (Nat.mul_le_mul_left a le)
  have gain i : F i 0-F i m=q^(a*i)*G i := by
    dsimp only [F,G]; rw [div_pow]; field_simp [(pow_pos (hp.trans pq) (a*i)).ne']; ring
  have endBest i : F i (v i)=max (F i 0) (F i m) := by
    by_cases h : 0≤G i
    · have le := sub_nonneg.mp ((gain i) ▸ mul_nonneg (pow_pos (hp.trans pq) _).le h)
      simp only [v,h,ite_true,max_eq_left le]
    · have ng := mul_neg_of_pos_of_neg (pow_pos (hp.trans pq) (a*i)) (lt_of_not_ge h)
      have le := sub_neg.mp ((gain i) ▸ ng)
      simp only [v,h,ite_false,max_eq_right le.le]
  have interior i h (h0 : 0<h) (hm : h<m) : F i h<F i (v i) := by
    rw [endBest]; exact endpoints P Q _ _ p0 ab uq (mul_pos pw (pow_pos hp _))
      m h h0 hm
  have one i h (hm : h≤m) : F i h≤F i (v i) := by
    by_cases z : h=0
    · rw [z,endBest]; exact le_max_left ..
    by_cases e : h=m
    · rw [e,endBest]; exact le_max_right ..
    exact (interior i h (by omega) (by omega)).le
  have sorted : Monotone v := by
    intro i j le; dsimp only [v]; split_ifs with left right right <;>
      first | omega | exact left.elim (le_trans right (dec le))
  refine ⟨⟨sorted,fun i _ => by dsimp only [v]; split <;> omega⟩,?_⟩
  intro h legal; have bound := fun i (hi : i∈range k) => one i (h i) (legal i (mem_range.mp hi))
  refine ⟨sum_le_sum bound,?_⟩; constructor
  · intro eq i hi; have atI := (sum_eq_sum_iff_of_le bound).mp eq i (mem_range.mpr hi)
    have hm := legal i hi; by_cases z : h i=0
    · left; refine ⟨z,?_⟩; rw [z,endBest] at atI; have le : F i m≤F i 0 := atI ▸ le_max_right ..
      exact nonneg_of_mul_nonneg_right ((gain i) ▸ sub_nonneg.mpr le) (pow_pos (hp.trans pq) _)
    · right; have e : h i=m := by
        by_contra ne; exact (interior i _ (by omega) (by omega)).ne atI
      refine ⟨e,?_⟩; rw [e,endBest] at atI; have le : F i 0≤F i m := atI ▸ le_max_left ..
      exact nonpos_of_mul_nonpos_right ((gain i) ▸ sub_nonpos.mpr le) (pow_pos (hp.trans pq) _)
  · intro optimal; apply sum_congr rfl; intro i hi; rw [endBest]
    rcases optimal i (mem_range.mp hi) with ⟨e,ge⟩|⟨e,le⟩
    · rw [e,max_eq_left (sub_nonneg.mp ((gain i) ▸ mul_nonneg (pow_pos (hp.trans pq) _).le ge))]
    · have ng := mul_nonpos_of_nonneg_of_nonpos (pow_pos (hp.trans pq) (a*i)).le le
      rw [e,max_eq_right (sub_nonpos.mp ((gain i) ▸ ng))]

end MathlibExt.Probability
