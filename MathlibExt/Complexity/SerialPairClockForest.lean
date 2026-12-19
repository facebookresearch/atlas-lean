/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Anonymous service clocks and a hidden graph

Intended reading of `serial_pair_clock_forest` (not proved in Lean): a uniform ticket selects
an undirected edge, then a fair coin orders its two different jobs, and the known distinct
$r_i$ are the jobs' geometric failure probabilities. One records the tail of the first job and
the probability of finishing both on tick $k+2$. On the scale of the edge census these are
$U_k$ (twice the edge count times the tail) and $V_k$ (edge count times the finishing
probability); summing the geometric convolution
$(1-r_i)(1-r_j)(r_i^{k+1}-r_j^{k+1})/(r_i-r_j)$ along the edges of a loopless graph gives
the sum $V_k$ of the theorem. The model uses a product law built from one full-support law
on a finite set, as in R. O'Donnell, *Analysis of Boolean Functions*, May 2021 arXiv edition,
Definition 8.1, p. 207 (not read; unverified).
-/

@[expose] public section
namespace MathlibExt.Probability
open Finset Matrix Set

private theorem weights {n : ℕ} {r c d : Fin n → ℝ} (sep : Function.Injective r)
    (obs : ∀ k : Fin n,(∑ i,r i^k.val*c i)=∑ i,r i^k.val*d i) : c=d := by
  have det : (vandermonde r).transpose.det≠0 := by
    rw [det_transpose]; exact det_vandermonde_ne_zero_iff.mpr sep
  apply Matrix.mulVec_injective_of_isUnit (A:=(vandermonde r).transpose)
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det))
  exact funext obs

private def deg {n : ℕ} (E : Fin n → Finset (Fin n)) (i : Fin n) : ℝ := (E i).card
private noncomputable def pole {n : ℕ} (r : Fin n → ℝ) (E : Fin n → Finset (Fin n)) (i : Fin n) :=
  ∑ j∈E i,(r i-r j)⁻¹
private noncomputable def delay {n : ℕ} (r : Fin n → ℝ) (E : Fin n → Finset (Fin n)) (i : Fin n) :=
  (1-r i)*(deg E i+(1-r i)*pole r E i)

private theorem peel {n : ℕ} (r : Fin n → ℝ) (sep : Function.Injective r)
    (E G : Fin n → Finset (Fin n))
    (symE : ∀ i j, j ∈ E i ↔ i ∈ E j) (symG : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (thin : ∀ i, ((E i).filter (i ≤ ·)).card ≤ 1) (degEq : deg E = deg G)
    (diff : pole r E = pole r G) : E = G := by
  classical
  suffices row : ∀ t : ℕ,∀ i : Fin n,i.val=t → E i=G i from funext fun i => row _ _ rfl
  intro t; induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro i e
    have earlier : (E i).filter (· < i)=(G i).filter (· < i) := by
      ext j; simp only [mem_filter]; by_cases h : j < i
      · rw [symE,ih j.val (e ▸ h) j rfl,←symG]
      · simp [h]
    let A := (E i).filter (i ≤ ·); let B := (G i).filter (i ≤ ·)
    have split (v : Fin n → ℝ) (S : Finset (Fin n)) :
        (∑ j∈S.filter (· < i),v j)+(∑ j∈S.filter (i ≤ ·),v j)=∑ j∈S,v j := by
      simpa only [not_lt] using sum_filter_add_sum_filter_not S (· < i) v
    have size : A.card=B.card := by
      have a := split (fun _ => (1:ℝ)) (E i); have b := split (fun _ => (1:ℝ)) (G i)
      rw [earlier] at a; simp only [sum_const, nsmul_eq_mul,mul_one] at a b
      have q := congrFun degEq i; dsimp only [deg] at q
      exact_mod_cast (show (A.card:ℝ)=B.card by dsimp only [A,B]; linarith only [a,b,q])
    have mass : (∑ j∈A,(r i-r j)⁻¹)=∑ j∈B,(r i-r j)⁻¹ := by
      have a := split (fun j => (r i-r j)⁻¹) (E i); have b := split (fun j => (r i-r j)⁻¹) (G i)
      rw [earlier] at a; have q := congrFun diff i; dsimp only [pole] at q
      dsimp only [A,B]; linarith only [a,b,q]
    have same : A=B := by
      rcases Nat.eq_zero_or_pos A.card with zero|pos
      · exact (card_eq_zero.mp zero).trans (card_eq_zero.mp (size.symm.trans zero)).symm
      · have one : A.card=1 := le_antisymm (thin i) pos
        obtain ⟨x,hx⟩ := card_eq_one.mp one; obtain ⟨y,hy⟩ := card_eq_one.mp (size.symm.trans one)
        rw [hx,hy,sum_singleton,sum_singleton,_root_.inv_inj] at mass
        have eq := sep (show r x=r y by linarith only [mass]); rw [hx,hy,eq]
    ext j; by_cases lt : j < i
    · have e := Finset.ext_iff.mp earlier j; simpa [mem_filter,lt] using e
    · have e := Finset.ext_iff.mp same j; simpa [A,B,mem_filter,le_of_not_gt lt] using e

/-- **Two power-sum surveys identify a forest numbered leaf by leaf, but not the 6-cycle.**
For reals $r_0,\ldots,r_{n-1}$ and neighbour sets $E_i\subseteq\{0,\ldots,n-1\}$, put
$U_k=\sum_i r_i^k\,|E_i|$ and
$V_k=\sum_i r_i^{k+1}(1-r_i)\bigl(|E_i|+(1-r_i)\sum_{j\in E_i}(r_i-r_j)^{-1}\bigr)$, with the
convention $0^{-1}=0$. Neighbour sets are symmetric ($j\in E_i$ iff $i\in E_j$) and may
contain loops; a loop adds $1$ to $|E_i|$ and $0$ to the reciprocal sum.
(1) Let the $r_i$ be distinct reals other than $0$ and $1$, and let $E$ and $G$ be symmetric
neighbour sets such that the labels remove $E$ leaf by leaf: each label $i$ has at most one
neighbour in $E_i$ among the labels $j\ge i$, itself included. If $U_k$ and $V_k$ agree for
$E$ and $G$ at every $k<n$, then $E=G$. No condition is put on $G$.
(2) For every $e>0$ there are distinct reals $r_0,\ldots,r_5$ with
$1/2<r_i<\min(1,1/2+e)$ such that the 6-cycle $E_i=\{i+1,i-1\}$ and the two triangles
$G_i=\{i+2,i-2\}$ (indices mod $6$) give equal $U_k$ and equal $V_k$ for every $k$.

Source: proved here. -/
theorem serial_pair_clock_forest :
    let U := fun {n : ℕ} (r : Fin n → ℝ) (E : Fin n → Finset (Fin n)) (k : ℕ) =>
      ∑ i,r i^k*((E i).card:ℝ)
    let V := fun {n : ℕ} (r : Fin n → ℝ) (E : Fin n → Finset (Fin n)) (k : ℕ) =>
      ∑ i,r i^(k+1)*(1-r i)*((E i).card+(1-r i)*∑ j∈E i,(r i-r j)⁻¹)
    (∀ {n : ℕ} (r : Fin n → ℝ),Function.Injective r → (∀ i,r i≠0 ∧ r i≠1) →
      ∀ E G : Fin n → Finset (Fin n),(∀ i j,j∈E i ↔ i∈E j) → (∀ i j,j∈G i ↔ i∈G j) →
        (∀ i,((E i).filter (i ≤ ·)).card≤1) → (∀ k<n,U r E k=U r G k ∧ V r E k=V r G k) → E=G) ∧
      ∀ e>0,∃ r : Fin 6 → ℝ,Function.Injective r ∧ (∀ i,1/2<r i ∧ r i<min 1 (1/2+e)) ∧
        let E := fun i : Fin 6 => {i+1,i-1}; let G := fun i : Fin 6 => {i+2,i-2}
        ∀ k,U r E k=U r G k ∧ V r E k=V r G k := by
  intro U V; constructor
  · intro n r sep good E G he hg thin reads
    have de : deg E=deg G := weights sep fun k => (reads k k.isLt).1
    have w (k : ℕ) (X : Fin n → Finset (Fin n)) :
        V r X k=∑ i,r i^k*(r i*delay r X i) := by
      apply sum_congr rfl; intro i _; dsimp only [delay,deg,pole]; rw [pow_succ]; ring
    have eq := weights (c:=fun i => r i*delay r E i) (d:=fun i => r i*delay r G i) sep (fun k => by
      rw [←w,←w]; exact (reads k k.isLt).2)
    apply peel r sep E G he hg thin de; funext i
    have h := mul_left_cancel₀ (good i).1 (congrFun eq i)
    have f : 1-r i≠0 := sub_ne_zero.mpr (good i).2.symm
    have g := mul_left_cancel₀ f h; rw [congrFun de i] at g
    exact mul_left_cancel₀ f (add_left_cancel g)
  · intro e pe
    let x : Fin 6 → ℝ := ![480,375,340,312,270,60]
    let s := min e 1/1000
    have ps : 0<s := div_pos (lt_min pe (by norm_num)) (by norm_num)
    let r := fun i => 1/2+s*x i
    have different : Function.Injective x := by
      intro i j; fin_cases i <;> fin_cases j <;> norm_num [x]
    have bound i : 0<x i ∧ x i≤480 := by fin_cases i <;> norm_num [x]
    have se : 1000*s≤e := by dsimp only [s]; linarith only [min_le_left e 1]
    have su : 1000*s≤1 := by dsimp only [s]; linarith only [min_le_right e 1]
    refine ⟨r,(fun _ _ h => different (mul_left_cancel₀ ps.ne' (add_left_cancel h))),?_,?_⟩
    · intro i; have a := mul_pos ps (bound i).1
      have b := mul_le_mul_of_nonneg_left (bound i).2 ps.le
      dsimp only [r]; exact ⟨by linarith only [a],
        lt_min (by linarith only [su,b,ps]) (by linarith only [se,b,ps])⟩
    · intro E G k
      have cardE i : (E i).card=(G i).card := by fin_cases i <;> decide
      have same i : (∑ j∈E i,(x i-x j)⁻¹)=∑ j∈G i,(x i-x j)⁻¹ := by
        change (∑ j∈{i+1,i-1},(x i-x j)⁻¹)=∑ j∈{i+2,i-2},(x i-x j)⁻¹
        rw [sum_pair (show i+1≠i-1 by fin_cases i <;> decide),
          sum_pair (show i+2≠i-2 by fin_cases i <;> decide)]
        fin_cases i
        · change (480-375:ℝ)⁻¹+(480-60)⁻¹=(480-340)⁻¹+(480-270)⁻¹; norm_num
        · change (375-340:ℝ)⁻¹+(375-480)⁻¹=(375-312)⁻¹+(375-60)⁻¹; norm_num
        · change (340-312:ℝ)⁻¹+(340-375)⁻¹=(340-270)⁻¹+(340-480)⁻¹; norm_num
        · change (312-270:ℝ)⁻¹+(312-340)⁻¹=(312-60)⁻¹+(312-375)⁻¹; norm_num
        · change (270-60:ℝ)⁻¹+(270-312)⁻¹=(270-480)⁻¹+(270-340)⁻¹; norm_num
        · change (60-480:ℝ)⁻¹+(60-270)⁻¹=(60-375)⁻¹+(60-312)⁻¹; norm_num
      have scale i j : (r i-r j)⁻¹=s⁻¹*(x i-x j)⁻¹ := by
        rw [show r i-r j=s*(x i-x j) by dsimp only [r]; ring,_root_.mul_inv_rev,mul_comm]
      constructor
      · dsimp only [U]; simp_rw [cardE]
      · dsimp only [V]; apply sum_congr rfl; intro i _
        simp_rw [scale,←mul_sum,cardE,same]

end MathlibExt.Probability
