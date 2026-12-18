/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-!
# The positive real partial quotient convergence criterion

Pair even and odd continuants. Each pair of convergents encloses the next, and its
width is the reciprocal of the product of its denominators. Divergence of the sum of the
partial quotients forces that product to infinity. A finite sum instead bounds the denominators
by a finite exponential and keeps the two ends apart.

## References

* William Stein, *Elementary Number Theory: Primes, Congruences, and Secrets*,
  Theorem 5.3.8, p. 105, <https://wstein.org/ent/ent.pdf>.
-/

namespace MathlibExt.NumberTheory

open Filter Finset Set GenContFract
open scoped Topology

private noncomputable abbrev frac (a : ℕ → ℝ) : GenContFract ℝ :=
  ⟨a 0,Stream'.Seq.ofStream (fun n ↦ ⟨1,a (n+1)⟩)⟩
private lemma numRec (a : ℕ → ℝ) (n : ℕ) : (frac a).nums (n+2) =
    (frac a).nums n + a (n+2)*(frac a).nums (n+1) := by
  change a (n+2)*(frac a).nums (n+1) + 1*(frac a).nums n = _; ring
private lemma denRec (a : ℕ → ℝ) (n : ℕ) : (frac a).dens (n+2) =
    (frac a).dens n + a (n+2)*(frac a).dens (n+1) := by
  change a (n+2)*(frac a).dens (n+1) + 1*(frac a).dens n = _; ring

private lemma criterion (a : ℕ → ℝ) (ha : ∀ n, 0 < a (n + 1)) :
    (∃ x, Tendsto (frac a).convs atTop (𝓝 x)) ↔ ¬ Summable a := by
  let P n := (frac a).nums (2*n); let Q n := (frac a).dens (2*n)
  let R n := (frac a).nums (2*n+1); let S n := (frac a).dens (2*n+1)
  let h n := a (2*n+2); let k n := a (2*n+3)
  have hpos n : 0<h n := ha _; have kpos n : 0<k n := ha _
  have ap : 0<a 1 := ha 0
  have p0 : P 0=a 0 := rfl; have q0 : Q 0=1 := rfl
  have r0 : R 0=a 1*a 0+1 := by change a 1*a 0+1*1=_; ring
  have s0 : S 0=a 1 := by change a 1*1+1*0=_; ring
  have pstep n : P (n+1)=P n+h n*R n := by simpa only [P,R,h,Nat.mul_succ] using numRec a (2*n)
  have qstep n : Q (n+1)=Q n+h n*S n := by simpa only [Q,S,h,Nat.mul_succ] using denRec a (2*n)
  have rstep n : R (n+1)=R n+k n*P (n+1) := by
    simpa only [R,P,k,Nat.mul_succ] using numRec a (2*n+1)
  have sstep n : S (n+1)=S n+k n*Q (n+1) := by
    simpa only [S,Q,k,Nat.mul_succ] using denRec a (2*n+1)
  have lo (n : ℕ) : 1 ≤ Q n ∧ a 1 ≤ S n := by
    induction n with
    | zero => simp [q0,s0]
    | succ n ih =>
      have u : 1 ≤ Q (n+1) := by
        rw [qstep]; linarith [mul_nonneg (hpos n).le (ap.le.trans ih.2),ih.1]
      exact ⟨u,by rw [sstep]; linarith [mul_nonneg (kpos n).le (zero_le_one.trans u),ih.2]⟩
  have qp n : 0<Q n := zero_lt_one.trans_le (lo n).1
  have sp n : 0<S n := ap.trans_le (lo n).2
  have det (n : ℕ) : R n*Q n-P n*S n=1 := by
    induction n with
    | zero => rw [p0,q0,r0,s0]; ring
    | succ n ih => rw [rstep,sstep,qstep,pstep]; linear_combination ih
  let L n := P n/Q n; let U n := R n/S n
  have gap n : U n-L n=1/(Q n*S n) := by
    dsimp [U,L]; field_simp [(qp n).ne',(sp n).ne']; linarith [det n]
  have le n : L n ≤ U n :=
    sub_nonneg.mp ((gap n).symm ▸ (one_div_nonneg.mpr (mul_nonneg (qp n).le (sp n).le)))
  have lm : Monotone L := monotone_nat_of_le_succ fun n ↦ by
    apply (div_le_div_iff₀ (qp n) (qp (n+1))).mpr; rw [pstep,qstep]
    have t := congrArg (fun z : ℝ ↦ h n*z) (det n)
    nlinarith only [t,(hpos n).le]
  have um : Antitone U := antitone_nat_of_succ_le fun n ↦ by
    apply (div_le_div_iff₀ (sp (n+1)) (sp n)).mpr; rw [rstep,sstep,pstep,qstep]
    have t := congrArg (fun z : ℝ ↦ k n*z) (det n); nlinarith only [t,(kpos n).le]
  have llim := tendsto_atTop_ciSup lm (show BddAbove (range L) from
    ⟨U 0,fun _ ⟨n,e⟩ ↦ e ▸ (le n).trans (um (Nat.zero_le n))⟩)
  have ulim := tendsto_atTop_ciInf um (show BddBelow (range U) from
    ⟨L 0,fun _ ⟨n,e⟩ ↦ e ▸ (lm (Nat.zero_le n)).trans (le n)⟩)
  let T (n : ℕ) := ∑ j ∈ range (2*n), a (j+2)
  have ts n : T (n+1)=T n+h n+k n := by simp [T,h,k,Nat.mul_succ,sum_range_succ]
  have monoSum : Monotone (fun n ↦ ∑ j ∈ range n, a (j+2)) := monotone_nat_of_le_succ fun n ↦ by
    rw [sum_range_succ]; exact le_add_of_nonneg_right (ha _).le
  have idx (d : ℕ) : Tendsto (fun n : ℕ ↦ 2*n+d) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b,fun n hn ↦ by omega⟩
  constructor
  · rintro ⟨x,hx⟩ sum
    have sm := (summable_nat_add_iff 2).mpr sum
    let B := (1+a 1)*Real.exp (∑' j, a (j+2))
    have bound (n : ℕ) : Q n+S n ≤ (1+a 1)*Real.exp (T n) := by
      induction n with
      | zero => simp [q0,s0,T]
      | succ n ih =>
        have m1 : Q (n+1)+S n ≤ (Q n+S n)*(1+h n) := by
          rw [qstep]; nlinarith only [mul_nonneg (qp n).le (hpos n).le]
        have m2 : Q (n+1)+S (n+1) ≤ (Q (n+1)+S n)*(1+k n) := by
          rw [sstep]; nlinarith only [mul_nonneg (sp n).le (kpos n).le]
        have m3 : Q (n+1)+S n ≤ (1+a 1)*Real.exp (T n)*Real.exp (h n) := by
          apply m1.trans; apply mul_le_mul ih (by linarith [Real.add_one_le_exp (h n)])
            (by linarith [hpos n]) (by positivity)
        rw [ts,Real.exp_add,Real.exp_add]; apply m2.trans
        calc _ ≤ ((1+a 1)*Real.exp (T n)*Real.exp (h n))*Real.exp (k n) :=
                  mul_le_mul m3 (by linarith [Real.add_one_le_exp (k n)])
                    (by linarith [kpos n]) (by positivity)
             _ = _ := by ring
    have cap n : Q n+S n ≤ B := (bound n).trans (by
      dsimp [B]; gcongr; exact sm.sum_le_tsum _ (fun j _ ↦ (ha (j+1)).le))
    have bp : 0<B := lt_of_lt_of_le (add_pos (qp 0) (sp 0)) (cap 0)
    have lower n : 1/(B*B) ≤ U n-L n := by
      rw [gap,one_div,one_div]; apply inv_anti₀ (mul_pos (qp n) (sp n))
      apply mul_le_mul _ _ (sp n).le bp.le <;> linarith [cap n,qp n,sp n]
    have tl : Tendsto L atTop (𝓝 x) := hx.comp (idx 0)
    have tu : Tendsto U atTop (𝓝 x) := hx.comp (idx 1)
    have impossible := le_of_tendsto_of_tendsto' tendsto_const_nhds (tu.sub tl) lower
    have positive : 0<1/(B*B) := by positivity
    linarith
  · intro ns
    have non : ¬ Summable (fun j ↦ a (j+2)) := fun H ↦ ns ((summable_nat_add_iff 2).mp H)
    let c := min 1 (a 1)
    have cp : 0<c := lt_min zero_lt_one ap
    have cq n : c ≤ Q n := (min_le_left ..).trans (lo n).1
    have cs n : c ≤ S n := (min_le_right ..).trans (lo n).2
    have grow (n : ℕ) : T n*c^2 ≤ Q n*S n := by
      induction n with
      | zero => simp [T,q0,s0,ap.le]
      | succ n ih =>
        rw [ts,sstep]; have E : Q (n+1)*S n = Q n*S n + h n*(S n)^2 := by rw [qstep]; ring
        have b1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cp.le (cs n) 2) (hpos n).le
        have b2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cp.le (cq (n+1)) 2) (kpos n).le
        nlinarith only [E,ih,b1,b2]
    have div := not_not.mp ((summable_iff_not_tendsto_nat_atTop_of_nonneg
      (fun n ↦ (ha (n+1)).le)).not.mp non)
    have tT : Tendsto T atTop atTop := div.comp (idx 0)
    have big : Tendsto (fun n ↦ Q n*S n) atTop atTop :=
      tendsto_atTop_mono grow (tT.atTop_mul_const (by positivity : 0<c^2))
    have small : Tendsto (fun n ↦ U n-L n) atTop (𝓝 0) := by
      simp_rw [gap,one_div]; exact tendsto_inv_atTop_zero.comp big
    have equal := tendsto_nhds_unique (ulim.sub llim) small
    rw [sub_eq_zero.mp equal] at ulim
    refine ⟨⨆ n, L n,Metric.tendsto_atTop.mpr (fun ε hε ↦ ?_)⟩
    obtain ⟨m,hm⟩ := Metric.tendsto_atTop.mp llim ε hε
    obtain ⟨k,hk⟩ := Metric.tendsto_atTop.mp ulim ε hε
    refine ⟨2*max m k,fun n hn ↦ ?_⟩; rcases Nat.even_or_odd n with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [← two_mul]; exact hm j (by omega)
    · exact hk j (by omega)

/-- **A positive real continued fraction converges exactly when the sum of its partial quotients
diverges.**
For real $a_0$ and strictly positive real $a_n$ for $n\ge1$, the convergents
$[a_0; a_1,\ldots,a_n]$ have a finite real limit if and only if $\sum a_n$ diverges.

Source: William Stein, *Elementary Number Theory: Primes, Congruences, and Secrets*,
Theorem 5.3.8, p. 105, <https://wstein.org/ent/ent.pdf>. Stein states the equivalence and
proves that a divergent sum gives convergence. For the converse he refers to
H. S. Wall, *Analytic Theory of Continued Fractions* (1948), Ch. II, Theorem 6.1,
pp. 28-29 (not read; unverified), whose bound of the continuants by $\prod(1+a_k)$ the proof
follows. -/
public theorem positive_real_continued_fraction_criterion (a : ℕ → ℝ) (ha : ∀ n, 0 < a (n + 1)) :
    let g : GenContFract ℝ := ⟨a 0,Stream'.Seq.ofStream (fun n ↦ ⟨1,a (n+1)⟩)⟩
    (∃ x, Tendsto g.convs atTop (𝓝 x)) ↔ ¬ Summable a := criterion a ha

end MathlibExt.NumberTheory
