/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set

private theorem advance (f g : ℕ → ℝ) (x : ℝ) (pos : 0 ≤ x) (start : f 0 = 0)
    (step : ∀ n, f (n + 1) = x * f n + g n) (good : ∀ n, 0 ≤ g n) :
    (∀ n,0≤f n) ∧ ∀ n,0<g n → 0<f (n+1) := by
  have z n : 0≤f n := by
    induction n with
    | zero => rw [start]
    | succ n ih => rw [step]; exact add_nonneg (mul_nonneg pos ih) (good n)
  exact ⟨z,fun n h => by rw [step]; exact add_pos_of_nonneg_of_pos (mul_nonneg pos (z n)) h⟩

private theorem fourRates (a b c d A B C D : ℝ) (ab : a < b) (bc : b < c)
    (cd : c < d) (pa : 0 < a) (pd : 0 < D) :
    let f := fun n : ℕ => A*a^n+B*b^n+C*c^n+D*d^n
    f 0=0 → f 1=0 → f 2=0 → ∀ n,0<f (n+3) := by
  intro f h0 h1 h2
  let g := fun n : ℕ => B*(b-a)*b^n+C*(c-a)*c^n+D*(d-a)*d^n
  let h := fun n : ℕ => C*(c-a)*(c-b)*c^n+D*(d-a)*(d-b)*d^n
  let w := fun n : ℕ => D*(d-a)*(d-b)*(d-c)*d^n
  have e n : f (n+1)=a*f n+g n := by dsimp only [f,g]; simp only [pow_succ]; ring
  have l n : g (n+1)=b*g n+h n := by dsimp only [g,h]; simp only [pow_succ]; ring
  have r n : h (n+1)=c*h n+w n := by dsimp only [h,w]; simp only [pow_succ]; ring
  have g0 : g 0=0 := by linarith only [e 0,h0,h1,show a*f 0=0 by rw [h0,mul_zero]]
  have g1 : g 1=0 := by linarith only [e 1,h2,show a*f 1=0 by rw [h1,mul_zero]]
  have c0 : h 0=0 := by linarith only [l 0,g1,show b*g 0=0 by rw [g0,mul_zero]]
  have wp n : 0<w n := by
    dsimp only [w]
    exact mul_pos (mul_pos (mul_pos (mul_pos pd (sub_pos.mpr ((ab.trans bc).trans cd)))
      (sub_pos.mpr (bc.trans cd))) (sub_pos.mpr cd)) (pow_pos (((pa.trans ab).trans bc).trans cd) _)
  have H := advance h w c ((pa.trans ab).trans bc).le c0 r (fun n => (wp n).le)
  have G := advance g h b (pa.trans ab).le g0 l H.1
  have F := advance f g a pa.le h0 e G.1
  intro n; exact F.2 (n+2) (G.2 (n+1) (H.2 n (wp n)))

/-- **Four interleaved retry rates reverse raw deadline risk without reversing capped means.**
Each service selects one of two persistent miss rates at the start of a job, then retries
independently at that rate until it succeeds. The four rates strictly interleave as
$0<a<b<c<d<1$: the first service uses $a,c$, the second $b,d$, with both regimes of
each having positive weight. Suppose the first-slot miss chance and the uncapped mean
number of attempts agree. Then the second service has a strictly smaller expected number
of attempts under every integer cap of at least three. It also misses less often at
deadline two, but more often at every sufficiently late deadline. In particular the latter
comparison holds as soon as $(c/d)^n$ is below the second service's weight on its slower
regime. Here $S$ denotes the still-waiting probability and $M$ the uncapped mean.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite trials at each fixed
regime. The uniform capped-time comparison and raw deadline reversal are proved here. -/
theorem calibrated_retry_deadline_reversal :
    let S := fun (a b w : ℝ) (n : ℕ) => w*a^n+(1-w)*b^n
    let M := fun a b w : ℝ => w/(1-a)+(1-w)/(1-b)
    ∀ a b c d u v : ℝ,0<a → a<b → b<c → c<d → d<1 → u∈Ioo (0:ℝ) 1 → v∈Ioo (0:ℝ) 1 →
      S a c u 1=S b d v 1 → M a c u=M b d v →
      (∀ n≥3,(∑ j∈range n,S b d v j)<∑ j∈range n,S a c u j) ∧ S b d v 2<S a c u 2 ∧
        (∀ n : ℕ,(c/d)^n<1-v → S a c u n<S b d v n) ∧
        ∃ N : ℕ,∀ n≥N,S a c u n<S b d v n := by
  intro S M a b c d u v pa ab bc cd ud pu pv one means
  have order : ∀ n≥3,(∑ j∈range n,S b d v j)<∑ j∈range n,S a c u j := by
    let f := fun n : ℕ => (-u/(1-a))*a^n+(v/(1-b))*b^n+(-(1-u)/(1-c))*c^n+((1-v)/(1-d))*d^n
    have den : 0<1-a ∧ 0<1-b ∧ 0<1-c ∧ 0<1-d := ⟨by linarith,by linarith,by linarith,by linarith⟩
    have next n : f (n+1)=f n+S a c u n-S b d v n := by
      dsimp only [f,S]; simp only [pow_succ]; field_simp [den.1.ne',den.2.1.ne',den.2.2.1.ne',
        den.2.2.2.ne']; ring
    have z : f 0=0 := by
      dsimp only [f,M] at means ⊢; simp only [pow_zero,mul_one,neg_div]; linarith only [means]
    have t : f 1=0 := by rw [next 0,z]; dsimp [S]; ring
    have w : f 2=0 := by rw [next 1,t,one]; ring
    have cum n : (∑ j∈range n,S a c u j)-(∑ j∈range n,S b d v j)=f n := by
      induction n with
      | zero => simp [z]
      | succ n ih => rw [sum_range_succ,sum_range_succ,next]; linarith only [ih]
    intro n hn; obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
    have pos := fourRates a b c d _ _ _ _ ab bc cd pa (div_pos (sub_pos.mpr pv.2) den.2.2.2) z t w i
    change 0<f (i+3) at pos; rw [Nat.add_comm] at pos; linarith only [cum (3+i),pos]
  have pc := (pa.trans ab).trans bc; have pd := pc.trans cd
  have compare n (small : (c/d)^n<1-v) : S a c u n<S b d v n := by
    rw [div_pow,div_lt_iff₀ (pow_pos pd _)] at small
    have cc := pow_le_pow_left₀ pa.le (ab.trans bc).le n
    dsimp only [S]; nlinarith only [small,mul_nonneg pu.1.le (sub_nonneg.mpr cc),
      mul_nonneg pv.1.le (pow_nonneg (pa.trans ab).le n)]
  have early := order 3 (by decide); simp only [sum_range_succ,sum_range_zero,zero_add] at early
  have f0 : S a c u 0=S b d v 0 := by dsimp only [S]; simp
  refine ⟨order,by linarith only [early,one,f0],compare,?_⟩
  have conv := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg pc.le pd.le) ((div_lt_one pd).mpr cd)
  have ev := (Filter.Tendsto.eventually_lt_const (show 0<1-v by linarith [pv.2]) conv)
  obtain ⟨N,h⟩ := Filter.eventually_atTop.mp ev
  exact ⟨N,fun n hn => compare n (h n hn)⟩

end MathlibExt.Probability
