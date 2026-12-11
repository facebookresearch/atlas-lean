/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.TakeDrop
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

private def received (msg : List Bool) : List Bool → List Bool
  | [] => []
  | visible :: rest => if visible then msg.take 1 ++ received (msg.drop 1) rest
    else received msg rest

private lemma received_eq (msg mask : List Bool) :
    received msg mask = msg.take (mask.count true) := by
  induction mask generalizing msg with
  | nil => simp [received]
  | cons b tail ih => cases b <;> cases msg <;> simp [received,ih]

open Real Finset Filter
open scoped Topology

private lemma expTilt (d R : ℝ) (hr : R < 1 - d) :
    ∃ u : ℝ, 0 < u ∧ exp (u*R)*(d+(1-d)*exp (-u)) < 1 := by
  let F := fun u : ℝ => exp (u*R)*(d+(1-d)*exp (-u))
  have D : HasDerivAt F (R-(1-d)) 0 := by
    have h := (((hasDerivAt_id (0:ℝ)).mul_const R).exp).mul
      (((((hasDerivAt_id (0:ℝ)).neg).exp).const_mul (1-d)).const_add d)
    convert h using 1
    · funext u; dsimp [F]
    · simp; ring
  have e := D.tendsto_slope_zero_right.eventually_lt_const (show R-(1-d)<0 by linarith)
  have both := e.and (self_mem_nhdsWithin : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Set.Ioi 0)
  obtain ⟨u,lt,pos⟩ := both.exists
  have s : (F u-F 0)/u < 0 := by simpa [div_eq_inv_mul] using lt
  have v := (div_lt_iff₀ pos).mp s
  refine ⟨u,pos,?_⟩; have z : F 0=1 := by simp [F]
  change F u<1; linarith

/-- **Feedback retransmission on an erasure channel has a binomial failure tail.**
In $n$ uses, transmit the next bit of a finite message, retaining it after an erasure and
advancing only when feedback confirms receipt. If $j$ uses were visible, the collected bits
are exactly the first $j$ message bits, or the whole message if it was shorter. For a message
of length $k$, declaring failure when a bit is missing has exact probability
$\Pr[\operatorname{Bin}(n,1-d)<k]$ for iid erasures of probability $0\le d\le1$. For every
$u\ge0$ it is at most $e^{uk}[d+(1-d)e^{-u}]^n$. At each rate $R<1-d$ this gives a bound $c^n$
with $0<c<1$ whenever $k\le nR$, uniformly in the message.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, Exercise IV.37, p. 471, asks for a feedback code attaining BEC
capacity and its subcapacity error exponent. The explicit finite retransmission rule, exact
failure probability and exponential-moment bound are proved here, not exponent optimality.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem erasure_repeat_feedback (n : ℕ) (msg : List Bool) (d : ℝ) (hd : d ∈ Set.Icc 0 1) :
    let mask := fun s : Finset (Fin n) => List.ofFn (fun i => decide (i ∈ s))
    let decode : List Bool → List Bool → List Bool := fun msg v =>
      List.rec (motive := fun _ : List Bool => List Bool → List Bool) (fun _ => [])
        (fun seen _ f m => if seen then m.take 1 ++ f (m.drop 1) else f m) v msg
    let p := fun j : ℕ => (1 - d) ^ j * d ^ (n - j)
    let fail := ∑ s : Finset (Fin n), if decode msg (mask s) = msg then 0 else p s.card
    (∀ s, decode msg (mask s) = msg.take s.card) ∧
      fail = (∑ j ∈ range (n + 1), if j < msg.length then (n.choose j : ℝ) * p j else 0) ∧
      (∀ u : ℝ, 0 ≤ u → fail ≤ exp (u * msg.length) * (d + (1 - d) * exp (-u)) ^ n) ∧
      ∀ R : ℝ, R < 1 - d → ∃ c ∈ Set.Ioo (0 : ℝ) 1, (msg.length : ℝ) ≤ n * R → fail ≤ c ^ n := by
  classical
  intro mask decode p fail
  have same v m : decode m v=received m v := by induction v generalizing m with
    | nil => rfl
    | cons b v ih => cases b <;> simp [decode,received,← ih]
  have count (s : Finset (Fin n)) : (mask s).count true=s.card := by
    dsimp [mask]; rw [List.count_ofFn]; simp
  have take s : decode msg (mask s)=msg.take s.card := by rw [same,received_eq,count]
  have iff s : decode msg (mask s)=msg ↔ msg.length≤s.card := by rw [take,List.take_eq_self_iff]
  let tail := fun j : ℕ => if j<msg.length then p j else 0
  have eq : fail=∑ j ∈ range (n+1),(n.choose j:ℝ)*tail j := by
    have h := sum_powerset (univ : Finset (Fin n)) (fun s => tail s.card)
    simp only [powerset_univ,card_univ,Fintype.card_fin] at h
    have row s : (if decode msg (mask s)=msg then 0 else p s.card)=tail s.card := by
      by_cases lt : s.card < msg.length
      · simp [tail,lt,not_le.mpr lt,iff s]
      · simp [tail,lt,le_of_not_gt lt,iff s]
    dsimp only [fail]; simp_rw [row]; rw [h]; apply sum_congr rfl; intro j _
    rw [sum_powersetCard j univ tail]; simp [nsmul_eq_mul]
  have mgf (u : ℝ) (hu : 0 ≤ u) : fail ≤ exp (u * msg.length) * (d + (1 - d) * exp (-u)) ^ n := by
    rw [eq,add_comm d,add_pow,mul_sum]; apply sum_le_sum; intro j _
    have pp : 0≤p j := mul_nonneg (pow_nonneg (sub_nonneg.mpr hd.2) _) (pow_nonneg hd.1 _)
    have e : exp (u*msg.length)*(((1-d)*exp (-u))^j*d^(n-j)*(n.choose j:ℝ))=
        (n.choose j:ℝ)*p j*exp (u*((msg.length:ℝ)-j)) := by
      dsimp only [p]; rw [mul_pow,← exp_nat_mul]
      rw [show u*((msg.length:ℝ)-j)=u*msg.length+j*(-u) by ring,exp_add]; ring
    rw [e]; dsimp only [tail]; split <;> rename_i h
    · apply le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) pp); apply one_le_exp
      exact mul_nonneg hu (sub_nonneg.mpr (Nat.cast_le.mpr h.le))
    · simp only [mul_zero]; positivity
  refine ⟨take,?_,mgf,?_⟩
  · rw [eq]; apply sum_congr rfl; intro j _; dsimp [tail]; split <;> simp_all
  · intro R hR; obtain ⟨u,hu,ub⟩ := expTilt d R hR
    have pos : 0<d+(1-d)*exp (-u) := by
      rcases hd.1.eq_or_lt with h|h
      · simpa [← h] using exp_pos (-u)
      · exact add_pos_of_pos_of_nonneg h (mul_nonneg (sub_nonneg.mpr hd.2) (exp_pos _).le)
    refine ⟨_,⟨mul_pos (exp_pos _) pos,ub⟩,?_⟩; intro h
    apply (mgf _ hu.le).trans; rw [mul_pow,← exp_nat_mul]; apply mul_le_mul_of_nonneg_right
    · apply exp_le_exp.mpr; nlinarith [mul_le_mul_of_nonneg_left h hu.le]
    · exact pow_nonneg pos.le _

end InformationTheory
