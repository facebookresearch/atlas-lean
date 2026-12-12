/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

/-- **Collision probabilities determine the divergence cost of sampling without replacement.**
Draw $k\le n$ ordered labels from $n>0$ possibilities. Write $P$ for uniform sampling without
replacement and $Q$ for independent uniform draws. With $u=n(n-1)\cdots(n-k+1)/n^k$,
$\operatorname{TV}(P,Q)=1-u$ and $D(P\Vert Q)=-\log u$ in nats. Moreover the collision
probability $1-u$ lies between $1-\exp(-k(k-1)/(2n))$ and $k(k-1)/(2n)$. Here TV is half
the sum of the absolute mass discrepancies, and the empty draw is allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.50(a–b), p. 186. The exercise asks for exact TV and KL
for the first $1\le k\le n$ uniform draws with and without replacement, and for their asymptotic
birthday threshold. The finite exponential and quadratic bounds, the empty draw and the
natural-log formulation are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem sampling_collision_distance (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    let A : ℝ := n.descFactorial k
    let N : ℝ := (n : ℝ) ^ k
    let P := fun x : Fin k → Fin n => if Function.Injective x then 1 / A else 0
    let Q := 1 / N
    let b := (k : ℝ) * ((k : ℝ) - 1) / (2 * n)
    (∑ x, |P x - Q|) / 2 = 1 - A / N ∧ (∑ x, P x * log (P x / Q)) = -log (A / N) ∧
      1 - exp (-b) ≤ 1 - A / N ∧ 1 - A / N ≤ b := by
  classical
  intro A N P Q b
  let U : Finset (Fin k → Fin n) := univ.filter Function.Injective
  have cardU : U.card=n.descFactorial k := by
    let e : {x : Fin k → Fin n // Function.Injective x} ≃ (Fin k ↪ Fin n) :=
      ⟨fun x => ⟨x.val,x.property⟩,fun x => ⟨x,x.injective⟩,fun _ => rfl,fun _ => rfl⟩
    calc U.card = Fintype.card {x : Fin k → Fin n // Function.Injective x} :=
      (Fintype.card_subtype _).symm
         _ = Fintype.card (Fin k ↪ Fin n) := Fintype.card_congr e
         _ = _ := by simp
  have cardAll : (univ : Finset (Fin k → Fin n)).card=n^k := by simp
  have nn : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have a0 : 0<A := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hk)
  have n0 : 0<N := pow_pos nn k
  have an : A ≤ N := by dsimp [A,N]; exact_mod_cast Nat.descFactorial_le_pow n k
  have count (u v : ℝ) : (∑ x : Fin k → Fin n, if Function.Injective x then u else v) =
      A*u+(N-A)*v := by
    rw [sum_ite]; simp only [sum_const,nsmul_eq_mul]; change (U.card:ℝ)*u+_=_
    have comp : (univ.filter fun x : Fin k → Fin n => ¬Function.Injective x)=Uᶜ := by ext; simp [U]
    rw [comp, card_compl, Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,cardU,
      Nat.cast_sub (Nat.descFactorial_le_pow n k)]; simp [A,N]
  have tv x : |P x-Q|=(if Function.Injective x then 1/A-1/N else 1/N) := by
    by_cases hx : Function.Injective x
    · simp only [P,Q,hx,↓reduceIte,abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le a0 an))]
    · simp [P,Q,hx,abs_of_pos n0]
  have kl x : P x*log (P x/Q)=(if Function.Injective x then (1/A)*(-log (A/N)) else 0) := by
    by_cases hx : Function.Injective x
    · simp only [P,Q,hx,↓reduceIte,one_div,← log_inv,inv_div, inv_div_inv]
    · simp [P,hx]
  let rate := fun (j : ℕ) => (n.descFactorial j : ℝ)/(n:ℝ)^j
  let g := fun (j : ℕ) => (j:ℝ)*((j:ℝ)-1)/(2*n)
  have bounds : ∀ j ≤ n, 1-g j ≤ rate j ∧ rate j ≤ exp (-g j) := by
    intro j; induction j with
    | zero => intro _; norm_num [rate,g]
    | succ j ih =>
      intro h; have hle : j ≤ n := by omega
      obtain ⟨lo,hi⟩ := ih hle
      let t := (j:ℝ)/n
      have t0 : 0≤t := div_nonneg (Nat.cast_nonneg _) nn.le
      have t1 : t≤1 := (div_le_one nn).mpr (by exact_mod_cast hle)
      have gn : 0≤g j := by
        cases j with
        | zero => norm_num [g]
        | succ j => simp only [g,Nat.cast_succ,add_sub_cancel_right]; positivity
      have step : rate (j+1)=(1-t)*rate j := by
        dsimp only [rate,t]
        rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hle,pow_succ]
        field_simp
      have inc : g (j+1)=g j+t := by dsimp [g,t]; push_cast; field_simp; ring
      rw [inc,step,neg_add_rev,exp_add]
      exact ⟨by nlinarith [mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr t1),mul_nonneg t0 gn],
        mul_le_mul (one_sub_le_exp_neg t) hi (by dsimp [rate]; positivity) (exp_pos _).le⟩
  obtain ⟨lo,hi⟩ := bounds k hk
  change 1-b ≤ A/N at lo; change A/N ≤ exp (-b) at hi
  refine ⟨?_,?_,by linarith,by linarith⟩
  · simp_rw [tv,count]; field_simp; ring
  · simp_rw [kl,count]; field_simp; ring

end InformationTheory
