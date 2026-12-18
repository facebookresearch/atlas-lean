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

-- The collision probability `1 - A / N` of the main theorem is bounded on both sides at the
-- birthday scale by `Cslib.Crypto.Birthday.collisionProb_le` and
-- `Cslib.Crypto.Birthday.one_sub_exp_le_collisionProb` (CSLibExt/Crypto/Hash/Birthday.lean),
-- which `Cslib.Crypto.Birthday.collisionProb_eq` identifies with this quantity.

open Finset Real

/-- **Collision probabilities determine the divergence cost of sampling without replacement.**
Draw $k\le n$ ordered labels from $n>0$ possibilities. Write $P$ for uniform sampling without
replacement and $Q$ for independent uniform draws. With $u=n(n-1)\cdots(n-k+1)/n^k$,
$\operatorname{TV}(P,Q)=1-u$ and $D(P\Vert Q)=-\log u$ in nats. Here TV is half the sum of the
absolute mass discrepancies, and the empty draw $k=0$ is allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.50(a), p. 186, for the two identities when $1\le k\le n$.
The case $k=0$ and the natural-log units are added here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem sampling_collision_distance (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    let A : ℝ := n.descFactorial k
    let N : ℝ := (n : ℝ) ^ k
    let P := fun x : Fin k → Fin n => if Function.Injective x then 1 / A else 0
    let Q := 1 / N
    (∑ x, |P x - Q|) / 2 = 1 - A / N ∧ (∑ x, P x * log (P x / Q)) = -log (A / N) := by
  classical
  intro A N P Q
  let U : Finset (Fin k → Fin n) := univ.filter Function.Injective
  have cardU : U.card=n.descFactorial k := by
    calc U.card = Fintype.card {x : Fin k → Fin n // Function.Injective x} :=
      (Fintype.card_subtype _).symm
         _ = Fintype.card (Fin k ↪ Fin n) :=
           Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _)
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
  refine ⟨?_,?_⟩
  · simp_rw [tv,count]; field_simp; ring
  · simp_rw [kl,count]; field_simp; ring

end InformationTheory
