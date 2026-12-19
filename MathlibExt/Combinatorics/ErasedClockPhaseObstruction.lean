/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Clock parity hidden by a missing read

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan discusses ordered visits on a graph walk. The overlap and
erasure comparison on one deterministic tape is local.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.ErasedClockPhaseObstruction

open Finset

private def sgn (b : Bool) : ℤ := if b then -1 else 1
private def tag {n : ℕ} (v : Fin n → Bool) := ∏ i,sgn (v i)

/-- **A contiguous binary observation at a clock position.**
For a bit tape on the nonnegative integers, return the next $k$ bits starting at the
specified tick. The observations are ordered. An arbitrary starting position can be
chosen, so periodic tapes are included without specifying their period.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan studies ordered observations on walks. The finite window of a
deterministic tape is defined here. -/
def window (x : ℕ → Bool) (k i : ℕ) (j : Fin k) := x (i+j.val)

private theorem parity_form {n : ℕ} (D : (Fin n → Bool) → ℤ)
    (edge : ∀ v i, D (Function.update v i (!(v i))) = -D v) :
    ∀ v, D v = D (fun _ ↦ false) * tag v := by
  classical
  intro v
  let path := fun k : ℕ ↦ fun i : Fin n ↦ if i.val < k then v i else false
  have walk (k : ℕ) (hk : k ≤ n) : D (path k) = D (fun _ ↦ false) * tag (path k) := by
    induction k with
    | zero => simp [path,tag,sgn]
    | succ k ih =>
      let j : Fin n := ⟨k,by omega⟩
      have last := ih (by omega)
      have step : path (k+1) = Function.update (path k) j (v j) := by
        funext i; by_cases e : i=j
        · subst i; simp [path,j]
        · have diff : i.val ≠ k := fun h ↦ e (Fin.ext h)
          rw [Function.update_of_ne e]; dsimp [path]
          by_cases h : i.val < k
          · rw [ite_eq_left h, ite_eq_left (by omega)]
          · rw [ite_eq_right h, ite_eq_right (by omega)]
      have z : path k j = false := by simp [path,j]
      cases e : v j with
      | false =>
        have es : v j = path k j := e.trans z.symm
        rw [step,es,Function.update_eq_self]; exact last
      | true =>
        have h : D (path (k+1)) = -D (path k) := by
          rw [step,e,show true = !(path k j) by rw [z]; decide,edge]
        have eq : tag (path (k+1)) = -tag (path k) := by
          unfold tag; rw [← Finset.prod_erase_mul univ _ (mem_univ j),
            ← Finset.prod_erase_mul univ (fun i ↦ sgn (path k i)) (mem_univ j),step]
          have keep : (∏ i ∈ univ.erase j,sgn (Function.update (path k) j (v j) i)) =
              ∏ i ∈ univ.erase j,sgn (path k i) := by
            apply prod_congr rfl; intro i hi; rw [Function.update_of_ne (mem_erase.mp hi).1]
          rw [keep,Function.update_self,e,z]; simp [sgn]
        rw [h,eq,last]; ring
  have endp : path n = v := by funext i; simp [path,i.isLt]
  simpa only [endp] using walk n le_rfl

/-- **No single bit tape can reveal the clock phase only through all its consecutive reads.**
Use $k≥3$ successive bits. Give every $k$-word its signed multiplicity: even-phase mass
minus odd-phase mass, allowing unnormalized integer counts. Suppose erasing any one
coordinate makes the two histograms equal, so the two completions have opposite signed
multiplicities. Suppose every word with nonzero signed multiplicity occurs on the tape.
Then the signed multiplicities of the observed windows cannot be strictly positive at
every even tick and strictly negative at every odd tick. In particular, no uniformly
started single even cycle has perfect phase recovery together with complete blindness
under each one-read erasure.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan uses ordered reads along walks. The incompatibility between
clock overlap and erasure blindness is proved here. -/
theorem obstruction (k : ℕ) (hk : 3 ≤ k) (x : ℕ → Bool) (D : (Fin k → Bool) → ℤ)
    (erase : ∀ v i, D (Function.update v i (!(v i))) + D v = 0)
    (covered : ∀ v, D v ≠ 0 → ∃ t : ℕ, window x k t = v) :
    ¬ ∀ t : ℕ, if t%2 = 0 then 0 < D (window x k t) else D (window x k t) < 0 := by
  classical
  intro signed
  have form := parity_form D (fun v i ↦ by linarith only [erase v i])
  have nonzero : D (fun _ ↦ false) ≠ 0 := by
    have q := signed 0; simp only [Nat.zero_mod,ite_true] at q
    intro z; rw [form,z,zero_mul] at q; omega
  have surj (v : Fin k → Bool) : ∃ i, window x k i = v := by
    apply covered; rw [form]; apply mul_ne_zero nonzero
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ by cases v i <;> simp [sgn])
  have alt (i : ℕ) : x (i+k) = !(x i) := by
    by_contra bad
    have same : x (i+k)=x i := by
      cases a : x i <;> cases b : x (i+k) <;>
        simp only [a,b,Bool.not_false,Bool.not_true] at bad <;> trivial
    have tags : tag (window x k i) = tag (window x k (i+1)) := by
      cases k with
      | zero => simp [tag]
      | succ n =>
        unfold tag
        rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc (fun j ↦ sgn (window x (n+1) (i+1) j))]
        dsimp [window] at *; rw [show i+1+n=i+(n+1) by omega,same]; rw [mul_comm]
        congr 1; apply prod_congr rfl; intro j _; congr 2; omega
    have eq : D (window x k i) = D (window x k (i+1)) := by rw [form,form (window x k (i+1)),tags]
    have l := signed i; have r := signed (i+1)
    by_cases ev : i%2=0
    · rw [ite_eq_left ev] at l; rw [ite_eq_right (by omega)] at r; omega
    · rw [ite_eq_right ev] at l; rw [ite_eq_left (by omega)] at r; omega
  have period (i) : x (i+2*k)=x i := by
    rw [show i+2*k=i+k+k by omega,alt,alt,Bool.not_not]
  have winperiod (i q : ℕ) : window x k (i+q*(2*k)) = window x k i := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [← ih]; funext j; dsimp [window]
      have e : i+q.succ*(2*k)+j.val = (i+q*(2*k)+j.val)+(2*k) := by
        rw [Nat.succ_mul]; omega
      rw [e,period]
  have onto : Function.Surjective (fun i : Fin (2*k) ↦ window x k i.val) := by
    intro v; obtain ⟨i,iv⟩ := surj v
    refine ⟨⟨i%(2*k),Nat.mod_lt _ (by omega)⟩,?_⟩
    calc
      _ = window x k ((i%(2*k))+(i/(2*k))*(2*k)) := (winperiod _ _).symm
      _ = _ := by rw [Nat.mul_comm (i/(2*k)),Nat.mod_add_div]; exact iv
  have card := Fintype.card_le_of_surjective _ onto
  simp only [Fintype.card_pi_const,Fintype.card_bool,Fintype.card_fin] at card
  have grow (n : ℕ) : 2*(n+3) < 2^(n+3) := by
    induction n with
    | zero => decide
    | succ n ih => rw [show n.succ+3=(n+3)+1 by omega,pow_succ]; omega
  have h := grow (k-3); rw [show k-3+3=k by omega] at h; omega

end MathlibExt.Combinatorics.ErasedClockPhaseObstruction
