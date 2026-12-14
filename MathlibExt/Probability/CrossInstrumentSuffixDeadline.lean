/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# A finite deadline for cross-instrument conditional forecasts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan studies successive powers of one regular
walk. The product-state bound for repeated observations in different instruments is local.
-/

@[expose] public section

namespace MathlibExt.Probability.CrossInstrumentSuffixDeadline
open Finset Module

/-- **Unnormalized future-score numerator from a word of reported symbols.**
Each observed symbol selects its hidden transition weights. Multiply a terminal score
backwards through the symbols, supplied newest first. The all-ones terminal score gives
the likelihood of the same word from each starting state, for labelled substochastic
transition weights. A normalized score at an impossible word is left unspecified.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan uses transition matrices for successive
random-walk steps. This labelled word readout is defined here. -/
def readout {A I : Type*} [Fintype I] (K : A → I → I → ℝ) (f : I → ℝ) : List A → I → ℝ
  | [] => f
  | a::w => readout K (fun i ↦ ∑ j,K a i j*f j) w

private def tower {A V : Type*} [AddCommGroup V] [Module ℝ V] (L : A → V →ₗ[ℝ] V) :
    ℕ → Submodule ℝ V
  | 0 => ⊥
  | n+1 => ⨅ a,(tower L n).comap (L a)

private theorem cutoff {A V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (L : A → V →ₗ[ℝ] V) (m : ℕ) : tower L m≤tower L (finrank ℝ V) := by
  let U := tower L
  have inc (k) : U k≤U (k+1) := by
    induction k with
    | zero => exact bot_le
    | succ k ih => exact iInf_mono (fun _ ↦ Submodule.comap_mono ih)
  have mono : Monotone U := monotone_nat_of_le_succ inc
  let N := finrank ℝ V
  by_cases stall : ∃ k<N,U k=U (k+1)
  · obtain ⟨k,lt,eq⟩ := stall
    have same (j) : U (k+j)=U k := by
      induction j with
      | zero => rfl
      | succ j ih =>
        change (⨅ a,(U (k+j)).comap (L a))=U k; rw [ih]; exact eq.symm
    by_cases low : m≤k
    · exact mono (low.trans lt.le)
    · obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (by omega : k≤m)
      change U m≤U N; rw [e,same]; exact mono lt.le
  · have rank (j) (hj : j≤N) : j≤finrank ℝ (U j) := by
      induction j with
      | zero => omega
      | succ j ih =>
        have hlt := lt_of_le_of_ne (inc j) (fun eq ↦ stall ⟨j,by omega,eq⟩)
        have l := Submodule.finrank_lt_finrank_of_lt hlt; have := ih (by omega); omega
    have full : U N = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm (U N).finrank_le (rank N le_rfl))
    change U m≤U N; rw [full]; exact le_top

private def pairMap {A I T : Type*} [Fintype I] [Fintype T]
    (K : A → I → I → ℝ) (H : A → T → T → ℝ) (a : A) :
    (I × T → ℝ) →ₗ[ℝ] (I × T → ℝ) where
  toFun F s := ∑ i,∑ t,K a s.1 i*H a s.2 t*F (i,t)
  map_add' x y := by funext s; simp [mul_add,sum_add_distrib]
  map_smul' c x := by funext s; simp [mul_comm c,sum_mul,mul_assoc]

private def cross {I T : Type*} (f g : I → ℝ) (b c : T → ℝ) (s : I × T) := f s.1*c s.2-g s.1*b s.2

private def act {A S : Type*} [Fintype S] (P : A → S → S → ℝ) (a : A) (v : S → ℝ) (i : S) :=
  ∑ j, P a i j * v j

private theorem meaning {A I T : Type*} [Fintype I] [Fintype T]
    (K : A → I → I → ℝ) (H : A → T → T → ℝ) (n : ℕ) (f g : I → ℝ) (b c : T → ℝ) :
    cross f g b c ∈ tower (pairMap K H) n ↔ ∀ w : List A,w.length=n → ∀ i t,
      readout K f w i*readout H c w t=readout K g w i*readout H b w t := by
  have eq (a f g b c) : pairMap K H a (cross f g b c) =
      cross (act K a f) (act K a g) (act H a b) (act H a c) := by
    funext s; dsimp [pairMap,cross,act]; simp_rw [sum_mul,mul_sum,←sum_sub_distrib];
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro t _; ring
  induction n generalizing f g b c with
  | zero =>
    change cross f g b c=0 ↔ _; constructor
    · intro h w len i t; have e : w=[] := List.length_eq_zero_iff.mp len; subst w
      exact sub_eq_zero.mp (congrFun h (i,t))
    · intro h; funext s; exact sub_eq_zero.mpr (h [] rfl s.1 s.2)
  | succ n ih =>
    change cross f g b c ∈ ⨅ a,(tower (pairMap K H) n).comap (pairMap K H a) ↔ _
    rw [Submodule.mem_iInf]; simp only [Submodule.mem_comap,eq,ih]; constructor
    · intro h w len; cases w with
      | nil => simp at len
      | cons a w => exact h a w (by simpa using len)
    · intro h a w len; exact h (a::w) (by simp [len])

/-- **A product-state deadline tests eventual agreement of two conditional word forecasts.**
Compare two instruments with finite hidden state sets, the same observation alphabet,
possibly different labelled transition arrays and their own real terminal payoffs.
A horizon passes when, for *every* observed word of precisely that length and every
pair of starting states, the payoff numerators agree after cross-multiplication by
the two word likelihoods. For nonnegative probabilistic instruments this compares
conditional expectations wherever both words are possible and imposes no condition
on an impossible word. If any common horizon passes, then the product of the hidden
state counts passes. Equivalently, failure at that one length rules out every finite
agreement horizon. Neither stationarity nor equality of the two likelihoods is needed;
the algebraic cross-product test also holds for signed arrays and infinite alphabets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan derives a bound at successive powers of a
regular random-walk matrix. The finite deadline for comparing two word-conditioned instruments is
local. -/
theorem deadline {A I T : Type*} [Fintype I] [Fintype T] (K : A → I → I → ℝ)
    (H : A → T → T → ℝ) (f : I → ℝ) (b : T → ℝ) :
    let pass := fun n ↦ ∀ w : List A,w.length=n → ∀ i t,
      readout K f w i*readout H (fun _ ↦ 1) w t=readout K (fun _ ↦ 1) w i*readout H b w t
    (∃ n,pass n) → pass (Fintype.card I*Fintype.card T) := by
  rintro pass ⟨n,h⟩
  apply (meaning K H _ f (fun _ ↦ 1) b (fun _ ↦ 1)).mp
  have mem := (meaning K H n f (fun _ ↦ 1) b (fun _ ↦ 1)).mpr h
  simpa [Module.finrank_pi,Fintype.card_prod] using cutoff (pairMap K H) n mem

end MathlibExt.Probability.CrossInstrumentSuffixDeadline
