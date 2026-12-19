/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Count
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Isolated equilibrium fees for a priority pass preserving the original queue -/

@[expose] public section
namespace MathlibExt.GameTheory.PriorityPassFeeGrid

/-- **Best-response test for a queue in its initial order.** A true entry buys priority;
service is first all buyers, then all nonbuyers, maintaining arrival order in each class.
One place of waiting costs one unit. With $a$ earlier nonbuyers, changing from ordinary
to priority saves exactly $a$ plus the number of later buyers in positions. Thus an
upgrader requires the fee to be no larger than that saving; a nonbuyer requires the
reverse. The accumulator counts only earlier nonbuyers, not customers already served.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
actions. The ordered upgrade market and its deviation test are defined here. -/
def stable (fee : ℝ) (a : ℕ) : List Bool → Prop
  | [] => True
  | true::t => fee≤(a : ℝ) + t.count true ∧ stable fee a t
  | false::t => (a : ℝ) + t.count true≤fee ∧ stable fee (a + 1) t

/-- **Integer fees can support opposite buying patterns where neighboring fees support none.**
With $2k+1$ customers and $k>0$, fee $k$ admits both alternating profiles: either the
first customer buys and $k+1$ buy, or the first abstains and $k$ buy. At every noninteger
fee strictly between zero and $2k$, no pure equilibrium exists. More generally, at any
noninteger fee every stable profile must be constant. Hence a change of fee as small as
desired can eliminate, rather than merely perturb, the two deterministic priority queues.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns pure
incentives. The pass-fee obstruction and contrasting purchase patterns are proved here. -/
theorem grid (k : ℕ) :
    let alt : ℕ → Bool → List Bool := fun j b => (List.replicate j [b,!b]).flatten++[b]
    (∀ b, (alt k b).length=2 * k + 1 ∧ (alt k b).count true=k + (if b then 1 else 0) ∧
      stable k 0 (alt k b)) ∧
      (∀ f : ℝ, (∀ d : ℕ, f≠d) → ∀ t, stable f 0 t →
        t=List.replicate t.length true ∨ t=List.replicate t.length false) ∧
      ∀ f : ℝ, 0<f → f<2 * k → (∀ d : ℕ, f≠d) → ¬∃ t, t.length=2 * k + 1 ∧ stable f 0 t := by
  intro alt
  have step j b : alt (j + 1) b=b::(!b)::alt j b := by simp [alt, List.replicate_succ]
  have sizes j b : (alt j b).length=2 * j + 1 ∧ (alt j b).count true=j + (if b then 1 else 0) := by
    induction j with
    | zero => cases b <;> simp [alt]
    | succ j ih => rw [step]; cases b <;> simp_all <;> omega
  have yes j a b : stable (a + j : ℕ) a (alt j b) := by
    induction j generalizing a with
    | zero => cases b <;> simp [alt, stable]
    | succ j ih =>
      rw [step]; have rest :=  ih (a + 1); have eq : a + j.succ=a + 1 + j := by omega
      cases b <;> simp [stable, (sizes j _).2, eq, add_assoc] at rest ⊢ <;> grind
  have mono (f : ℝ) (off : ∀ d : ℕ, f≠d) (t : List Bool) (a : ℕ) (st : stable f a t) :
      t=List.replicate t.length true ∨ t=List.replicate t.length false := by
    have agree (b c : Bool) (u : List Bool) (v : ℕ) (h : stable f v (b::c::u)) : b=c := by
      cases b <;> cases c <;> try rfl
      · have ne := off (v + 1 + u.count true); push_cast at ne
        simp [stable] at h; grind
      · have ne := off (v + u.count true); push_cast at ne
        simp [stable] at h; grind
    induction t generalizing a with
    | nil => simp
    | cons b tail ih =>
      cases tail with
      | nil => cases b <;> simp
      | cons c u =>
        have bc := agree b c u a st; subst c
        have join (v : Bool) (q : b::u=List.replicate (b::u).length v) :
            b::b::u=List.replicate (b::b::u).length v := by
          have bv : b=v := by simpa [List.replicate_succ] using congrArg List.head? q
          simp only [List.length_cons, List.replicate_succ] at q ⊢
          rw [bv] at q ⊢; exact congrArg _ q
        cases b <;> exact (ih _ st.2).imp (join true) (join false)
  have tailT (f : ℝ) j a (h : stable f a (List.replicate (j + 1) true)) : f≤a := by
    induction j with
    | zero => simpa [List.replicate_succ, stable] using h
    | succ j ih => exact ih h.2
  have tailF (f : ℝ) j a (h : stable f a (List.replicate (j + 1) false)) : (a + j : ℕ)≤f := by
    induction j generalizing a with
    | zero => simpa [List.replicate_succ, stable] using h
    | succ j ih => have z := ih (a + 1) h.2; push_cast at z ⊢; linarith
  refine ⟨fun b => ⟨(sizes _ _).1, (sizes _ _).2, by simpa using yes k 0 b⟩,
    fun f off t st => mono f off t 0 st, ?_⟩
  intro f pos lo off; rintro ⟨t, len, st⟩; rcases mono f off t 0 st with eq|eq
  · rw [len] at eq; rw [eq] at st; have z := tailT _ _ _ st; norm_num at z; linarith
  · rw [len] at eq; rw [eq] at st; have z := tailF _ _ _ st; push_cast at z; linarith

end MathlibExt.GameTheory.PriorityPassFeeGrid
