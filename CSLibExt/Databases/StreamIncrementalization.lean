/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Abel

/-!
# Incremental view maintenance as stream calculus

Streams over an abelian group `A` are functions `ℕ → A`. The delay `z⁻¹` shifts a stream by one
step, integration `I` takes running sums and differentiation `D` takes successive differences.
Since `I s = s + z⁻¹ (I s)` and `D s = s - z⁻¹ s`, the two are mutually inverse; both are additive,
commute with the delay and read only the past. The incremental version of a stream operator `Q`
is `Q^Δ = D ∘ Q ∘ I`. Inverting `I` gives the chain rule, an additive operator commuting with the
delay commutes with `D` and so is its own incremental version, and expanding `I a = a + z⁻¹(I a)`
in a bilinear operator gives the three-term rule for products.

Source: M. Budiu, F. McSherry, L. Ryzhyk and V. Tannen, *DBSP: Automatic incremental view
maintenance for rich query languages*, VLDB 2023, arXiv:2203.16684, Proposition 3.2,
Theorem 3.3 and Theorem 3.4.
-/

@[expose] public section

namespace Cslib.Databases.Stream

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- **Delay** `z⁻¹`: the stream `0, s[0], s[1], …`. -/
def delay (s : ℕ → A) : ℕ → A
  | 0 => 0
  | t + 1 => s t

/-- **Integration** `I`: the running sum, `I(s)[t] = s[0] + ⋯ + s[t]`. -/
def integrate (s : ℕ → A) : ℕ → A :=
  fun t => ∑ k ∈ Finset.range (t + 1), s k

/-- **Differentiation** `D`: `D(s)[t] = s[t] - s[t - 1]`, with `s[-1] = 0`. -/
def differentiate (s : ℕ → A) : ℕ → A :=
  fun t => s t - delay s t

/-- **Incremental version** of a stream operator `Q`: `Q^Δ = D ∘ Q ∘ I`. -/
def incremental (Q : (ℕ → A) → ℕ → B) : (ℕ → A) → ℕ → B :=
  differentiate ∘ Q ∘ integrate

/-- **Linear time-invariant stream operator**: additive, and commuting with the delay. -/
def IsLinearTimeInvariant (Q : (ℕ → A) → ℕ → B) : Prop :=
  (∀ s s', Q (s + s') = Q s + Q s') ∧ ∀ s, Q (delay s) = delay (Q s)

/-- **Causal stream operator**: its output at time `t` depends only on its input up to time `t`. -/
def IsCausal (Q : (ℕ → A) → ℕ → B) : Prop :=
  ∀ s s' t, (∀ k ≤ t, s k = s' k) → Q s t = Q s' t

private theorem differentiate_eq_sub {X : Type*} [AddCommGroup X] (s : ℕ → X) :
    differentiate s = s - delay s :=
  rfl

private theorem integrate_eq (s : ℕ → A) : integrate s = s + delay (integrate s) := by
  funext t
  cases t with
  | zero => simp [integrate, delay]
  | succ t =>
    simp only [integrate, delay, Pi.add_apply, Finset.sum_range_succ _ (t + 1)]
    exact add_comm _ _

private theorem delay_add (s s' : ℕ → A) : delay (s + s') = delay s + delay s' := by
  funext t
  cases t with
  | zero => simp [delay]
  | succ t => rfl

private theorem differentiate_integrate (s : ℕ → A) : differentiate (integrate s) = s := by
  funext t
  have h := congrFun (integrate_eq s) t
  simp only [Pi.add_apply] at h
  simp only [differentiate]
  rw [h, add_sub_cancel_right]

private theorem integrate_differentiate (s : ℕ → A) : integrate (differentiate s) = s := by
  funext t
  induction t with
  | zero => simp [integrate, differentiate, delay]
  | succ t ih =>
    change ∑ k ∈ Finset.range (t + 1 + 1), differentiate s k = s (t + 1)
    rw [Finset.sum_range_succ]
    change integrate (differentiate s) t + differentiate s (t + 1) = s (t + 1)
    rw [ih]
    simp [differentiate, delay]

/-- **Incremental view maintenance as stream calculus.** For streams over abelian groups:

1. integration and differentiation are mutually inverse, and both are causal linear
   time-invariant operators;
2. (chain rule) `(Q₁ ∘ Q₂)^Δ = Q₁^Δ ∘ Q₂^Δ`;
3. every linear time-invariant operator `Q` satisfies `Q^Δ = Q`;
4. for a bilinear time-invariant operator `×` (additive in each argument, with
   `z⁻¹(a × b) = z⁻¹(a) × z⁻¹(b)`) and streams of changes `a, b`, the incremental version of `×`
   satisfies `D(I(a) × I(b)) = a × b + z⁻¹(I(a)) × b + a × z⁻¹(I(b))`.

Source: M. Budiu, F. McSherry, L. Ryzhyk and V. Tannen, *DBSP: Automatic incremental view
maintenance for rich query languages*, VLDB 2023, arXiv:2203.16684, Proposition 3.2,
Theorem 3.3 and Theorem 3.4. -/
theorem incremental_rules :
    ((∀ s : ℕ → A, differentiate (integrate s) = s ∧ integrate (differentiate s) = s) ∧
      IsLinearTimeInvariant (integrate (A := A)) ∧ IsLinearTimeInvariant (differentiate (A := A)) ∧
      IsCausal (integrate (A := A)) ∧ IsCausal (differentiate (A := A))) ∧
    (∀ (Q₁ : (ℕ → B) → ℕ → C) (Q₂ : (ℕ → A) → ℕ → B),
      incremental (Q₁ ∘ Q₂) = incremental Q₁ ∘ incremental Q₂) ∧
    (∀ Q : (ℕ → A) → ℕ → B, IsLinearTimeInvariant Q → incremental Q = Q) ∧
    ∀ mul : (ℕ → A) → (ℕ → B) → ℕ → C,
      (∀ a a' b, mul (a + a') b = mul a b + mul a' b) →
      (∀ a b b', mul a (b + b') = mul a b + mul a b') →
      (∀ a b, delay (mul a b) = mul (delay a) (delay b)) →
      ∀ a b, differentiate (mul (integrate a) (integrate b)) =
        mul a b + mul (delay (integrate a)) b + mul a (delay (integrate b)) := by
  refine ⟨⟨fun s => ⟨differentiate_integrate s, integrate_differentiate s⟩, ⟨fun s s' => ?_,
      fun s => ?_⟩, ⟨fun s s' => ?_, fun s => ?_⟩, fun s s' t h => ?_, fun s s' t h => ?_⟩,
    fun Q₁ Q₂ => ?_, fun Q hQ => ?_, fun mul hl hr htime a b => ?_⟩
  · funext t
    simp [integrate, Finset.sum_add_distrib]
  · funext t
    cases t with
    | zero => simp [integrate, delay]
    | succ t =>
      simp only [integrate, delay]
      rw [Finset.sum_range_succ']
      simp
  · rw [differentiate_eq_sub, differentiate_eq_sub, differentiate_eq_sub, delay_add]
    abel
  · rw [differentiate_eq_sub, differentiate_eq_sub]
    funext t
    cases t with
    | zero => simp [delay]
    | succ t => rfl
  · exact Finset.sum_congr rfl fun k hk => h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  · simp only [differentiate]
    cases t with
    | zero => simp [delay, h 0 le_rfl]
    | succ t => simp [delay, h (t + 1) le_rfl, h t (Nat.le_succ t)]
  · funext s
    simp only [incremental, Function.comp_apply, integrate_differentiate]
  · obtain ⟨hadd, htime⟩ := hQ
    have hsub : ∀ s s', Q (s - s') = Q s - Q s' := fun s s' => by
      have := hadd (s - s') s'
      rw [sub_add_cancel] at this
      rw [this, add_sub_cancel_right]
    funext s
    simp only [incremental, Function.comp_apply]
    have : Q (differentiate (integrate s)) = differentiate (Q (integrate s)) := by
      rw [differentiate_eq_sub, differentiate_eq_sub, hsub, htime]
    rw [← this, differentiate_integrate]
  · set X := integrate a
    set Y := integrate b
    have hX : X = a + delay X := integrate_eq a
    have hY : Y = b + delay Y := integrate_eq b
    have e : mul X Y = mul (a + delay X) (b + delay Y) := by rw [← hX, ← hY]
    rw [differentiate_eq_sub, htime, e, hl, hr, hr]
    abel

end Cslib.Databases.Stream
