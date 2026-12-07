/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HyperbolicGroup
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Rify
import MathlibExt.GroupTheory.HyperbolicGroupFinitelyPresented

/-!
# Hyperbolicity does not depend on the finite generating set

If a group `G` is word-hyperbolic (`Group.IsHyperbolic G`), then the word metric of every finite
generating family of `G` is `δ`-hyperbolic for some `δ`
(`MathlibExt.GroupTheory.HyperbolicGroupWanted.isDeltaHyperbolic_of_isHyperbolic`).

## Proof

A point `p` lies between `x` and `y` when `d x p + d p y = d x y`. Two word metrics `d_Q` and
`d_P` of finite generating families are integer valued and bi-Lipschitz equivalent, and every two
points at distance `n` are joined by a chain of points at consecutive distances `1`. Let `d_Q`
satisfy the four-point inequality.

* In `d_Q`, a point between `x` and `y` is close to a point between `x` and `z` or between `z`
  and `y` (geodesic triangles are slim), and a bisection argument shows that a point between the
  endpoints of a chain with bounded steps is within a logarithmic distance of the chain.
* Every point between the endpoints of a `d_P`-geodesic is `d_Q`-close to the geodesic, and every
  point of the geodesic is `d_Q`-close to a point between its endpoints (Morse lemma).
* Hence `d_P`-geodesic triangles are slim and the Gromov product `(x ∣ z)_w` is, up to a constant,
  the `d_P`-distance from `w` to a `d_P`-geodesic from `x` to `z`; the four-point inequality for
  `d_P` follows.

## References

* M. Gromov, *Hyperbolic groups*, in Essays in Group Theory (S. M. Gersten, ed.),
  Math. Sci. Res. Inst. Publ. 8, Springer (1987), 75-263, Corollary 2.3.E.
-/

namespace MathlibExt.GroupTheory.HyperbolicGroupWanted

/-- An `ℕ`-valued metric in which any two points at distance `n` have, for every `t ≤ n`, a point
between them at distance `t` from the first one. -/
private structure NatMetric (X : Type*) where
  /-- The distance. -/
  d : X → X → ℕ
  self : ∀ x, d x x = 0
  eq_of_eq_zero : ∀ x y, d x y = 0 → x = y
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  div : ∀ x y t, t ≤ d x y → ∃ q, d x q = t ∧ d q y = d x y - t

/-- The four-point inequality with constant `K`, in doubled Gromov products. -/
private def Hyp {X : Type*} (M : NatMetric X) (K : ℕ) : Prop :=
  ∀ w x y z, M.d w x + M.d w y + M.d x z ≤ M.d w x + M.d w z + M.d x y + 2 * K ∨
    M.d w y + M.d w z + M.d x z ≤ M.d w x + M.d w z + M.d y z + 2 * K

private theorem walk {A B : ℕ → Prop} {n : ℕ} (hAB : ∀ t ≤ n, A t ∨ B t) (hA : A 0)
    (hB : B n) : ∃ s ≤ n, A s ∧ ∃ s', s ≤ s' ∧ s' ≤ s + 1 ∧ s' ≤ n ∧ B s' := by
  classical
  have hex : ∃ t, B t := ⟨n, hB⟩
  have hle : Nat.find hex ≤ n := Nat.find_min' hex hB
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · exact ⟨0, Nat.zero_le _, hA, 0, le_rfl, Nat.zero_le _, Nat.zero_le _, h0 ▸ Nat.find_spec hex⟩
  · refine ⟨Nat.find hex - 1, by omega, ?_, Nat.find hex, by omega, by omega, hle,
      Nat.find_spec hex⟩
    exact (hAB _ (by omega)).resolve_right (Nat.find_min hex (by omega))

private theorem exists_geod {X : Type*} (M : NatMetric X) (x y : X) :
    ∃ c : ℕ → X, c 0 = x ∧ c (M.d x y) = y ∧
      ∀ i j, i ≤ j → j ≤ M.d x y → M.d (c i) (c j) = j - i := by
  classical
  let step : X → X := fun q =>
    if h : 1 ≤ M.d q y then Classical.choose (M.div q y 1 h) else q
  let c : ℕ → X := fun t => step^[t] x
  have hsucc : ∀ t, c (t + 1) = step (c t) := fun t => Function.iterate_succ_apply' step t x
  have key : ∀ t, t < M.d x y → M.d (c t) y = M.d x y - t →
      M.d (c t) (c (t + 1)) = 1 ∧ M.d (c (t + 1)) y = M.d x y - (t + 1) := by
    intro t ht hct
    have h1 : 1 ≤ M.d (c t) y := by omega
    have hs := Classical.choose_spec (M.div (c t) y 1 h1)
    rw [hsucc]
    simp only [step, h1, ↓reduceDIte]
    exact ⟨hs.1, by omega⟩
  have inv : ∀ t, t ≤ M.d x y → M.d (c t) y = M.d x y - t := by
    intro t
    induction t with
    | zero => intro _; simp [c]
    | succ t ih => intro ht; exact (key t (by omega) (ih (by omega))).2
  have adj : ∀ t, t < M.d x y → M.d (c t) (c (t + 1)) = 1 :=
    fun t ht => (key t ht (inv t ht.le)).1
  have upper : ∀ i j, i ≤ j → j ≤ M.d x y → M.d (c i) (c j) ≤ j - i := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => simp [M.self]
    | succ j hij ih =>
      have := M.tri (c i) (c j) (c (j + 1))
      have := adj j (by omega)
      have := ih (by omega)
      omega
  refine ⟨c, rfl, M.eq_of_eq_zero _ _ (by rw [inv _ le_rfl]; omega), fun i j hij hj => ?_⟩
  have := upper i j hij hj
  have := M.tri (c i) (c j) y
  have := inv i (by omega)
  have := inv j hj
  omega

private theorem insize {X : Type*} {M : NatMetric X} {K : ℕ} (hK : Hyp M K) (p x z : X) :
    ∃ q, M.d x q + M.d q z = M.d x z ∧
      2 * M.d p q + M.d x z ≤ M.d p x + M.d p z + 4 * K + 1 := by
  have := M.tri x z p
  have := M.tri p x z
  have := M.symm z p
  have := M.symm p x
  have := M.symm z x
  obtain ⟨q, hq1, hq2⟩ := M.div x z ((M.d x p + M.d x z - M.d p z) / 2) (by omega)
  refine ⟨q, by omega, ?_⟩
  have h1 := hK x p z q
  have h2 := hK z p x q
  have := M.symm z q
  omega

private theorem slim {X : Type*} {M : NatMetric X} {K : ℕ} (hK : Hyp M K) {p x y : X}
    (hp : M.d x p + M.d p y = M.d x y) (z : X) :
    ∃ q, (M.d x q + M.d q z = M.d x z ∨ M.d z q + M.d q y = M.d z y) ∧ M.d p q ≤ 3 * K := by
  have := M.symm p x
  have := M.symm z y
  rcases hK p x z y with h | h
  · obtain ⟨q, hq, hq'⟩ := insize hK p x z
    exact ⟨q, Or.inl hq, by omega⟩
  · obtain ⟨q, hq, hq'⟩ := insize hK p z y
    exact ⟨q, Or.inr hq, by omega⟩

private theorem log_lemma {X : Type*} {M : NatMetric X} {K C n : ℕ} (hK : Hyp M K)
    (c : ℕ → X) (hc : ∀ i < n, M.d (c i) (c (i + 1)) ≤ C) (k : ℕ) :
    ∀ a b, a ≤ b → b ≤ n → b - a ≤ 2 ^ k → ∀ p, M.d (c a) p + M.d p (c b) = M.d (c a) (c b) →
      ∃ l, a ≤ l ∧ l ≤ b ∧ M.d p (c l) ≤ 3 * K * k + C := by
  induction k with
  | zero =>
    intro a b hab hbn hba p hp
    have hC : M.d (c a) (c b) ≤ C := by
      rcases Nat.eq_or_lt_of_le hab with h | h
      · subst h
        rw [M.self]
        exact Nat.zero_le _
      · have : b = a + 1 := by simp at hba; omega
        subst this
        exact hc a (by omega)
    have := M.symm p (c a)
    exact ⟨a, le_rfl, hab, by omega⟩
  | succ k ih =>
    intro a b hab hbn hba p hp
    rw [Nat.pow_succ] at hba
    obtain ⟨q, hq, hpq⟩ := slim hK hp (c ((a + b) / 2))
    have e1 : 3 * K * (k + 1) = 3 * K * k + 3 * K := by ring
    rcases hq with hq | hq
    · obtain ⟨l, hl1, hl2, hl⟩ := ih a ((a + b) / 2) (by omega) (by omega) (by omega) q hq
      have := M.tri p q (c l)
      exact ⟨l, hl1, by omega, by omega⟩
    · obtain ⟨l, hl1, hl2, hl⟩ := ih ((a + b) / 2) b (by omega) hbn (by omega) q hq
      have := M.tri p q (c l)
      exact ⟨l, by omega, hl2, by omega⟩

private theorem small_of_pow_le {B k : ℕ} (h : 2 ^ k ≤ B * (k + 1)) : k ≤ 4 * B := by
  have hj : k / 2 + 1 ≤ 2 ^ (k / 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (k / 2) * 2 ^ (k / 2) ≤ 2 ^ k := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : (k / 2 + 1) * (k / 2 + 1) ≤ (2 * B) * (k / 2 + 1) := by
    calc (k / 2 + 1) * (k / 2 + 1) ≤ 2 ^ (k / 2) * 2 ^ (k / 2) := Nat.mul_le_mul hj hj
      _ ≤ 2 ^ k := h2
      _ ≤ B * (k + 1) := h
      _ ≤ B * (2 * (k / 2 + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * B) * (k / 2 + 1) := by ring
  have := Nat.le_of_mul_le_mul_right h3 (by omega)
  omega

private theorem morse_near {X : Type*} {M P : NatMetric X} {K C : ℕ} (hK : Hyp M K)
    (hMP : ∀ x y, M.d x y ≤ C * P.d x y) (hPM : ∀ x y, P.d x y ≤ C * M.d x y) :
    ∃ D, ∀ (n : ℕ) (c : ℕ → X), (∀ i j, i ≤ j → j ≤ n → P.d (c i) (c j) = j - i) →
      ∀ p, M.d (c 0) p + M.d p (c n) = M.d (c 0) (c n) → ∃ i ≤ n, M.d p (c i) ≤ D := by
  classical
  refine ⟨2 * (3 * K) + C + 4 * (3 * K) * (12 * C * (3 * (3 * K) + C) + 2), ?_⟩
  intro n c hc p hp
  set S := 3 * K with hS
  set B := 12 * C * (3 * S + C) + 2 with hB
  have hstep : ∀ i < n, M.d (c i) (c (i + 1)) ≤ C := by
    intro i hi
    have := hMP (c i) (c (i + 1))
    rw [hc i (i + 1) (by omega) (by omega)] at this
    simpa using this
  let Near : ℕ → Prop := fun r => ∀ p, M.d (c 0) p + M.d p (c n) = M.d (c 0) (c n) →
    ∃ i ≤ n, M.d p (c i) ≤ r
  have hex : ∃ r, Near r := ⟨M.d (c 0) (c n), fun p hp => ⟨0, Nat.zero_le _, by
    have := M.symm p (c 0)
    omega⟩⟩
  have hD : Near (Nat.find hex) := Nat.find_spec hex
  suffices hbound : Nat.find hex ≤ 2 * S + C + 4 * S * B by
    obtain ⟨i, hi, h⟩ := hD p hp
    exact ⟨i, hi, h.trans hbound⟩
  set D := Nat.find hex with hDdef
  by_contra! hlt
  have hmin : ¬ Near (D - 1) := Nat.find_min hex (by omega)
  simp only [Near] at hmin
  push Not at hmin
  obtain ⟨p0, hp0, hfar⟩ := hmin
  obtain ⟨u, hu1, hu2⟩ := M.div p0 (c 0) (min (2 * D) (M.d p0 (c 0))) (min_le_right _ _)
  obtain ⟨v, hv1, hv2⟩ := M.div p0 (c n) (min (2 * D) (M.d p0 (c n))) (min_le_right _ _)
  have := M.symm u (c 0)
  have := M.symm p0 (c 0)
  have := M.symm u p0
  have := M.symm v p0
  have := M.symm v (c n)
  have huI : M.d (c 0) u + M.d u (c n) = M.d (c 0) (c n) := by
    have := M.tri (c 0) u (c n)
    have := M.tri u p0 (c n)
    omega
  have hvI : M.d (c 0) v + M.d v (c n) = M.d (c 0) (c n) := by
    have := M.tri (c 0) v (c n)
    have := M.tri (c 0) p0 v
    omega
  have hpI : M.d u p0 + M.d p0 v = M.d u v := by
    have := M.tri u p0 v
    have := M.tri (c 0) u v
    have := M.tri (c 0) v (c n)
    omega
  have hU : ∃ i ≤ n, M.d u (c i) ≤ D ∧ (M.d p0 u = 2 * D ∨ M.d u (c i) = 0) := by
    by_cases h : 2 * D ≤ M.d p0 (c 0)
    · obtain ⟨i, hi, hui⟩ := hD u huI
      exact ⟨i, hi, hui, Or.inl (by omega)⟩
    · exact ⟨0, Nat.zero_le _, by omega, Or.inr (by omega)⟩
  have hV : ∃ j ≤ n, M.d v (c j) ≤ D ∧ (M.d p0 v = 2 * D ∨ M.d v (c j) = 0) := by
    by_cases h : 2 * D ≤ M.d p0 (c n)
    · obtain ⟨j, hj, hvj⟩ := hD v hvI
      exact ⟨j, hj, hvj, Or.inl (by omega)⟩
    · exact ⟨n, le_rfl, by omega, Or.inr (by omega)⟩
  obtain ⟨i, hi, hui, hui'⟩ := hU
  obtain ⟨j, hj, hvj, hvj'⟩ := hV
  have hfi := hfar i hi
  have hfj := hfar j hj
  have hpu : M.d p0 u ≤ 2 * D := by omega
  have hpv : M.d p0 v ≤ 2 * D := by omega
  set k := Nat.log 2 (6 * C * D) with hk
  obtain ⟨q1, hq1, h1⟩ := slim hK hpI (c j)
  have key : D ≤ 2 * S + C + S * (k + 1) := by
    rcases hq1 with hq1 | hq1
    · obtain ⟨q2, hq2, h2⟩ := slim hK hq1 (c i)
      have := M.tri p0 q1 q2
      rcases hq2 with hq2 | hq2
      · have := M.tri p0 q2 u
        have := M.tri p0 q2 (c i)
        have := M.symm u q2
        omega
      · have hce : M.d (c i) (c j) ≤ 6 * D := by
          have := M.tri (c i) u (c j)
          have := M.tri u p0 (c j)
          have := M.tri p0 v (c j)
          have := M.symm (c i) u
          omega
        have hlog : 6 * C * D < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
        have hmul : C * M.d (c i) (c j) ≤ C * (6 * D) := Nat.mul_le_mul_left _ hce
        have e6 : C * (6 * D) = 6 * C * D := by ring
        have hl : ∃ l ≤ n, M.d q2 (c l) ≤ S * (k + 1) + C := by
          rcases le_total i j with hij | hji
          · have hP := hPM (c i) (c j)
            rw [hc i j hij hj] at hP
            obtain ⟨l, -, hl2, hl⟩ :=
              log_lemma hK c hstep (k + 1) i j hij hj (by omega) q2 hq2
            exact ⟨l, by omega, hl⟩
          · have hP := hPM (c j) (c i)
            rw [hc j i hji hi, M.symm (c j) (c i)] at hP
            have hq2' : M.d (c j) q2 + M.d q2 (c i) = M.d (c j) (c i) := by
              rw [M.symm (c j) q2, M.symm q2 (c i), M.symm (c j) (c i)]
              omega
            obtain ⟨l, -, hl2, hl⟩ :=
              log_lemma hK c hstep (k + 1) j i hji hi (by omega) q2 hq2'
            exact ⟨l, by omega, hl⟩
        obtain ⟨l, hl, hl'⟩ := hl
        have := hfar l hl
        have := M.tri p0 q2 (c l)
        omega
    · have := M.tri p0 q1 v
      have := M.tri p0 q1 (c j)
      have := M.symm (c j) q1
      have := M.symm (c j) v
      omega
  have h2k : 2 ^ (k + 1) ≤ 2 * (6 * C * D) + 2 := by
    rcases Nat.eq_zero_or_pos (6 * C * D) with h0 | h0
    · rw [hk, h0]
      simp
    · have : 2 ^ k ≤ 6 * C * D := Nat.pow_log_le_self 2 h0.ne'
      rw [Nat.pow_succ]
      omega
  have hCD : C * D ≤ C * (2 * S + C + S * (k + 1)) := Nat.mul_le_mul_left _ key
  have e1 : C * (2 * S + C + S * (k + 1)) = 3 * (C * S) + C * C + C * S * k := by ring
  have e2 : B * (k + 1 + 1) = 36 * (C * S * k) + 72 * (C * S) + 12 * (C * C * k) +
      24 * (C * C) + 2 * k + 4 := by rw [hB]; ring
  have e3 : 6 * C * D = 6 * (C * D) := by ring
  have hpow : 2 ^ (k + 1) ≤ B * (k + 1 + 1) := by omega
  have hk4 := small_of_pow_le hpow
  have : S * (k + 1) ≤ S * (4 * B) := Nat.mul_le_mul_left _ hk4
  have : S * (4 * B) = 4 * S * B := by ring
  omega

private theorem near_interval {X : Type*} {M P : NatMetric X} {K C : ℕ} (hK : Hyp M K)
    (hMP : ∀ x y, M.d x y ≤ C * P.d x y) (hPM : ∀ x y, P.d x y ≤ C * M.d x y) :
    ∃ E, ∀ (n : ℕ) (c : ℕ → X), (∀ i j, i ≤ j → j ≤ n → P.d (c i) (c j) = j - i) →
      ∀ u ≤ n, ∃ r, M.d (c 0) r + M.d r (c n) = M.d (c 0) (c n) ∧ M.d (c u) r ≤ E := by
  obtain ⟨D, hD⟩ := morse_near hK hMP hPM
  refine ⟨C * (C * (2 * D + 1)) + D, ?_⟩
  intro n c hc u hu
  obtain ⟨σ, hσ0, hσm, hσ⟩ := exists_geod M (c 0) (c n)
  have hσI : ∀ v ≤ M.d (c 0) (c n),
      M.d (c 0) (σ v) + M.d (σ v) (c n) = M.d (c 0) (c n) := by
    intro v hv
    have h1 := hσ 0 v (Nat.zero_le _) hv
    have h2 := hσ v _ hv le_rfl
    rw [hσ0] at h1
    rw [hσm] at h2
    omega
  obtain ⟨s, hs, ⟨i, hi, hsi⟩, s', hss', hs's, hs'm, ⟨j, hj1, hj2, hs'j⟩⟩ :=
    walk (A := fun v => ∃ i ≤ u, M.d (σ v) (c i) ≤ D)
      (B := fun v => ∃ j, u ≤ j ∧ j ≤ n ∧ M.d (σ v) (c j) ≤ D) (n := M.d (c 0) (c n))
      (fun v hv => by
        obtain ⟨l, hl, hl'⟩ := hD n c hc (σ v) (hσI v hv)
        rcases le_total l u with h | h
        · exact Or.inl ⟨l, h, hl'⟩
        · exact Or.inr ⟨l, h, hl, hl'⟩)
      ⟨0, Nat.zero_le _, by rw [hσ0, M.self]; exact Nat.zero_le _⟩
      ⟨n, hu, le_rfl, by rw [hσm, M.self]; exact Nat.zero_le _⟩
  refine ⟨σ s, hσI s hs, ?_⟩
  have hss : M.d (σ s) (σ s') ≤ 1 := by
    rw [hσ s s' hss' hs'm]
    omega
  have hij : M.d (c i) (c j) ≤ 2 * D + 1 := by
    have := M.tri (c i) (σ s) (c j)
    have := M.tri (σ s) (σ s') (c j)
    have := M.symm (c i) (σ s)
    omega
  have hPij : j - i ≤ C * (2 * D + 1) := by
    rw [← hc i j (by omega) hj2]
    exact (hPM _ _).trans (Nat.mul_le_mul_left _ hij)
  have hPiu : P.d (c i) (c u) ≤ C * (2 * D + 1) := by
    rw [hc i u hi hu]
    omega
  have hMiu : M.d (c i) (c u) ≤ C * (C * (2 * D + 1)) :=
    (hMP _ _).trans (Nat.mul_le_mul_left _ hPiu)
  have := M.tri (c u) (c i) (σ s)
  have := M.symm (c u) (c i)
  have := M.symm (c i) (σ s)
  omega

private theorem transfer {X : Type*} {M P : NatMetric X} {K C : ℕ} (hK : Hyp M K)
    (hMP : ∀ x y, M.d x y ≤ C * P.d x y) (hPM : ∀ x y, P.d x y ≤ C * M.d x y) :
    ∃ R, ∀ (n : ℕ) (c : ℕ → X), (∀ i j, i ≤ j → j ≤ n → P.d (c i) (c j) = j - i) →
      ∀ u ≤ n, ∀ y, ∃ a, (P.d (c 0) a + P.d a y = P.d (c 0) y ∨
        P.d y a + P.d a (c n) = P.d y (c n)) ∧ P.d (c u) a ≤ R := by
  obtain ⟨D, hD⟩ := morse_near hK hMP hPM
  obtain ⟨E, hE⟩ := near_interval hK hMP hPM
  refine ⟨C * (E + 3 * K + D), ?_⟩
  intro n c hc u hu y
  obtain ⟨r, hr, hur⟩ := hE n c hc u hu
  obtain ⟨q, hq, hrq⟩ := slim hK hr y
  have near : ∀ a b, M.d a q + M.d q b = M.d a b →
      ∃ a', P.d a a' + P.d a' b = P.d a b ∧ M.d q a' ≤ D := by
    intro a b hab
    obtain ⟨γ, hγ0, hγm, hγ⟩ := exists_geod P a b
    have hab' : M.d (γ 0) q + M.d q (γ (P.d a b)) = M.d (γ 0) (γ (P.d a b)) := by
      rw [hγ0, hγm]
      exact hab
    obtain ⟨l, hl, hql⟩ := hD (P.d a b) γ hγ q hab'
    refine ⟨γ l, ?_, hql⟩
    have h1 := hγ 0 l (Nat.zero_le _) hl
    have h2 := hγ l (P.d a b) hl le_rfl
    rw [hγ0] at h1
    rw [hγm] at h2
    omega
  have fin : ∀ a', M.d q a' ≤ D → P.d (c u) a' ≤ C * (E + 3 * K + D) := by
    intro a' ha'
    refine (hPM _ _).trans (Nat.mul_le_mul_left _ ?_)
    have := M.tri (c u) r q
    have := M.tri (c u) q a'
    omega
  rcases hq with hq | hq
  · obtain ⟨a', ha', hqa⟩ := near _ _ hq
    exact ⟨a', Or.inl ha', fin a' hqa⟩
  · obtain ⟨a', ha', hqa⟩ := near _ _ hq
    exact ⟨a', Or.inr ha', fin a' hqa⟩

private theorem hyp_transfer {X : Type*} {M P : NatMetric X} {K C : ℕ} (hK : Hyp M K)
    (hMP : ∀ x y, M.d x y ≤ C * P.d x y) (hPM : ∀ x y, P.d x y ≤ C * M.d x y) :
    ∃ K', Hyp P K' := by
  obtain ⟨R, hR⟩ := transfer hK hMP hPM
  refine ⟨3 * R + 1, fun w x y z => ?_⟩
  obtain ⟨γ, hγ0, hγn, hγ⟩ := exists_geod P x z
  obtain ⟨s, hs, ⟨a, ha, hsa⟩, s', hss', hs's, hs'n, ⟨b, hb, hs'b⟩⟩ :=
    walk (A := fun t => ∃ a, P.d x a + P.d a w = P.d x w ∧ P.d (γ t) a ≤ R)
      (B := fun t => ∃ b, P.d w b + P.d b z = P.d w z ∧ P.d (γ t) b ≤ R) (n := P.d x z)
      (fun t ht => by
        obtain ⟨a, ha, hta⟩ := hR (P.d x z) γ hγ t ht w
        rw [hγ0, hγn] at ha
        rcases ha with ha | ha
        · exact Or.inl ⟨a, ha, hta⟩
        · exact Or.inr ⟨a, ha, hta⟩)
      ⟨x, by rw [P.self, zero_add], by rw [hγ0, P.self]; exact Nat.zero_le _⟩
      ⟨z, by rw [P.self, add_zero], by rw [hγn, P.self]; exact Nat.zero_le _⟩
  obtain ⟨a', ha', hsa'⟩ := hR (P.d x z) γ hγ s hs y
  rw [hγ0, hγn] at ha'
  have hss : P.d (γ s) (γ s') ≤ 1 := by
    rw [hγ s s' hss' hs'n]
    omega
  have hsI : P.d x (γ s) + P.d (γ s) z = P.d x z := by
    have h1 := hγ 0 s (Nat.zero_le _) hs
    have h2 := hγ s (P.d x z) hs le_rfl
    rw [hγ0] at h1
    rw [hγn] at h2
    omega
  have := P.tri x a (γ s)
  have := P.tri (γ s) b z
  have := P.tri w a (γ s)
  have := P.tri w b (γ s)
  have := P.tri (γ s) (γ s') b
  have := P.tri w (γ s) a'
  have := P.symm a w
  have := P.symm x w
  have := P.symm a (γ s)
  have := P.symm b (γ s)
  rcases ha' with ha' | ha'
  · have := P.tri w a' x
    have := P.tri w a' y
    have := P.symm a' x
    left
    omega
  · have := P.tri w a' y
    have := P.tri w a' z
    have := P.symm a' y
    right
    omega

section WordMetric

variable {G : Type*} [Group G]

/-- The word metric of a generating family, as an `ℕ`-valued metric. -/
private noncomputable def wordMetric {ι : Type*} (P : Group.Generators G ι) : NatMetric G where
  d x y := P.wordLength (x⁻¹ * y)
  self x := by simp
  eq_of_eq_zero x y h := inv_mul_eq_one.mp ((P.wordLength_eq_zero_iff).mp h)
  symm x y := by rw [← P.wordLength_inv, mul_inv_rev, inv_inv]
  tri x y z := by
    have := P.wordLength_mul_le (x⁻¹ * y) (y⁻¹ * z)
    rwa [mul_assoc, mul_inv_cancel_left] at this
  div x y t ht := by
    obtain ⟨l, hl, hle⟩ := P.exists_isGeodesic (x⁻¹ * y)
    have hn : P.wordLength (x⁻¹ * y) = l.length := hle ▸ hl.eq
    refine ⟨x * P.wordProd (l.take t), ?_⟩
    have hq2 : (x * P.wordProd (l.take t))⁻¹ * y = P.wordProd (l.drop t) := by
      rw [mul_inv_rev, mul_assoc, ← hle, ← List.take_append_drop t l, P.wordProd_append,
        List.take_append_drop, inv_mul_cancel_left]
    rw [inv_mul_cancel_left, hq2]
    have a := P.wordLength_wordProd_le (l.take t)
    have b := P.wordLength_wordProd_le (l.drop t)
    have c := P.wordLength_mul_le (P.wordProd (l.take t)) (P.wordProd (l.drop t))
    rw [← P.wordProd_append, List.take_append_drop, hle] at c
    simp only [List.length_take, List.length_drop] at a b
    omega

private theorem dist_eq {ι : Type*} (P : Group.Generators G ι) (x y : G) :
    @dist G P.normedGroup.toPseudoMetricSpace.toDist x y = ((wordMetric P).d x y : ℝ) := by
  let _ := P.normedGroup
  rw [dist_eq_norm_inv_mul]
  rfl

private theorem hyp_of_isDeltaHyperbolic {ι : Type*} (P : Group.Generators G ι) {δ : ℝ}
    (h : @Metric.IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ) :
    ∃ K, Hyp (wordMetric P) K := by
  obtain ⟨K, hK⟩ := exists_nat_ge δ
  refine ⟨K, fun w x y z => ?_⟩
  have four := @Metric.IsDeltaHyperbolic.four_point G P.normedGroup.toPseudoMetricSpace δ h w x y z
  simp only [Metric.gromovProduct_eq, dist_eq] at four
  by_contra! hcon
  obtain ⟨h1, h2⟩ := hcon
  rify at h1 h2
  rw [min_def] at four
  split_ifs at four <;> linarith

private theorem isDeltaHyperbolic_of_hyp {ι : Type*} (P : Group.Generators G ι) {K : ℕ}
    (h : Hyp (wordMetric P) K) :
    @Metric.IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace K := by
  refine ⟨Nat.cast_nonneg K, fun w x y z => ?_⟩
  simp only [Metric.gromovProduct_eq, dist_eq]
  rw [min_def]
  rcases h w x y z with h1 | h1 <;> rify at h1 <;> split_ifs <;> linarith

private theorem exists_wordLength_le {ι κ : Type*} [Finite ι] (P : Group.Generators G ι)
    (Q : Group.Generators G κ) : ∃ C, ∀ g, Q.wordLength g ≤ C * P.wordLength g := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun i => Q.wordLength (P.val i)).bddAbove
  have key : ∀ l : List (ι × Bool), Q.wordLength (P.wordProd l) ≤ C * l.length := by
    intro l
    induction l with
    | nil => simp [Group.Generators.wordProd_nil]
    | cons a l ih =>
      obtain ⟨i, b⟩ := a
      rw [P.wordProd_cons, List.length_cons]
      have hi : Q.wordLength (cond b (P.val i) (P.val i)⁻¹) ≤ C := by
        cases b <;> simpa using hC ⟨i, rfl⟩
      calc _ ≤ _ := Q.wordLength_mul_le _ _
        _ ≤ C + C * l.length := Nat.add_le_add hi ih
        _ = C * (l.length + 1) := by ring
  refine ⟨C, fun g => ?_⟩
  obtain ⟨l, hl, rfl⟩ := P.exists_isGeodesic g
  rw [hl.eq]
  exact key l

end WordMetric

/-- **Hyperbolicity does not depend on the finite generating set** (Gromov, *Hyperbolic groups*,
1987, Corollary 2.3.E). If `G` is word-hyperbolic, then the word metric of every finite generating
family of `G` is `δ`-hyperbolic for some `δ` (depending on the family). -/
public theorem isDeltaHyperbolic_of_isHyperbolic {G ι : Type*} [Group G] [Finite ι]
    (h : Group.IsHyperbolic G) (P : Group.Generators G ι) :
    ∃ δ : ℝ, @Metric.IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ := by
  obtain ⟨κ, hκ, Q, δ, hδ⟩ := h
  have := hκ
  obtain ⟨K, hK⟩ := hyp_of_isDeltaHyperbolic Q hδ
  obtain ⟨C₁, h₁⟩ := exists_wordLength_le P Q
  obtain ⟨C₂, h₂⟩ := exists_wordLength_le Q P
  obtain ⟨K', hK'⟩ := hyp_transfer (P := wordMetric P) (C := max C₁ C₂) hK
    (fun x y => (h₁ _).trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
    (fun x y => (h₂ _).trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
  exact ⟨K', isDeltaHyperbolic_of_hyp P hK'⟩

end MathlibExt.GroupTheory.HyperbolicGroupWanted
