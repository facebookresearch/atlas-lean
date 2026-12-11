/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.PisaRelativePosition
-- Reuse the occurrence count and infinitude from the existing block decomposition.
import all MathlibExt.Combinatorics.Words.PisaRelativePosition
import MathlibExt.Combinatorics.Words.LetterPositionReconstruction
import MathlibExt.Combinatorics.Words.RelativePositionInjective
import Mathlib.Tactic.Linarith

/-! # Reconstruction of the extended Pisa fixed point from letter positions -/

namespace MetaMathlibExt

-- With positive displacement, the next a uses the first unoccupied position.
private lemma uniqueness {w v : ℕ → Bool} (hw : BothLettersInfinite w) (hv : BothLettersInfinite v)
    (head : v 0 = true) (D : ℕ → ℕ → ℤ)
    (ew : ∀ t, (letterPosition w false (t + 1) : ℤ) = D t (letterPosition w true (t + 1)))
    (ev : ∀ t, (letterPosition v false (t + 1) : ℤ) = D t (letterPosition v true (t + 1)))
    (later : ∀ t a : ℕ, t ≤ a → (a : ℤ) < D t a) : w = v := by
  have pos (x : ℕ → Bool) (hx : BothLettersInfinite x)
      (ex : ∀ t, (letterPosition x false (t + 1) : ℤ) = D t (letterPosition x true (t + 1)))
      (t : ℕ) : 0 < relativePosition x (t + 1) := by
    rw [relativePosition_eq_sub, sub_pos, ex]
    exact later _ _ ((Nat.nth_strictMono hx.1).id_le t)
  have nextA (x : ℕ → Bool) (hx : BothLettersInfinite x) {t : ℕ} (ht : 1 ≤ t)
      (hr : 0 < relativePosition x (t + 1)) : letterPosition x true (t + 1) =
        sInf {a : ℕ | ∀ j, 1 ≤ j → j ≤ t →
          a ≠ letterPosition x true j ∧ a ≠ letterPosition x false j} := by
    simpa only [ne_eq, Int.natCast_inj] using (((letterPosition_reconstruction hx).2.2 t ht).1 hr).1
  have agree (t : ℕ) : ∀ a : Bool, letterPosition w a (t + 1) = letterPosition v a (t + 1) := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      have equalA : letterPosition w true (t + 1) = letterPosition v true (t + 1) := by
        by_cases zero : t = 0
        · subst t; rw [letterPosition_one_of_head head]
          simpa using ((letterPosition_reconstruction hw).1 (pos w hw ew 0)).1
        rw [nextA w hw (by omega) (pos w hw ew t), nextA v hv (by omega) (pos v hv ev t)]
        congr 1; ext a
        have prev (j : ℕ) (hj : 1 ≤ j) (le : j ≤ t) (c : Bool) :
            letterPosition w c j = letterPosition v c j := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
          exact ih j (by omega) c
        exact forall_congr' fun j ↦ forall_congr' fun hj ↦ forall_congr' fun le ↦ by
          rw [prev j hj le true, prev j hj le false]
      intro a; cases a with
      | true => exact equalA
      | false => exact_mod_cast (ew t).trans ((congrArg (D t) equalA).trans (ev t).symm)
  apply (eq_iff_relativePosition_eq hw hv).mpr
  intro n hn; obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [relativePosition_eq_sub, agree]

/-- **Position identities for the extended Pisa substitution.** Let $k \ge 1$, $l \ge 0$ and
$m \ge 1$ be natural numbers, let $\sigma$ be the substitution $a \mapsto a^k b a^l$,
$b \mapsto a^m$, and let $w$ be a one-sided fixed point of $\sigma$ (so $\sigma(w) = w$) that
begins with $a$. For an infinite word $v$ over $\{a, b\}$ and $n \ge 1$, let $p_a(n)$ and
$p_b(n)$ be the positions (counted from $0$) of the $n$-th $a$ and the $n$-th $b$ in $v$, and let
$r(n) = p_b(n) - p_a(n)$. Then for $v = w$ and every $n \ge 1$,
$$p_b(n) = m\,p_a(n) + (k + l + 1 - m)n + m - l - 1$$
and
$$r(n) = (m - 1)p_a(n) + (k + l + 1 - m)n + m - l - 1.$$
Moreover, every infinite word $v$ over $\{a, b\}$ in which both letters occur infinitely often
and whose functions $r$ and $p_a$ satisfy the second identity for all $n \ge 1$ equals $w$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5,
[Theorem 57, (6), pp. 26–27](https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf#page=26),
for both identities and uniqueness. The proof here corrects the lower bound on p. 27:
with positions counted from zero, $p_a(n) \ge n-1$, not necessarily $n$. -/
public theorem pisa_letterPosition_identity (k l m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m)
    {w : ℕ → Bool} (hfix : IsSubstitutionImage (fun x : Bool => if x then List.replicate k true ++
        [false] ++ List.replicate l true else List.replicate m true) w w)
    (h₀ : w 0 = true) :
    (∀ n, 1 ≤ n → (letterPosition w false n : ℤ) =
        m * letterPosition w true n + (k + l + 1 - m : ℤ) * n + m - l - 1) ∧
      (∀ n, 1 ≤ n → relativePosition w n =
        (m - 1 : ℤ) * letterPosition w true n + (k + l + 1 - m : ℤ) * n + m - l - 1) ∧
      ∀ w' : ℕ → Bool, BothLettersInfinite w' →
        (∀ n, 1 ≤ n → relativePosition w' n =
          (m - 1 : ℤ) * letterPosition w' true n + (k + l + 1 - m : ℤ) * n + m - l - 1) →
        w' = w := by
  let B (n a : ℕ) : ℤ := m * (a : ℤ) + (k + l + 1 - m : ℤ) * n + m - l - 1
  have posB (n : ℕ) (hn : 1 ≤ n) :
      (letterPosition w false n : ℤ) = B n (letterPosition w true n) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := pisa_relativePosition_of_letterPosition_b.letterPosition_false_succ hk hm hfix t
    have hz : (letterPosition w false (t + 1) : ℤ) + t * m =
        t * (k + 1 + l) + letterPosition w true (t + 1) * m + k := by exact_mod_cast h
    dsimp [B]; linear_combination hz
  -- At rank n=t+1 the displacement is (m−1)(a−t)+(k+l)t+k; only a ≥ t is needed.
  have later (t a : ℕ) (h : t ≤ a) : (a : ℤ) < B (t + 1) a := by
    have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
    have h' : (t : ℤ) ≤ a := by exact_mod_cast h
    have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
    dsimp [B]
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr h'),
      mul_nonneg (Int.natCast_nonneg (k + l)) (Int.natCast_nonneg t)]
  refine ⟨posB, ?_, ?_⟩
  · intro n hn; rw [relativePosition, posB n hn]; dsimp [B]; ring
  · intro v hv eqn
    have ha := pisa_relativePosition_of_letterPosition_b.infinite_true hk hm hfix
    have hb : {i | w i = false}.Infinite := by
      intro hf
      let t := hf.toFinset.card
      have z : letterPosition w false (t + 1) = 0 := by
        rw [letterPosition_succ]; exact Nat.nth_of_card_le hf le_rfl
      have low : t ≤ letterPosition w true (t + 1) := (Nat.nth_strictMono ha).id_le t
      have strict := later _ _ low
      rw [← posB (t + 1) (by omega), z] at strict; omega
    apply uniqueness hv ⟨ha, hb⟩ h₀ (fun t a ↦ B (t + 1) a) _ (fun t ↦ posB _ (by omega)) later
    intro t
    have h := eqn (t + 1) (by omega)
    dsimp only [relativePosition] at h
    dsimp [B]; push_cast at h ⊢; linear_combination h

end MetaMathlibExt
