/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

/-!
# Finite colorings avoiding lacunary differences

For a sequence of positive integers with successive ratios bounded below by a fixed number
strictly greater than one, there is a finite coloring of `ℕ` that separates `b` and `b + a k`
for every `b` and `k`. We apply the nested middle-half interval argument to finitely many
subsequences whose successive ratios are at least four and take the product of their colorings.

## References

* Yuval Peres and Wilhelm Schlag, *Two Erdős problems on lacunary sequences: chromatic number
  and Diophantine approximation*, Bull. Lond. Math. Soc. 42 (2010), 295–300, §1, the elementary
  argument following (1.2), including (1.3), https://arxiv.org/abs/0706.0223.
* Yitzhak Katznelson, *Chromatic numbers of Cayley graphs on ℤ and recurrence*, Combinatorica
  21 (2001), 211–219, for the coloring by arcs.
* A prior Lean formalization of the same argument appears in [`plby/lean-proofs`][lean-proofs],
  in `src/latest/ErdosProblems/Erdos894.lean`.

[lean-proofs]: https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e

Source: T. F. Bloom, Erdős Problems, Problem #894, https://www.erdosproblems.com/894 (status
PROVED). UnsolvedMath record UM-30007072 (`EP-894`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.NumberTheory.LacunaryDifferenceColoringErdosProblem894Wanted

/-- **Middle halves for rapidly growing integers.** If `a` is a sequence of positive integers
with `4 * a k ≤ a (k + 1)` for all `k`, some real `θ` has `θ * a k` in the middle half of the
unit interval modulo one, endpoints included, for every `k`. -/
public theorem exists_fract_between_quarters_of_four_mul_le (a : ℕ → ℕ)
    (ha : ∀ k, 0 < a k) (hg : ∀ k, 4 * a k ≤ a (k + 1)) :
    ∃ θ : ℝ, ∀ k, 1 / 4 ≤ Int.fract (θ * a k) ∧ Int.fract (θ * a k) ≤ 3 / 4 := by
  have hp (k : ℕ) : 0 < (a k : ℝ) := by exact_mod_cast ha k
  let j : ℕ → ℤ := fun k => Nat.rec (motive := fun _ => ℤ) 0 (fun i z =>
    ⌈(a (i + 1) : ℝ) * ((Int.cast z + 1 / 4) / a i)⌉) k
  let l (k : ℕ) : ℝ := (Int.cast (R := ℝ) (j k) + 1 / 4) / a k
  let u (k : ℕ) : ℝ := (Int.cast (R := ℝ) (j k) + 3 / 4) / a k
  have hstep (k : ℕ) : j (k + 1) = ⌈(a (k + 1) : ℝ) * l k⌉ := rfl
  have hlu (k : ℕ) : l k ≤ u k := by
    dsimp [l, u]
    exact div_le_div_of_nonneg_right (by norm_num) (hp k).le
  have hnest (k : ℕ) : l k ≤ l (k + 1) ∧ u (k + 1) ≤ u k := by
    have hj₁ : (a (k + 1) : ℝ) * l k ≤ (j (k + 1) : ℝ) := by
      rw [hstep]
      exact Int.le_ceil _
    have hj₂ : (j (k + 1) : ℝ) < (a (k + 1) : ℝ) * l k + 1 := by
      rw [hstep]
      exact Int.ceil_lt_add_one _
    refine ⟨(le_div_iff₀ (hp _)).2 (by linarith [mul_comm (l k) (a (k + 1) : ℝ)]), ?_⟩
    have hw : (1 / 2 : ℝ) ≤ (u k - l k) * a k := by
      dsimp [l, u]
      rw [sub_mul, div_mul_cancel₀ _ (hp k).ne', div_mul_cancel₀ _ (hp k).ne']
      linarith
    have hdiff : 0 ≤ u k - l k := sub_nonneg.mpr (hlu k)
    have hg' : 4 * (a k : ℝ) ≤ a (k + 1) := by exact_mod_cast hg k
    have hwidth : 2 ≤ (u k - l k) * a (k + 1) := by
      calc
        2 ≤ 4 * ((u k - l k) * a k) := by linarith
        _ = (u k - l k) * (4 * a k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hg' hdiff
    apply (div_le_iff₀ (hp _)).2
    dsimp [u] at ⊢
    linarith only [hj₂, hwidth, sub_mul (u k) (l k) (a (k + 1) : ℝ),
      mul_comm (l k) (a (k + 1) : ℝ)]
  have hl : Monotone l := monotone_nat_of_le_succ fun k => (hnest k).1
  have hu : Antitone u := antitone_nat_of_succ_le fun k => (hnest k).2
  have hbound (k : ℕ) : ∀ x ∈ Set.range l, x ≤ u k := by
    rintro _ ⟨i, rfl⟩
    rcases le_total i k with hik | hki
    · exact (hl hik).trans (hlu k)
    · exact (hlu i).trans (hu hki)
  refine ⟨sSup (Set.range l), fun k => ?_⟩
  have hlo := le_csSup ⟨u 0, hbound 0⟩ (Set.mem_range_self k)
  have hhi := csSup_le (Set.range_nonempty l) (hbound k)
  have h₁ := (div_le_iff₀ (hp k)).1 hlo
  have h₂ := (le_div_iff₀ (hp k)).1 hhi
  have hfloor : ⌊sSup (Set.range l) * (a k : ℝ)⌋ = j k :=
    Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [Int.fract, hfloor]
  exact ⟨by linarith, by linarith⟩

private noncomputable def quarterColor (θ : ℝ) (b : ℕ) : Fin 4 :=
  ⟨⌊4 * Int.fract (θ * b)⌋₊, (Nat.floor_lt (by positivity)).2 (by
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one (θ * b)) (show (0 : ℝ) < 4 by norm_num))⟩

private theorem quarterColor_add_ne (θ : ℝ) (b a : ℕ)
    (hl : 1 / 4 ≤ Int.fract (θ * a)) (hu : Int.fract (θ * a) ≤ 3 / 4) :
    quarterColor θ (b + a) ≠ quarterColor θ b := by
  intro he
  have hfin := congrArg Fin.val he
  change ⌊4 * Int.fract (θ * ((b + a : ℕ) : ℝ))⌋₊ = ⌊4 * Int.fract (θ * b)⌋₊ at hfin
  push_cast at hfin
  rw [mul_add] at hfin
  have hbefore := Nat.floor_le (show 0 ≤ 4 * Int.fract (θ * b) by positivity)
  have hafter := Nat.floor_le (show 0 ≤ 4 * Int.fract (θ * b + θ * a) by positivity)
  have hbefore' := Nat.lt_floor_add_one (4 * Int.fract (θ * b))
  have hafter' := Nat.lt_floor_add_one (4 * Int.fract (θ * b + θ * a))
  rw [hfin] at hafter hafter'
  rcases Int.fract_add_eq_or (θ * b) (θ * a) with h | h <;> linarith

private theorem stride_le (a : ℕ → ℕ) {q : ℝ} (hq : 0 ≤ q)
    (ha : ∀ k, q * a k ≤ a (k + 1)) (i m : ℕ) : q ^ m * a i ≤ a (i + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hq).trans (ha (i + m))

@[expose] public section

/-- Erdős Problem 894: for every lacunary sequence of positive integers `a_k` (some `ε > 0` has
`a_{k+1} ≥ (1 + ε) a_k` for all `k`) there is a coloring of `ℕ` with finitely many colors and no
two integers of the same color whose difference is some `a_k`. -/
def lacunaryDifferenceColoring : Prop :=
  ∀ a : ℕ → ℕ, (∀ k, 0 < a k) → (∃ ε : ℝ, 0 < ε ∧ ∀ k, (1 + ε) * a k ≤ a (k + 1)) →
    ∃ (r : ℕ) (col : ℕ → Fin r), ∀ b k, col (b + a k) ≠ col b

/-- **Finite colorings avoiding lacunary differences (Erdős Problem 894).** For a sequence of
positive integers whose successive ratios are bounded below by a fixed number greater than one,
there is a finite coloring of `ℕ` in which `b` and `b + a k` have different colors for all `b`
and `k`.

Source: T. F. Bloom, Erdős Problems, Problem #894, https://www.erdosproblems.com/894;
Peres and Schlag, §1, using Katznelson's coloring by arcs. -/
public theorem lacunaryDifferenceColoring_holds : lacunaryDifferenceColoring := by
  intro a ha hg
  obtain ⟨ε, hε, hg⟩ := hg
  have hq : 1 < 1 + ε := by linarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (4 : ℝ) hq
  have hm₀ : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    subst m
    norm_num at hm
  let seq (i : Fin m) (k : ℕ) := a (i.val + m * k)
  have hseq (i : Fin m) (k : ℕ) : 4 * seq i k ≤ seq i (k + 1) := by
    have hstride := stride_le a (by linarith : 0 ≤ 1 + ε) hg (i.val + m * k) m
    have hindex : i.val + m * (k + 1) = i.val + m * k + m := by ring
    simp only [seq, hindex]
    exact_mod_cast (mul_le_mul_of_nonneg_right hm.le (Nat.cast_nonneg (a (i.val + m * k)))).trans
      hstride
  choose θ hθ using fun i : Fin m =>
    exists_fract_between_quarters_of_four_mul_le (seq i) (fun k => ha _) (hseq i)
  let enc := Fintype.equivFin (Fin m → Fin 4)
  refine ⟨_, fun b => enc (fun i => quarterColor (θ i) b), fun b k hc => ?_⟩
  let i : Fin m := ⟨k % m, Nat.mod_lt k hm₀⟩
  have hk : seq i (k / m) = a k := congrArg a (Nat.mod_add_div k m)
  obtain ⟨hl, hu⟩ := hθ i (k / m)
  rw [hk] at hl hu
  exact quarterColor_add_ne (θ i) b (a k) hl hu (congrFun (enc.injective hc) i)

end

end MathlibExt.NumberTheory.LacunaryDifferenceColoringErdosProblem894Wanted
