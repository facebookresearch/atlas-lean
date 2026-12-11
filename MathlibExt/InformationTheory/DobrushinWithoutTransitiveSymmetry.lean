/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field

public section

open scoped BigOperators ENNReal

namespace InformationTheory

private theorem distinct_atom_law (A : Type*) [Finite A] [Nonempty A] :
    ∃ p : PMF A, Function.Injective (fun a => p a) ∧ ∀ a, p a ≠ 0 := by
  classical
  let _ := Fintype.ofFinite A
  let e := Fintype.equivFin A
  let w (a : A) : ℝ := ((e a).val : ℝ) + 1
  let z : ℝ := ∑ a, w a
  have hw (a : A) : 0 < w a := by dsimp [w]; positivity
  have hz : 0 < z :=
    Finset.sum_pos (fun a _ => hw a) Finset.univ_nonempty
  have hsum : (∑ a, w a / z) = 1 := by
    rw [← Finset.sum_div]
    exact div_self hz.ne'
  let p : PMF A := PMF.ofFintype (fun a => ENNReal.ofReal (w a / z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => (div_pos (hw a) hz).le),
      hsum, ENNReal.ofReal_one])
  have hp (a : A) : (p a).toReal = w a / z := ENNReal.toReal_ofReal (div_pos (hw a) hz).le
  refine ⟨p, ?_, ?_⟩
  · intro a b hab
    have h := congrArg ENNReal.toReal hab
    change (p a).toReal = (p b).toReal at h
    rw [hp a, hp b] at h
    have hwab : w a = w b := by
      calc
        w a = (w a / z) * z := (div_mul_cancel₀ _ hz.ne').symm
        _ = (w b / z) * z := congrArg (fun v : ℝ => v * z) h
        _ = w b := div_mul_cancel₀ _ hz.ne'
    have he : ((e a).val : ℝ) = ((e b).val : ℝ) := by
      dsimp only [w] at hwab
      linarith
    apply e.injective
    apply Fin.ext
    exact_mod_cast he
  · intro a ha
    have h := hp a
    rw [ha, ENNReal.toReal_zero] at h
    exact (div_pos (hw a) hz).ne' h.symm

variable {H K : Type*} [AddCommGroup H] [AddCommGroup K] [DecidableEq K]

private def bump (t : H) (i j : K) : H := if i = 0 ∧ j = 0 then t else 0

private def entry (t : H) (x y : H × K) : H × K :=
  (x.1 + y.1 + bump t x.2 y.2, x.2 + y.2)

private theorem entry_comm (t : H) (x y : H × K) : entry t x y = entry t y x := by
  have h : bump t x.2 y.2 = bump t y.2 x.2 := by simp only [bump, and_comm]
  apply Prod.ext
  · change x.1 + y.1 + bump t x.2 y.2 = y.1 + x.1 + bump t y.2 x.2
    rw [h, add_comm x.1 y.1]
  · exact add_comm _ _

private def entryPerm (t : H) (x : H × K) : Equiv.Perm (H × K) where
  toFun := entry t x
  invFun z := (z.1 - x.1 - bump t x.2 (z.2 - x.2), z.2 - x.2)
  left_inv := by
    rintro ⟨u, i⟩
    apply Prod.ext
    · change (x.1 + u + bump t x.2 i) - x.1 -
          bump t x.2 (x.2 + i - x.2) = u
      rw [show x.2 + i - x.2 = i by abel]
      abel
    · change x.2 + i - x.2 = i
      abel
  right_inv := by
    rintro ⟨v, j⟩
    apply Prod.ext
    · change x.1 + (v - x.1 - bump t x.2 (j - x.2)) +
          bump t x.2 (j - x.2) = v
      abel
    · change x.2 + (j - x.2) = j
      abel

private theorem cannot_move {t : H} {s : K} (ht : t ≠ 0) (hs : s + s ≠ 0)
    (f g : H × K → H × K)
    (h : ∀ x y, entry t (f x) (g y) = entry t x y) :
    f (0, 0) ≠ (0, s) := by
  let a : H × K := (0, 0)
  let b : H × K := (0, s)
  have hs0 : s ≠ 0 := by
    intro hz
    exact hs (by simp [hz])
  intro hbad
  change f a = b at hbad
  have ha (y : H × K) : entry t b (g y) = entry t a y := by
    simpa only [hbad] using h a y
  -- The proposed image of the zero row determines both components of g.
  have hfirst (y : H × K) :
      (g y).1 = y.1 + (if y.2 = 0 then t else 0) := by
    simpa [entry, bump, a, b, hs0] using congrArg Prod.fst (ha y)
  have hsecond (y : H × K) : s + (g y).2 = y.2 := by
    simpa [entry, a, b] using congrArg Prod.snd (ha y)
  have hgb : (g b).2 = 0 := by
    have h' : s + (g b).2 = s + 0 := by simpa [b] using hsecond b
    exact add_left_cancel h'
  have hfb : (f b).2 = s + s := by
    have h' := congrArg Prod.snd (h b b)
    change (f b).2 + (g b).2 = s + s at h'
    simpa only [hgb, add_zero] using h'
  have hfn : (f b).2 ≠ 0 := hfb ▸ hs
  -- Neither b nor f(b) lies in the modified row block. Thus g would
  -- have to shift the H-coordinate by the same amount in every column.
  have hb (y : H × K) : (f b).1 + (g y).1 = y.1 := by
    have h' := congrArg Prod.fst (h b y)
    change (f b).1 + (g y).1 + bump t (f b).2 (g y).2 =
      (0 : H) + y.1 + bump t s y.2 at h'
    simpa [bump, hfn, hs0] using h'
  have ga : (g a).1 = t := by simpa [a] using hfirst a
  have gb : (g b).1 = 0 := by simpa [b, hs0] using hfirst b
  have fb : (f b).1 = 0 := by
    have h' := hb b
    change (f b).1 + (g b).1 = 0 at h'
    simpa [gb] using h'
  have h' := hb a
  change (f b).1 + (g a).1 = 0 at h'
  exact ht (by simpa [fb, ga] using h')

omit [DecidableEq K] in
/-- **Square Dobrushin symmetry need not imply transitivity on either alphabet.**
Let $H,K$ be finite abelian groups, with $t\ne0$ in $H$
and $s+s\ne0$ in $K$. On $H\times K$ there is a square channel whose
rows and columns are all permutations of a common full-support probability
law with distinct atom masses. Nevertheless no simultaneous permutation
of the two alphabets preserving all channel entries can send $(0,0)$ to
$(0,s)$ on either alphabet.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
§19.4, p. 384, the two nonimplications following (19.21), with the
channel-symmetry criterion (19.16), p. 382. The source proves the separation
with a five-symbol example. The family on $H\times K$ and its marked-pair
obstruction are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem dobrushin_without_transitive_symmetry [Finite H] [Finite K]
    (t : H) (s : K) (ht : t ≠ 0) (hs : s + s ≠ 0) :
    ∃ (p : PMF (H × K)) (W : H × K → PMF (H × K)),
      Function.Injective (fun z => p z) ∧ (∀ z, p z ≠ 0) ∧
      (∀ x, ∃ e : Equiv.Perm (H × K), ∀ y, W x y = p (e y)) ∧
      (∀ y, ∃ e : Equiv.Perm (H × K), ∀ x, W x y = p (e x)) ∧
      ∀ f g : Equiv.Perm (H × K), (∀ x y, W (f x) (g y) = W x y) →
        f (0, 0) ≠ (0, s) ∧ g (0, 0) ≠ (0, s) := by
  classical
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite K
  obtain ⟨p, hp, hpos⟩ := distinct_atom_law (H × K)
  let W (x : H × K) : PMF (H × K) := PMF.ofFintype (fun y => p (entry t x y)) (by
    calc
      (∑ y, p (entry t x y)) = ∑ y, p y := Equiv.sum_comp (entryPerm t x) (fun y => p y)
      _ = 1 := by simpa only [tsum_fintype] using p.tsum_coe)
  have hW (x y : H × K) : W x y = p (entry t x y) := rfl
  refine ⟨p, W, hp, hpos, ?_, ?_, ?_⟩
  · intro x
    exact ⟨entryPerm t x, hW x⟩
  · intro y
    refine ⟨entryPerm t y, fun x => ?_⟩
    exact (hW x y).trans (congrArg (fun v => p v) (entry_comm t x y))
  · intro f g h
    have hfg (x y : H × K) : entry t (f x) (g y) = entry t x y :=
      hp (by simpa only [hW] using h x y)
    refine ⟨cannot_move ht hs f g hfg, cannot_move ht hs g f ?_⟩
    intro x y
    exact (entry_comm t (g x) (f y)).trans ((hfg y x).trans (entry_comm t y x))

end InformationTheory
