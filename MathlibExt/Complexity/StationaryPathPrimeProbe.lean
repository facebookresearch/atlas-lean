/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private lemma primeProbe {a b c d e f g h : ℕ}
    (eq : 3 ^ a * 5 ^ b * 13 ^ c * 11 ^ d = 3 ^ e * 5 ^ f * 13 ^ g * 11 ^ h) :
    a=e ∧ b=f ∧ c=g ∧ d=h := by
  have eval (p : ℕ) := congrArg (fun k : ℕ => k.factorization p) eq
  have clean (p a b c d : ℕ) : (3^a*5^b*13^c*11^d : ℕ).factorization p=
      a*(3:ℕ).factorization p+b*(5:ℕ).factorization p+
      c*(13:ℕ).factorization p+d*(11:ℕ).factorization p := by
    repeat rw [Nat.factorization_mul (by positivity) (by positivity)]
    simp [Nat.factorization_pow]
  have k p := (clean p a b c d).symm.trans ((eval p).trans (clean p e f g h))
  have pa := k 3; have pb := k 5; have pc := k 13; have pd := k 11
  norm_num [Nat.Prime.factorization (by decide : Nat.Prime 3),
    Nat.Prime.factorization (by decide : Nat.Prime 5),
    Nat.Prime.factorization (by decide : Nat.Prime 13),
    Nat.Prime.factorization (by decide : Nat.Prime 11),Finsupp.single_apply] at pa pb pc pd
  exact ⟨pa,pb,pc,pd⟩

/-- **One rational stationary binary chain separates all path likelihood types.**
Consider nonempty binary paths of the same length. A chain switches from zero to one
with probability $a$ and back with probability $b$, and starts in its stationary law.
Two paths have the same probability for every pair of interior rates if and only if
they do at the single pair $(3/16,5/16)$. Equivalently the paths have the same counts
of zero runs and one runs and the same counts of adjacent $00$ and $11$ pairs. The
criterion includes constant words and words whose endpoint bits differ.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Remark 9.11, p. 255, describes the stationary reversible bit-flip chain.
The one-probe criterion for path likelihoods across asymmetric stationary binary chains is
proved here. -/
theorem stationary_path_prime_probe (n : ℕ) (x y : Fin (n + 1) → Bool) :
    let C := fun (w : Fin (n+1) → Bool) (i j : Bool) =>
      #{t : Fin n | w t.castSucc=i ∧ w t.succ=j}
    let U := fun w => C w false true+(if w 0 then 1 else 0)
    let V := fun w => C w true false+(if w 0 then 0 else 1)
    let law := fun (a b : ℝ) (w : Fin (n+1) → Bool) =>
      ((if w 0 then a else b)/(a+b))*∏ t : Fin n,
        (if w t.castSucc then (if w t.succ then 1-b else b) else (if w t.succ then a else 1-a))
    let same := U x=U y ∧ V x=V y ∧ C x false false=C y false false ∧ C x true true=C y true true
    (law (3/16) (5/16) x=law (3/16) (5/16) y ↔ same) ∧
      ((∀ a∈Set.Ioo (0:ℝ) 1,∀ b∈Set.Ioo (0:ℝ) 1,law a b x=law a b y) ↔ same) := by
  classical
  intro C U V law same
  let W := Fin (n+1) → Bool
  let step := fun (A B D E : ℝ) (w : W) => ∏ t : Fin n,
    if w t.castSucc then (if w t.succ then E else B) else (if w t.succ then A else D)
  have fact (A B D E : ℝ) (w : W) : step A B D E w=
      A^(C w false true)*B^(C w true false)*D^(C w false false)*E^(C w true true) := by
    let v := fun (t : Fin n) i j (z : ℝ) => if w t.castSucc=i ∧ w t.succ=j then z else 1
    have prod i j z : (∏ t,v t i j z)=z^(C w i j) := by simp [v,prod_ite,C]
    rw [←prod,←prod,←prod,←prod,←prod_mul_distrib,←prod_mul_distrib,←prod_mul_distrib]
    apply prod_congr rfl; intro t _; dsimp only [v]; cases w t.castSucc <;> cases w t.succ <;> simp
  have withFirst A B D E w : (if w 0 then A else B)*step A B D E w=
      A^(U w)*B^(V w)*D^(C w false false)*E^(C w true true) := by
    rw [fact]; dsimp only [U,V]; cases h : w 0 <;> simp [pow_succ] <;> ring
  have form a b w : law a b w=
      (a^(U w)*b^(V w)*(1-a)^(C w false false)*(1-b)^(C w true true))/(a+b) := by
    rw [←withFirst]; change (_/(a+b))*step _ _ _ _ w=_; ring
  have probe w : law (3/16) (5/16) w=
      ((3^(U w)*5^(V w)*13^(C w false false)*11^(C w true true):ℕ):ℝ)/(8*16^n) := by
    push_cast; rw [←withFirst]; dsimp only [law]
    have z (t : Fin n) : (if w t.castSucc then (if w t.succ then 1-(5/16:ℝ) else 5/16)
        else (if w t.succ then 3/16 else 1-3/16))=
        (if w t.castSucc then (if w t.succ then 11 else 5)
          else (if w t.succ then 3 else 13))/16 := by
      cases h : w t.castSucc <;> cases h' : w t.succ <;> norm_num
    change ((if w 0 then (3/16:ℝ) else 5/16)/(3/16+5/16))*step (3/16) (5/16) (1-3/16) (1-5/16) w=_
    dsimp only [step]; simp_rw [z,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
    split_ifs <;> ring
  have forward (s : same) a b : law a b x=law a b y := by
    rw [form,form,s.1,s.2.1,s.2.2.1,s.2.2.2]
  have iff' : law (3/16) (5/16) x=law (3/16) (5/16) y ↔ same := by
    refine ⟨fun h => ?_,fun s => forward s _ _⟩
    rw [probe,probe,div_left_inj₀ (by positivity)] at h
    apply primeProbe; exact_mod_cast h
  exact ⟨iff',⟨fun h => iff'.mp (h _ (by constructor <;> norm_num) _ (by constructor <;> norm_num)),
    fun s a _ b _ => forward s a b⟩⟩

end MathlibExt.Probability
