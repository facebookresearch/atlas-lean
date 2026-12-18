/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

namespace InformationTheory
open Finset Real Set

private def flips {n : ℕ} (x : Fin (n + 1) → Bool) (i : Fin n) := xor (x i.castSucc) (x i.succ)

private def restore {n : ℕ} (b : Bool) (z : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.induction b fun i v => xor v (z i)

private def splitPath (n : ℕ) : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun x := (x 0, flips x)
  invFun bz := restore bz.1 bz.2
  left_inv x := by
    funext i;induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      change xor (restore (x 0) (flips x) i.castSucc) (flips x i) = x i.succ
      change restore (x 0) (flips x) i.castSucc = x i.castSucc at ih
      rw [ih];unfold flips;cases x i.castSucc <;> cases x i.succ <;> rfl
  right_inv bz := by
    rcases bz with ⟨b,z⟩;apply Prod.ext
    · rfl
    · funext i;change xor (restore b z i.castSucc) (xor (restore b z i.castSucc) (z i))=z i
      cases restore b z i.castSucc <;> cases z i <;> rfl

private lemma log_pair {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 ≤ w) :
    w*log (w/(u+v)) ≤ (w/2)*log ((w/2)/u)+(w/2)*log ((w/2)/v) := by
  rcases hw.eq_or_lt with eq | pos
  · rw [←eq];simp
  have h : 2*log ((u+v)/2) ≥ log u + log v := by
    rw [←log_mul hu.ne' hv.ne',two_mul,← log_mul (by positivity) (by positivity)]
    apply log_le_log (mul_pos hu hv);nlinarith only [sq_nonneg (u-v)]
  rw [log_div (by positivity) (by norm_num)] at h
  rw [log_div pos.ne' (add_pos hu hv).ne',log_div (by positivity) hu.ne',
    log_div (by positivity) hv.ne',log_div pos.ne' (by norm_num)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) pos.le]

/-- **Minimax redundancy of the symmetric binary Markov chain with a fair start equals that of its
i.i.d. flip sequence.**
For a fair initial bit followed by $n$ transitions of common flip probability $p$, every
uniform upper bound on expected log loss relative to the true law is achievable on paths
if and only if it is achievable on $n$ independent Bernoulli flips. Use natural logarithms
and strictly positive normalized coding distributions. The comparison is exact at every block
length and includes deterministic transitions.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part II, Exercise II.17(b), p. 270, asks for asymptotic minimax redundancy
of a symmetric binary chain. The exact finite-block reduction to the Bernoulli family is
proved here, not the logarithmic redundancy asymptotic for that family.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem markov_innovation_redundancy (n : ℕ) (r : ℝ) :
    let B := Fin n → Bool
    let X := Fin (n + 1) → Bool
    let W := fun (p : ℝ) (z : B) => ∏ i, if z i then p else 1-p
    let M := fun (p : ℝ) (x : X) => W p (fun i => xor (x i.castSucc) (x i.succ))/2
    (∃ q : X → ℝ, (∀ x, 0 < q x) ∧ (∑ x,q x) = 1 ∧
      ∀ p ∈ Icc (0:ℝ) 1, ∑ x, M p x*log (M p x/q x) ≤ r) ↔
    (∃ u : B → ℝ, (∀ z, 0 < u z) ∧ (∑ z,u z) = 1 ∧
      ∀ p ∈ Icc (0:ℝ) 1, ∑ z, W p z*log (W p z/u z) ≤ r) := by
  classical
  -- A path code induces a flip code by summing over the starting bit; the reverse construction
  -- splits each flip-code mass evenly.
  intro B X W M
  let e := splitPath n
  have sumX (f : X → ℝ) : (∑ x,f x) = ∑ z : B, (f (e.symm (true,z))+f (e.symm (false,z))) := by
    rw [← e.symm.sum_comp f,Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib]
  have inv (b : Bool) (z : B) : flips (e.symm (b,z)) = z :=
    congrArg Prod.snd (e.apply_symm_apply (b,z))
  have mass (p : ℝ) (b : Bool) (z : B) : M p (e.symm (b,z))=W p z/2 := by
    change W p (flips _) / 2 = _;rw [inv]
  constructor
  · rintro ⟨q,hq,qn,rad⟩
    let u := fun z : B => q (e.symm (true,z))+q (e.symm (false,z))
    refine ⟨u,fun z => add_pos (hq _) (hq _),(sumX q).symm.trans qn,?_⟩
    intro p hp
    have hh := rad p hp;rw [sumX] at hh;simp only [mass] at hh
    apply LE.le.trans _ hh;apply sum_le_sum;intro z _
    apply log_pair (hq _) (hq _);exact prod_nonneg fun i _ => by split_ifs <;> linarith [hp.1,hp.2]
  · rintro ⟨u,hu,un,rad⟩
    let q := fun x : X => u (flips x)/2
    have he (b : Bool) (z : B) : q (e.symm (b,z))=u z/2 := by dsimp only [q];rw [inv]
    refine ⟨q,fun x => div_pos (hu _) (by norm_num),?_,?_⟩
    · rw [sumX];simp only [he];simpa only [add_halves] using un
    · intro p hp;rw [sumX];simp only [he,mass]
      convert rad p hp using 1
      apply sum_congr rfl;intro z _
      rw [div_div_div_cancel_right₀ (by norm_num : (2:ℝ)≠0)];ring

end InformationTheory
