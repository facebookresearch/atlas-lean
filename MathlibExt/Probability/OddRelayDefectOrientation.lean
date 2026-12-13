/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic

/-!
# Oriented idle-site law of a congested relay ring

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares finite probability laws through
event probabilities. The optimal oriented relay schedule and its forced idle-site frequencies are
local.
-/

@[expose] public section

namespace MathlibExt.Probability.OddRelayDefectOrientation
open Finset
open scoped Fin.NatCast

private abbrev RingSite (m : ℕ) := Fin (m+m+1)
private def onEdge {m : ℕ} (s j : RingSite m) : Prop := (j-s).val%2=1
private instance {m} (s j : RingSite m) : Decidable (onEdge s j) :=
  inferInstanceAs (Decidable (_%2=1))
private theorem edge_step {m} (s j : RingSite m) :
    onEdge s j ↔ j≠s ∧ ¬onEdge s (j-1) := by
  let u := j-1-s
  have step : j-s = u+1 := by dsimp [u]; abel
  have eq : j≠s ↔ (j-s).val≠0 := by rw [ne_eq,ne_eq,Fin.val_eq_zero_iff,sub_eq_zero]
  change (j-s).val%2=1 ↔ _ ∧ ¬u.val%2=1
  rw [eq,step,Fin.val_add_one]; split_ifs with e
  · simp
  · omega

/-- **Binary word with one idle relay and a prescribed idle bit.**
On the ring with $2m+1$ labeled sites, place a chosen bit at site $s$. The next site
sends one, the following site sends zero, and continue alternating back to $s$. Every
one immediately followed by zero forms a handshake; these disjoint pairs leave $s$ idle.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan considers distributions on finite outcomes.
These specific relay words are defined here. -/
def schedule {m : ℕ} (s : Fin (m + m + 1)) (b : Bool) (j : Fin (m + m + 1)) : Bool :=
  if j=s then b else decide ((j-s).val%2=1)

private theorem lastOff {m : ℕ} (s : RingSite m) : ¬onEdge s (s-1) := by
  have neg : -(1:RingSite m) = Fin.last (m+m) := by
    exact neg_eq_of_add_eq_zero_left (Fin.last_add_one _)
  dsimp only [onEdge]; rw [show s-1-s= -(1:RingSite m) by abel,neg,Fin.val_last]; omega

private theorem detects {m} (s j : RingSite m) (b : Bool) :
    schedule (m := m) s b j=true ∧ schedule (m := m) s b (j+1)=false ↔ onEdge s j := by
  have cur := edge_step s j; have next := edge_step s (j+1); rw [add_sub_cancel_right] at next
  change (if j=s then b else decide (onEdge s j))=true ∧
    (if j+1=s then b else decide (onEdge s (j+1)))=false ↔ onEdge s j
  have off : j+1=s → ¬onEdge s j := by
    intro h; have fj : j=s-1 := by rw [← h]; abel
    rw [fj]; exact lastOff s
  by_cases e : j=s <;> by_cases f : j+1=s <;> cases b <;>
    simp [e,f] at * <;> grind


private theorem odd_zero {m : ℕ} (v : RingSite m → ℝ) (alt : ∀ j, v j + v (j - 1) = 0) : ∀ j, v
    j = 0 := by
  have walk (n : ℕ) : v (n : RingSite m) = if n%2=0 then v 0 else -v 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]; have h := alt ((n : RingSite m)+1); rw [add_sub_cancel_right,ih] at h
      by_cases e : n%2=0 <;> simp only [e,ite_true,ite_false] at h <;>
        split_ifs <;> first | omega | linarith
  have loop := walk (m+m+1); have endp : ((m+m+1:ℕ) : RingSite m)=0 := Fin.natCast_self _
  rw [endp,ite_eq_right (by omega)] at loop
  intro j; have t := walk j.val; rw [Fin.cast_val_eq_self] at t
  have zero : v 0=0 := by linarith only [loop]
  simpa [zero] using t

/-- **Crowded directional handshakes fix the side of the idle relay.**
Consider an odd ring of at least five sites with unequal prescribed sending probabilities
$p_i$ in $[0,1]$. A handshake is a one at $i$ followed by a zero at the next site. Its
separate capacity is $c_i=\min(p_i,1-p_{i+1})$. Suppose total capacity exceeds the
$m$ handshakes that fit in a round. Scale every capacity to $e_i=mc_i/\sum c$.
The schedules with idle site $s$ and idle bit one or zero are assigned respectively
$p_s-e_s$ and $1-p_s-e_{s-1}$. These masses sum to one, give exactly the prescribed
sending margins and attain every target. Under any finite sampler with the given margins
meeting all the targets, the handshake masses and the two oriented idle frequencies
at every site must equal these same values. Thus no larger common factor is possible.
The proof does not need unequal probabilities or the five-site minimum; they isolate the
heterogeneous ring regime rather than uniform-seed or triangle schedules.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares finite laws by event masses. The
crowded ring schedule and forced oriented idle frequencies are proved here. -/
theorem crowded (m : ℕ) (_ring : 2 ≤ m) (p : Fin (m + m + 1) → ℝ) (_unequal : ∃ i j, p i ≠ p j)
    (site : ∀ i, p i ∈ Set.Icc 0 1) :
    let c := fun i ↦ min (p i) (1-p (i+1)); let C := ∑ i,c i
    let e := fun i ↦ (m:ℝ)/C*c i; let hi := fun i ↦ p i-e i; let lo := fun i ↦ 1-p i-e (i-1)
    let read := fun (event : (Fin (m+m+1) → Bool) → Bool) ↦ ∑ s : Fin (m+m+1),
      ((if event (schedule (m := m) s true) then hi s else 0) +
        (if event (schedule (m := m) s false) then lo s else 0))
    (m:ℝ)<C → (∀ i,0≤hi i ∧ 0≤lo i) ∧ (∑ s,(hi s+lo s))=1 ∧
      (∀ j,read (fun x ↦ x j)=p j ∧ read (fun x ↦ x j && !x (j+1))=e j) ∧
      ∀ (N : ℕ) (w : Fin N → ℝ) (x : Fin N → Fin (m+m+1) → Bool), (∀ a,0≤w a) →
        (∑ a,w a)=1 → (∀ j,(∑ a,if x a j then w a else 0)=p j) →
        (∀ j,e j≤∑ a,if x a j && !x a (j+1) then w a else 0) → ∀ j,
        (∑ a,if x a j && !x a (j+1) then w a else 0)=e j ∧
        (∑ a,if x a j && x a (j+1) then w a else 0)=hi j ∧
        (∑ a,if !x a j && !x a (j-1) then w a else 0)=lo j := by
  classical
  intro c C e hi lo read crowd
  have pc : 0<C := lt_of_le_of_lt (Nat.cast_nonneg m) crowd
  have fit (j) : 0≤e j ∧ e j≤p j ∧ e j≤1-p (j+1) := by
    have posc : 0≤c j := le_min (site j).1 (by linarith only [(site (j+1)).2])
    have h := mul_le_of_le_one_left posc ((div_le_one pc).2 crowd.le)
    exact ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg _) pc.le) posc,
      h.trans (min_le_left ..),h.trans (min_le_right ..)⟩
  have sumE : ∑ j,e j=(m:ℝ) := by dsimp only [e]; rw [←mul_sum]; exact div_mul_cancel₀ _ pc.ne'
  have shift {T : Type} [AddCommMonoid T] (f : RingSite m → T) (s : RingSite m) :
      ∑ j,f (j+s) = ∑ j,f j := Equiv.sum_comp (Equiv.addRight s) f
  have tot : ∑ s,(hi s+lo s)=1 := by
    have ss : (∑ j,e (j-1))=(m:ℝ) := by simpa only [sub_eq_add_neg,sumE] using shift e (-1)
    simp only [hi,lo,sum_add_distrib,sum_sub_distrib,sumE,ss,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    push_cast; ring
  let T := fun i ↦ hi i+lo i
  let B := fun j ↦ ∑ s,if onEdge s j then T s else 0
  have edge (j) : B j=e j := by
    have pair (j) : B j+B (j-1)=1-T j := by
      dsimp only [B]; rw [←sum_add_distrib,←tot]; change _ = (∑ s,T s)-T j
      calc
        _ = ∑ s, (T s-(if s=j then T s else 0)) := by
          apply sum_congr rfl; intro s _; have a := edge_step s j
          by_cases h : j=s
          · subst j; have b := lastOff s
            simp [a,b]
          · split_ifs <;> grind
        _ = _ := by simp [sum_sub_distrib]
    have z := odd_zero (fun j ↦ B j-e j) (fun j ↦ by
      have h := pair j; dsimp [T,hi,lo] at h; linarith)
    linarith only [z j]
  have lp (j) : 0≤lo j := by
    have h := (fit (j-1)).2.2; simp at h; dsimp [lo]; linarith
  refine ⟨fun j ↦ ⟨sub_nonneg.mpr (fit j).2.1,lp j⟩,tot,fun j ↦ ⟨?_,?_⟩,?_⟩
  · dsimp only [read]
    have calc' (s : RingSite m) : (if schedule (m := m) s true j then hi s else 0) +
        (if schedule (m := m) s false j then lo s else 0) =
        (if onEdge s j then T s else 0)+(if s=j then hi s else 0) := by
      by_cases h : j=s
      · subst j; simp [schedule,onEdge]
      · by_cases e : (j-s).val%2=1 <;> simp [schedule,h,Ne.symm h,T,onEdge,e]
    simp only [calc',sum_add_distrib]; change B j+_=p j; simp [edge,hi]
  · dsimp only [read]
    simp only [Bool.and_eq_true,Bool.not_eq_true',detects]; dsimp only [B] at edge
    rw [← edge j]; apply sum_congr rfl; intro s _; dsimp [T]; split_ifs <;> grind
  · intro N w x weights norm margins lower
    let hit := fun a (j : RingSite m) ↦ x a j && !x a (j+1)
    let H := fun j ↦ ∑ a, if hit a j then w a else 0
    have per (a : Fin N) : (∑ j,if hit a j then (1:ℕ) else 0)≤m := by
      let f := fun j ↦ if hit a j then 1 else (0:ℕ)
      have truth (a b c : Bool) : (if a && !b then 1 else 0)+(if b && !c then 1 else 0)≤1 := by
        cases a <;> cases b <;> cases c <;> decide
      have z (j) : f j+f (j+1)≤1 := truth _ _ _
      have b := sum_le_sum (s := univ) (fun j _ ↦ z j); rw [sum_add_distrib,shift f 1] at b
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_one] at b
      change (∑ j,f j)+(∑ j,f j) ≤ m+m+1 at b
      change (∑ j,f j)≤m; omega
    have bound : (∑ j,H j)≤(m:ℝ) := by
      dsimp only [H]; rw [sum_comm,←mul_one (m:ℝ),←norm,mul_sum]; apply sum_le_sum; intro a _
      have eq (j) : (if hit a j then w a else 0)=(if hit a j then (1:ℝ) else 0)*w a := by
        split_ifs <;> ring
      simp only [eq,←sum_mul]; apply mul_le_mul_of_nonneg_right _ (weights a); exact_mod_cast per a
    have he := (sum_eq_sum_iff_of_le (s := univ) (fun j _ ↦ lower j)).1
      (le_antisymm (sum_le_sum (fun j _ ↦ lower j)) (by rw [sumE]; exact bound))
    intro j; have hj := he j (mem_univ _); have hp := he (j-1) (mem_univ _)
    rw [sub_add_cancel] at hp
    refine ⟨hj.symm,?_,?_⟩
    · dsimp only [hi]; rw [hj,←margins j,←sum_sub_distrib]; apply sum_congr rfl; intro a _
      cases x a j <;> cases x a (j+1) <;> simp
    · dsimp only [lo]; rw [hp,←margins j,←norm,←sum_sub_distrib,←sum_sub_distrib]
      apply sum_congr rfl; intro a _
      cases x a j <;> cases x a (j-1) <;> simp

end MathlibExt.Probability.OddRelayDefectOrientation
