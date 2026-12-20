/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Budgeting bonuses for lone and joint volunteers -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.VolunteerContingentPayroll
open Finset

/-- **Expected payoff from an independent volunteering decision.** For real $b,c,A,D,t,x$,
`payoff b c A D t x` $=x(b-c+tA+(1-t)D)+(1-x)(1-t)b$. For $t,x\in[0,1]$ this is the expected
payoff of a player who volunteers with probability $x$ against rivals who all abstain with
joint probability $t$, when helping costs $c$, a service worth $b$ to each person is supplied
if at least one helps, a lone helper gets a bonus $A$, each of several helpers gets $D$, and
nonvolunteers get no bonus.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.7, p. 95, describes volunteering
for a shared benefit. The two contingent bonuses are specified here. -/
def payoff (b c A D t x : ℝ) := x * (b - c + t * A + (1 - t) * D) + (1 - x) * b * (1 - t)

/-- **The cheapest cash ceiling equalizes the lone and full-team bonus bills.**
There are $N=n+2$ players, $0<c<b$, and target individual abstention $0<s<1$. Players
volunteer independently, player $i$ with probability $x_i\in[0,1]$, and player $i$ gets
`payoff` at joint rival abstention $\prod_{j\ne i}(1-x_j)$ and own probability $x_i$; in an
equilibrium no player gains by switching to any probability in $[0,1]$. Write $t=s^{N-1}$ and
assume $g=c-bt>0$. For every real pair $(A,D)$, everyone volunteering with probability $1-s$
is an equilibrium exactly when $tA+(1-t)D=g$. With $k$ helpers the sponsor pays $0$ if $k=0$,
$A$ if $k=1$ and $kD$ if $k\ge 2$. Among all real pairs making that profile an equilibrium
(in particular the nonnegative ones), the least possible largest payroll over $k=0,\dots,N$ is
$K=Ng/(1+(N-1)t)$, and only $A=K$, $D=K/N$ attains it. For this contract every equilibrium,
symmetric or not, has failure probability $\prod_i(1-x_i)$ at most $s^N$, and the symmetric
target attains that maximum.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.7, p. 95, asks for symmetric mixed
play without bonuses. The contract and the funding and reliability bounds are derived here. -/
theorem contract (n : ℕ) (b c s : ℝ) (cheap : 0 < c ∧ c < b) (sr : s ∈ Set.Ioo (0 : ℝ) 1)
    (fund : b * s ^ (n + 1) < c) : let N : ℝ := n + 2; let T := s ^ (n + 1); let g := c - b * T
    let d := g / (1 + (N - 1) * T); let K := N * d; let I := Set.Icc (0 : ℝ) 1
    let none := fun (x : Fin (n + 2) → ℝ) i => ∏ j ∈ univ.erase i, (1 - x j)
    let eq := fun (A D : ℝ) (x : Fin (n + 2) → ℝ) => ∀ i, x i ∈ I ∧
      ∀ z ∈ I, payoff b c A D (none x i) z≤payoff b c A D (none x i) (x i)
    let target := fun _ : Fin (n + 2) => 1 - s
    let bill := fun (A D : ℝ) (k : ℕ) => if k=0 then 0 else if k=1 then A else k * D
    (∀ A D : ℝ, eq A D target ↔ T * A + (1 - T) * D=g) ∧ eq K d target ∧
      (∀ A D : ℝ, eq A D target → ∀ M : ℝ,
        (∀ k≤n + 2, bill A D k≤M) → K≤M ∧ (M=K → A=K ∧ D=d)) ∧
      (∀ k≤n + 2, bill K d k≤K) ∧
      IsGreatest {v : ℝ | ∃ x, eq K d x ∧ v=∏ i, (1 - x i)} (s ^ (n + 2)) := by
  intro N T g d K I none eq target bill
  have tn : 0<T := pow_pos sr.1 _
  have tl : T<1 := pow_lt_one₀ sr.1.le sr.2 (by omega)
  have sp : 0<1 - s := sub_pos.mpr sr.2
  have np : 1<N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have den : 0<1 + (N - 1) * T := by nlinarith only [mul_pos (sub_pos.mpr np) tn]
  have dp : 0<d := div_pos (sub_pos.mpr fund) den
  have dk : d * (1 + (N - 1) * T)=g := div_mul_cancel₀ _ den.ne'
  have zero : (0 : ℝ) ∈ I := ⟨le_rfl, by norm_num⟩
  have one : (1 : ℝ) ∈ I := ⟨by norm_num, le_rfl⟩
  have pure i : none target i=T := by simp [none, target, T, card_erase_of_mem]
  have linear A D t x z : payoff b c A D t z - payoff b c A D t x=
      (z - x) * (b * t - c + t * A + (1 - t) * D) := by dsimp [payoff]; ring
  have tests A D : eq A D target ↔ T * A + (1 - T) * D=g := by
    constructor
    · intro h; have l := (h 0).2 0 zero; have r := (h 0).2 1 one
      rw [pure] at l r
      change payoff _ _ _ _ _ _≤payoff _ _ _ _ _ (1 - s) at l r
      have p := linear A D T (1 - s) 0; have q := linear A D T (1 - s) 1
      dsimp [g]; by_contra ne; rcases lt_or_gt_of_ne ne with neg|pos
      · have v : b * T - c + T * A + (1 - T) * D<0 := by linarith
        nlinarith only [p, l, mul_neg_of_pos_of_neg sp v]
      · nlinarith only [q, r, mul_pos sr.1 (show 0<b * T - c + T * A + (1 - T) * D by linarith)]
    · intro e i; rw [pure]; refine ⟨⟨sp.le, by dsimp [target]; linarith [sr.1]⟩, ?_⟩
      intro z _; have coef : b * T - c + T * A + (1 - T) * D=0 := by dsimp [g] at e; linarith
      have id := linear A D T (target i) z; rw [coef, mul_zero] at id; linarith
  have tie : T * K + (1 - T) * d=g := by dsimp [K]; nlinarith only [dk]
  have good := (tests K d).2 tie
  have slope : 0<b + K - d := by
    dsimp [K]; nlinarith only [cheap.1, cheap.2, mul_pos (sub_pos.mpr np) dp]
  refine ⟨tests, good, ?_, ?_,⟨?_, ?_⟩⟩
  · intro A D h M cap
    have ca : A≤M := by simpa [bill] using cap 1 (by omega)
    have cd : N * D≤M := by simpa [bill, N, Nat.add_assoc] using cap (n + 2) le_rfl
    have e := (tests A D).1 h
    have km : K≤M := by
      by_contra! short; have l : A<K := ca.trans_lt short
      have r : D<d := by by_contra! le; dsimp [K] at short; nlinarith only [cd, short,
        mul_le_mul_of_nonneg_left le (by linarith only [np] : 0≤N)]
      nlinarith only [e, tie, mul_lt_mul_of_pos_left l tn,
        mul_lt_mul_of_pos_left r (sub_pos.mpr tl)]
    refine ⟨km, ?_⟩; rintro rfl
    have vd : D≤d := by dsimp [K] at cd; exact le_of_mul_le_mul_left cd (by linarith only [np])
    constructor
    · by_contra ne; nlinarith only [e, tie, mul_lt_mul_of_pos_left (lt_of_le_of_ne ca ne) tn,
          mul_le_mul_of_nonneg_left vd (sub_nonneg.mpr tl.le)]
    · by_contra ne; nlinarith only [e, tie, mul_le_mul_of_nonneg_left ca tn.le,
          mul_lt_mul_of_pos_left (lt_of_le_of_ne vd ne) (sub_pos.mpr tl)]
  · intro k hk; dsimp only [bill]; split_ifs
    · dsimp [K]; positivity
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right (by dsimp [N]; exact_mod_cast hk) dp.le
  · exact ⟨target, good, by simp [target]⟩
  · rintro _ ⟨x, h, rfl⟩
    by_cases full : ∃ i, x i=1
    · obtain ⟨i, e⟩ := full
      rw [← mul_prod_erase univ (fun j => 1 - x j) (mem_univ i), e]
      simp only [sub_self, zero_mul]
      exact pow_nonneg sr.1.le _
    have upper i : x i<1 := lt_of_le_of_ne (h i).1.2 (fun e => full ⟨i, e⟩)
    have grad t : b * t - c + t * K + (1 - t) * d=(t - T) * (b + K - d) := by
      dsimp [g] at tie; nlinarith only [tie]
    have below i : none x i≤T := by
      by_contra! gt; have v := (h i).2 1 one; have a := linear K d (none x i) (x i) 1
      rw [grad] at a
      nlinarith only [a, v, mul_pos (sub_pos.mpr (upper i)) (mul_pos (sub_pos.mpr gt) slope)]
    have large : ∃ i, 1 - s≤x i := by
      by_contra! no; let E := (univ : Finset (Fin (n + 2))).erase 0
      have ec : E.card=n + 1 := by simp [E, card_erase_of_mem]
      have ne : E.Nonempty := card_pos.mp (by rw [ec]; omega)
      have strict := prod_lt_prod_of_nonempty₀ (f := fun _ : Fin (n + 2) => s)
        (g := fun j => 1 - x j) (fun _ _ => sr.1) (fun j _ => by linarith [no j]) ne
      simp only [prod_const, ec] at strict; exact (not_lt_of_ge (below 0)) strict
    obtain ⟨i, hi⟩ := large
    rw [← mul_prod_erase univ (fun j => 1 - x j) (mem_univ i), pow_succ s (n + 1)]
    change (1 - x i) * none x i≤T * s
    nlinarith only [mul_le_mul_of_nonneg_left (below i) (sub_nonneg.mpr (h i).1.2),
      mul_le_mul_of_nonneg_right (show 1 - x i≤s by linarith only [hi]) tn.le]

end MathlibExt.GameTheory.VolunteerContingentPayroll
