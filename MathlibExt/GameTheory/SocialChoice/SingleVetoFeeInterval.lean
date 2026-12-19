/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Filing fees for single-use vetoes -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SingleVetoFeeInterval

/-- **Voter payoff on changing one veto filing.** The proposed outcome is that
$a$ files against the first item, $b$ against the second and all others abstain.
For voter $i$ let $x_i,y_i,z_i$ be the values of defeating the three items. With
the other filings held fixed, action zero abstains and actions one through three
file against the corresponding item, each at fee $f$. One filing defeats an item;
benefits accrue to the voter even when somebody else pays for the veto.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, describes alternative
individual choices. The filing mechanism and payoffs are specified here. -/
def pay {I : Type*} [DecidableEq I] (x y z : I → ℝ) (f : ℝ) (a b i : I) (j : Fin 4) :=
  (if i≠a ∨ j=1 then x i else 0) + (if i≠b ∨ j=2 then y i else 0)+
    (if j=3 then z i else 0) - (if j=0 then 0 else f)

/-- **The fees supporting the two named vetoes form an interval even across filer changes.**
Use three proposals and additive voter benefits. At positive fee $f$, two distinct
filers $a,b$ are stable exactly when each values its own veto at least at $f$ and
at least as much as the third veto; each other voter values that third veto at most
at $f$. If some filers work at one positive fee and possibly different filers work
at a higher fee, then some pair works at each intermediate fee. In an electorate
with three distinct members there are valuations where fees one and three both
work but no pair can implement the vetoes at both prices. Duplicate filings cannot
survive a positive fee, since one of their authors could withdraw without effect.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the unilateral
payoff comparison. The filing roles and fee interval are derived here. -/
theorem fees {I : Type*} [DecidableEq I] :
    let action := fun (a b i : I) => if i=a then (1 : Fin 4) else if i=b then 2 else 0
    let ok := fun (x y z : I → ℝ) f a b => a≠b ∧ ∀ i j,
      pay x y z f a b i j≤pay x y z f a b i (action a b i)
    (∀ x y z f, 0<f → ∀ a b, ok x y z f a b ↔ a≠b ∧
      f≤x a ∧ z a≤x a ∧ f≤y b ∧ z b≤y b ∧ ∀ i, i≠a → i≠b → z i≤f) ∧
      (∀ x y z L F H, 0<L → L≤F → F≤H → (∃ a b, ok x y z L a b) →
        (∃ a b, ok x y z H a b) → ∃ a b, ok x y z F a b) ∧
      ∀ a b c : I, a≠b → a≠c → b≠c → ∃ x y z : I → ℝ,
        ok x y z 1 a c ∧ ok x y z 3 b c ∧ ¬∃ i j, ok x y z 1 i j ∧ ok x y z 3 i j := by
  intro action ok
  have cert (x y z : I → ℝ) (f : ℝ) (fp : 0<f) (a b : I) : ok x y z f a b ↔ a≠b ∧
      f≤x a ∧ z a≤x a ∧ f≤y b ∧ z b≤y b ∧ ∀ i, i≠a → i≠b → z i≤f := by
    constructor
    · rintro ⟨ab, best⟩
      have a₀ := best a 0; have a₃ := best a 3; have b₀ := best b 0; have b₃ := best b 3
      simp [pay, action, ab, Ne.symm ab] at a₀ a₃ b₀ b₃
      refine ⟨ab, by linarith, by linarith, by linarith, by linarith, ?_⟩
      intro i ia ib; have h := best i 3; simp [pay, action, ia, ib] at h; linarith
    · rintro ⟨ab, ax, az, by', bz, rest⟩; refine ⟨ab, ?_⟩; intro i j
      by_cases ia : i=a
      · subst i; fin_cases j <;> simp [pay, action, ab] <;> linarith
      · by_cases ib : i=b
        · subst i; fin_cases j <;> simp [pay, action, ia] <;> linarith
        · have h := rest i ia ib; fin_cases j <;> simp [pay, action, ia, ib] <;> linarith
  refine ⟨cert, ?_, ?_⟩
  · rintro x y z L F H lp lf fh ⟨a, b, low⟩ ⟨u, v, high⟩
    have fp := lp.trans_le lf; have hp := fp.trans_le fh
    obtain ⟨ab, _, ax, _, by', outside⟩ := (cert _ _ _ _ lp _ _).1 low
    obtain ⟨uv, ux, uz, vy, vz, _⟩ := (cert _ _ _ _ hp _ _).1 high
    have free i (ia : i≠a) (ib : i≠b) : z i≤F := (outside i ia ib).trans lf
    by_cases ca : F<z a <;> by_cases cb : F<z b
    · exact ⟨a, b, (cert _ _ _ _ fp _ _).2 ⟨ab, ca.le.trans ax, ax, cb.le.trans by', by', free⟩⟩
    · have off i (ia : i≠a) : z i≤F := by
        by_cases ib : i=b
        · exact ib ▸ le_of_not_gt cb
        · exact free i ia ib
      by_cases av : a=v
      · exact ⟨u, v, (cert _ _ _ _ fp _ _).2 ⟨uv, fh.trans ux, uz, fh.trans vy, vz,
          fun i _ iv => off i (av ▸ iv)⟩⟩
      · exact ⟨a, v, (cert _ _ _ _ fp _ _).2 ⟨av, ca.le.trans ax, ax, fh.trans vy, vz,
          fun i ia _ => off i ia⟩⟩
    · have off i (ib : i≠b) : z i≤F := by
        by_cases ia : i=a
        · exact ia ▸ le_of_not_gt ca
        · exact free i ia ib
      by_cases bu : b=u
      · exact ⟨u, v, (cert _ _ _ _ fp _ _).2 ⟨uv, fh.trans ux, uz, fh.trans vy, vz,
          fun i iu _ => off i (bu ▸ iu)⟩⟩
      · exact ⟨u, b, (cert _ _ _ _ fp _ _).2 ⟨Ne.symm bu, fh.trans ux, uz, cb.le.trans by', by',
          fun i _ ib => off i ib⟩⟩
    · refine ⟨u, v, (cert _ _ _ _ fp _ _).2 ⟨uv, fh.trans ux, uz, fh.trans vy, vz, ?_⟩⟩
      intro i _ _; by_cases ia : i=a
      · exact ia ▸ le_of_not_gt ca
      · by_cases ib : i=b
        · exact ib ▸ le_of_not_gt cb
        · exact free i ia ib
  · intro a b c ab ac bc
    let x := fun i => if i=a then (2 : ℝ) else if i=b then 4 else 0
    let y := fun i => if i=c then (4 : ℝ) else 0; let z := fun i => if i=a then (2 : ℝ) else 0
    refine ⟨x, y, z, ?_, ?_, ?_⟩
    · apply (cert _ _ _ _ (by norm_num) _ _).2
      refine ⟨ac, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [x, y, z, Ne.symm ac]; grind
    · apply (cert _ _ _ _ (by norm_num) _ _).2
      refine ⟨bc, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [x, y, z, Ne.symm ab, Ne.symm ac] <;> grind
    · rintro ⟨i, j, lo, hi⟩
      have off := ((cert _ _ _ _ (by norm_num) _ _).1 lo).2.2.2.2.2
      obtain ⟨_, xi, _, yj, _, _⟩ := (cert _ _ _ _ (by norm_num) _ _).1 hi
      by_cases ai : a=i
      · rw [← ai] at xi; norm_num [x] at xi
      · by_cases aj : a=j
        · rw [← aj] at yj; norm_num [y, ac] at yj
        · have bad := off a ai aj; norm_num [z] at bad

end MathlibExt.GameTheory.SingleVetoFeeInterval
