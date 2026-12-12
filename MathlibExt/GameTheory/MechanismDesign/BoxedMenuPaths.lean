/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CyclicImplementability
import Mathlib.Tactic

/-! # Payment bands and pathwise menu regret -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BoxedMenuPaths

open Finset MathlibExt.GameTheory.MechanismDesign.SocialChoiceMonotonicity

/-- **Approximate price menu with a floor and cap at each outcome.** The comparison from
$a$ to $b$ bounds the price increase $p_b-p_a$ by $w_{ab}+e$. For a report assigned $b$,
$w_{ab}$ can be its value at $b$ minus its value at $a$; the common tolerance then bounds
the gain from choosing $a$ instead. A menu is also required to fit the prescribed closed
interval at every outcome. No symmetry of the comparison weights is assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 16.4, pp. 297–298, asks about exact
truthful menus. These approximate price and band constraints are defined here. -/
def Fits {I : Type*} (w : I → I → ℝ) (l u : I → ℝ) (e : ℝ) (p : I → ℝ) :=
  (∀ i, p i ∈ Set.Icc (l i) (u i)) ∧ ∀ i j, p j - p i ≤ w i j + e

private theorem along {I : Type*} {v : I → I → ℝ} {p : I → ℝ} (h : ∀ i j, p j - p i ≤ v i j)
    {i j : I} {d : ℝ} (hd : d ∈ pathCosts v i j) : p j - p i ≤ d := by
  obtain ⟨n, c, rfl, rfl, rfl⟩ := hd
  let f := fun k => p (c k)
  have s := sum_le_sum (s := univ) fun k : Fin n => fun _ => h (c k.castSucc) (c k.succ)
  rw [sum_sub_distrib] at s
  linarith only [s, Fin.sum_univ_succ f, Fin.sum_univ_castSucc f]

/-- **Path test and greatest feasible prices.** A menu exists at tolerance $e$ exactly when
every finite path from $i$ to $j$ costs at least $l_j-u_i$, with edge costs $w_{ab}+e$.
Length zero is allowed and tests the endpoints of each individual price band. If these tests
hold, the greatest feasible price at $j$ is the infimum of $u_i$ plus the cost of a path to
$j$, over all starts $i$ and such paths. These upper bounds are attained by one menu all at
once. No finite domain, minimizing path, or preselected common price anchor is required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 16.4, pp. 297–298, asks for the exact
menu characterization. The price-band path test and greatest approximate menu are proved here. -/
theorem greatest {I : Type*} (w : I → I → ℝ) (l u : I → ℝ) (e : ℝ) :
    let v := fun i j => w i j + e; let test := ∀ i j d, d ∈ pathCosts v i j → l j - u i ≤ d
    let costs := fun j => {z : ℝ | ∃ i d, d ∈ pathCosts v i j ∧ z=u i + d}
    ((∃ p, Fits w l u e p) ↔ test) ∧
      (test → IsGreatest {p | Fits w l u e p} (fun j => sInf (costs j))) := by
  intro v test costs
  have ne (j) : u j ∈ costs j := by
    exact ⟨j, 0,⟨0, fun _ => j, rfl, rfl, by simp⟩, by ring⟩
  have construct (t : test) : IsGreatest {p | Fits w l u e p} (fun j => sInf (costs j)) := by
    have low (j z) (hz : z ∈ costs j) : l j ≤ z := by
      obtain ⟨i, d, hd, rfl⟩ := hz; linarith [t i j d hd]
    have bound j : BddBelow (costs j) := ⟨l j, fun _ => low j _⟩
    constructor
    · refine ⟨fun j => ⟨le_csInf ⟨_, ne j⟩ (fun _ => low j _), csInf_le (bound j) (ne j)⟩, ?_⟩
      intro a b; change sInf (costs b) - sInf (costs a) ≤ v a b
      have m : sInf (costs b) - v a b ≤ sInf (costs a) := by
        apply le_csInf ⟨_, ne a⟩; rintro _ ⟨i, d, hd, rfl⟩
        have z : u i + (d + v a b) ∈ costs b := ⟨i, d + v a b, pathCosts_snoc hd, rfl⟩
        linarith [csInf_le (bound b) z]
      linarith
    · intro p hp j; apply le_csInf ⟨_, ne j⟩; rintro _ ⟨i, d, hd, rfl⟩
      linarith [(hp.1 i).2, along (v := v) hp.2 hd]
  refine ⟨⟨?_, fun t => ⟨_, (construct t).1⟩⟩, construct⟩
  rintro ⟨p, h⟩ i j d hd; linarith [(h.1 i).2, (h.1 j).1, along (v := v) h.2 hd]

/-- **Regret obstruction per edge of a report path.** Apart from the individual band tests,
feasibility at $e$ is equivalent to one lower bound on $e$ for each nonempty finite path:
subtract the starting cap and the sum of unrelaxed edge weights from the final floor, then
divide by path length. Open paths matter even when every closed-path bound is satisfied.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 16.4, pp. 297–298, formulates truthful
outcome prices. The path-length normalized bounds are proved here. -/
theorem tolerance {I : Type*} (w : I → I → ℝ) (l u : I → ℝ) (e : ℝ) :
    (∃ p, Fits w l u e p) ↔ (∀ i, l i ≤ u i) ∧ ∀ (n : ℕ) (c : Fin (n + 1) → I), 0 < n →
      (l (c (Fin.last n)) - u (c 0) - (∑ j : Fin n, w (c j.castSucc) (c j.succ))) /
        (n : ℝ) ≤ e := by
  rw [(greatest w l u e).1]; constructor
  · intro h; constructor
    · intro i; have z := h i i 0 ⟨0, fun _ => i, rfl, rfl, by simp⟩; linarith
    · intro n c pos; apply (div_le_iff₀ (by exact_mod_cast pos : 0 < (n : ℝ))).2
      have z := h _ _ _ ⟨n, c, rfl, rfl, rfl⟩
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at z
      linarith
  · rintro ⟨box, h⟩ i j d ⟨n, c, rfl, rfl, rfl⟩; cases n with
    | zero => simpa using (sub_nonpos.mpr (box (c 0)))
    | succ n =>
      have z := (div_le_iff₀ (by positivity)).1 (h _ c (Nat.succ_pos _))
      rw [sum_add_distrib]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith

end MathlibExt.GameTheory.BoxedMenuPaths
