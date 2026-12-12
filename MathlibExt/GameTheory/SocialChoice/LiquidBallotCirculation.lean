/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # The free circulation in a cyclic ballot delegation -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.LiquidBallotCirculation
open Finset

/-- **Flow equations for a ballot ring.** At vertex $i$ its original positive weight
$a_i$ joins the incoming delegation flow $F_i$. A fraction $p_i$ is retained as its
final vote $w_i$ and the rest is forwarded to the next vertex. The flow at the end of
the ordered circuit equals the incoming flow at its start. Only the $n$ vertices and
the $n+1$ boundary readings are constrained. Passing mass through a vertex counts as
forwarding, even on a later traversal of the same circuit.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes voting
outcomes. The cyclic fractional delegation accounts are defined here. -/
def Fits (n : ℕ) (a w p F : ℕ → ℝ) := F n=F 0 ∧ ∀ i < n, 0 ≤ F i ∧ p i ∈ Set.Ioc 0 1 ∧
  w i=p i * (a i + F i) ∧ F (i + 1)=(1 - p i) * (a i + F i)

/-- **Final vote weights determine circulation up to an additive constant.** Assume a
nonempty circuit, strictly positive original and final weights, and equal grand totals.
Write $s_i$ for cumulative original minus final mass strictly before vertex $i$, and
$L=-\min_i s_i$ over the circuit. Every assignment has $F_i=u+s_i$ for a unique $u≥L$
and retention $p_i=w_i/(a_i+F_i)$. Conversely every such $u$ works. The mean incoming
flow is $u+\bar s$, so one observed mean pins down every flow and retention exactly, and
is possible precisely at or above $L+\bar s$. The boundary solution allows a vertex to
forward nothing; full retention is not excluded.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns voting
from reports. The cyclic delegation inverse and the mean-flow test are proved here. -/
theorem recover (n : ℕ) (many : 0 < n) (a w : ℕ → ℝ) (ap : ∀ i < n, 0 < a i) (wp : ∀ i < n, 0 < w i)
    (tot : (∑ i ∈ range n, a i) = ∑ i ∈ range n, w i) :
    let s := fun j => ∑ i ∈ range j, (a i - w i)
    let L := -((range n).inf' (nonempty_range_iff.mpr many.ne') s)
    let avg := fun f : ℕ → ℝ => (∑ i ∈ range n, f i) / (n : ℝ)
    (∀ p F, Fits n a w p F ↔ L ≤ F 0 ∧ (∀ i ≤ n, F i=F 0 + s i) ∧
      ∀ i < n, p i=w i / (a i + F i)) ∧ ∀ z : ℝ,
      ((∃ p F, Fits n a w p F ∧ avg F=z) ↔ L + avg s ≤ z) ∧
      (∀ p F, Fits n a w p F → avg F=z → F 0=z - avg s) := by
  intro s L avg
  have nn : (0 : ℝ)<n := by exact_mod_cast many
  have last : s n=0 := by dsimp [s]; rw [sum_sub_distrib, tot, sub_self]
  have step i : s (i + 1)=s i + (a i - w i) := sum_range_succ ..
  have low (u : ℝ) : L ≤ u ↔ ∀ i < n, 0 ≤ u + s i := by
    rw [show L ≤ u ↔ -u ≤ (range n).inf' (nonempty_range_iff.mpr many.ne') s by
        dsimp [L]; constructor <;> intro h <;> linarith,
      le_inf'_iff]; simp only [mem_range]
    apply forall_congr'; intro i; apply forall_congr'; intro _
    constructor <;> intro h <;> linarith
  have law (p F : ℕ → ℝ) : Fits n a w p F ↔ L ≤ F 0 ∧ (∀ i ≤ n, F i=F 0 + s i) ∧
      ∀ i < n, p i=w i / (a i + F i) := by
    constructor
    · rintro ⟨_, ok⟩; have all i (hi : i ≤ n) : F i=F 0 + s i := by
        induction i with
        | zero => simp [s]
        | succ j ih =>
          have x := ok j (by omega); rw [step]; linarith only [x.2.2.2, x.2.2.1, ih (by omega)]
      exact ⟨(low _).2 (fun i hi => by rw [← all i hi.le]; exact (ok i hi).1), all, fun i hi =>
        (eq_div_iff (add_pos_of_pos_of_nonneg (ap i hi) (ok i hi).1).ne').2 (ok i hi).2.2.1.symm⟩
    · rintro ⟨cut, all, rat⟩; refine ⟨by rw [all n le_rfl, last, add_zero], ?_⟩; intro i hi
      have nf : 0 ≤ F i := by rw [all i hi.le]; exact (low _).1 cut i hi
      have next : F (i + 1)=a i + F i - w i := by
        linarith only [all (i + 1) (by omega), all i hi.le, step i]
      have next0 : 0 ≤ F (i + 1) := by
        rcases lt_or_eq_of_le (show i + 1 ≤ n by omega) with lt|eq
        · rw [all _ lt.le]; exact (low _).1 cut _ lt
        · rw [eq, all _ le_rfl, last, add_zero, all 0 (by omega)]; exact (low _).1 cut _ many
      have den := add_pos_of_pos_of_nonneg (ap i hi) nf
      have rate := (eq_div_iff den.ne').1 (rat i hi)
      exact ⟨nf,⟨by rw [rat i hi]; exact div_pos (wp i hi) den,
        by rw [rat i hi]; exact (div_le_one den).2 (by linarith only [next, next0])⟩,
        rate.symm, by linarith only [rate, next]⟩
  have mean u (F : ℕ → ℝ) (eq : ∀ i < n, F i=u + s i) : avg F=u + avg s := by
    dsimp [avg]; rw [sum_congr rfl (fun i hi => eq i (mem_range.mp hi)), sum_add_distrib,
      sum_const, card_range, nsmul_eq_mul]; field_simp [nn.ne']
  refine ⟨law, ?_⟩; intro z
  have pin p F (fit : Fits n a w p F) (eq : avg F=z) : F 0=z - avg s := by
    have valid :=  (law _ _).1 fit; linarith only [mean (F 0) F (fun i hi => valid.2.1 i hi.le), eq]
  refine ⟨⟨?_, ?_⟩, pin⟩
  · rintro ⟨p, F, h, e⟩; linarith only [(law _ _).1 h |>.1, pin _ _ h e]
  · intro h; let F := fun i => z - avg s + s i; let p := fun i => w i / (a i + F i)
    have start : F 0=z - avg s := by simp [F, s]
    refine ⟨p, F, (law _ _).2 ⟨by rw [start]; linarith, fun i _ => by rw [start], fun _ _ => rfl⟩,
      ?_⟩
    rw [mean (z - avg s) F (fun _ _ => rfl)]; ring

end MathlibExt.GameTheory.LiquidBallotCirculation
