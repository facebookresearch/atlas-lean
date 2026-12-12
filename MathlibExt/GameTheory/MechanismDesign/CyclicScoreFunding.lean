/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Neighbor-funded proper rewards on a cycle -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CyclicScoreFunding

/-- **Funding path from a trial closing edge.** Arrange forecasters in cyclic order. Adjacent
forecasters exchange their realized score difference multiplied by the edge's nonnegative
weight. The coefficient of participant $j$'s own score is the sum of its two incident
weights. Prescribe this coefficient as $b_j$. Given incoming weight $s$ before participant
zero, `edge` gives the incoming weight at each subsequent participant. A cycle requires
the last outgoing weight to be the original $s$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 16.3.3, p. 294, defines scoring rewards.
This neighbor-funded payment model is defined here. -/
def edge (b : ℕ → ℝ) (s : ℝ) : ℕ → ℝ
  | 0 => s
  | j + 1 => b j - edge b s j

private theorem even_odd (b : ℕ → ℝ) (s : ℝ) (j : ℕ) :
    edge b s (2 * j)=edge b 0 (2 * j) + s ∧ edge b s (2 * j + 1)=edge b 0 (2 * j + 1) - s := by
  induction j with
  | zero => simp [edge]
  | succ j ih =>
    rw [Nat.mul_succ]
    change b (2 * j + 1) - edge b s (2 * j + 1)=b (2 * j + 1) - edge b 0 (2 * j + 1) + s ∧ _
    constructor
    · linarith [ih.2]
    · change b (2 * j + 2) - (b (2 * j + 1) - edge b s (2 * j + 1)) =
        b (2 * j + 2) - (b (2 * j + 1) - edge b 0 (2 * j + 1)) - s; linarith [ih.2]

/-- **All feasible funding weights.** A cycle of $n≥3$ participants admits a nonnegative
edge schedule with prescribed own-score coefficients exactly when there is an initial
weight $s$ with the following properties. For every even index $2j<n$, $s≥-E_{2j}$; for
every odd index $2j+1<n$, $s≤E_{2j+1}$, where $E_i$ is the recurrence starting at zero.
If $n$ is even, closure requires $E_n=0$; if $n$ is odd, it fixes $2s=E_n$ instead.
Every admissible schedule is uniquely determined on the cycle by its initial weight.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 16.3.3, p. 294, describes outcome-based
rewards. The cycle financing and parity characterization are proved here. -/
theorem feasible (b : ℕ → ℝ) (n : ℕ) (s : ℝ) :
    let fit := fun w : ℕ → ℝ => w 0=s ∧ w n=s ∧ (∀ j<n, 0 ≤ w j) ∧ ∀ j<n, w j + w (j + 1)=b j
    let E := edge b 0
    ((∃ w, fit w) ↔ (∀ j, 2 * j<n → -E (2 * j) ≤ s) ∧ (∀ j, 2 * j + 1<n → s ≤ E (2 * j + 1)) ∧
      (∀ j, n=2 * j → E n=0) ∧ (∀ j, n=2 * j + 1 → E n=2 * s)) ∧
      ∀ w, fit w → ∀ j ≤ n, w j=edge b s j := by
  intro fit E
  have eq (w) (h : fit w) (j) (hj : j ≤ n) : w j=edge b s j := by
    induction j with
    | zero => exact h.1
    | succ j ih => rw [edge,← ih (by omega)]; linarith [h.2.2.2 j (by omega)]
  refine ⟨⟨?_, ?_⟩, eq⟩
  · rintro ⟨w, h⟩; have cap (j) (jlt : j<n) : 0 ≤ edge b s j := eq w h j (by omega) ▸ h.2.2.1 j jlt
    have endEq : edge b s n=s := (eq w h n le_rfl).symm.trans h.2.1
    dsimp only [E]; refine ⟨?_, ?_, ?_, ?_⟩
    · intro j jl; linarith [cap _ jl, (even_odd b s j).1]
    · intro j jl; linarith [cap _ jl, (even_odd b s j).2]
    · rintro j rfl; linarith [(even_odd b s j).1]
    · rintro j rfl; linarith [(even_odd b s j).2]
  · rintro ⟨lo, hi, ev, od⟩; refine ⟨edge b s, rfl, ?_, ?_, ?_⟩
    · rcases Nat.mod_two_eq_zero_or_one n with z|z
      · have nEq : n=2 * (n / 2) := by omega
        have h := ev _ nEq; dsimp only [E] at h; rw [nEq] at h ⊢
        linarith [(even_odd b s (n / 2)).1]
      · have nEq : n=2 * (n / 2) + 1 := by omega
        have h := od _ nEq; dsimp only [E] at h; rw [nEq] at h ⊢
        linarith [(even_odd b s (n / 2)).2]
    · intro j jl; rcases Nat.mod_two_eq_zero_or_one j with z|z
      · have e : j=2 * (j / 2) := by omega
        have h := lo (j / 2) (by omega); dsimp only [E] at h; rw [e]
        linarith [(even_odd b s (j / 2)).1]
      · have e : j=2 * (j / 2) + 1 := by omega
        have h := hi (j / 2) (by omega); dsimp only [E] at h; rw [e]
        linarith [(even_odd b s (j / 2)).2]
    · intro j _; rw [edge]; ring

/-- **Budget and individual incentives.** Represent a cyclic score stream by endpoints
$S_n=S_0$. On edge $j$ a signed payment $w_j(S_j-S_{j+1})$ to participant $j$ is charged
to its neighbor. Total net payment is zero in every outcome. If a participant alone changes
its score by $d$, its net payment changes by the sum of its two incident weights times $d$;
positive own-score scale therefore preserves the underlying expected score incentives.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 16.3.3, p. 294, concerns scores as
rewards. The budget identity and unilateral score response are proved here. -/
theorem accounting (n : ℕ) (t : ℕ → ℝ) (closed : t n = t 0) (a b x d l r : ℝ) :
    (∑ j ∈ Finset.range n, (t (j + 1) - t j))=0 ∧
      (l * (x + d - a) + r * (x + d - b)) - (l * (x - a) + r * (x - b))=(l + r) * d := by
  constructor
  · have telesc (k : ℕ) : (∑ j ∈ Finset.range k, (t (j + 1) - t j))=t k - t 0 := by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    rw [telesc, closed, sub_self]
  · ring

end MathlibExt.GameTheory.CyclicScoreFunding
