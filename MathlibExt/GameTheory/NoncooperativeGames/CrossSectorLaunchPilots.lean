/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Range
import Mathlib.Tactic

/-! # Guaranteed registrations for starting both sides of a market -/

@[expose] public section
namespace MathlibExt.GameTheory.CrossSectorLaunchPilots
open Finset

/-- **Supplier registrations after alternating buyer and supplier enrollment waves.**
There are caps $n,m$ on the buyer and supplier counts. With $j$ suppliers, $f(j)$
ordinary buyers are ready; there are also $a$ guaranteed buyers. With $i$ buyers,
$g(i)$ ordinary suppliers are ready, in addition to $b$ guaranteed suppliers. Each
side counts ordinary and guaranteed registrations separately until its cap binds.
One wave updates buyers first, then suppliers. Start before any suppliers register.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns feasible
individual choices. The monotone enrollment responses are inputs to the launch rule here. -/
def wave (n m : ℕ) (f g : ℕ → ℕ) (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => min m (b + g (min n (a + f (wave n m f g a b k))))

/-- **A cross-sector registration deficit sets the least supplier pilot budget.**
Fix any nondecreasing ordinary responses and any guaranteed buyer count $a$.
A launch here means filling the supplier cap; filling that cap must also make the
buyer cap reachable. For each integer $j<m$, compare $j+1$ with ordinary supplier
interest at buyer count $\min(n,a+f(j))$. The largest positive deficit, or zero
if there is none, is exactly the least number of guaranteed suppliers for a launch.
That many pilots fill the supplier side within $m$ waves. With fewer, one level
$j<m$ bounds registrations in every wave, not merely for the first $m$. Extra buyer
pilots cannot increase the required supplier count. Zero market caps are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
choices. The two-sided launch threshold and its permanent obstruction are derived here. -/
theorem frontier (n m : ℕ) (f g : ℕ → ℕ) (up : Monotone f) (rise : Monotone g) :
    let need := fun a : ℕ => (range m).sup (fun j => j + 1 - g (min n (a + f j)))
    Antitone need ∧ ∀ a, n≤a + f m → ∀ b,
      ((∃ k, wave n m f g a b k=m ∧ n≤a + f (wave n m f g a b k)) ↔ need a≤b) ∧
      (need a≤b → wave n m f g a b m=m) ∧
      (b<need a → ∃ j<m, b + g (min n (a + f j))≤j ∧ ∀ k, wave n m f g a b k≤j) := by
  intro need; constructor
  · intro a a' le; apply Finset.sup_le; intro j hj
    apply le_trans _ (Finset.le_sup (f := fun j => j + 1 - g (min n (a + f j))) hj)
    exact Nat.sub_le_sub_left (rise (min_le_min_left _ (Nat.add_le_add_right le _))) _
  · intro a buyers b; let G := fun j => b + g (min n (a + f j))
    have mono : Monotone G := fun _ _ ij => Nat.add_le_add_left
      (rise (min_le_min_left _ (Nat.add_le_add_left (up ij) a))) b
    have crit : need a≤b ↔ ∀ j<m, j<G j := by
      dsimp [need, G]; rw [Finset.sup_le_iff]; simp only [mem_range]; constructor <;>
        intro all j hj <;> specialize all j hj <;> omega
    have cap k : wave n m f g a b k≤m := by cases k <;> simp [wave]
    have go (h : need a≤b) : wave n m f g a b m=m := by
      have step := crit.1 h
      have advance k (km : k≤m) : k≤wave n m f g a b k := by
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          have prev := ih (by omega); have u := cap k
          change k + 1≤min m (G (wave n m f g a b k)); apply le_min km
          exact (Nat.lt_of_lt_of_le (step k (by omega)) (mono prev))
      exact Nat.le_antisymm (cap _) (advance _ le_rfl)
    have stuck (h : b<need a) : ∃ j<m, G j≤j ∧ ∀ k, wave n m f g a b k≤j := by
      have no : ¬∀ j<m, j<G j := fun yes => h.not_ge (crit.2 yes)
      push Not at no; obtain ⟨j, small, wall⟩ := no; refine ⟨j, small, wall, ?_⟩
      intro k; induction k with
      | zero => exact Nat.zero_le _
      | succ k ih => exact (min_le_right ..).trans ((mono ih).trans wall)
    refine ⟨⟨?_, ?_⟩, go, stuck⟩
    · rintro ⟨k, h, _⟩; by_contra no; obtain ⟨j, small, _, all⟩ := stuck (lt_of_not_ge no)
      have e := all k; omega
    · intro h; exact ⟨m, go h, by rw [go h]; exact buyers⟩

end MathlibExt.GameTheory.CrossSectorLaunchPilots
