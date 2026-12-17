/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PartizanSubtraction
import Mathlib.Tactic

/-!
**Two turn orders matter.** When Left can take one, giving Right the additional move two
produces Right wins on all heaps of size at least three, but not on heap one. A separate check
instantiates the disjoint construction for $L=\{2,4\}$ on the entire progression of nines.

Source: E. Duchêne, M. Heinrich, R. J. Nowakowski and A. Parreau,
[*Partizan Subtraction Games*](http://zenodo.org/records/10939678/files/vb8.pdf?download=1)
([author's publication list](https://perso.liris.cnrs.fr/eric.duchene/publications.html)),
INTEGERS 21B (2021), A8, §3.1, Theorems 9–10, p. 8; the menu checks are proved here. -/

namespace MathlibExtTest.GameTheory.PartizanSubtraction

open MetaMathlibExt.PartizanSubtraction MetaMathlibExt.SpragueGrundy Finset

private def leftMenu : Finset ℕ := {1}
private def rightMenu : Finset ℕ := insert 2 leftMenu

private theorem period_two (n : ℕ) :
    IsP (SubtractionGame.game leftMenu 0) (n + 2) ↔ IsP (SubtractionGame.game leftMenu 0) n := by
  have step (j : ℕ) : IsP (SubtractionGame.game leftMenu 0) (j + 1) ↔
      ¬ IsP (SubtractionGame.game leftMenu 0) j := by
    rw [SubtractionGame.isP_game_iff]
    simp [leftMenu]
  rw [step, step, not_not]

example (n : ℕ) (hn : 3 ≤ n) : RightWins leftMenu rightMenu n :=
  rightWins_insert_period leftMenu (N := 0) (p := 2) (by decide) (fun j _ => period_two j) n
    (by simpa [leftMenu] using hn)

-- At size one the starter can take the last token, so Right does not win in both orders.
example : ¬ RightWins leftMenu rightMenu 1 := by
  intro h
  apply h.2
  rw [FirstWins.eq_1]
  refine ⟨1, by decide, by decide, le_rfl, ?_⟩
  change ¬ FirstWins rightMenu leftMenu 0
  rw [FirstWins.eq_1]
  rintro ⟨s, _, hp, hs, _⟩
  omega

example (k : ℕ) : RightWins {2,4} {5,7,9} ((k+1)*9) := by
  obtain ⟨R, _, _, _, ⟨menu, wins⟩, _⟩ :=
    exists_disjoint_right_menu ({2,4} : Finset ℕ) (by simp)
  have hm : R = {5,7,9} := menu.trans (by decide)
  have h := wins k
  rw [hm] at h
  exact h

end MathlibExtTest.GameTheory.PartizanSubtraction
