/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SubtractionGame
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-!
# Right's menu in a finite partizan subtraction game

**Two ways to favor Right.** Fix Left's finite menu of positive removals. Right can copy that
menu and add a period of its impartial outcome sequence to win on every sufficiently large
heap, irrespective of who starts. Alternatively, Right can use a disjoint menu containing just
one more removal than Left's and win in either turn order at infinitely many sizes.

Source: E. Duchêne, M. Heinrich, R. J. Nowakowski and A. Parreau,
[*Partizan Subtraction Games*](http://zenodo.org/records/10939678/files/vb8.pdf?download=1)
([author's publication list](https://perso.liris.cnrs.fr/eric.duchene/publications.html)),
INTEGERS 21B (2021), A8, §3.1, Theorems 9–10, p. 8.
-/

@[expose] public section

namespace MetaMathlibExt.PartizanSubtraction

open Finset SpragueGrundy

/-- **Winning with the next move.** For finite menus $A,B$ and a heap of size $n$, the mover
can win under normal play if it can subtract a positive $s\in A$ with $s\le n$ and leave a
losing heap to the opponent. After each move the two menus exchange roles. With no legal
removal the mover loses.

Source: E. Duchêne, M. Heinrich, R. J. Nowakowski and A. Parreau,
[*Partizan Subtraction Games*](http://zenodo.org/records/10939678/files/vb8.pdf?download=1)
([author's publication list](https://perso.liris.cnrs.fr/eric.duchene/publications.html)),
INTEGERS 21B (2021), A8, §1, pp. 1–2, for normal play and the two outcome functions. -/
def FirstWins (A B : Finset ℕ) (n : ℕ) : Prop :=
  ∃ s ∈ A, ∃ _ : 0 < s, ∃ _ : s ≤ n, ¬ FirstWins B A (n - s)
termination_by n

/-- **Right wins in either turn order.** With finite menus $L,R$ at heap $n$, Right can win
moving first using $R$, and Left cannot win moving first using $L$.

Source: E. Duchêne, M. Heinrich, R. J. Nowakowski and A. Parreau,
[*Partizan Subtraction Games*](http://zenodo.org/records/10939678/files/vb8.pdf?download=1)
([author's publication list](https://perso.liris.cnrs.fr/eric.duchene/publications.html)),
INTEGERS 21B (2021), A8, §1, p. 2, outcome class $\mathcal R$. -/
def RightWins (L R : Finset ℕ) (n : ℕ) : Prop := FirstWins R L n ∧ ¬ FirstWins L R n

-- Losing positions of the ordinary (equal-menu) game from the existing impartial API.
private abbrev P (L : Finset ℕ) (n : ℕ) := IsP (SubtractionGame.game L 0) n

private theorem copy_menu {L R : Finset ℕ} (hLR : L ⊆ R) (n : ℕ) :
    (P L n → ¬ FirstWins L R n) ∧ (¬ P L n → FirstWins R L n) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have eqn := SubtractionGame.isP_game_iff L 0 n
    constructor
    · intro hp hw
      rw [FirstWins] at hw
      obtain ⟨s, hs, pos, le, lose⟩ := hw
      exact lose ((ih (n-s) (by omega)).2 (eqn.mp hp s hs pos le))
    · intro hn
      have bad := mt eqn.mpr hn
      push Not at bad
      obtain ⟨s, hs, pos, le, hp⟩ := bad
      rw [FirstWins]
      exact ⟨s, hLR hs, pos, le, (ih (n-s) (by omega)).1 hp⟩

/-- **Adding a period gives eventual Right dominance.** Let $L$ be a finite menu of positive
removals. If the impartial losing predicate for $L$ repeats with period $p>0$ starting at
$N$, give Right the menu $L\cup\{p\}$. For every $n\ge N+p+M$, where $M$ is the largest entry
of $L$ (zero for the empty menu), Right wins on heap $n$ both moving first and moving second.
The period supplied need not be the least one.

Source: E. Duchêne, M. Heinrich, R. J. Nowakowski and A. Parreau,
[*Partizan Subtraction Games*](http://zenodo.org/records/10939678/files/vb8.pdf?download=1)
([author's publication list](https://perso.liris.cnrs.fr/eric.duchene/publications.html)),
INTEGERS 21B (2021), A8, §3.1, Theorem 9, p. 8. The stated weak threshold and arbitrary
positive eventual period formulation are proved here. -/
theorem rightWins_insert_period (L : Finset ℕ) {N p : ℕ} (hp : 0 < p)
    (period : ∀ n ≥ N, IsP (SubtractionGame.game L 0) (n + p) ↔ IsP (SubtractionGame.game L 0) n)
    (n : ℕ) (hn : N + p + L.sup id ≤ n) : RightWins L (insert p L) n := by
  classical
  have copy := copy_menu (L := L) (R := insert p L) (subset_insert p L)
  have first (m : ℕ) (hm : N + p ≤ m) : FirstWins (insert p L) L m := by
    by_cases h : P L m
    · rw [FirstWins]
      have prev : P L (m - p) := (period (m - p) (by omega)).mp
        (by simpa only [Nat.sub_add_cancel (by omega : p ≤ m)] using h)
      exact ⟨p, mem_insert_self .., hp, by omega, (copy _).1 prev⟩
    · exact (copy _).2 h
  refine ⟨first n (by omega), ?_⟩
  rw [FirstWins]
  rintro ⟨s, hs, _, le, lose⟩
  have size : s ≤ L.sup id := le_sup (f := id) hs
  exact lose (first (n-s) (by omega))

-- A bounded recurrence is deterministic from a finite Boolean window, including when L is
-- empty. Equal windows yield equal tails without any symmetry hypothesis on L.
private theorem period_exists (L : Finset ℕ) : ∃ N p, 0 < p ∧ ∀ n ≥ N, P L (n + p) ↔ P L n := by
  classical
  let M := L.sup id
  let window (a : ℕ) : Fin M → Bool := fun i => decide (P L (a + i))
  obtain ⟨u, v, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite window
  wlog huv : u < v generalizing u v
  · obtain ⟨N,p,hp,h⟩ := this v u hne.symm he.symm (by omega)
    exact ⟨N,p,hp,h⟩
  have same (k : ℕ) : P L (u+k) ↔ P L (v+k) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k < M
      · have hw := congrFun he (⟨k,hk⟩ : Fin M)
        simpa only [window, decide_eq_decide] using hw
      · unfold P
        rw [SubtractionGame.isP_game_iff, SubtractionGame.isP_game_iff]
        have transfer (s : ℕ) (hs : s ∈ L) (pos : 0 < s) :
            P L (u+k-s) ↔ P L (v+k-s) := by
          have bound : s ≤ M := le_sup (f := id) hs
          simpa only [Nat.add_sub_assoc (by omega : s ≤ k)] using ih (k-s) (by omega)
        have hsM {s : ℕ} (hs : s ∈ L) : s ≤ M := le_sup (f := id) hs
        constructor <;> intro H s hs pos _
        · exact mt (transfer s hs pos).mpr (H s hs pos (by have := hsM hs; omega))
        · exact mt (transfer s hs pos).mp (H s hs pos (by have := hsM hs; omega))
  refine ⟨u, v-u, by omega, fun n hn => ?_⟩
  simpa only [show n + (v-u) = v + (n-u) by omega, Nat.add_sub_cancel' hn] using (same (n-u)).symm

/-- **A period menu always exists.** For every finite Left subtraction menu $L$ consisting of
positive integers, there is a positive eventual period $p$ of its impartial win/loss sequence
and a threshold after which $L\cup\{p\}$ makes Right win independently of the starter. Zero,
if included in an input finset, is ignored by the positive-removal rule.

Source: E. Duchêne, M. Heinrich, R. J. Nowakowski and A. Parreau,
[*Partizan Subtraction Games*](http://zenodo.org/records/10939678/files/vb8.pdf?download=1)
([author's publication list](https://perso.liris.cnrs.fr/eric.duchene/publications.html)),
INTEGERS 21B (2021), A8, §1, p. 2 and §3.1, Theorem 9, p. 8. The finite-window derivation of
period existence for the impartial outcome is included here. -/
theorem exists_dominating_period (L : Finset ℕ) : ∃ N p, 0 < p ∧
    (∀ n ≥ N, IsP (SubtractionGame.game L 0) (n+p) ↔ IsP (SubtractionGame.game L 0) n) ∧
    ∀ n ≥ N+p+L.sup id, RightWins L (insert p L) n := by
  obtain ⟨N,p,hp,h⟩ := period_exists L
  exact ⟨N,p,hp,h,rightWins_insert_period L hp h⟩

/-- **A disjoint winning menu on a progression.** For each finite Left menu $L$ of positive
removals there is a disjoint finite menu $R$ of positive removals with $|R|=|L|+1$. Set
$d=2M+1$, with $M$ the largest Left removal (zero if $L$ is empty), take $R$ to contain $d$
and all complements $d-s$ for $s\in L$. Right wins in either order at every positive multiple
of $d$. This does not assert that this menu wins at all sufficiently large heaps.

Source: E. Duchêne, M. Heinrich, R. J. Nowakowski and A. Parreau,
[*Partizan Subtraction Games*](http://zenodo.org/records/10939678/files/vb8.pdf?download=1)
([author's publication list](https://perso.liris.cnrs.fr/eric.duchene/publications.html)),
INTEGERS 21B (2021), A8, §3.1, Theorem 10 and proof, p. 8. -/
theorem exists_disjoint_right_menu (L : Finset ℕ) (hL : ∀ s ∈ L, 0 < s) :
    ∃ R : Finset ℕ, Disjoint L R ∧ (∀ s ∈ R, 0 < s) ∧ R.card = L.card + 1 ∧
      (let d := 2 * L.sup id + 1
       R = insert d (L.image (fun s => d - s)) ∧ ∀ k : ℕ, RightWins L R ((k + 1) * d)) ∧
      {n | RightWins L R n}.Infinite := by
  classical
  let M := L.sup id
  let d := 2*M + 1
  let A := L.image (fun s => d-s)
  let R := insert d A
  have hd : 0 < d := by dsimp [d]; omega
  have bound {s} (hs : s ∈ L) : s ≤ M := le_sup (f := id) hs
  have big {s} (hs : s ∈ R) : M < s := by
    obtain he | hA := mem_insert.mp hs
    · dsimp [d] at he; omega
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
      have := bound ha; dsimp [d]; omega
  have hnot : d ∉ A := by
    intro hin
    obtain ⟨a,ha,he⟩ := mem_image.mp hin
    have := hL a ha
    omega
  have hc : A.card = L.card := card_image_iff.mpr fun a ha b hb he => by
    have := bound ha; have := bound hb; dsimp [d] at he; omega
  have second (k : ℕ) : ¬ FirstWins L R (k*d) := by
    induction k with
    | zero =>
      rw [Nat.zero_mul, FirstWins]
      rintro ⟨s, _, hs, he, _⟩
      omega
    | succ k ih =>
      rw [FirstWins]
      rintro ⟨s,hs,hp,le,lose⟩
      have := bound hs
      apply lose
      rw [FirstWins]
      refine ⟨d-s, mem_insert_of_mem (mem_image_of_mem _ hs), by dsimp [d]; omega, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · rwa [Nat.succ_mul, show k*d + d - s - (d-s) = k*d by dsimp [d]; omega]
  have win (k : ℕ) : RightWins L R ((k+1)*d) := by
    refine ⟨?_, second (k+1)⟩
    rw [FirstWins]
    exact ⟨d, mem_insert_self .., hd, by rw [Nat.succ_mul]; omega,
      by simpa [Nat.succ_mul] using second k⟩
  refine ⟨R, disjoint_left.mpr (fun x hx hr => (big hr).not_ge (bound hx)),
    fun _ hs => (Nat.zero_le M).trans_lt (big hs), ?_, ⟨rfl, win⟩, ?_⟩
  · rw [show R.card = A.card + 1 from card_insert_of_notMem hnot, hc]
  · exact Set.infinite_of_forall_exists_gt fun n =>
      ⟨(n+1)*d, win n, lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_mul_of_pos_right _ hd)⟩

end MetaMathlibExt.PartizanSubtraction
