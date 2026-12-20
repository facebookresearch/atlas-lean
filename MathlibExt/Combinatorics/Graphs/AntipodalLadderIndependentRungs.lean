/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Independent sets on a cycle with diametrical chords -/

@[expose] public section
namespace ChordPacking

/-- **Check the horizontal and twisted seam edges after choosing at most one vertex per rung.**
Identify column $i$ with the two opposite vertices $i$ and $i+m$ on the long cycle of
length $2m$. Some false denotes top and some true denotes bottom. Adjacent columns in the
interior may not select the same rail. At the seam, the top rail leads into the bottom
rail, so two occupied end columns must instead select the same rail. None leaves a gap.
This reading of the test as the edges of `ladder` is not proved here; `indepNum_ladder` is
proved directly on the graph.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§1.3.2, Theorem 1.3.5, p. 10,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The graph is the one
constructed in the proof of the theorem. The two-rail encoding and this test are derived
here. -/
def check (first prev : Option Bool) : List (Option Bool) → Bool
  | [] => decide (first=none ∨ prev=none ∨ first=prev)
  | x::s => decide (prev=none ∨ x=none ∨ x≠prev) && check first x s

/-- **The rail test as a chain condition and a seam condition.**
`check first prev s` holds exactly when no two consecutive entries of `prev :: s` are the same
occupied rail, and `first` equals the last entry of `prev :: s` unless one of the two is
empty.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§1.3.2, Theorem 1.3.5, p. 10,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The graph is the one
constructed in the proof of the theorem. This reformulation of the test is derived here. -/
theorem edges (first prev : Option Bool) (s : List (Option Bool)) : check first prev s=true ↔
    (prev::s).IsChain (fun a b => a=none ∨ b=none ∨ b≠a) ∧
    (first=none ∨ s.getLastD prev=none ∨ first=s.getLastD prev) := by
  induction s generalizing prev with
  | nil => simp [check]
  | cons a s ih =>
    have last : (a::s).getLastD prev=s.getLastD a := by cases s <;> rfl
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,ih,List.isChain_cons_cons,last,and_assoc]

/-- **Generate successive occupied rungs with alternating rail choices.**
The parameter supplies the first rail. A missing rung can be inserted separately to
remove a seam constraint when the full alternating pattern does not close.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§1.3.2, Theorem 1.3.5, p. 10,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The graph is the one
constructed in the proof of the theorem. These packings in the two-rail encoding are derived
here. -/
def zig : Nat → Bool → List (Option Bool)
  | 0,_ => [] | n+1,b => some b :: zig n (!b)

/-- **One can occupy every rung exactly in the odd case, and otherwise all but one.**
With $k+1$ rungs in the two-rail model, every legal packing meets the stated bound and
some legal packing attains it. The simple cubic graph in the text has at least two rungs.
The same equations also describe the one-rung boundary of the rail test.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§1.3.2, Theorem 1.3.5, p. 10,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The book proves
regularity of degree three, not this independence number. The parity obstruction and explicit
near-full packing are derived here. -/
theorem sharp (k : Nat) :
    let cap := if k%2=0 then k+1 else k
    (∀ f s, s.length=k → check f f s=true → ((f::s).countP Option.isSome)≤cap) ∧
    ∃ f s, s.length=k ∧ check f f s=true ∧ (f::s).countP Option.isSome=cap := by
  have len (n b) : (zig n b).length=n ∧ (zig n b).countP Option.isSome=n := by
    induction n generalizing b with
    | zero => simp [zig]
    | succ n ih => simp [zig,ih]
  have path (f : Option Bool) (p : Bool) (n : Nat) :
      check f (some p) (zig n (!p))=decide (f=none ∨ f=some (if n%2=0 then p else !p)) := by
    induction n generalizing p with
    | zero => simp [check,zig]
    | succ n ih =>
      have prev :=  ih (!p)
      have parity : ((n+1)%2=0) ↔ n%2≠0 := by omega
      cases p <;> by_cases e : n%2=0 <;> simpa [check,zig,e,parity] using prev
  have forced (f : Option Bool) (p : Bool) (s : List (Option Bool))
      (h : check f (some p) s=true) (all : s.countP Option.isSome=s.length) :
      s=zig s.length (!p) := by
    induction s generalizing p with
    | nil => rfl
    | cons a s ih =>
      have le := List.countP_le_length (p:=Option.isSome) (l:=s)
      cases a with
      | none => simp at all; omega
      | some b =>
        have bd : b≠p ∧ check f (some b) s=true := by simpa [check] using h
        have tail : s.countP Option.isSome=s.length := by simpa using all
        have eq : b=!p := (show ∀ x y : Bool, x≠y → x=!y by decide) b p bd.1
        simp only [List.length_cons,zig]; congr 1
        · exact congrArg some eq
        · simpa only [eq] using ih b bd.2 tail
  dsimp only; constructor
  · intro f s l h; have le := List.countP_le_length (p:=Option.isSome) (l:=s)
    cases f with
    | none => simp; split <;> omega
    | some b => simp only [List.countP_cons_of_pos (by simp : (some b).isSome=true)]; split
                · omega
                · rename_i odd; by_contra! bad
                  have all : s.countP Option.isSome=s.length := by omega
                  have eq := forced _ b s h all; rw [eq,path] at h
                  have notEven : s.length%2≠0 := by omega
                  cases b <;> simp [notEven] at h
  · by_cases even : k%2=0
    · exact ⟨some false,zig k true,(len ..).1,by simpa [path,even] using path (some false) false k,
        by simp [len,even]⟩
    · refine ⟨none,zig k true,(len ..).1,?_,by simp [len,even]⟩
      cases k with
      | zero => rfl
      | succ k => simpa [zig,check] using path none true k

/-- **The cubic graph on a cycle of length $2m$ with its $m$ diametrical chords.**
The vertices are $0,\dots,2m-1$. The edges are $\{i,i+1\}$ for $i+1<2m$, the closing edge
$\{2m-1,0\}$ and the chords $\{i,i+m\}$ for $i<m$.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§1.3.2, Theorem 1.3.5, p. 10,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The graph is the one
constructed in the proof of the theorem. -/
def ladder (m : ℕ) : SimpleGraph (Fin (2 * m)) :=
  SimpleGraph.fromRel fun u v =>
    (v : ℕ) = u + 1 ∨ ((u : ℕ) = 2 * m - 1 ∧ (v : ℕ) = 0) ∨ (v : ℕ) = u + m

private theorem ladder_adj {m : ℕ} (u v : Fin (2 * m)) :
    (ladder m).Adj u v ↔ (u : ℕ) ≠ v ∧
      (((v : ℕ) = u + 1 ∨ ((u : ℕ) = 2 * m - 1 ∧ (v : ℕ) = 0) ∨ (v : ℕ) = u + m) ∨
        ((u : ℕ) = v + 1 ∨ ((v : ℕ) = 2 * m - 1 ∧ (u : ℕ) = 0) ∨ (u : ℕ) = v + m)) := by
  simp [ladder, SimpleGraph.fromRel_adj, Fin.ext_iff]

/-- Every independent set has at most `m` vertices, and at most `m - 1` when `m` is even. -/
private theorem bound {m : ℕ} (hm : 2 ≤ m) (s : Finset (Fin (2 * m)))
    (hs : (ladder m).IsIndepSet s) : s.card ≤ if m % 2 = 1 then m else m - 1 := by
  classical
  have noAdj (u v : Fin (2 * m)) (hu : u ∈ s) (hv : v ∈ s) (h : (ladder m).Adj u v) : False := by
    have ne : u ≠ v := h.ne
    exact hs hu hv ne h
  let col : Fin (2 * m) → Fin m := fun v =>
    ⟨if (v : ℕ) < m then v else v - m, by split_ifs <;> omega⟩
  have inj : Set.InjOn col s := by
    intro u hu v hv e
    simp only [col, Fin.ext_iff] at e
    by_contra ne
    have ne' : (u : ℕ) ≠ v := fun h => ne (Fin.ext h)
    apply noAdj u v hu hv
    rw [ladder_adj]
    split_ifs at e <;> omega
  have le : s.card ≤ m := by
    simpa using Finset.card_le_card_of_injOn col (fun _ _ => Finset.mem_univ _) inj
  split_ifs with odd
  · exact le
  by_contra! big
  have full : s.card = m := by omega
  obtain ⟨mem, hmem⟩ : ∃ mem : ℕ → Prop,
      ∀ i, mem i ↔ ∃ h : i < 2 * m, (⟨i, h⟩ : Fin (2 * m)) ∈ s := ⟨_, fun _ => Iff.rfl⟩
  have cover (i : ℕ) (hi : i < m) : mem i ∨ mem (i + m) := by
    have img : s.image col = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn inj, full, Fintype.card_fin]
    have : (⟨i, hi⟩ : Fin m) ∈ s.image col := by rw [img]; exact Finset.mem_univ _
    obtain ⟨v, hv, e⟩ := Finset.mem_image.mp this
    simp only [col, Fin.ext_iff] at e
    split_ifs at e with lt
    · left; rw [hmem]; refine ⟨by omega, ?_⟩; convert hv using 1
      exact Fin.ext (show i = (v : ℕ) by omega)
    · right; rw [hmem]; refine ⟨by omega, ?_⟩; convert hv using 1
      exact Fin.ext (show i + m = (v : ℕ) by omega)
  have clash (i j : ℕ) (hi : mem i) (hj : mem j)
      (r : j = i + 1 ∨ (i = 2 * m - 1 ∧ j = 0) ∨ j = i + m) : False := by
    obtain ⟨hi, si⟩ := (hmem i).mp hi
    obtain ⟨hj, sj⟩ := (hmem j).mp hj
    apply noAdj _ _ si sj
    rw [ladder_adj]
    simp only
    omega
  have alt (i : ℕ) (hi : i < m) : (mem i ↔ (mem 0 ↔ i % 2 = 0)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have ih := ih (by omega)
      have step : mem (i + 1) ↔ ¬ mem i := by
        constructor
        · intro h1 h0; exact clash i (i + 1) h0 h1 (Or.inl rfl)
        · intro h0
          rcases cover i (by omega) with h | h
          · exact absurd h h0
          rcases cover (i + 1) hi with h' | h'
          · exact h'
          exact (clash (i + m) (i + 1 + m) h h' (Or.inl (by omega))).elim
      have par : (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 := by omega
      rw [step, ih, par]
      tauto
  have last := alt (m - 1) (by omega)
  have par : ¬ (m - 1) % 2 = 0 := by omega
  by_cases h0 : mem 0
  · have hl : ¬ mem (m - 1) := fun h => par (((last.mp h).mp h0))
    rcases cover (m - 1) (by omega) with h | h
    · exact hl h
    · exact clash (m - 1 + m) 0 h h0 (Or.inr (Or.inl ⟨by omega, rfl⟩))
  · have hl : mem (m - 1) := by
      rw [last]; exact ⟨fun h => absurd h h0, fun h => absurd h par⟩
    rcases cover 0 (by omega) with h | h
    · exact h0 h
    · exact clash (m - 1) (0 + m) hl h (Or.inl (by omega))

/-- **Independence number of the cycle with diametrical chords.** For $m\ge2$, the largest
independent set of `ladder m` has $m$ vertices when $m$ is odd and $m-1$ vertices when $m$ is
even.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§1.3.2, Theorem 1.3.5, p. 10,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The graph is the one
constructed in the proof of the theorem, which proves its regularity of degree three. The
independence number is derived here. -/
theorem indepNum_ladder {m : ℕ} (hm : 2 ≤ m) :
    (ladder m).indepNum = if m % 2 = 1 then m else m - 1 := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (ladder m).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    exact bound hm s hs.isIndepSet
  · set k := if m % 2 = 1 then m else m - 1 with hk
    have kcases : (m % 2 = 1 ∧ k = m) ∨ (m % 2 = 0 ∧ k = m - 1) := by
      rw [hk]; split_ifs <;> omega
    have km : k ≤ m := by omega
    let f : Fin k → Fin (2 * m) := fun i =>
      ⟨if (i : ℕ) % 2 = 0 then i else i + m, by split_ifs <;> omega⟩
    have inj : Function.Injective f := by
      intro i j e
      simp only [f, Fin.ext_iff] at e
      ext
      split_ifs at e <;> omega
    have indep : (ladder m).IsIndepSet (Finset.univ.image f : Finset (Fin (2 * m))) := by
      intro x hx y hy _ h
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      rw [ladder_adj] at h
      have hi := i.2
      have hj := j.2
      simp only [f] at h
      split_ifs at h <;> omega
    have := indep.card_le_indepNum
    rwa [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at this

end ChordPacking
