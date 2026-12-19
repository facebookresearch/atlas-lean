/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic

/-! # Locating several tape heads from sparse nearest-carriage distances -/

@[expose] public section
namespace CarriageShell
open Finset

/-- **A nearest-head report both excludes an open interval and requires contact at its boundary.**
A reading at a named integer cell must be attained by an installed head, and
no installed head may be closer. The tape and the sensor index set need not
be finite for this definition; the supplied head layout is finite. In the
absence of any sensor no condition is imposed on the empty layout.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
addressed tape cells. The nearest-head observation is local. Defined here. -/
def fits {J : Type*} (c d : J → ℤ) (H : Finset ℤ) :=
  ∀ j, (∀ h ∈ H, d j ≤ |h-c j|) ∧ ∃ h ∈ H, |h-c j|=d j

/-- **The entire tape-layout fiber is a nearest-neighbor path cover with forced sites.**
Take a finite set of allowed integer head positions, any set of reports at
integer cells, and a nonnegative integer distance for each report. Discard
every position too close to any reporting cell. A report with no surviving
endpoint makes fitting impossible. If just one of its two endpoints survives,
that site is compulsory; if two distinct endpoints survive, at least one must
be used. The two sites in each genuine choice are consecutive among *all*
surviving positions. Covering these local constraints suffices simultaneously
for all reports, including zero distances and repeated midpoint reports.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives tape
positions. The full layout-fiber reduction is local. Proved here. -/
theorem reduce {J : Type*} (U : Finset ℤ) (c d : J → ℤ) (nn : ∀ j, 0 ≤ d j) :
    let safe := fun h => h ∈ U ∧ ∀ j, d j ≤ |h-c j|
    let left := fun j => c j-d j
    let right := fun j => c j+d j
    (∀ H : Finset ℤ, H ⊆ U ∧ fits c d H ↔ (∀ h ∈ H, safe h) ∧ ∀ j,
      (safe (left j) ∧ left j ∈ H) ∨ (safe (right j) ∧ right j ∈ H)) ∧
      (∀ j h, safe h → left j < h → h < right j → False) ∧
      ∀ j, safe (left j) ∧ safe (right j) ∧ left j ≠ right j →
        left j < right j ∧ ∀ h, safe h → h ≤ left j ∨ right j ≤ h := by
  intro safe left right
  have ends j h : |h-c j|=d j ↔ h=left j ∨ h=right j := by
    dsimp [left,right]; rw [abs_eq_max_neg]; have :=nn j; omega
  have outside j h (ok : safe h) : h≤left j ∨ right j≤h := by
    have b:=ok.2 j; dsimp [left,right]; rw [abs_eq_max_neg] at b; omega
  refine ⟨?_,fun j h ok l r => by rcases outside j h ok with a|a <;> omega,?_⟩
  · intro H; constructor
    · rintro ⟨sub,all⟩; have ok h (m : h ∈ H) : safe h := ⟨sub m,fun j => (all j).1 h m⟩
      refine ⟨ok,?_⟩; intro j; obtain ⟨h,m,e⟩:=(all j).2
      rcases (ends j h).1 e with eq|eq <;> subst h
      · exact Or.inl ⟨ok _ m,m⟩
      · exact Or.inr ⟨ok _ m,m⟩
    · rintro ⟨ok,hit⟩; refine ⟨fun _ m => (ok _ m).1,?_⟩; intro j
      refine ⟨fun h m => (ok h m).2 j,?_⟩
      rcases hit j with ⟨_,m⟩|⟨_,m⟩
      · exact ⟨_,m,(ends j _).2 (Or.inl rfl)⟩
      · exact ⟨_,m,(ends j _).2 (Or.inr rfl)⟩
  · intro j h; refine ⟨?_,outside j⟩; have ne:=h.2.2; dsimp [left,right] at ne ⊢
    have :=nn j; omega

private def covered : List Bool → Prop
  | [] | [_] => True
  | a::b::l => (a=true ∨ b=true) ∧ covered (b::l)

/-- **Enumerate exact-size choices on an uninterrupted run of remaining two-way demands.**
Delete the compulsory sites and the demands they already serve. In a remaining
run every consecutive pair of candidate sites must contain a head. The input
is its natural number of sites and the prescribed number of heads. Each output
word marks precisely the head positions in their tape order. A single isolated
site counts as a run of length one and may be left empty.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
tape cells. The head-layout run census is local. Defined here. -/
def layouts : Nat → Nat → List (List Bool)
  | 0,k => if k=0 then [[]] else []
  | 1,0 => [[false]]
  | 1,1 => [[true]]
  | 1,_+2 => []
  | _+2,0 => []
  | n+2,k+1 => ((layouts (n+1) k).map (true::·)) ++ ((layouts n k).map (false::true::·))

/-- **The cheapest fits on each remaining run have one parity-sensitive multiplicity.**
After forced cells are selected, use a maximal run with all consecutive pairs
still requiring one selected endpoint. The enumeration includes each layout of
the specified size once and no others. For either two k or two k plus one sites,
fewer than k heads never suffice. At k heads the even run has k plus one
layouts and the odd run just one. This includes both an empty and an isolated
run. Independent runs can be fitted separately without duplicated choices.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
the tape model. The exact run-size and multiplicity calculation is local. Proved here. -/
theorem census :
    (∀ n k, (layouts n k).Nodup ∧ ∀ l, l ∈ layouts n k ↔ l.length=n ∧
      l.count true=k ∧ ∀ i (b : i+1<l.length), l[i]=true ∨ l[i+1]=true) ∧
    ∀ k, (layouts (2*k) k).length=k+1 ∧ (layouts (2*k+1) k).length=1 ∧
      ∀ j<k, layouts (2*k) j=[] ∧ layouts (2*k+1) j=[] := by
  have eqv (l : List Bool) : covered l ↔ ∀ i (b : i+1<l.length), l[i]=true ∨ l[i+1]=true := by
    induction l with
    | nil => simp [covered]
    | cons a l ih =>
      cases l with
      | nil => simp [covered]
      | cons b l =>
        constructor
        · rintro ⟨first,next⟩ i hi; cases i with
          | zero => exact first
          | succ i => exact (ih.mp next) i (by simpa using hi)
        · intro h; refine ⟨h 0 (by simp),ih.mpr ?_⟩; intro i hi; exact h (i+1) (by simpa using hi)
  have push (l : List Bool) : covered (true::l) ↔ covered l := by cases l <;> simp [covered]
  have rule n k : (layouts n k).Nodup ∧
      ∀ l, l ∈ layouts n k ↔ l.length=n ∧ l.count true=k ∧ covered l := by
    induction n using Nat.strong_induction_on generalizing k with
    | ind n ih =>
      rcases n with _|_|n
      · by_cases e : k=0 <;> simp [layouts,e,eq_comm,covered]
      · rcases k with _|_|k <;> simp only [layouts] <;> constructor
        all_goals first | decide | (intro l; cases l with
          | nil => simp
          | cons a l => cases l <;> cases a <;> simp [covered])
      · cases k with
        | zero =>
          simp only [layouts,List.nodup_nil,true_and,List.not_mem_nil,false_iff,not_and]
          intro l length c; cases l with
          | nil => simp at length
          | cons a l => cases l with
            | nil => simp at length
            | cons b l => cases a <;> cases b <;> simp_all [covered]
        | succ k =>
          obtain ⟨dn,hn⟩:=ih (n+1) (by omega) k; obtain ⟨dm,hm⟩:=ih n (by omega) k
          constructor
          · rw [layouts,List.nodup_append]; refine ⟨dn.map (fun _ _ h => (List.cons.inj h).2),
              dm.map (fun _ _ h => (List.cons.inj (List.cons.inj h).2).2),?_⟩
            intro a x b y; obtain ⟨u,_,rfl⟩:=List.mem_map.mp x
            obtain ⟨v,_,rfl⟩:=List.mem_map.mp y; simp
          · intro l; cases l with
            | nil => simp [layouts]
            | cons b l => cases b with
              | true => simp [layouts,List.mem_map,hn,push,eq_comm]
              | false => cases l with
                | nil => simp [layouts]
                | cons b l => cases b <;> simp [layouts,List.mem_map,hm,covered,push,eq_comm]
  refine ⟨fun n k => ⟨(rule n k).1,fun l => (rule n k).2 l |>.trans (by rw [eqv])⟩,?_⟩
  intro k; induction k with
  | zero => simp [layouts]
  | succ k ih =>
    obtain ⟨even,odd,short⟩:=ih
    have m : 2*(k+1)=2*k+2 := by omega
    have less : layouts (2*k+2) k=[] := by
      cases k with
      | zero => rfl
      | succ k => simp only [layouts,List.map_eq_nil_iff,List.append_eq_nil_iff]; exact
                    ⟨(short k (by omega)).2,(short k (by omega)).1⟩
    refine ⟨?_,?_,?_⟩
    · rw [m,layouts]; simp [even,odd]; omega
    · rw [m,show 2*k+2+1=(2*k+1)+2 by omega,layouts]; simp [less,odd]
    · intro j l; rw [m]; cases j with
      | zero => simp [layouts]
      | succ j => have lt : j<k := by omega
                  have e:=(short j lt).1; have o:=(short j lt).2
                  have g : layouts (2*k+2) j=[] := by
                    cases j with
                    | zero => rfl
                    | succ j => simp [layouts,(short j (by omega)).1,(short j (by omega)).2]
                  simp [layouts,e,o,g]

end CarriageShell
