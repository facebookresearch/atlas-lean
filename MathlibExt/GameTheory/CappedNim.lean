/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SpragueGrundy
public import MathlibExt.GameTheory.BoutonNim
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Card
import Batteries.Data.Nat.Bitwise.Lemmas
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! # All winning removals in Nim with a separate cap on each heap -/

@[expose] public section

open Finset MetaMathlibExt.SpragueGrundy

namespace MathlibExt.GameTheory.CappedNim

variable {n : ℕ}

private abbrev Board (n : ℕ) := Fin n → ℕ

private abbrev lower (p : Board n) (i : Fin n) (a : ℕ) := Function.update p i (p i - a)

private theorem decrease (p : Board n) (i : Fin n) (a : ℕ) (ha : 0 < a) (hp : a ≤ p i) :
    ∑ j, lower p i a j < ∑ j, p j := by
  have dec := sum_update_of_mem (mem_univ i) p (p i - a)
  have old := sum_update_of_mem (mem_univ i) p (p i)
  rw [Function.update_eq_self] at old
  change (∑ j, Function.update p i (p i - a) j) < _; rw [dec, old]; omega

/-- **Normal-play Nim with heap-specific removal caps.**
For $n$ labeled heaps, a natural cap $c_i$ and initial size $p_i$ per heap, one move chooses
one heap $i$ and removes an integer from $1$ through $\min(c_i,p_i)$. The player unable to
move loses. The rank is the total chip count; a cap of zero freezes that heap.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercises 1.1–1.2, p. 32, specify particular common and unequal caps. This finite-family
model with possibly frozen or empty heaps is defined here. -/
def game (c p : Fin n → ℕ) : ImpartialGame where
  Pos := Fin n → ℕ
  eqDec := inferInstance
  moves b := univ.biUnion fun i => (Icc 1 (min (c i) (b i))).image
    (fun a => Function.update b i (b i-a))
  rank b := ∑ i, b i
  rank_lt b q h := by
    obtain ⟨i, _, hqi⟩ := mem_biUnion.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hqi
    exact decrease b i a (mem_Icc.mp ha).1 (le_trans (mem_Icc.mp ha).2 (min_le_right ..))
  start := p

private def residues (c p : Board n) := List.ofFn (fun i => p i % (c i+1))

/-- **Xor score of a capped Nim position.**
For $n$ labeled heaps of sizes $p_i$ and caps $c_i$ in normal play, reduce each size modulo
$c_i+1$ and take the bitwise exclusive-or of these residues. The empty fold is zero.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercises 1.1–1.2, p. 32, ask about the outcomes for specified heap and cap choices. The
score for arbitrary finite boards is the formula verified here. -/
def score (c p : Fin n → ℕ) := (List.ofFn fun i => p i % (c i+1)).foldl Nat.xor 0

private local instance : Std.Associative Nat.xor := ⟨Nat.xor_assoc⟩
private abbrev X (l : List ℕ) := l.foldl Nat.xor 0

private theorem prepend (a : ℕ) (l : List ℕ) : X (a :: l) = a ^^^ X l := by
  simpa only [X, List.foldl_cons, Nat.xor_eq, Nat.zero_xor, Nat.xor_zero] using
    (List.foldl_assoc (op := Nat.xor) (l := l) (a₁ := a) (a₂ := 0))

private theorem replaced (l : List ℕ) (i t : ℕ) (hi : i < l.length) :
    X (l.set i t) = X l ^^^ l[i] ^^^ t := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero =>
      change X (t :: l) = X (x :: l) ^^^ x ^^^ t
      rw [prepend, prepend, Nat.xor_right_comm x (X l) x, Nat.xor_self, Nat.zero_xor, Nat.xor_comm]
    | succ j =>
      have hj : j < l.length := by simpa using hi
      change X (x :: l.set j t) = X (x :: l) ^^^ l[j] ^^^ t
      rw [prepend, prepend, ih j hj]; simp only [Nat.xor_assoc]

private theorem residue_edit (c p : Board n) (i : Fin n) (a : ℕ) :
    residues c (lower p i a) = (residues c p).set i.val ((p i-a) % (c i+1)) := by
  apply List.ext_getElem (by simp [residues]); intro j hj₁ hj₂
  have hj : j < n := by simpa [residues] using hj₁
  by_cases h : i.val = j
  · subst j; simp [residues, lower]
  · have ne : (⟨j,hj⟩ : Fin n) ≠ i := fun e => h (congrArg Fin.val e).symm
    simp [residues, lower, h, Function.update_of_ne ne]

private theorem score_edit (c p : Board n) (i : Fin n) (a : ℕ) :
    score c (lower p i a) = (score c p ^^^ (p i % (c i+1))) ^^^ ((p i-a) % (c i+1)) := by
  change X (residues c (lower p i a)) = _
  rw [residue_edit, replaced _ _ _ (by simp [residues])]
  simp [residues, X, score]

private def gap (h d t : ℕ) : ℕ := if t ≤ h % d then h % d - t else h % d + d - t

private theorem gap_spec {h d t a : ℕ} (hd : 0 < d) (ht : t < d) (ha : a < d) (ah : a ≤ h) :
    (h-a) % d = t ↔ a = gap h d t := by
  have rlt := Nat.mod_lt h hd
  have small : gap h d t < d := by unfold gap; split <;> omega
  have congr : t + gap h d t ≡ h [MOD d] := by
    unfold gap; split_ifs with le
    · rw [show t + (h%d-t) = h%d by omega]; exact Nat.mod_modEq ..
    · change (t + (h%d+d-t)) % d = h % d
      rw [show t+(h%d+d-t) = h%d+d by omega, Nat.add_mod_right, Nat.mod_mod]
  have restore : h-a+a = h := Nat.sub_add_cancel ah
  constructor
  · intro eq
    have same : h-a ≡ t [MOD d] := by change _ = t % d; rw [eq, Nat.mod_eq_of_lt ht]
    have z := same.add_right a; rw [restore] at z
    exact (Nat.ModEq.add_left_cancel' t (z.symm.trans congr.symm)).eq_of_lt_of_lt ha small
  · rintro rfl
    have z := Nat.ModEq.add_right_cancel' (gap h d t)
      (show h-gap h d t + gap h d t ≡ t + gap h d t [MOD d] by rw [restore]; exact congr.symm)
    exact Eq.trans z (Nat.mod_eq_of_lt ht)

private theorem reduce_to (c p : Board n) (hne : score c p ≠ 0) :
    ∃ i a, a ∈ Icc 1 (min (c i) (p i)) ∧ score c (lower p i a) = 0 := by
  let l := residues c p
  obtain ⟨j,t,ht,after⟩ := (MetaMathlibExt.BoutonNim.bouton_nim_p_positions l).2 hne
  let i : Fin n := ⟨j.val, by simpa [l, residues] using j.isLt⟩
  have atj : l.get j = p i % (c i+1) := List.get_ofFn _ j
  have less : t < p i % (c i+1) := ht.trans_eq atj
  let a := p i % (c i+1) - t
  have rd : p i % (c i+1) < c i+1 := Nat.mod_lt _ (by omega)
  have ah : a ≤ p i := (Nat.sub_le _ _).trans (Nat.mod_le _ _)
  have ac : a < c i+1 := (Nat.sub_le _ _).trans_lt rd
  have ok : a ∈ Icc 1 (min (c i) (p i)) :=
    mem_Icc.mpr ⟨Nat.sub_pos_of_lt less, le_min (by omega) ah⟩
  have take := (gap_spec (h := p i) (d := c i+1) (t := t) (a := a) (by omega)
    (less.trans rd) ac ah).mpr (by simp [gap, a, less.le])
  refine ⟨i,a,ok, ?_⟩
  change X (l.set j.val t) = 0 at after
  rw [replaced _ _ _ j.isLt] at after
  change X l ^^^ l.get j ^^^ t = 0 at after
  rw [atj] at after
  rw [score_edit, take]; exact after

private theorem zero_avoids (c p : Board n) (z : score c p = 0) (i : Fin n) (a : ℕ)
    (ha : a ∈ Icc 1 (min (c i) (p i))) : score c (lower p i a) ≠ 0 := by
  rw [score_edit, z, Nat.zero_xor, ne_eq, Nat.xor_eq_zero_iff]
  intro same
  have ⟨apos, cap⟩ := mem_Icc.mp ha
  have eq := (gap_spec (h := p i) (d := c i+1) (t := p i % (c i+1)) (a := a)
    (by omega) (Nat.mod_lt _ (by omega)) (by omega) (by omega)).mp same.symm
  simp [gap] at eq; omega

/-- **Losing positions in Nim with heterogeneous caps.**
On a finite labeled board with natural sizes $p_i$ and caps $c_i$, a move removes at least
one chip from exactly one heap, never exceeding its size or its cap. In normal play the
next player loses against optimal play exactly when the xor of the residues $p_i\bmod(c_i+1)$
is zero. This includes empty boards and zero caps.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercises 1.1–1.2, p. 32, ask for four- and two-heap outcomes. The arbitrary-cap criterion
is derived here, using the library's ordinary Nim move theorem on the residues. -/
theorem losing_iff (c start p : Fin n → ℕ) : IsP (game c start) p ↔ score c p = 0 := by
  let _ := (game c start).eqDec
  induction p using (wfRel (game c start)).induction with
  | h p ih =>
    rw [isP_iff]; constructor
    · intro hp; by_contra hn
      obtain ⟨i,a,ha,zero⟩ := reduce_to c p hn
      exact hp _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨a,ha,rfl⟩⟩)
        ((ih _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨a,ha,rfl⟩⟩)).mpr zero)
    · intro z q hq; obtain ⟨i,_, hqi⟩ := mem_biUnion.mp hq
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hqi
      exact fun hp => zero_avoids c p z i a ha ((ih _ hq).mp hp)

/-- **Heap indices that admit a winning removal.**
For a capped normal-play Nim board let $d_i=c_i+1$, $r_i=p_i\bmod d_i$ and $S$ be the xor
of all residues. Set $t_i=S\mathbin{\mathrm{xor}} r_i$. Heap $i$ can be used exactly when
$t_i<d_i$ and the forward count from $t_i$ to $r_i$ modulo $d_i$ is positive and at most
$p_i$. This count is $r_i-t_i$ if $t_i\le r_i$ and $r_i+d_i-t_i$ otherwise. The test thus
includes wraparound when the new residue is larger, but excludes unaffordable removals.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercises 1.1–1.2, p. 32, set the rules in particular cases. The per-heap arithmetic test
for general caps is derived here. -/
def eligible (c p : Fin n → ℕ) : Finset (Fin n) := univ.filter fun i =>
  let d := c i+1
  let r := p i % d
  let t := score c p ^^^ r
  let a := if t ≤ r then r-t else r+d-t
  t < d ∧ 0 < a ∧ a ≤ p i

/-- **Each eligible heap gives exactly one winning move.**
Let $p$ be any finite board of labeled heaps with natural removal caps $c_i$ in normal play.
In heap $i$, put $d=c_i+1$, $r=p_i\bmod d$, $t=S\mathbin{\mathrm{xor}}r$ with $S$ the xor
score of the entire board. A move taking $a$ chips is legal and leaves the next player losing
exactly when the heap is eligible and $a$ is the cyclic difference $r-t$ modulo $d$ in
$\{0,\ldots,d-1\}$. Consequently the number of winning labeled moves is the number of
eligible heaps, not the number of distinct target residues or distinct unlabeled boards.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercises 1.1–1.2, p. 32, request outcomes and a winning opening in the stated examples. The
complete list and count criterion for an arbitrary capped board are proved here. -/
theorem all_winning_removals (c p : Fin n → ℕ) :
    let amount (i : Fin n) := let d := c i+1; let r := p i % d; let t := score c p ^^^ r
                              if t ≤ r then r-t else r+d-t
    let wins := {m : Fin n × ℕ | m.2 ∈ Icc 1 (min (c m.1) (p m.1)) ∧
      IsP (game c p) (Function.update p m.1 (p m.1-m.2))}
    (∀ i a, (i,a) ∈ wins ↔ i ∈ eligible c p ∧ a = amount i) ∧
      wins.ncard = (eligible c p).card := by
  intro amount wins
  have iffAt (i a) : (i,a) ∈ wins ↔ i ∈ eligible c p ∧ a = amount i := by
    let d := c i + 1; let r := p i % d; let t := score c p ^^^ r
    change (a ∈ Icc 1 (min (c i) (p i)) ∧ IsP (game c p) (lower p i a)) ↔ _
    rw [losing_iff, score_edit, Nat.xor_eq_zero_iff]
    change (a ∈ Icc 1 (min (c i) (p i)) ∧ t = (p i-a) % d) ↔ _
    have mem : i ∈ eligible c p ↔ t < d ∧ 0 < gap (p i) d t ∧ gap (p i) d t ≤ p i :=
      mem_filter.trans (by simp [gap, t, r, d])
    rw [mem]; change _ ↔ _ ∧ a = gap (p i) d t
    have hd : 0 < d := Nat.succ_pos _
    constructor
    · rintro ⟨ha, eq⟩; obtain ⟨apos, lim⟩ := mem_Icc.mp ha
      have ht : t < d := eq ▸ Nat.mod_lt _ hd
      have amt := (gap_spec hd ht (show a < d by dsimp [d]; omega)
        (show a ≤ p i by omega)).mp eq.symm
      exact ⟨⟨ht, amt ▸ apos, amt ▸ (show a ≤ p i by omega)⟩, amt⟩
    · rintro ⟨⟨ht,apos,lim⟩, rfl⟩
      have rd := Nat.mod_lt (p i) hd
      have small : gap (p i) d t < d := by unfold gap; split <;> omega
      have ha : gap (p i) d t ∈ Icc 1 (min (c i) (p i)) :=
        mem_Icc.mpr ⟨apos, le_min (Nat.le_of_lt_succ small) lim⟩
      exact ⟨ha, ((gap_spec hd ht small lim).mpr rfl).symm⟩
  refine ⟨iffAt, ?_⟩
  have image : wins = (fun i => (i, amount i)) '' (eligible c p : Set (Fin n)) := by
    ext ⟨i,a⟩; simp only [Set.mem_image, mem_coe, iffAt]; constructor
    · rintro ⟨hi,rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨j,hj,eq⟩; cases eq; exact ⟨hj, rfl⟩
  rw [image, Set.ncard_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq),
    Set.ncard_coe_finset]

/-- **Winning openings on the four heaps and losing pairs for two different caps.**
In normal play on heaps $(9,10,11,12)$, the only winning ordinary Nim opening takes four
from heap four. A common cap of twelve models ordinary play here since no heap can grow.
With cap nine the winning openings are taking six from heap one or four from heap four.
For two heaps of arbitrary natural sizes $m,n$ with caps four and five respectively, the
next player loses exactly when $m\bmod 5=n\bmod 6$. The formal indices start at zero.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercises 1.1–1.2, p. 32, pose these positions and rules. The complete winning-opening lists
and the two-heap residue equality are answers proved here. -/
theorem textbook_openings :
    let p : Fin 4 → ℕ := ![9,10,11,12]
    let win (c : ℕ) (i : Fin 4) (a : ℕ) := a ∈ Icc 1 (min c (p i)) ∧
      IsP (game (fun _ => c) p) (Function.update p i (p i-a))
    (∀ i a, win 12 i a ↔ i = 3 ∧ a = 4) ∧
      (∀ i a, win 9 i a ↔ (i = 0 ∧ a = 6) ∨ (i = 3 ∧ a = 4)) ∧
      ∀ m n : ℕ, IsP (game ![4,5] ![m,n]) ![m,n] ↔ m % 5 = n % 6 := by
  intro p win
  have convertWin (c : ℕ) (i : Fin 4) (a : ℕ) : win c i a ↔
      a ∈ Icc 1 (min c (p i)) ∧ score (fun _ => c) (lower p i a) = 0 := by
    change (_ ∧ IsP _ _) ↔ _; rw [losing_iff]
  have bounded (c : ℕ) (i : Fin 4) (a : ℕ) (large : 12 < a) : ¬ win c i a := by
    intro h; have ha := (mem_Icc.mp ((convertWin c i a).mp h).1).2.trans (min_le_right ..)
    have hp : ∀ j, p j ≤ 12 := by decide
    exact (Nat.not_le_of_lt large) (ha.trans (hp i))
  constructor
  · intro i a; by_cases ha : a < 13
    · have check : ∀ j : Fin 4, ∀ b : Fin 13,
          (b.val ∈ Icc 1 (min 12 (p j)) ∧ score (fun _ => 12) (lower p j b.val) = 0) ↔
          j = 3 ∧ b.val = 4 := by decide
      exact (convertWin 12 i a).trans (check i ⟨a,ha⟩)
    · exact iff_of_false (bounded 12 i a (by omega)) (by omega)
  constructor
  · intro i a; by_cases ha : a < 13
    · have check : ∀ j : Fin 4, ∀ b : Fin 13,
          (b.val ∈ Icc 1 (min 9 (p j)) ∧ score (fun _ => 9) (lower p j b.val) = 0) ↔
          (j = 0 ∧ b.val = 6) ∨ (j = 3 ∧ b.val = 4) := by decide
      exact (convertWin 9 i a).trans (check i ⟨a,ha⟩)
    · exact iff_of_false (bounded 9 i a (by omega)) (by omega)
  · intro m n; rw [losing_iff]; simp [score, List.ofFn_succ, Nat.xor_eq, Nat.xor_eq_zero_iff]

end MathlibExt.GameTheory.CappedNim
