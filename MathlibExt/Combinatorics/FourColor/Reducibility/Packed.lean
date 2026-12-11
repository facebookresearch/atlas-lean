/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.FourColor.Reducibility.Leaves
public import MathlibExt.Combinatorics.FourColor.Reducibility.KempeSound
public import MathlibExt.Combinatorics.FourColor.Reducibility.TraceSets

/-!
# Soundness of the coverage pass

The packed layout of a ring of size `n` stores, at each bit position `o`, the trace decoded from
the base-3 index `ConvNet.pos net o`. When the layout has the slot structure the pass relies on
(`GroupOK`: in group `k`, toggling in-slot bit `s` swaps `c2` and `c3` on the local edges `s` and
`k - 1`), every trace added by a coverage pass is in the Kempe co-closure of any predicate whose
co-closure contains the traces of the input.

## Main definitions

* `MetaMathlibExt.FourColor.Kempe.packedTrace`, `MetaMathlibExt.FourColor.Kempe.PValid`: the trace
  stored at a packed position, and whether it is a valid zero-sum trace.
* `MetaMathlibExt.FourColor.Kempe.GroupOK`: the slot structure of packed group `k`.

## Main results

* `MetaMathlibExt.FourColor.Kempe.pass_sound`: the coverage pass preserves the invariant that
  every stored valid trace is in the co-closure.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Color

theorem swap23_swap23 (e : Color) : swap23 (swap23 e) = e := by cases e <;> rfl

theorem swap23_eq_c1 {e : Color} : swap23 e = c1 ↔ e = c1 := by cases e <;> simp [swap23]

/-- **Composing flips**: flipping by `G` then by `F` flips by `F xor G`. -/
theorem flipL_flipL (F G : ℕ → Bool) (l : ℕ) (c : Colseq) :
    flipL F l (flipL G l c) = flipL (fun i => F i ^^ G i) l c := by
  induction c generalizing l with
  | nil => rfl
  | cons e c ih =>
    by_cases he : e = c1
    · simp [flipL, he, ih]
    · have he' : (if G l = true then swap23 e else e) ≠ c1 := by
        split_ifs
        · exact fun h => he (swap23_eq_c1.mp h)
        · exact he
      simp only [flipL, he, ↓reduceIte, he', ih, List.cons.injEq, and_true]
      by_cases hF : F l = true <;> by_cases hG : G l = true <;> simp [hF, hG, swap23_swap23]

theorem flipL_congr {F G : ℕ → Bool} (h : ∀ i, F i = G i) (l : ℕ) (c : Colseq) :
    flipL F l c = flipL G l c := by
  rw [show F = G from funext h]

/-- The number of non-`c1` edges of a trace. -/
def nonc1 (c : Colseq) : ℕ := (c.filter fun e => e ≠ c1).length

theorem length_localWord_of_matchg {lb : List Bool} {c : Colseq} {w : Chromogram}
    (h : matchg lb c w = true) : (localWord w).length = nonc1 c := by
  induction c generalizing lb w with
  | nil => cases w <;> cases lb <;> simp_all [matchg, localWord, nonc1]
  | cons e c ih =>
    cases w with
    | nil => cases lb <;> simp [matchg] at h
    | cons s w =>
      have e1 : ∀ t, localWord (t :: w) = (match t with
          | GramSymbol.gskip => none
          | GramSymbol.gpop1 => some GramSymbol.gpop0
          | t => some t).toList ++ localWord w := by
        intro t; cases t <;> rfl
      rcases lb with _ | ⟨b, lb⟩ <;> cases e <;> cases s <;> (try cases b) <;>
        simp only [matchg, Bool.false_eq_true] at h <;>
        simp [e1, nonc1, ih h]

namespace Kempe

open Trace3 ConvNet

/-- **The trace at a packed position**: `decodeB n (pos net o)`. -/
def packedTrace (n : ℕ) (net : List (ℕ × ℕ)) (o : ℕ) : Colseq := decodeB n (pos net o)

/-- **Valid packed positions**: the base-3 index `pos net o` is below `3 ^ (n - 1)` and its
decoded last colour is not `c0`. -/
def PValid (n : ℕ) (net : List (ℕ × ℕ)) (o : ℕ) : Prop :=
  pos net o < 3 ^ (n - 1) ∧ sumt (decode (List.range (n - 1)) (pos net o)) ≠ c0

/-- **The flip of a toggle**: toggling in-slot bit `s` of group `k` flips the local edges `s` and
`k - 1`. -/
def togFlip (k s : ℕ) (l : ℕ) : Bool := l == s || l + 1 == k

/-- **Slot structure of group `k`**: every position `groupOffset n k + j` with
`j < groupWidth n k` holds a valid trace with `k` non-`c1` edges, and toggling in-slot bit `s`
(`s + 1 < k`) flips its local edges `s` and `k - 1`. -/
structure GroupOK (n : ℕ) (net : List (ℕ × ℕ)) (k : ℕ) : Prop where
  valid : ∀ j < groupWidth n k, PValid n net (groupOffset n k + j)
  count : ∀ j < groupWidth n k, nonc1 (packedTrace n net (groupOffset n k + j)) = k
  toggle : ∀ j < groupWidth n k, ∀ s, s + 1 < k →
    packedTrace n net (groupOffset n k + (j ^^^ 2 ^ s)) =
      flipL (togFlip k s) 0 (packedTrace n net (groupOffset n k + j))

/-- **Flip of a chord list**: `chordFlip S l` is the parity of the number of chords of `S` with
end `l`. -/
def chordFlip : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => false
  | c :: S, l => (l == c.1 || l == c.2) ^^ chordFlip S l

theorem mod_two_pow_succ_lt {j s : ℕ} (h : j.testBit s = false) : j % 2 ^ (s + 1) < 2 ^ s := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at h
  simp only [decide_eq_false_iff_not] at h
  have hr : j % 2 ^ (s + 1) / 2 ^ s = j / 2 ^ s % 2 := by
    rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
  have : j % 2 ^ (s + 1) / 2 ^ s = 0 := by omega
  rwa [Nat.div_eq_zero_iff_lt (Nat.two_pow_pos s)] at this

theorem xor_two_pow_lt {j w s : ℕ} (hw : 2 ^ (s + 1) ∣ w) (hj : j < w) : j ^^^ 2 ^ s < w := by
  rw [Bits.xor_two_pow]
  split_ifs with h
  · omega
  · have hr := mod_two_pow_succ_lt (by simpa using h)
    obtain ⟨m, rfl⟩ := hw
    have hd := Nat.div_add_mod j (2 ^ (s + 1))
    have hq : j / 2 ^ (s + 1) < m := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; rwa [Nat.mul_comm]
    have hp : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
    have : 2 ^ (s + 1) * (j / 2 ^ (s + 1) + 1) ≤ 2 ^ (s + 1) * m := Nat.mul_le_mul_left _ hq
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

theorem flipL_false (l : ℕ) (c : Colseq) : flipL (fun _ => false) l c = c := by
  induction c generalizing l with
  | nil => rfl
  | cons e c ih => by_cases he : e = c1 <;> simp [flipL, he, ih]

theorem togFlip_one {k p q : ℕ} (hq : q + 1 = k) (S : List (ℕ × ℕ)) (l : ℕ) :
    (togFlip k p l ^^ chordFlip S l) = chordFlip ((p, q) :: S) l := by
  simp only [togFlip, chordFlip]
  cases e3 : (l == p) <;> cases e4 : (l == q) <;> cases e5 : (l + 1 == k) <;>
    cases chordFlip S l <;>
    simp only [beq_iff_eq, beq_eq_false_iff_ne] at e3 e4 e5 <;> simp <;> omega

theorem togFlip_two {k p q : ℕ} (hq : q + 1 < k) (hpq : p < q) (S : List (ℕ × ℕ)) (l : ℕ) :
    (togFlip k q l ^^ (togFlip k p l ^^ chordFlip S l)) = chordFlip ((p, q) :: S) l := by
  simp only [togFlip, chordFlip]
  cases e3 : (l == p) <;> cases e4 : (l == q) <;> cases e5 : (l + 1 == k) <;>
    cases chordFlip S l <;>
    simp only [beq_iff_eq, beq_eq_false_iff_ne] at e3 e4 e5 <;> simp <;> omega

/-- **Toggle masks flip chords**: on a group with the slot structure, xoring an in-slot index
with a toggle mask of `ν` flips the ends of a sublist of the chords of `ν`. -/
theorem toggles_flip {n : ℕ} {net : List (ℕ × ℕ)} {k : ℕ} (hG : GroupOK n net k)
    (hw : 2 ^ (k - 1) ∣ groupWidth n k) {j : ℕ} (hj : j < groupWidth n k) :
    ∀ {ν : List (ℕ × ℕ)}, ValidChords k ν → ∀ m ∈ toggles k ν, ∃ S, S.Sublist ν ∧
      j ^^^ m < groupWidth n k ∧
      packedTrace n net (groupOffset n k + (j ^^^ m)) =
        flipL (chordFlip S) 0 (packedTrace n net (groupOffset n k + j)) := by
  intro ν
  induction ν with
  | nil =>
    intro _ m hm
    simp only [toggles, List.mem_singleton] at hm
    subst hm
    refine ⟨[], List.Sublist.slnil, by simpa using hj, ?_⟩
    simp only [Nat.xor_zero]
    exact (flipL_false 0 _).symm
  | cons c ν ih =>
    intro hν m hm
    have hc := hν c List.mem_cons_self
    have hν' : ValidChords k ν := fun d hd => hν d (List.mem_cons_of_mem _ hd)
    simp only [toggles, List.mem_append, List.mem_map] at hm
    rcases hm with hm | ⟨m₀, hm₀, rfl⟩
    · obtain ⟨S, hS, h1, h2⟩ := ih hν' m hm
      exact ⟨S, hS.cons c, h1, h2⟩
    · obtain ⟨S, hS, h1, h2⟩ := ih hν' m₀ hm₀
      refine ⟨c :: S, hS.cons_cons c, ?_⟩
      obtain ⟨p, q⟩ := c
      simp only at hc
      rw [← Nat.xor_assoc]
      have hdp : 2 ^ (p + 1) ∣ groupWidth n k := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hw
      unfold cmask
      split_ifs with hq
      · refine ⟨xor_two_pow_lt hdp h1, ?_⟩
        rw [hG.toggle _ h1 p (by omega), h2, flipL_flipL]
        apply flipL_congr
        intro l
        exact togFlip_one hq S l
      · have hdq : 2 ^ (q + 1) ∣ groupWidth n k :=
          Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hw
        have h1' := xor_two_pow_lt hdp h1
        rw [← Nat.xor_assoc]
        refine ⟨xor_two_pow_lt hdq h1', ?_⟩
        rw [hG.toggle _ h1' q (by omega), hG.toggle _ h1 p (by omega), h2, flipL_flipL,
          flipL_flipL]
        apply flipL_congr
        intro l
        simp only [Bool.xor_assoc]
        exact togFlip_two (by omega) hc.1 S l

/-- **Disjoint chords**: no two chords of `ν` share an end. -/
def ChordsDisjoint (ν : List (ℕ × ℕ)) : Prop :=
  ν.Pairwise fun c d => c.1 ≠ d.1 ∧ c.1 ≠ d.2 ∧ c.2 ≠ d.1 ∧ c.2 ≠ d.2

instance : DecidablePred ChordsDisjoint := fun ν =>
  inferInstanceAs (Decidable (ν.Pairwise fun c d => c.1 ≠ d.1 ∧ c.1 ≠ d.2 ∧ c.2 ≠ d.1 ∧ c.2 ≠ d.2))

theorem chordFlip_eq_false {S : List (ℕ × ℕ)} {l : ℕ} (h : ∀ c ∈ S, l ≠ c.1 ∧ l ≠ c.2) :
    chordFlip S l = false := by
  induction S with
  | nil => rfl
  | cons c S ih =>
    have hc := h c List.mem_cons_self
    simp [chordFlip, hc.1, hc.2, ih fun d hd => h d (List.mem_cons_of_mem _ hd)]

theorem chordFlip_chord {S ν : List (ℕ × ℕ)} (hS : S.Sublist ν) (hd : ChordsDisjoint ν)
    {a b : ℕ} (hab : (a, b) ∈ ν) : chordFlip S a = chordFlip S b := by
  induction hS with
  | slnil => rfl
  | cons d hS ih =>
    rw [ChordsDisjoint, List.pairwise_cons] at hd
    rcases List.mem_cons.mp hab with rfl | hab
    · rw [chordFlip_eq_false, chordFlip_eq_false]
      · intro c hc; have := hd.1 c (hS.subset hc); exact ⟨fun h => this.2.2.1 h,
          fun h => this.2.2.2 h⟩
      · intro c hc; have := hd.1 c (hS.subset hc); exact ⟨fun h => this.1 h,
          fun h => this.2.1 h⟩
    · exact ih hd.2 hab
  | cons_cons d hS ih =>
    rw [ChordsDisjoint, List.pairwise_cons] at hd
    rcases List.mem_cons.mp hab with rfl | hab
    · rw [chordFlip, chordFlip, chordFlip_eq_false, chordFlip_eq_false]
      · simp
      · intro c hc; have := hd.1 c (hS.subset hc); exact ⟨fun h => this.2.2.1 h,
          fun h => this.2.2.2 h⟩
      · intro c hc; have := hd.1 c (hS.subset hc); exact ⟨fun h => this.1 h,
          fun h => this.2.1 h⟩
    · have := hd.1 _ hab
      simp only [chordFlip, ih hd.2 hab]
      have e1 : (a == d.1 || a == d.2) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨fun h => this.1 h.symm,
          fun h => this.2.2.1 h.symm⟩
      have e2 : (b == d.1 || b == d.2) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨fun h => this.2.1 h.symm,
          fun h => this.2.2.2 h.symm⟩
      rw [e1, e2]

theorem leaves_valid {k : ℕ} : ∀ (prog : List ℕ), ValidProg k prog →
    ∀ (st L : List (List (ℕ × ℕ))), (∀ μ ∈ st, ValidChords k μ) → (∀ μ ∈ L, ValidChords k μ) →
      ∀ μ ∈ leaves prog st L, ValidChords k μ := by
  intro prog
  induction prog with
  | nil => intro _ st L _ hL μ hμ; exact hL μ hμ
  | cons i is ih =>
    intro hprog st L hst hL μ hμ
    have hprog' : ValidProg k is := fun i' hi' => hprog i' (List.mem_cons_of_mem _ hi')
    rcases st with _ | ⟨μ₀, st⟩
    · rcases i with _ | _ | _ | c <;> simp only [leaves] at hμ <;>
        exact ih hprog' [] L (by simp) hL μ hμ
    · have hμ₀ := hst μ₀ List.mem_cons_self
      have hst' : ∀ ν ∈ st, ValidChords k ν := fun ν hν => hst ν (List.mem_cons_of_mem _ hν)
      rcases i with _ | _ | _ | c <;> simp only [leaves] at hμ
      · exact ih hprog' _ L (by simp_all) hL μ hμ
      · exact ih hprog' st _ hst' (by simp_all) μ hμ
      · exact ih hprog' st L hst' hL μ hμ
      · have hc := hprog (c + 3) List.mem_cons_self (by omega)
        simp only [Nat.add_sub_cancel] at hc
        refine ih hprog' _ L ?_ hL μ hμ
        intro ν hν
        rcases List.mem_cons.mp hν with rfl | hν
        · intro d hd
          rcases List.mem_append.mp hd with hd | hd
          · exact hμ₀ d hd
          · rw [List.mem_singleton] at hd; subst hd; exact hc
        · exact hst' ν hν

/-- **Checks on the matching program for `k` local edges**: its chord instructions are valid,
its leaves have disjoint chords, and it is complete (`leafCheck`). -/
def progCheck (k : ℕ) : Bool :=
  (prog k).all (fun i => decide (3 ≤ i → (i - 3) / 16 < (i - 3) % 16 ∧ (i - 3) % 16 < k)) &&
    (progLeaves k).all (fun ν => decide (ChordsDisjoint ν)) && leafCheck k

theorem progCheck_spec {k : ℕ} (h : progCheck k = true) :
    ValidProg k (prog k) ∧ (∀ ν ∈ progLeaves k, ChordsDisjoint ν ∧ ValidChords k ν) ∧
      leafCheck k = true := by
  simp only [progCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun ν hν => ⟨h2 ν hν, ?_⟩, h3⟩
  exact leaves_valid (prog k) h1 [[]] [] (by simp [ValidChords]) (by simp) ν hν

/-- The group vector of group `k` in the packed set `x`. -/
def groupVec (n k x : ℕ) : ℕ := (x >>> groupOffset n k) &&& (2 ^ groupWidth n k - 1)

theorem testBit_groupVec (n k x i : ℕ) :
    (groupVec n k x).testBit i =
      (x.testBit (groupOffset n k + i) && decide (i < groupWidth n k)) := by
  simp [groupVec, Bool.and_comm]

theorem groupVec_lt (n k x : ℕ) : groupVec n k x < 2 ^ groupWidth n k :=
  Nat.lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos _) (by norm_num))

theorem testBit_pass_aux {n x o : ℕ} :
    ∀ (L : List ℕ) (acc : ℕ),
      (L.foldl (fun acc j =>
        acc ||| (run (groupWidth n (2 * (j + 1))) (2 * (j + 1)) (prog (2 * (j + 1)))
          [groupVec n (2 * (j + 1)) x] (2 ^ groupWidth n (2 * (j + 1)) - 1) <<<
            groupOffset n (2 * (j + 1)))) acc).testBit o = true →
      acc.testBit o = true ∨ ∃ i ∈ L, groupOffset n (2 * (i + 1)) ≤ o ∧
        (run (groupWidth n (2 * (i + 1))) (2 * (i + 1)) (prog (2 * (i + 1)))
          [groupVec n (2 * (i + 1)) x] (2 ^ groupWidth n (2 * (i + 1)) - 1)).testBit
          (o - groupOffset n (2 * (i + 1))) = true := by
  intro L
  induction L with
  | nil => intro acc h; exact Or.inl h
  | cons i L ih =>
    intro acc h
    simp only [List.foldl_cons] at h
    rcases ih _ h with h | ⟨i', hi', h'⟩
    · simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq] at h
      rcases h with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, List.mem_cons_self, h1, h2⟩
    · exact Or.inr ⟨i', List.mem_cons_of_mem _ hi', h'⟩

/-- **Bits of a coverage pass**: a bit of `pass n x` is a bit of `x`, or bit `j` of the matching
program's result on some group `k` with `j < groupWidth n k`. -/
theorem testBit_pass {n x o : ℕ} (h : (pass n x).testBit o = true) :
    x.testBit o = true ∨ ∃ i < n / 2, ∃ j < groupWidth n (2 * (i + 1)),
      o = groupOffset n (2 * (i + 1)) + j ∧
        (run (groupWidth n (2 * (i + 1))) (2 * (i + 1)) (prog (2 * (i + 1)))
          [groupVec n (2 * (i + 1)) x] (2 ^ groupWidth n (2 * (i + 1)) - 1)).testBit j = true := by
  rcases testBit_pass_aux (List.range (n / 2)) _ h with h | ⟨i, hi, h1, h2⟩
  · simp only [Nat.testBit_and, Bool.and_eq_true] at h
    exact Or.inl h.1
  · right
    refine ⟨i, List.mem_range.mp hi, o - groupOffset n (2 * (i + 1)), ?_, by omega, h2⟩
    have := run_acc _ _ _ h2
    simp only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at this
    exact this

theorem groupWidth_dvd (n i : ℕ) : 2 ^ (2 * (i + 1) - 1) ∣ groupWidth n (2 * (i + 1)) := by
  unfold groupWidth
  have h1 : 2 * (i + 1) ≠ 0 := by omega
  have h2 : ¬ 2 * (i + 1) % 2 = 1 := by omega
  simp only [h1, h2, ↓reduceIte]
  exact Dvd.intro_left _ rfl

/-- **Soundness of the coverage pass**: if every packed group of the ring size `n` has the slot
structure and its matching program passes `progCheck`, and every valid trace stored in `x` lies
in a set `K` closed under covering (a trace all of whose chromograms are matched by traces of
`K` is in `K`), then so does every valid trace stored in `pass n x`. -/
theorem pass_sound {n : ℕ} {net : List (ℕ × ℕ)} {K : Colseq → Prop}
    (hG : ∀ i < n / 2, GroupOK n net (2 * (i + 1)))
    (hP : ∀ i < n / 2, progCheck (2 * (i + 1)) = true)
    (hK : ∀ c, (∀ w, matchg [] c w = true → ∃ c', K c' ∧ matchg [] c' w = true) → K c)
    {x : ℕ} (hx : ∀ o, x.testBit o = true → PValid n net o → K (packedTrace n net o))
    (o : ℕ) (ho : (pass n x).testBit o = true) (hv : PValid n net o) :
    K (packedTrace n net o) := by
  rcases testBit_pass ho with h | ⟨i, hi, j, hj, rfl, hrun⟩
  · exact hx o h hv
  set k := 2 * (i + 1) with hk
  obtain ⟨hvp, hleaf, hlc⟩ := progCheck_spec (hP i hi)
  have hGk := hG i hi
  have hw := groupWidth_dvd n i
  rw [← hk] at hw
  apply hK
  intro w hmw
  obtain ⟨μ, hscan, hch⟩ := scanL_of_matchg hmw
  have hlen : (localWord w).length = k := by
    rw [length_localWord_of_matchg hmw, hGk.count j hj]
  obtain ⟨ν, hν, hperm⟩ := exists_leaf hlc hlen hch
  have hcl := testBit_run (x := groupVec n k x) j (prog k) hvp [[]] (by simp [ValidChords]) _ []
    hrun ν hν
  simp only [List.not_mem_nil, false_or] at hcl
  obtain ⟨hdisj, hvalid⟩ := hleaf ν hν
  obtain ⟨m, hm, hbit⟩ := (testBit_closure' hvalid hw (groupVec_lt n k x) j).mp hcl
  obtain ⟨S, hS, hlt, htr⟩ := toggles_flip hGk hw hj hvalid m hm
  rw [testBit_groupVec, Bool.and_eq_true] at hbit
  refine ⟨packedTrace n net (groupOffset n k + (j ^^^ m)),
    hx _ hbit.1 (hGk.valid _ hlt), ?_⟩
  rw [htr]
  apply matchg_flipL (chordFlip S) hscan
  intro p hp
  exact chordFlip_chord hS hdisj (hperm.symm.subset hp)

end Kempe

end MetaMathlibExt.FourColor
