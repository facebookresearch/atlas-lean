/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Checkpoint certificates for a deterministic bounded-work computation

Guess all checkpoint bits, then universally choose a segment and replay just that segment.
The checker scans the certificate in order. It does not get an oracle for the source trajectory.
The proof of soundness forces every block of a successful certificate to be the actual endpoint.
-/

@[expose] public section

namespace Cslib.Complexity.Checkpoint

/-- **Local binary machine with a bounded work window.**
A machine has $q$ live labels and two more labels, $q$ and $q+1$. It consists of an initial
live label and a transition table, which sends a live label, an input symbol (a bit, or no bit
for the endmarker) and a work bit to a next label among the $q+2$, a new work bit and two
optional bits, the input-head and work-head moves.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§5.4, Claim 5.14.1, p. 97, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source verifies a deterministic computation by checking successive configurations. The
finite state set and the transition function are those of the source's Turing machines (§1.2,
pp. 16–17). The bounded binary tapes are specified here. -/
structure Machine (q : ℕ) where
  start : Fin q
  table : Fin q → Option Bool → Bool → Fin (q + 2) × Bool × Option Bool × Option Bool

/-- **Checkpoint configuration.**
On $n$ read-only input bits and $w+1$ mutable work cells, keep the finite control and both head
positions and the contents of the work cells. The input head may be just past the last bit.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§5.4, Claim 5.14.1, p. 97, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source verifies a deterministic computation by checking successive configurations. The
finite binary configuration is defined here. -/
structure Config (q n w : ℕ) where
  label : Fin (q + 2)
  input : Fin (n + 1)
  head : Fin (w + 1)
  tape : Fin (w + 1) → Bool

variable {q n w : ℕ} (M : Machine q) (x : Fin n → Bool)
private def move {k} (i : Fin (k + 1)) : Option Bool → Fin (k + 1)
  | none => i
  | some false => ⟨i.val-1,by omega⟩
  | some true => ⟨min (i.val+1) k,by omega⟩
private def tick (c : Config q n w) : Config q n w :=
  if live : c.label.val < q then
    let a := M.table ⟨_,live⟩ (if hi : c.input.val < n then some (x ⟨_,hi⟩) else none)
      (c.tape c.head)
    ⟨a.1,move c.input a.2.2.1,move c.head a.2.2.2,Function.update c.tape c.head a.2.1⟩
  else c
private def start : Config q n w :=
  ⟨⟨M.start.val,by have := M.start.isLt; omega⟩,0,0,fun _ => false⟩
private def yes (c : Config q n w) := decide (c.label.val = q)

/-- **Bounded-work machine verdict at a clock.**
For a fixed machine, an $n$-bit word, $w+1$ work cells and $t$ local steps, start at the
machine's initial label with both heads at zero and all work bits false. One step at a live label
reads the input bit under the input head (no bit when the head is just past the last bit) and
the work bit under the work head, applies the table, writes the new work bit at the work head,
and moves each head: no bit stays, false moves left and true moves right, clamped at either
boundary. At the labels $q$ and $q+1$ a step changes nothing, so both are absorbing. Return true
exactly when the label is $q$ (accepting) after the $t$ steps; the rejecting label $q+1$ or a
live label yields false.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§5.4, Claim 5.14.1, p. 97, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source verifies a deterministic computation by checking successive configurations. Staying
in place on a left move from the leftmost cell, and halting states that the transition function
cannot leave, are the source's Turing machine conventions (§1.2, p. 17). The fixed-clock
acceptance predicate for this bounded-work machine, including the clamp at the right end of
its bounded tapes, is defined here. -/
@[no_expose] def acceptsAt (w t : ℕ) : Bool := yes ((tick M x)^[t] (start (n := n) (w := w) M))

-- One-hot headers allow a simple serial decoder. Invalid encodings never pass all comparisons.
private abbrev Addr (q n w : ℕ) := Fin (q + 2) ⊕ Fin (n + 1) ⊕ Fin (w + 1) ⊕ Fin (w + 1)
private abbrev Block (q n w : ℕ) := Addr q n w → Bool
private def width (q n w : ℕ) := q + n + 2*w + 5
private def pack (c : Config q n w) : Block q n w := Sum.elim (· == c.label)
  (Sum.elim (· == c.input) (Sum.elim (· == c.head) c.tape))
private def find {k} (f : Fin (k + 1) → Bool) : List (Fin (k + 1)) → Fin (k + 1) × ℕ
  | [] => (0,0)
  | j::l => if f j then (j,1) else let r := find f l; (r.1,r.2+1)
private theorem find_self {k} (i : Fin (k + 1)) (l : List (Fin (k + 1))) (h : i ∈ l) :
    (find (· == i) l).1 = i := by
  induction l with
  | nil => simp at h
  | cons j l ih => by_cases e : j = i <;> simp_all [find, Ne.symm]
private theorem find_cost {k} (f : Fin (k + 1) → Bool) (l) : (find f l).2 ≤ l.length := by
  induction l with
  | nil => rfl
  | cons j l ih => cases h : f j <;> simp [find,h]; omega
private def decode (c : Block q n w) : Config q n w × ℕ :=
  let a := find (fun i => c (.inl i)) (List.finRange (q+2))
  let b := find (fun i => c (.inr (.inl i))) (List.finRange (n+1))
  let h := find (fun i => c (.inr (.inr (.inl i)))) (List.finRange (w+1))
  (⟨a.1,b.1,h.1,fun i => c (.inr (.inr (.inr i)))⟩,a.2+b.2+h.2+(w+1))
private theorem roundtrip (c : Config q n w) : (decode (pack c)).1 = c := by
  cases c; simp [decode,pack,find_self,List.mem_finRange]
private theorem decode_cost (c : Block q n w) : (decode c).2 ≤ width q n w := by
  dsimp only [decode,width]
  have bound {k} (f : Fin (k + 1) → Bool) : (find f (List.finRange (k+1))).2 ≤ k+1 := by
    simpa using find_cost f (List.finRange (k+1))
  have a := bound (fun i => c (.inl i)); change (find _ (List.finRange (q+2))).2 ≤ q+2 at a
  have b := bound (fun i => c (.inr (.inl i)))
  have h := bound (fun i => c (.inr (.inr (.inl i)))); omega

private def addresses (q n w : ℕ) : List (Addr q n w) := (List.finRange (q+2)).map Sum.inl ++
  (List.finRange (n+1)).map (Sum.inr ∘ Sum.inl) ++
  (List.finRange (w+1)).map (Sum.inr ∘ Sum.inr ∘ Sum.inl) ++
  (List.finRange (w+1)).map (Sum.inr ∘ Sum.inr ∘ Sum.inr)
private theorem all_addr (i : Addr q n w) : i ∈ addresses q n w := by
  rcases i with a | b | c | d <;> simp [addresses,Function.comp_def]
private def matchBits (u v : Block q n w) : List (Addr q n w) → Bool × ℕ
  | [] => (true,0)
  | i::l => if u i = v i then let t := matchBits u v l; (t.1,t.2+1) else (false,1)
private theorem match_spec (u v : Block q n w) (l) :
    ((matchBits u v l).1 = true ↔ ∀ i ∈ l, u i = v i) ∧ (matchBits u v l).2 ≤ l.length := by
  induction l with
  | nil => simp [matchBits]
  | cons i l ih => by_cases eq : u i = v i <;> simp_all [matchBits]
private theorem eq_spec (u v : Block q n w) :
    ((matchBits u v (addresses q n w)).1 = true ↔ u = v) ∧
      (matchBits u v (addresses q n w)).2 ≤ width q n w := by
  have h := match_spec u v (addresses q n w)
  exact ⟨h.1.trans ⟨fun e => funext fun i => e i (all_addr i),fun e _ _ => congrFun e _⟩,
    by simpa [addresses,width,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,two_mul] using h.2⟩

-- A serial witness with a statically known number of equal-width blocks. Skip charges the whole
-- block, independently of its contents. The previous block is kept for the next comparison.
private def pair {A : Type} (W : ℕ) : (b : ℕ) → (Fin b → A) → A → Fin b → (A × A) × ℕ
  | 0, _, _, i => i.elim0
  | b+1, cs, prev, i => Fin.cases ((prev,cs 0),W) (fun j =>
      let p := pair W b (fun l => cs l.succ) (cs 0) j; (p.1,p.2+W)) i
private theorem pair_spec {A} (W b : ℕ) (cs : Fin b → A) (prev : A) (i : Fin b) :
    pair W b cs prev i = ((Fin.cases prev cs i.castSucc,cs i),(i.val+1)*W) := by
  induction b generalizing prev with
  | zero => exact i.elim0
  | succ b ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact congrArg (fun v => ((prev,cs 0),v)) (Nat.one_mul W).symm
    · change ((pair W b (fun l => cs l.succ) (cs 0) j).1,
        (pair W b (fun l => cs l.succ) (cs 0) j).2 + W) = _
      rw [ih]; apply Prod.ext
      · apply Prod.ext
        · change Fin.cases (cs 0) (fun l => cs l.succ) j.castSucc = cs j.castSucc
          exact Fin.cases (motive := fun a => Fin.cases (cs 0) (fun l => cs l.succ) a = cs a)
            rfl (fun _ => rfl) j.castSucc
        · rfl
      · exact (Nat.succ_mul _ _).symm

private def replay : ℕ → Config q n w → Config q n w × ℕ
  | 0,c => (c,0)
  | h+1,c => let r := replay h (tick M x c); (r.1,r.2+1)
private theorem replay_eq (h : ℕ) (c : Config q n w) :
    replay M x h c = ((tick M x)^[h] c,h) := by
  induction h generalizing c with
  | zero => rfl
  | succ h ih => simp [replay,ih,Function.iterate_succ_apply]

/-- **One universal branch of a bit-checkpoint verifier.**
For $b>0$ segments of $h$ ticks each, a certificate lists $b$ fixed-size bit records. Each
record is laid out as control, input-head and work-head header fields (one-hot in an honest
certificate; the first set bit of each field is decoded, $0$ if none), then the work bits. On
challenge $i<b$ the
checker reads through record $i$, decodes the preceding record (or the fixed initial state),
replays $h$ local transitions, and compares the full result against record $i$. The final
challenge also demands acceptance. The second result counts witness bits traversed, header probes
and work bits loaded, local replay steps, compared bits and one final verdict check.

Source: Arora–Barak, 8 January 2007 web draft, §5.4, Claim 5.14.1, p. 97,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The one-hot layout and this indexed
operation count are specified here; addresses and individual local transitions are unit cost. -/
@[no_expose] def challenge {b : ℕ} (w h : ℕ)
    (cs : Fin b → (Fin (q + 2) ⊕ Fin (n + 1) ⊕ Fin (w + 1) ⊕ Fin (w + 1)) → Bool)
    (i : Fin b) : Bool × ℕ :=
  let p := pair (width q n w) b cs (pack (start (n := n) (w := w) M)) i
  let c := decode p.1.1
  let r := replay M x h c.1
  let e := matchBits (pack r.1) p.1.2 (addresses q n w)
  (e.1 && (i.val+1 != b || yes r.1), p.2+c.2+r.2+e.2+1)

private theorem check_iff {b} (cs : Fin b → Block q n w) (h) (i : Fin b) :
    (challenge M x w h cs i).1 = true ↔
    let c := (tick M x)^[h] (decode (Fin.cases (pack (start M)) cs i.castSucc)).1
    pack c = cs i ∧ (i.val+1 = b → yes c = true) := by
  simp [challenge,pair_spec,replay_eq,(eq_spec _ _).1]; grind

/-- **All checkpoint challenges pass exactly for an accepting computation.**
For a deterministic binary machine on a fixed word, with $w+1$ work cells and $b>0$, the run
is at its accepting label at tick $bh$ exactly when some $b$-block bit certificate passes every
segment challenge. Malformed claimed records need no promise.

Source: Arora–Barak, 8 January 2007 web draft, §5.4, Claim 5.14.1, p. 97,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the existential-checkpoint,
universal-segment argument for this machine model, not a complexity-class identification. -/
theorem exists_checkpoints {b : ℕ} (hb : 0 < b) (w h : ℕ) :
    acceptsAt M x w (b*h) = true ↔ ∃ cs, ∀ i : Fin b, (challenge M x w h cs i).1 = true := by
  let c0 := start (n := n) (w := w) M
  let atTime := fun j : ℕ => (tick M x)^[j*h] c0
  have next (j : ℕ) : (tick M x)^[h] (atTime j) = atTime (j+1) := by
    simp only [atTime,Nat.succ_mul,Nat.add_comm (j*h) h,Function.iterate_add_apply]
  constructor
  · intro done
    let cs := fun i : Fin b => pack (atTime (i.val+1))
    refine ⟨cs,fun i => (check_iff M x cs h i).mpr ?_⟩
    have prev (j : Fin (b + 1)) : Fin.cases (pack c0) cs j = pack (atTime j.val) := by
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [atTime]
      · rfl
    rw [prev i.castSucc,roundtrip,next]; refine ⟨rfl,fun eq => ?_⟩
    change yes (atTime b) = true at done; simpa [eq] using done
  · rintro ⟨cs,pass⟩
    have agree (j : Fin (b + 1)) : Fin.cases (pack c0) cs j = pack (atTime j.val) := by
      induction j using Fin.induction with
      | zero => simp [atTime]
      | succ i ih =>
        have eq := ((check_iff M x cs h i).mp (pass i)).1
        rw [ih,roundtrip,next] at eq; exact eq.symm
    let last : Fin b := ⟨b-1,by omega⟩
    have eq : last.val+1 = b := by dsimp [last]; omega
    have done := ((check_iff M x cs h last).mp (pass last)).2 eq
    rw [agree last.castSucc,roundtrip,next] at done
    change yes (atTime b) = true; simpa only [Fin.val_castSucc,eq] using done

/-- **The twelfth-power computation has an eighth-power checkpoint branch bound.**
For $n\ge1$ use $n^2+1$ binary work cells and $n^6$ segments of $n^6$ steps. Acceptance at
$n^{12}$ steps is equivalent to one existential certificate followed by one universal segment
choice. Each branch costs at most $(4q+38)n^8$ in the specified indexed model, including the
entire guessed certificate, up to $n^6$ binary choices to select the challenge, and its actual
checking cost. The $q$ live control labels are independent of $n$.

Source: Arora–Barak, 8 January 2007 web draft, §5.4, Claim 5.14.1, p. 97,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source trades $n^{12}$ time and $n^2$
space for $O(n^8)$ alternating time. This is an explicit finite-window realization, not a full
TM complexity-class inclusion or a claim about the bit cost of indexed addressing. -/
theorem eighth_power (hn : 1 ≤ n) :
    (acceptsAt M x (n^2) (n^12) = true ↔
      ∃ cs, ∀ i : Fin (n^6), (challenge M x (n^2) (n^6) cs i).1 = true) ∧
    ∀ cs (i : Fin (n^6)), (n^6)*(q+n+2*n^2+5) + n^6 + (challenge M x (n^2) (n^6) cs i).2 ≤
      (4*q+38)*n^8 := by
  constructor
  · convert exists_checkpoints M x (b := n^6) (by positivity) (n^2) (n^6) using 1; ring_nf
  · intro cs i
    have cost {w b h} (cs : Fin b → Block q n w) (i : Fin b) :
        (challenge M x w h cs i).2 ≤ b*width q n w + 2*width q n w + h+1 := by
      simp only [challenge,pair_spec,replay_eq]
      have dc := decode_cost (Fin.cases (pack (start M)) cs i.castSucc)
      let previous : Block q n w := Fin.cases (pack (start M)) cs i.castSucc
      have mc := (eq_spec (pack ((tick M x)^[h] (decode previous).1)) (cs i)).2
      dsimp only [previous] at mc
      nlinarith [Nat.mul_le_mul_right (width q n w) (show i.val+1 ≤ b by omega)]
    have raw := cost (w := n^2) (b := n^6) (h := n^6) cs i
    let W := width q n (n^2)
    have wbound : W ≤ (q+8)*n^2 := by dsimp [W,width]; nlinarith [Nat.mul_le_mul_left q hn]
    have n6 : n^6 ≤ n^8 := Nat.pow_le_pow_right (by omega) (by decide)
    have n2 : n^2 ≤ n^8 := Nat.pow_le_pow_right (by omega) (by decide)
    have p : n^6*W ≤ (q+8)*n^8 := by
      calc n^6*W ≤ n^6*((q+8)*n^2) := Nat.mul_le_mul_left _ wbound
           _ = _ := by ring
    change _*W + _ + _ ≤ _
    nlinarith [Nat.mul_le_mul_left (q+8) n2, Nat.one_le_pow 8 n hn]

-- A total decoding of the universally guessed bits. Invalid or all-zero selectors choose zero;
-- one-hot selectors reach every segment, so there is no promise on the universal branch.
private def choose : (b : ℕ) → 0 < b → (Fin b → Bool) → Fin b × ℕ
  | 0,h,_ => False.elim (by omega)
  | b+1,_,f => find f (List.finRange (b+1))
private theorem choice_cost (b : ℕ) (hb : 0 < b) (f) : (choose b hb f).2 ≤ b := by
  cases b with
  | zero => omega
  | succ b => simpa [choose] using find_cost f (List.finRange (b+1))
private theorem picks (b : ℕ) (hb : 0 < b) (i : Fin b) : (choose b hb (· == i)).1 = i := by
  cases b with
  | zero => exact i.elim0
  | succ b => exact find_self _ _ (List.mem_finRange i)

/-- **An alternating verifier using only bit choices.**
For positive $n$, existentially choose the checkpoint bits and universally choose a string of
$n^6$ selector bits. Its first set bit gives a segment index, with zero as the default. The
result is the verdict of that segment's challenge (with $n^2+1$ work cells and $n^6$ ticks per
segment), paired with an operation count: the $n^6$ certificate records at full width, the $n^6$
selector bits, the selector scan and the challenge's own count.

Source: concrete bit-choice specialization of Arora–Barak, 8 January 2007 web draft, §5.4,
Claim 5.14.1, p. 97, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives
$O(n^8)$; unary selectors here need no log-time division or promise of a valid encoding. -/
@[no_expose] def verifyBits (hn : 0 < n)
    (cs : Fin (n ^ 6) → (Fin (q + 2) ⊕ Fin (n + 1) ⊕ Fin (n ^ 2 + 1) ⊕ Fin (n ^ 2 + 1)) → Bool)
    (selector : Fin (n ^ 6) → Bool) : Bool × ℕ :=
  let j := choose (n^6) (Nat.pow_pos hn) selector
  let r := challenge M x (n^2) (n^6) cs j.1
  (r.1,(n^6)*width q n (n^2)+n^6+j.2+r.2)

/-- **Correctness and branch cost of the two-block bit certificate.**
With one fixed machine and positive-length binary input, the existential checkpoint choice and
unrestricted universal bit choice decide the $n^{12}$-tick outcome for $n^2+1$ work cells. No
candidate may evade a failing segment by giving noncanonical checkpoint headers. The operation
bound includes all guessed bits, but treats a local machine tick as one operation.

Source: Arora–Barak, 8 January 2007 web draft, §5.4, Claim 5.14.1, p. 97,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the checkpoint verification
bound in the stated machine model; it does not claim a separate class separation. -/
theorem bit_game (hn : 0 < n) :
    (acceptsAt M x (n^2) (n^12) = true ↔ ∃ cs, ∀ sel, (verifyBits M x hn cs sel).1 = true) ∧
    ∀ cs sel, (verifyBits M x hn cs sel).2 ≤ (4*q+39)*n^8 := by
  obtain ⟨eq,bound⟩ := eighth_power M x hn
  constructor
  · rw [eq]; constructor
    · rintro ⟨cs,pass⟩; exact ⟨cs,fun sel => pass _⟩
    · rintro ⟨cs,pass⟩; exact ⟨cs,fun i => by simpa only [verifyBits,picks] using pass (· == i)⟩
  · intro cs sel
    have hb := bound cs (choose (n^6) (Nat.pow_pos hn) sel).1
    have hsel := choice_cost (n^6) (Nat.pow_pos hn) sel
    have hpow : n^6 ≤ n^8 := Nat.pow_le_pow_right hn (by decide)
    dsimp only [verifyBits,width]; nlinarith

end Cslib.Complexity.Checkpoint
