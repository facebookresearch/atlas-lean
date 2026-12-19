/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Crossing sequences force quadratic time for one-tape palindrome recognition

A step writes at the departure cell, then moves by at most one. Thus each move can cross at
most one cut, and only the new control state travels with the head. The proof splices actual
local runs; injectivity of crossing sequences is a conclusion, not a machine assumption.
-/
@[expose] public section
namespace Cslib.Computability.PalindromeCrossings

/-- **Deterministic one-head, one-tape instruction table.**
At a control state and scanned symbol, either return a Boolean verdict or specify a new state,
replacement symbol and nearest-neighbour move. `none` stays put; `some false` goes left and
`some true` right. Input and mutable workspace occupy the very same tape. Tape cells are
indexed by integers, and the input head starts at zero.

Source: single-tape model of Arora–Barak, joint 8 January 2007 draft, §1.2, Remark 1.7,
p. 19, <https://theory.cs.princeton.edu/complexity/book.pdf>. The tape convention is fixed here. -/
abbrev Machine (Q A : Type) := Q → A → Bool ⊕ (Q × A × Option Bool)

/-- **Destination and crossed boundary of a single head move.**
A cut is named by its right-hand cell. Moving left from $p$ crosses cut $p$; moving right
crosses $p+1$. A stay changes neither position nor side and has no crossing label.

Source: Arora and Barak, joint 8 January 2007 draft, §1.2, Remark 1.7, p. 19,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The book states a quadratic lower bound for the one-tape model; the cut-crossing convention is
specified here. -/
def motion (p : ℤ) : Option Bool → ℤ × Option ℤ
  | none => (p,none) | some false => (p-1,some p) | some true => (p+1,some (p+1))

/-- **An accepting history records one event per executed head transition.**
A true verdict terminates successfully without a further transition. A continuing instruction
writes at the current position and runs on the resulting tape at the destination. The history
records its optional boundary label and arriving state, then the tail history. A rejecting
verdict or an infinite computation has no such derivation.

Source: Arora and Barak, joint 8 January 2007 draft, §1.2, Remark 1.7, p. 19,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source states the one-tape palindrome lower bound. Accepting histories and their
transition counts are represented here. -/
inductive Accept {Q A : Type} (M : Machine Q A) : Q → ℤ → (ℤ → A) → List (Option ℤ × Q) → Prop where
  | stop {q p a} (eq : M q (a p) = .inl true) : Accept M q p a []
  | next {q p a v b d l} (eq : M q (a p) = .inr (v,b,d))
      (tail : Accept M v (motion p d).1 (Function.update a p b) l) :
      Accept M q p a (((motion p d).2,v)::l)

/-- **Crossing sequence of a cut.**
Keep precisely the control states carried across the designated boundary, in chronological
order. No symbols, other states or elapsed times on either side are transmitted.

Source: Arora and Barak, joint 8 January 2007 draft, §1.2, Remark 1.7, p. 19,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source states the lower bound without the cut argument. The crossing sequences used in
this proof are defined here. -/
def crossing {Q : Type} (k : ℤ) : List (Option ℤ × Q) → List Q
  | [] => [] | (o,q)::xs => if o = some k then q::crossing k xs else crossing k xs
private def side (k p : ℤ) := decide (p < k)
private def land (k : ℤ) (s : Bool) := if s then k else k-1
private theorem at_cut {k p : ℤ} {d : Option Bool} (e : (motion p d).2 = some k) :
    (motion p d).1 = land k (side k p) ∧ side k (motion p d).1 = !side k p := by
  cases d with
  | none => simp [motion] at e
  | some d =>
    cases d <;> simp [motion] at e <;> subst k <;> simp [side,land,motion]
private theorem stays {k p : ℤ} {d : Option Bool} (e : (motion p d).2 ≠ some k) :
    side k (motion p d).1 = side k p := by
  cases d with
  | none => rfl
  | some b =>
    cases b
    · have ne : p ≠ k := by simpa [motion] using e
      have h : (p-1 < k) ↔ p < k := by omega
      simp only [side,motion,h]
    · have ne : p+1 ≠ k := by simpa [motion] using e
      have h : (p+1 < k) ↔ p < k := by omega
      simp only [side,motion,h]
private def joinTape {A} (k : ℤ) (s : Bool) (a b : ℤ → A) (j : ℤ) :=
  if side k j = s then a j else b j
private theorem write_join {A} {k p : ℤ} {s : Bool} (pSide : side k p = s) (a b : ℤ → A) (c : A) :
    Function.update (joinTape k s a b) p c = joinTape k s (Function.update a p c) b := by
  funext j; by_cases e : j = p <;> simp_all [joinTape,Function.update]
private theorem flip_join {A} (k : ℤ) (s : Bool) (a b b' : ℤ → A)
    (same : ∀ j, side k j ≠ s → b' j = b j) : joinTape k (!s) b' a = joinTape k s a b := by
  funext j; cases s <;> cases h : side k j <;> simp_all [joinTape]
-- Advance the unused run just far enough to meet the next crossing. Until then it did not
-- write on the half whose continuation will be needed by the mixed run.
private theorem catchUp {Q A} {M : Machine Q A} {k : ℤ} {s : Bool} {q p a xs}
    (run : Accept M q p a xs) (here : side k p = s) {v rest} (log : crossing k xs = v::rest) :
    ∃ a' ys, Accept M v (land k s) a' ys ∧ crossing k ys = rest ∧ ys.length < xs.length ∧
      ∀ j, side k j ≠ s → a' j = a j := by
  induction run with
  | stop eq => simp [crossing] at log
  | @next q p a u c d xs eq tail ih =>
    have untouched (j : ℤ) (e : side k j ≠ s) : Function.update a p c j = a j := by
      apply Function.update_of_ne; exact fun h => e (h ▸ here)
    by_cases hop : (motion p d).2 = some k
    · obtain ⟨rfl,rfl⟩ : u = v ∧ crossing k xs = rest := by simpa [crossing,hop] using log
      exact ⟨_,xs,by simpa only [(at_cut hop).1,here] using tail,rfl,by simp,untouched⟩
    · have e : crossing k xs = v::rest := by simpa [crossing,hop] using log
      obtain ⟨a',ys,next,rem,le,ok⟩ := ih ((stays hop).trans here) e
      exact ⟨_,ys,next,rem,by simp; omega,fun j ne => (ok j ne).trans (untouched j ne)⟩
private theorem mix {Q A} {M : Machine Q A} (k : ℤ) (s : Bool) {q p a xs t u b ys}
    (active : Accept M q p a xs) (passive : Accept M t u b ys)
    (h₁ : side k p = s) (h₂ : side k u = s) (eq : crossing k xs = crossing k ys) :
    ∃ zs, Accept M q p (joinTape k s a b) zs := by
  induction total : xs.length+ys.length using Nat.strong_induction_on
      generalizing s q p a xs t u b ys with
  | ind N ih =>
    cases active with
    | stop instr => exact ⟨[],.stop (by simpa [joinTape,h₁] using instr)⟩
    | @next _ _ _ v c d tail instr run =>
      have cmd : M q (joinTape k s a b p) = .inr (v,c,d) := by simpa [joinTape,h₁] using instr
      by_cases hop : (motion p d).2 = some k
      · have seq : crossing k ys = v::crossing k tail := by simpa [crossing,hop] using eq.symm
        obtain ⟨b',l,follow,rem,short,untouched⟩ := catchUp passive h₂ seq
        have pos := (at_cut hop).1; rw [h₁] at pos
        have dest := (at_cut hop).2; rw [h₁] at dest
        obtain ⟨zs,done⟩ := ih (l.length+tail.length)
          (by simp only [List.length_cons] at total; omega)
          (!s) follow run (pos ▸ dest) dest rem rfl
        rw [flip_join k s _ b b' untouched,←pos,←write_join h₁] at done
        exact ⟨_,.next cmd done⟩
      · have same := (stays hop).trans h₁
        obtain ⟨zs,done⟩ := ih (tail.length+ys.length)
          (by simp only [List.length_cons] at total; omega)
          s run passive same h₂ (by simpa [crossing,hop] using eq) rfl
        rw [←write_join h₁] at done; exact ⟨_,.next cmd done⟩

/-- **Accepting computations with the same crossing sequence can be spliced.**
Take two accepting one-tape computations, each starting on the left of the same cut. If the
ordered lists of crossing states agree, start with the first control and position, take tape
cells left of the cut from the first computation and all other cells from the second. The
hybrid tape has an accepting run. The two original heads need not start together and the
numbers of steps between successive crossings need not agree.

Source: local proof of the lower bound stated by Arora–Barak, joint 8 January 2007 draft,
§1.2, Remark 1.7, p. 19, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source states the lower bound and does not supply this splice lemma. -/
theorem splice {Q A} (M : Machine Q A) (k : ℤ) {q t p u a b xs ys}
    (run : Accept M q p a xs) (other : Accept M t u b ys) (hp : p < k) (hu : u < k)
    (same : crossing k xs = crossing k ys) :
    ∃ zs, Accept M q p (fun j => if j < k then a j else b j) zs := by
  have tape : joinTape k true a b = (fun j => if j < k then a j else b j) := by
    funext j; by_cases h : j < k <;> simp [joinTape,side,h]
  rw [←tape]; exact mix k true run other (by simp [side,hp]) (by simp [side,hu]) same

/-- **Initial single tape holding a binary word followed and preceded by blanks.**
At positions $0$ through $|w|-1$ place the supplied encoding of each bit; every other cell
gets the blank symbol. No extra work or input tape is available. Any distinctions needed
among these symbols are already forced by correct recognition of every word.

Source: Arora and Barak, joint 8 January 2007 draft, §1.2, Remark 1.7, p. 19,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The tape encoding for the lower-bound statement is fixed here. -/
def load {A : Type} (blank : A) (digit : Bool → A) (w : List Bool) (j : ℤ) : A :=
  if 0 ≤ j then (w[j.toNat]?.map digit).getD blank else blank

private def specimen (x y : List Bool) (g : ℕ) := x++List.replicate g false++y.reverse
private theorem symmetry (x y : List Bool) (g : ℕ) (len : x.length = y.length) :
    (specimen x y g).reverse = specimen x y g ↔ x = y := by
  simp only [specimen,List.reverse_append,List.reverse_reverse,List.reverse_replicate,
    List.append_assoc]
  constructor
  · intro h; have eq := congrArg (List.take x.length) h
    have hy : List.take x.length (y++(List.replicate g false++x.reverse)) = y := by
      rw [len,List.take_left]
    rw [hy,List.take_left] at eq; exact eq.symm
  · rintro rfl; rfl
private theorem tile {A} (blank : A) (bit : Bool → A) (l r u v : List Bool)
    (same : l.length = u.length) :
    (fun j : ℤ => if j < (l.length : ℤ) then load blank bit (l++r) j else load blank bit (u++v) j) =
      load blank bit (l++v) := by
  funext j; by_cases neg : 0 ≤ j
  · by_cases inside : j < (l.length : ℤ)
    · simp only [inside,ite_true,load,neg,
        List.getElem?_append_left (show j.toNat < l.length by omega)]
    · rw [ite_eq_right inside]
      simp only [load,neg,ite_true,List.getElem?_append_right (show u.length ≤ j.toNat by omega),
        List.getElem?_append_right (show l.length ≤ j.toNat by omega),same]
  · simp [load,neg]
private theorem identify {Q A} {M : Machine Q A} {q blank bit} (g t : ℕ) {x y : List Bool}
    (le : t ≤ g) (len : x.length = y.length) (nonempty : 0 < x.length + t)
    (sound : ∀ w z, Accept M q 0 (load blank bit w) z → w.reverse = w)
    {xs ys} (hx : Accept M q 0 (load blank bit (specimen x x g)) xs)
    (hy : Accept M q 0 (load blank bit (specimen y y g)) ys)
    (eq : crossing ((x.length + t : ℕ) : ℤ) xs = crossing ((x.length + t : ℕ) : ℤ) ys) : x = y := by
  let l := x++List.replicate t false; let u := y++List.replicate t false
  let r := List.replicate (g-t) false++x.reverse; let v := List.replicate (g-t) false++y.reverse
  have decomp (a b : List Bool) :
      (a++List.replicate t false)++(List.replicate (g-t) false++b.reverse) = specimen a b g := by
    have reps : List.replicate t false ++ List.replicate (g-t) false = List.replicate g false := by
      rw [←List.replicate_add,show t+(g-t)=g by omega]
    simp only [specimen,List.append_assoc]; rw [←List.append_assoc (List.replicate t false),reps]
  have lens : l.length = u.length := by simp [l,u,len]
  have hl : l.length = x.length + t := by simp [l]
  obtain ⟨z,hz⟩ := splice M _ hx hy (by exact_mod_cast nonempty) (by exact_mod_cast nonempty) eq
  have h := tile blank bit l r u v lens
  change (fun j : ℤ => if j < (l.length : ℤ) then load blank bit ((x++_)++_) j
    else load blank bit ((y++_)++_) j) =
      load blank bit ((x++_)++_) at h
  rw [decomp,decomp,decomp,hl] at h; rw [h] at hz
  exact (symmetry x y g len).mp (sound _ z hz)
private theorem unique {Q A} {M : Machine Q A} {q p a l} (run : Accept M q p a l) {r}
    (other : Accept M q p a r) : l = r := by
  induction run generalizing r with
  | stop eq => cases other <;> simp_all
  | next eq tail ih => cases other <;> simp_all; grind
private def pack {Q} (r : ℕ) (l : List Q) : Fin r → Option Q := fun i => l[i.val]?
private theorem unpad {Q} {r : ℕ} {l u : List Q} (a : l.length ≤ r) (b : u.length ≤ r)
    (eq : pack r l = pack r u) : l = u := by
  apply List.ext_getElem?; intro i; by_cases lt : i < r
  · exact congrFun eq ⟨i,lt⟩
  · rw [List.getElem?_eq_none (by omega : l.length ≤ i),
      List.getElem?_eq_none (by omega : u.length ≤ i)]
private theorem inject_gap {Q : Type} [Fintype Q] (r : ℕ) :
    r*(Fintype.card Q+1)^r < 2^((Fintype.card Q+2)*r) := by
  let q := Fintype.card Q
  have pop : 0 < (q+1)^r := Nat.pow_pos (by omega)
  have a := Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := r)) pop
  have b := Nat.mul_le_mul_left (2^r)
    (Nat.pow_le_pow_left (show q+1 ≤ 2^(q+1) from (Nat.lt_two_pow_self).le) r)
  have eq : 2^r*(2^(q+1))^r = 2^((q+2)*r) := by rw [←pow_mul,←pow_add]; congr 1; ring
  exact a.trans_le (b.trans_eq eq)
private theorem hard {Q : Type} [Fintype Q] {L r : ℕ} {ks : Fin r → ℤ}
    (w : (Fin L → Bool) → List (Option ℤ × Q))
    (distinct : ∀ j : Fin r, Function.Injective (fun x => crossing (ks j) (w x)))
    (gap : r*(Fintype.card Q+1)^r < 2^L) : ∃ x, ∀ j, r ≤ (crossing (ks j) (w x)).length := by
  classical
  by_contra! fail; choose cut short using fail
  let f (x : Fin L → Bool) := (cut x,pack r (crossing (ks (cut x)) (w x)))
  have inj : Function.Injective f := by
    intro x y h; have k := congrArg Prod.fst h; change cut x = cut y at k
    have v := congrArg Prod.snd h; change pack r _ = pack r _ at v
    apply distinct (cut x); apply unpad (short x).le (by rw [k]; exact (short y).le)
    simpa only [k] using v
  have card := Fintype.card_le_of_injective f inj; simp only [Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,Fintype.card_option] at card; omega
private theorem budget {Q} {r : ℕ} (ks : Fin r → ℤ) (inj : Function.Injective ks)
    (l : List (Option ℤ × Q)) :
    ∑ i, (crossing (ks i) l).length ≤ l.length := by
  induction l with
  | nil => simp [crossing]
  | cons e l ih =>
    obtain ⟨o,q⟩ := e
    have per (i : Fin r) : (crossing (ks i) ((o,q)::l)).length =
        (if o = some (ks i) then 1 else 0)+(crossing (ks i) l).length := by
      by_cases h : o = some (ks i) <;> simp [crossing,h,Nat.add_comm]
    have one : (∑ i : Fin r, if o = some (ks i) then 1 else 0) ≤ 1 := by
      by_cases hit : ∃ j, o = some (ks j)
      · obtain ⟨j,rfl⟩ := hit; simp [inj.eq_iff]
      · push Not at hit; simp [hit]
    simp only [per,Finset.sum_add_distrib,List.length_cons]; omega

/-- **Some palindrome at every sufficiently large length requires quadratically many transitions.**
Fix a deterministic one-tape machine, a finite state type $Q$, a start state, a blank and an
encoding of input bits. Assume a finite accepting computation exists for a word exactly when
that word equals its reversal; no bound or halting promise on rejected words is required. Set
$C=2(|Q|+2)+1$. For every length $N\ge C$ there is a palindrome of exactly that length with
an accepting run, and every accepting run on it takes at least $\lfloor N/C\rfloor^2$ head
transitions. The constant depends only on the machine, so the worst-case time is $\Omega(N^2)$.
The argument allows arbitrary tape symbols; finite alphabets of ordinary machines are included.

Source: Arora–Barak, joint 8 January 2007 draft, §1.2, Remark 1.7, printed p. 19,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source states the lower bound;
the splicing proof, hard input family, constants and clock convention are supplied here. -/
theorem quadratic {Q A : Type} [Fintype Q] (M : Machine Q A) (q : Q) (blank : A) (bit : Bool → A)
    (recognizes : ∀ w : List Bool, (∃ z, Accept M q 0 (load blank bit w) z) ↔ w.reverse = w)
    (N : ℕ) (large : 2*(Fintype.card Q+2)+1 ≤ N) :
    ∃ w : List Bool, w.length = N ∧ w.reverse = w ∧ (∃ z, Accept M q 0 (load blank bit w) z) ∧
      ∀ z, Accept M q 0 (load blank bit w) z → (N/(2*(Fintype.card Q+2)+1))^2 ≤ z.length := by
  classical
  let c := Fintype.card Q+2; let r := N/(2*c+1); let L := c*r; let g := N-2*L
  have pos : 0 < r := Nat.div_pos large (by dsimp [c]; omega)
  have div := Nat.div_mul_le_self N (2*c+1)
  have space : 2*L+r ≤ N := by change r*(2*c+1) ≤ N at div; dsimp [L]; nlinarith only [div]
  have lengthL : 0 < L := Nat.mul_pos (by dsimp [c]; omega) pos
  let diag (x : Fin L → Bool) := specimen (List.ofFn x) (List.ofFn x) g
  have yes (x : Fin L → Bool) := (recognizes (diag x)).mpr ((symmetry _ _ g rfl).mpr rfl)
  choose w run using yes
  let ks (j : Fin r) : ℤ := (L+j.val : ℕ)
  have inject (j : Fin r) : Function.Injective (fun x => crossing (ks j) (w x)) := by
    intro x y e; apply List.ofFn_inj.mp
    apply identify g j.val (by dsimp [g]; omega) (by simp) (by simp; omega)
      (fun a z h => (recognizes a).mp ⟨z,h⟩) (run x) (run y)
    simpa only [List.length_ofFn,ks] using e
  obtain ⟨x,long⟩ := hard w inject (inject_gap r)
  refine ⟨diag x,?_,(recognizes _).mp ⟨_,run x⟩,⟨_,run x⟩,?_⟩
  · simp only [diag,specimen,List.length_append,List.length_replicate,List.length_reverse,
      List.length_ofFn,g]; omega
  · intro z yes; rw [←unique (run x) yes]
    have spent := budget ks (by intro i j e; apply Fin.ext; dsimp [ks] at e; omega) (w x)
    have lower := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin r) _ => long i)
    change r^2 ≤ _; simpa [pow_two] using lower.trans spent

end Cslib.Computability.PalindromeCrossings
