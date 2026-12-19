/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single-divisor certificate for interval factoring

There is no quotient in the certificate. Binary long division computes it (and a remainder)
by shifting in a bit and attempting one bit-serial subtraction. An outgoing borrow restores
the old shifted row. The final zero test and two inclusive endpoint tests decide the branch.
-/
@[expose] public section
namespace Cslib.Complexity.IntervalFactor
private abbrev W := List Bool

/-- **Unsigned value of a little-endian digit row.**
A finite row of bits $s_0,\dots,s_{k-1}$, lowest bit first, has value $\sum_j s_j2^j$, where a
bit counts as $0$ or $1$. It is defined as Lean's little-endian decoder `BitVec.ofBoolListLE`
read as a natural number, so it is below $2^k$. The empty row has value zero.

Source: Arora and Barak, joint 8 January 2007 draft, §2.1, factoring entry of Example 2.2,
p. 41, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source uses numeric inputs. Their little-endian representation is defined here. -/
def number (s : List Bool) : ℕ := (BitVec.ofBoolListLE s).toNat
@[simp] private theorem number_nil : number [] = 0 := rfl
@[simp] private theorem number_cons (b : Bool) (s : List Bool) :
    number (b::s) = b.toNat+2*number s := by
  simp only [number, BitVec.ofBoolListLE, BitVec.toNat_concat]; cases b <;> simp <;> omega
private theorem fit (x : W) : number x < 2^x.length := (BitVec.ofBoolListLE x).isLt
private def digits (w a : ℕ) : W := match w with
  | 0 => [] | k+1 => (a%2 == 1)::digits k (a/2)
private theorem digits_len (w a : ℕ) : (digits w a).length = w := by
  induction w generalizing a with | zero => rfl | succ w ih => simp [digits,ih]
private theorem digits_num (w a : ℕ) (h : a < 2 ^ w) : number (digits w a) = a := by
  induction w generalizing a with
  | zero => simp [digits]; omega
  | succ w ih => rw [Nat.pow_succ] at h
                 rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with e | e <;>
                   simp [digits,e,ih _ (by omega : a/2 < 2^w)] <;> omega
private theorem high_zero (x : W) : number (x++[false]) = number x := by
  induction x with | nil => rfl | cons b x ih => simp [ih]
private theorem low_bits (w : ℕ) (x : W) (h : number x < 2 ^ w) : number (x.take w) = number x := by
  induction w generalizing x with
  | zero => simp; omega
  | succ w ih => cases x with
    | nil => rfl
    | cons b s =>
      have le : number s < 2^w := by rw [Nat.pow_succ, number_cons] at h; omega
      simp [List.take_succ_cons,ih _ le]
private def borrow (a b c : Bool) := (a.xor b).xor c
private def out (a b c : Bool) := (!a && (b || c)) || (b && c)
private theorem column (a b c : Bool) :
    (borrow a b c).toNat+b.toNat+c.toNat = a.toNat+2*(out a b c).toNat := by
  cases a <;> cases b <;> cases c <;> rfl
private def sub : W → W → Bool → W × Bool
  | a::x,b::y,c => let (z,last) := sub x y (out a b c); (borrow a b c :: z,last)
  | _,_,c => ([],c)
private theorem sub_spec (x y : W) (c : Bool) (len : x.length = y.length) :
    (sub x y c).1.length = x.length ∧
    number (sub x y c).1 + number y + c.toNat = number x+2^x.length*(sub x y c).2.toNat := by
  induction x generalizing y c with
  | nil => cases y <;> simp_all [sub]
  | cons a x ih => cases y with
    | nil => simp at len
    | cons b y => have spec := ih y (out a b c) (by simpa using len); have col := column a b c
                  simp only [sub,List.length_cons,number_cons,Nat.pow_succ]
                  refine ⟨by rw [spec.1],?_⟩
                  nlinarith only [spec.2,col]
private theorem under (x y : W) (len : x.length = y.length) :
    (sub x y false).2 = true ↔ number x < number y := by
  obtain ⟨size,eq⟩ := sub_spec x y false len; have lt := fit (sub x y false).1; rw [size] at lt
  cases h : (sub x y false).2 <;> simp [h] at eq ⊢ <;> omega
private def zeros (w : ℕ) := List.replicate w false
private theorem num_zeros (w : ℕ) : number (zeros w) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => change number (false :: zeros w) = 0; rw [number_cons, ih]; rfl
private def round (d r : W) (b : Bool) :=
  let wide := b::r
  let (diff,carry) := sub wide (d++[false]) false
  ((!carry), (if carry then wide else diff).take d.length)
private theorem round_ok (d r : W) (b : Bool) (hr : r.length = d.length)
    (small : number r < number d) :
    (round d r b).2.length = d.length ∧ number (round d r b).2 < number d ∧
    number (round d r b).2 + (round d r b).1.toNat * number d = 2*number r+b.toNat := by
  let a := b::r; let v := d++[false]; have sz : a.length = v.length := by simp [a,v,hr]
  have spec := sub_spec a v false sz; have cut := under a v sz; have h0 := high_zero d
  have val : number a = b.toNat+2*number r := number_cons b r
  have vv : number v = number d := h0
  have limit := fit d; have bit : b.toNat ≤ 1 := by cases b <;> decide
  by_cases e : (sub a v false).2 = true
  · have lt : number a < number d := vv ▸ cut.mp e
    have eq : round d r b = (false,a.take d.length) := by simp [round,a,v] at e ⊢; simp [e]
    rw [eq]; simp [a,hr,List.length_take,low_bits _ _ (lt.trans limit)] at *; omega
  · have hc : (sub a v false).2 = false := Bool.eq_false_iff.mpr e
    have id := spec.2; rw [hc] at id
    simp only [Bool.toNat_false,Nat.add_zero,Nat.mul_zero,vv] at id
    have diff : number (sub a v false).1 < number d := by omega
    have eq : round d r b = (true,(sub a v false).1.take d.length) := by
      simp [round,a,v] at hc ⊢; simp [hc]
    rw [eq]
    simp only [List.length_take,low_bits _ _ (diff.trans limit),Bool.toNat_true,Nat.one_mul]
    refine ⟨Nat.min_eq_left (by rw [spec.1]; simp [a,hr]),diff,by omega⟩
private def scan (d : W) (bits : W) (r : W) : W × W := match bits with
  | [] => ([],r)
  | b::s => let (hi,r') := round d r b; let (qs,last) := scan d s r'; (qs++[hi],last)
private def feed (r : ℕ) : W → ℕ | [] => r | b::s => feed (2*r+b.toNat) s
private theorem offset (p q : ℕ) (s : W) : feed (p+q) s = feed p s + 2^s.length*q := by
  induction s generalizing p q with
  | nil => simp [feed]
  | cons b s ih => change feed (2*(p+q)+b.toNat) s = _
                   rw [show 2*(p+q)+b.toNat = (2*p+b.toNat)+2*q by ring,ih]
                   simp [feed,Nat.pow_succ]; ring
private theorem num_append (x y : W) : number (x++y) = number x+2^x.length*number y := by
  induction x with | nil => simp | cons b x ih => simp [ih,Nat.pow_succ]; ring
private theorem reversed (x : W) : feed 0 x.reverse = number x := by
  have app (x y : W) (r : ℕ) : feed r (x++y) = feed (feed r x) y := by
    induction x generalizing r with | nil => rfl | cons b x ih => exact ih (2*r+b.toNat)
  induction x with
  | nil => rfl
  | cons b x ih => simp [List.reverse_cons,app,ih,feed,Nat.add_comm]
private theorem divided (d s r : W) (len : r.length = d.length) (lt : number r < number d) :
    (scan d s r).1.length = s.length ∧ (scan d s r).2.length = d.length ∧
    number (scan d s r).2 < number d ∧
    number (scan d s r).1 * number d + number (scan d s r).2 = feed (number r) s := by
  induction s generalizing r with
  | nil => simp [scan,feed,len,lt]
  | cons b s ih =>
    obtain ⟨l,small,eq⟩ := round_ok d r b len lt
    obtain ⟨ql,rl,bd,id⟩ := ih _ l small
    simp only [scan,List.length_append,ql,List.length_cons,num_append,number_cons,
      number_nil,Nat.mul_zero,Nat.add_zero]; refine ⟨rfl,rl,bd,?_⟩
    rw [feed,←eq,offset]; nlinarith only [id]

/-- **Restore or keep a binary subtraction at each dividend digit.**
Supply little-endian dividend and divisor rows. Process the dividend most-significant digit
first, keeping a remainder row of divisor width. Return quotient and remainder in little-endian
order. Only digit/borrow gates, shifts, row copies and an overflow test are performed; the
implementation does not use an integer division oracle. The value theorem assumes a positive
divisor, but the program is total also on zero.

Source: explicit divisor verification for Arora–Barak, joint 8 January 2007 web draft, §2.1,
Example 2.2, p. 41, <https://theory.cs.princeton.edu/complexity/book.pdf>. The book names the
factor as the certificate; the restoring checker is an implementation supplied here. -/
@[no_expose] def divide (x d : List Bool) : List Bool × List Bool :=
  scan d x.reverse (zeros d.length)

/-- **Binary division computes a quotient and a strictly smaller remainder.**
For all dividend rows and every divisor row with positive represented value, the quotient has
the dividend's width, the remainder has the divisor's width, and dividend equals quotient
times divisor plus remainder. Leading zeros are permitted on either row; no hypothesis of
canonical width or exact divisibility is needed.

Source: Arora and Barak, joint 8 January 2007 draft, §2.1, factoring entry of Example 2.2,
p. 41, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source names a factor as the certificate. Correctness of the restoring division used here
is proved for a positive divisor. -/
theorem divide_spec (x d : List Bool) (hd : 0 < number d) :
    (divide x d).1.length = x.length ∧ (divide x d).2.length = d.length ∧
    number (divide x d).2 < number d ∧
    number (divide x d).1 * number d + number (divide x d).2 = number x := by
  simpa only [divide,num_zeros,reversed,List.length_reverse] using
    divided d x.reverse (zeros d.length) (by simp [zeros]) (by simpa only [num_zeros] using hd)
/-- **Interleave the dividend, lower endpoint and upper endpoint bit tracks.**
Emit triples from the least significant end. For equal-width inputs this encodes all three
numbers without further delimiters; if widths differ, stop at the shortest row. The semantic
and exact charge theorems use the equal-width case explicitly.

Source: Arora and Barak, joint 8 January 2007 draft, §2.1, factoring entry of Example 2.2,
p. 41, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source prescribes the dividend and two endpoints. Their interleaved binary format is
defined here. -/
def triple (x l u : List Bool) : List Bool := match x,l,u with
  | a::x,b::l,c::u => a::b::c::triple x l u | _,_,_ => []
private def split : W → Option (W × W × W)
  | a::b::c::s => (split s).map fun (x,l,u) => (a::x,b::l,c::u)
  | [] => some ([],[],[]) | _ => none
private theorem split_ok (x l u : W) (h : l.length = x.length) (g : u.length = x.length) :
    split (triple x l u) = some (x,l,u) := by
  induction x generalizing l u with
  | nil => cases l <;> cases u <;> simp_all [split,triple]
  | cons b x ih => cases l <;> cases u <;> simp_all [triple,split]
private theorem split_inv {s x l u : W} (e : split s = some (x, l, u)) :
    triple x l u = s ∧ l.length = x.length ∧ u.length = x.length ∧ s.length = 3*x.length := by
  induction s using split.induct generalizing x l u with
  | case1 a b c s ih => cases eq : split s with
    | none => simp [split,eq] at e
    | some z =>
      rcases z with ⟨y,lo,hi⟩
      obtain ⟨rfl,rfl,rfl⟩ : a::y = x ∧ b::lo = l ∧ c::hi = u := by simpa [split,eq] using e
      obtain ⟨out,h,g,sz⟩ := ih eq; simp [triple,out,h,g,sz]; omega
  | case2 =>
    obtain ⟨rfl,rfl,rfl⟩ : [] = x ∧ [] = l ∧ [] = u := by
      simpa only [split,Option.some.injEq,Prod.mk.injEq] using e
    decide
  | case3 => simp [split] at e
private def cmp (a b : W) := !(sub b a false).2
private theorem cmp_ok (a b : W) (e : a.length = b.length) :
    cmp a b = true ↔ number a ≤ number b := by
  have h := under b a e.symm; cases eq : (sub b a false).2 <;> simp_all [cmp]

/-- **Interval-factor language for a three-track binary input.**
A word interleaves three equal-width little-endian rows representing $N,L,U$; any other framing
is invalid. It belongs exactly if some positive natural divisor of $N$ lies in the inclusive
interval $[L,U]$. Endpoints may coincide or be reversed. One and $N$ are not excluded.
For $N=0$ this convention admits every positive divisor satisfying the endpoints.

Source: Arora–Barak, 8 January 2007 joint draft, §2.1, Example 2.2 (Factoring), p. 41,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Encoding and zero convention are fixed here. -/
@[no_expose] def InLanguage (s : List Bool) : Prop := ∃ x l u : List Bool,
  l.length = x.length ∧ u.length = x.length ∧ triple x l u = s ∧
    ∃ m : ℕ, 0 < m ∧ number l ≤ m ∧ m ≤ number u ∧ m ∣ number x

/-- **Verify one divisor, not a factor pair.**
Parse the three input rows and require the candidate to have exactly their common width.
Reject an all-zero factor, check both endpoints by binary borrow, then require zero remainder
from restoring division. A residual one- or two-bit input fragment and any extra witness bits
are rejected. No cofactor or multiplication witness is supplied.

Source: Arora and Barak, joint 8 January 2007 draft, §2.1, factoring entry of Example 2.2,
p. 41, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source uses the proposed divisor itself as the witness. The binary range and remainder
checks are specified here. -/
@[no_expose] def verify (s d : List Bool) : Bool := match split s with
  | none => false | some (x,l,u) => d.length == x.length && d.any id && cmp l d && cmp d u &&
    !(divide x d).2.any id
private theorem nonzero (r : W) : r.any id = true ↔ 0 < number r := by
  induction r with | nil => simp | cons b r ih => cases b <;> simp [ih]
private theorem verifies {s x l u : W} (e : split s = some (x, l, u)) (d : W) :
    verify s d = true ↔ d.length = x.length ∧ 0 < number d ∧ number l ≤ number d ∧
      number d ≤ number u ∧ number d ∣ number x := by
  obtain ⟨_,hl,hu,_⟩ := split_inv e; by_cases len : d.length = x.length
  · by_cases pos : 0 < number d
    · obtain ⟨_,_,small,id⟩ := divide_spec x d pos
      have rem : number d ∣ number x ↔ number (divide x d).2 = 0 := by
        rw [←id,Nat.dvd_add_right (Nat.dvd_mul_left ..)]
        exact Nat.dvd_iff_mod_eq_zero.trans (by rw [Nat.mod_eq_of_lt small])
      have r0 : (!(divide x d).2.any _root_.id) = true ↔ number d ∣ number x := by
        rw [rem]; have h := nonzero (divide x d).2
        cases e : (divide x d).2.any _root_.id <;> simp_all; omega
      simp only [verify,e,Bool.and_eq_true,beq_iff_eq,len,nonzero,pos,true_and,r0,
        cmp_ok _ _ (hl.trans len.symm),cmp_ok _ _ (len.trans hu.symm),and_assoc]
    · have no : d.any id = false := Bool.eq_false_iff.mpr (fun h => pos ((nonzero d).mp h))
      simp [verify,e,len,no,pos]
  · simp [verify,e,len]

/-- **A polynomial-width certificate exists exactly when the requested interval contains a factor.**
For every encoded input, including malformed words and zero-width rows, membership is equivalent
to an accepted binary witness of at most input length. In fact for a well-framed $3k$-bit input
any accepting witness has exactly $k$ bits. Completeness encodes the divisor itself: its upper
endpoint ensures it fits, even when $N=0$. The certificate is not a claim of fast factor search.

Source: Arora–Barak, joint 8 January 2007 draft, §2.1, Example 2.2, p. 41,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is certificate verification in the
explicit row model, not an assertion about all binary encodings or a canonical TM clock. -/
theorem certificate (s : List Bool) :
    (InLanguage s ↔ ∃ d : List Bool, d.length ≤ s.length ∧ verify s d = true) ∧
    ∀ d, verify s d = true → 3*d.length = s.length := by
  constructor
  · constructor
    · rintro ⟨x,l,u,hl,hu,rfl,m,pos,lo,hi,factor⟩
      have e := split_ok x l u hl hu; have size := (split_inv e).2.2.2
      have cap := hi.trans_lt (fit u); rw [hu] at cap
      refine ⟨digits x.length m,by rw [digits_len,size]; omega,(verifies e _).mpr ?_⟩
      simpa [digits_len,digits_num _ _ cap] using And.intro pos (And.intro lo (And.intro hi factor))
    · rintro ⟨d,_,yes⟩; cases e : split s with
      | none => simp [verify,e] at yes
      | some z =>
        obtain ⟨x,l,u⟩ := z; obtain ⟨h,g,fo,_⟩ := split_inv e
        obtain ⟨_,pos,lo,hi,factor⟩ := (verifies e d).mp yes
        exact ⟨x,l,u,g,fo,h,_,pos,lo,hi,factor⟩
  · intro d yes; cases e : split s with
    | none => simp [verify,e] at yes
    | some z => obtain ⟨x,l,u⟩ := z; obtain ⟨h,_,_,_,_⟩ := (verifies e d).mp yes
                rw [h,(split_inv e).2.2.2]

private def countedSub : W → W → Bool → (W × Bool) × ℕ
  | a::x,b::y,c => let z := countedSub x y (out a b c); ((borrow a b c :: z.1.1,z.1.2),z.2+1)
  | _,_,c => (([],c),0)
private theorem counted_sub (x y : W) (c : Bool) (len : x.length = y.length) :
    countedSub x y c = (sub x y c,x.length) := by
  induction x generalizing y c with
  | nil => cases y <;> simp_all [countedSub,sub]
  | cons a x ih => cases y with
    | nil => simp at len
    | cons b y => simp [countedSub,sub,ih y _ (by simpa using len)]
private def rounds (d : W) : W → W → W × ℕ
  | [],r => (r,0)
  | b::s,r => let z := countedSub (b::r) (d++[false]) false
              let h := rounds d s ((if z.1.2 then b::r else z.1.1).take d.length)
              (h.1,h.2+z.2)
private theorem rounds_eq (d s r : W) (len : r.length = d.length) (pos : number r < number d) :
    rounds d s r = ((scan d s r).2,s.length*(d.length+1)) := by
  induction s generalizing r with
  | nil => simp [rounds,scan]
  | cons b s ih =>
    have h := round_ok d r b len pos; have next := ih _ h.1 h.2.1
    have eq := counted_sub (b::r) (d++[false]) false (by simp [len])
    unfold rounds; rw [eq]; change ((rounds d s (round d r b).2).1,
      (rounds d s (round d r b).2).2+(b::r).length) = _
    rw [next]; simp only [scan,List.length_cons,Nat.succ_mul,len]
private def exactRow : ℕ → W → Bool
  | 0,s => s.isEmpty | _+1,[] => false | k+1,_::s => exactRow k s
private theorem exact_row (k : ℕ) (s : W) : exactRow k s = true ↔ s.length = k := by
  induction k generalizing s with
  | zero => simp [exactRow]
  | succ k ih => cases s <;> simp [exactRow,ih]

/-- **Audit a factor witness by remainder only, without even storing the computed quotient.**
For any binary input and arbitrary attempted witness, first inspect at most one digit beyond
the required width. Check positivity before processing the dividend. For every input digit the
program performs a guarded subtract/restore on the extended remainder row and counts the actual
borrow columns traversed. Reserve twelve operations per column for bit logic and row movement,
plus a linear allowance for input parsing, width, endpoint and zero tests. These are charged
binary-row operations, not a canonical TM runtime or the cost of searching for a divisor.

Source: Arora and Barak, joint 8 January 2007 draft, §2.1, factoring entry of Example 2.2,
p. 41, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The remainder-only audit for the interval certificate is defined here. -/
@[no_expose] def audit (s d : List Bool) : Bool × ℕ :=
  let overhead := 20*(s.length+1)
  match split s with
  | none => (false,overhead)
  | some (x,l,u) => if exactRow x.length d && d.any id then
      let z := rounds d x.reverse (zeros d.length)
      (cmp l d && cmp d u && !z.1.any id,overhead+12*z.2)
    else (false,overhead)

/-- **Every verification branch is quadratic in the explicit binary input.**
For any input and any witness, with no prior size or validity promise on either, the counted
remainder-only checker agrees with the verifier. On a well-framed input of three $k$-bit fields
and a positive correctly sized witness, the restoring part consumes exactly $k(k+1)$ borrow
columns, even on no instances. All other cases have just the fixed linear allowance. The entire
charge is at most $32(|s|+1)^2$; in particular malformed long witnesses are rejected by a
bounded prefix test before a complete witness scan.

Source: Arora and Barak, joint 8 January 2007 draft, §2.1, factoring entry of Example 2.2,
p. 41, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source gives the certificate. The quadratic bound on the charged operations is proved
here. -/
theorem audit_bound (s d : List Bool) :
    (audit s d).1 = verify s d ∧ (audit s d).2 ≤ 32*(s.length+1)^2 ∧
    ∀ x l u, s = triple x l u → l.length = x.length → u.length = x.length →
      d.length = x.length → 0 < number d →
        (audit s d).2 = 20*(s.length+1)+12*x.length*(x.length+1) := by
  have overhead : 20*(s.length+1) ≤ 32*(s.length+1)^2 := by
    nlinarith only [Nat.zero_le (s.length^2)]
  have run (x : W) (pos : 0 < number d) :
      rounds d x.reverse (zeros d.length) = ((divide x d).2,x.length*(d.length+1)) := by
    simpa only [divide,List.length_reverse] using rounds_eq d x.reverse (zeros d.length)
      (by simp [zeros]) (by simpa only [num_zeros] using pos)
  have eqRow (k) : exactRow k d = (d.length == k) := by
    apply Bool.eq_iff_iff.mpr; simpa only [beq_iff_eq] using exact_row k d
  constructor
  · cases e : split s with
    | none => simp [audit,verify,e]
    | some z =>
      obtain ⟨x,l,u⟩ := z; rw [audit,verify,e]; dsimp only
      by_cases pass : (exactRow x.length d && d.any id) = true
      · obtain ⟨len,pos⟩ := (show d.length = x.length ∧ 0 < number d by
          simpa only [Bool.and_eq_true,exact_row,nonzero] using pass)
        rw [ite_eq_left pass,run x pos]; simp [len,(nonzero d).mpr pos,Bool.and_assoc]
      · rw [ite_eq_right pass]; have no : (d.length == x.length && d.any id) = false := by
          rw [←eqRow]; exact Bool.eq_false_iff.mpr pass
        simp only [no,Bool.false_and]
  constructor
  · cases e : split s with
    | none => simpa only [audit,e] using overhead
    | some z => obtain ⟨x,l,u⟩ := z; have size := (split_inv e).2.2.2
                by_cases h : (exactRow x.length d && d.any id) = true
                · obtain ⟨len,pos⟩ := (show d.length = x.length ∧ 0 < number d by
                    simpa only [Bool.and_eq_true,exact_row,nonzero] using h)
                  rw [audit,e]; dsimp only; rw [ite_eq_left h,run x pos]; dsimp only; rw [len,size]
                  nlinarith only [Nat.zero_le (x.length^2),Nat.zero_le x.length]
                · simp only [audit,e,ite_eq_right h]; exact overhead
  · rintro x l u rfl hl hu len pos
    rw [audit,split_ok x l u hl hu]; dsimp only
    have pass : (exactRow x.length d && d.any id) = true :=
      Bool.and_eq_true_iff.mpr ⟨(exact_row ..).mpr len,(nonzero ..).mpr pos⟩
    rw [ite_eq_left pass,run x pos]; simp [len,Nat.mul_assoc]

end Cslib.Complexity.IntervalFactor
