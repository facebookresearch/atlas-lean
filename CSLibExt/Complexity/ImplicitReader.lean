/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# On-demand composition of implicit bit readers

The compiled program has a fixed directory independent of the input length. Each outer read
starts a fresh evaluation of the inner reader at the requested address. The return continuation
has only three cases: zero, one and end-of-word. No intermediate output tape is allocated.
-/

@[expose] public section

namespace Cslib.Complexity.ImplicitReader

/-- **Right sides of parallel counter assignments.**
For a register name in $R$, an expression selects zero, the value of that register, its successor,
or its predecessor truncated at zero. All right sides see the old bank of registers.

Source: instruction convention defined here for Arora–Barak, 8 January 2007 web draft, §4.4,
Lemma 4.15 and Figure 4.3, pp. 84–85, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source uses work tapes rather than this fixed bank of binary counters. -/
inductive Arg (R : Type) where | zero | copy (r : R) | up (r : R) | down (r : R)
/-- **Evaluation of one counter expression.**
Given the old bank of natural counters, evaluate the selected zero, copy, increment or decrement.
Decrement at zero yields zero.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§4.4, Definition 4.14 and Lemma 4.15, pp. 84–85,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The book uses a work tape to answer bit and length queries. The evaluation of these counter
expressions is defined here. -/
def value {R} (v : R → ℕ) : Arg R → ℕ
  | .zero => 0 | .copy i => v i | .up i => v i+1 | .down i => v i-1
private def rename {R S} (f : R → S) : Arg R → Arg S
  | .zero => .zero | .copy i => .copy (f i) | .up i => .up (f i) | .down i => .down (f i)

/-- **Instructions of a random-access bit reader.**
A step either returns a bit or end-of-word, assigns one expression per register and jumps,
branches on a zero counter, or reads the input at a counter address and branches on its reply.
The reply at an out-of-range address is end-of-word, distinct from a zero bit.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§4.4, Definition 4.14 and Lemma 4.15, pp. 84–85,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The book uses a work tape to answer bit and length queries. The finite instruction set and the
single three-valued read operation are defined here. -/
inductive Instr (Q R : Type) where
  | ret (out : Option Bool)
  | set (expr : R → Arg R) (q : Q)
  | test (r : R) (k : Bool → Q)
  | read (r : R) (k : Option Bool → Q)

/-- **A uniform finite reader directory.**
One start label and one instruction for each control label specify a program. In the space
statements both the label set $Q$ and register set $R$ are finite and fixed across input lengths.
To request output position $j$, all counters start at $j$; positions are zero-based.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§4.4, Definition 4.14 and Lemma 4.15, pp. 84–85,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The book uses a work tape to answer bit and length queries. The fixed register directory,
numerical address convention and initial register assignment are defined here. -/
structure Reader (Q R : Type) where
  start : Q
  code : Q → Instr Q R

/-- **Finite execution with a counter bound at every step.**
For a program, read-only input $x$ and bound $B$, a run from $(q,v)$ returns $a$ if its
instructions terminate with that reply and every counter in every visited bank is at most $B$.
Input is read only by indexed queries; neither the input word nor a history is a work register.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§4.4, Definition 4.14 and Lemma 4.15, pp. 84–85,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The book uses a work tape to answer bit and length queries. The terminating-run relation with
a numerical bound on all registers at all visited states is defined here. -/
inductive Run {Q R} (P : Reader Q R) (x : List Bool) (B : ℕ) : Q → (R → ℕ) → Option Bool → Prop
  | ret {q v a} (op : P.code q = .ret a) (bound : ∀ r, v r ≤ B) : Run P x B q v a
  | set {q v z f a} (op : P.code q = .set f z) (bound : ∀ r, v r ≤ B)
      (rest : Run P x B z (fun r => value v (f r)) a) : Run P x B q v a
  | test {q v i k a} (op : P.code q = .test i k) (bound : ∀ r, v r ≤ B)
      (rest : Run P x B (k (decide (v i = 0))) v a) : Run P x B q v a
  | read {q v i k a} (op : P.code q = .read i k) (bound : ∀ r, v r ≤ B)
      (rest : Run P x B (k x[v i]?) v a) : Run P x B q v a

private theorem mono {Q R P x B D q v a} (h : @Run Q R P x B q v a) (le : B ≤ D) :
    Run P x D q v a := by
  induction h with
  | ret op bd => exact .ret op (fun i => (bd i).trans le)
  | set op bd _ ih => exact .set op (fun i => (bd i).trans le) ih
  | test op bd _ ih => exact .test op (fun i => (bd i).trans le) ih
  | read op bd _ ih => exact .read op (fun i => (bd i).trans le) ih

variable {P Q R S : Type}
private abbrev Label (P Q : Type) := Q ⊕ ((Option Bool → Q) × P)
private abbrev join (v : S → ℕ) (w : R → ℕ) : S ⊕ R → ℕ := Sum.elim v w
private def boot (i : S) : S ⊕ R → Arg (S ⊕ R) := Sum.elim (fun j => .copy (.inl j))
  (fun _ => .copy (.inl i))
private def clearInner : S ⊕ R → Arg (S ⊕ R) := Sum.elim (fun j => .copy (.inl j)) (fun _ => .zero)
private def outerSet (f : S → Arg S) : S ⊕ R → Arg (S ⊕ R) :=
  Sum.elim (fun j => rename Sum.inl (f j)) (fun _ => .zero)
private def innerSet (f : R → Arg R) : S ⊕ R → Arg (S ⊕ R) :=
  Sum.elim (fun j => .copy (.inl j)) (fun j => rename Sum.inr (f j))

/-- **Compile a reader that recomputes each requested intermediate bit.**
For inner and outer programs, take disjoint register banks. Outer reads become calls of the
inner start label, with its counters initialized from the saved address. While servicing the
call, only the inner bank changes. On return the specified outer continuation receives the bit
or end-of-word. The compiled directory has no instruction that reads an intermediate word.

Source: Arora–Barak, 8 January 2007 web draft, §4.4, Lemma 4.15 and Figure 4.3, pp. 84–85,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The saved continuation and two banks are
this construction's explicit register realization of the virtual input tape. -/
@[no_expose] def compose (F : Reader P R) (G : Reader Q S) :
    Reader (Q ⊕ ((Option Bool → Q) × P)) (S ⊕ R) where
  start := .inl G.start
  code
    | .inl q => match G.code q with
      | .ret a => .ret a
      | .set f z => .set (outerSet f) (.inl z)
      | .test i k => .test (.inl i) (Sum.inl ∘ k)
      | .read i k => .set (boot i) (.inr (k,F.start))
    | .inr (k,p) => match F.code p with
      | .ret a => .set clearInner (.inl (k a))
      | .set f z => .set (innerSet f) (.inr (k,z))
      | .test i b => .test (.inr i) (fun flag => .inr (k,b flag))
      | .read i b => .read (.inr i) (fun flag => .inr (k,b flag))

private theorem boundedJoin {v : S → ℕ} {w : R → ℕ} {B : ℕ} (hv : ∀ i, v i ≤ B)
    (hw : ∀ i, w i ≤ B) : ∀ i, join v w i ≤ B := by
  rintro (i | i); exacts [hv i, hw i]
private theorem innerValues (f : R → Arg R) (v : S → ℕ) (w : R → ℕ) :
    (fun i => value (join v w) (innerSet f i)) = join v (fun i => value w (f i)) := by
  funext i; cases i with
  | inl => rfl
  | inr j => change value _ (rename _ (f j)) = value _ (f j); cases f j <;> rfl
private theorem outerValues (f : S → Arg S) (v : S → ℕ) (w : R → ℕ) :
    (fun i => value (join v w) (outerSet f i)) = join (fun i => value v (f i)) (fun _ => 0) := by
  funext i; cases i with
  | inr => rfl
  | inl j => change value _ (rename _ (f j)) = value _ (f j); cases f j <;> rfl

private theorem service {F : Reader P R} {G : Reader Q S} {x B q w a}
    (h : Run F x B q w a) (k : Option Bool → Q) (v : S → ℕ) (hv : ∀ j, v j ≤ B) {out}
    (resume : Run (compose F G) x B (.inl (k a)) (join v (fun _ => 0)) out) :
    Run (compose F G) x B (.inr (k,q)) (join v w) out := by
  induction h with
  | ret op bd =>
    refine .set (by simp only [compose,op]; rfl) (boundedJoin hv bd) ?_
    convert resume using 2; rename_i i; cases i <;> rfl
  | set op bd _ ih =>
    refine .set (by simp only [compose,op]; rfl) (boundedJoin hv bd) ?_
    rw [innerValues]; exact ih resume
  | test op bd _ ih => exact .test (by simp only [compose,op]; rfl) (boundedJoin hv bd) (ih resume)
  | read op bd _ ih => exact .read (by simp only [compose,op]; rfl) (boundedJoin hv bd) (ih resume)

private theorem simulate {F : Reader P R} {G : Reader Q S} {x y B D q v out}
    (h : Run G y B q v out) (le : B ≤ D)
    (oracle : ∀ j ≤ B, Run F x D F.start (fun _ => j) y[j]?)
    (w : R → ℕ) (hw : ∀ i, w i ≤ D) : Run (compose F G) x D (.inl q) (join v w) out := by
  induction h generalizing w with
  | ret op bd => exact .ret (by simp only [compose,op]) (boundedJoin (fun i => (bd i).trans le) hw)
  | set op bd _ ih =>
    refine .set (by simp only [compose,op]; rfl) (boundedJoin (fun i => (bd i).trans le) hw) ?_
    rw [outerValues]; exact ih _ (fun _ => Nat.zero_le _)
  | test op bd _ ih =>
    exact .test (by simp only [compose,op]; rfl)
      (boundedJoin (fun i => (bd i).trans le) hw) (ih _ hw)
  | @read q v i k a op bd _ ih =>
    refine .set (by simp only [compose,op]; rfl) (boundedJoin (fun j => (bd j).trans le) hw) ?_
    have eq : (fun j => value (join v w) (boot i j)) = join v (fun _ => v i) := by
      funext j; cases j <;> rfl
    rw [eq]; exact service (oracle _ (bd i)) k v (fun j => (bd j).trans le)
      (ih _ (fun _ => Nat.zero_le _))

/-- **Implicit computation with polynomially bounded counters.**
A bit-string function has polynomial output length and one fixed finite reader for every input
and output address. On a word $x$ and zero-based address $j$, the reader must return exactly
the addressed bit, or end-of-word. All counters, including input addresses, stay below or equal
to $(|x|+j+2)^a$ for a fixed exponent. Thus polynomially bounded addresses require only
logarithmically many bits per counter. The numerical address is supplied in the initial bank.

Source: register version of Arora–Barak, 8 January 2007 web draft, Definition 4.14, p. 84,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book uses binary-string TM queries
for bit and length predicates; this definition uses a single three-valued indexed reply. -/
def Implicit (f : List Bool → List Bool) : Prop :=
  (∃ a : ℕ, ∀ x, (f x).length ≤ (x.length+2)^a) ∧
  ∃ (P R : Type) (_ : Finite P) (_ : Finite R) (M : Reader P R) (a : ℕ), ∀ x j,
    Run M x ((x.length+j+2)^a) M.start (fun _ => j) (f x)[j]?

-- The extra power pays for addition before nesting exponents.
private theorem absorb {N u v a b : ℕ} (hn : 2 ≤ N) (hu : u ≤ N ^ a) (hv : v ≤ N ^ b) :
    u+v ≤ N^(a+b+1) := by
  have h : 0 < N := by omega
  have h1 := Nat.pow_le_pow_right h (show a ≤ a+b by omega)
  have h2 := Nat.pow_le_pow_right h (show b ≤ a+b by omega)
  rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (N^(a+b)) hn]

/-- **Implicit readers are closed under composition without buffering the intermediate word.**
For polynomial-length functions $f,g$ with uniform bounded-counter readers, the composite
$g\circ f$ again has such a reader. Its finite control stores a suspended return label while
servicing a virtual input read. The proof bounds both register banks and the recomputed addresses
on every terminating run constructed for every input, including queries past the output end.

Source: Arora–Barak, 8 January 2007 web draft, §4.4, Lemma 4.15, pp. 84–85,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the composition step in the
specified register model, without assuming an equivalence with a tape-based complexity class. -/
theorem compose_implicit {f g} (hf : Implicit f) (hg : Implicit g) : Implicit (g ∘ f) := by
  obtain ⟨⟨a,flen⟩,P,R,iP,iR,F,b,rf⟩ := hf
  obtain ⟨⟨c,glen⟩,Q,S,iQ,iS,G,d,rg⟩ := hg
  let A := (a+2)*d
  let K := (1+A+1)*b + A + 1
  constructor
  · refine ⟨(a+2)*c, fun x => ?_⟩
    have h := absorb (N := x.length+2) (a := a) (b := 1) (v := 2) (by omega) (flen x) (by simp)
    exact (glen (f x)).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left h c)
  · let _ := Fintype.ofFinite P; let _ := Fintype.ofFinite Q
    let _ := Fintype.ofFinite R; let _ := Fintype.ofFinite S
    refine ⟨_,_,inferInstance,inferInstance,compose F G,K,fun x j => ?_⟩
    let N := x.length+j+2
    have hn : 2 ≤ N := by dsimp [N]; omega
    have hlen : (f x).length ≤ N^a := (flen x).trans (Nat.pow_le_pow_left (by dsimp [N]; omega) _)
    have outer := rg (f x) j
    have hd : (f x).length+j+2 ≤ N^(a+2) := by
      have z := absorb hn hlen (b := 1) (v := j+2) (by dsimp [N]; simp)
      simpa [Nat.add_assoc] using z
    have bound : ((f x).length+j+2)^d ≤ N^A := by dsimp [A]; rw [pow_mul]; gcongr
    have hA : N^A ≤ N^K := Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega)
    have init : j ≤ N^K := (show j ≤ N^1 by dsimp [N]; simp; omega).trans
      (Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega))
    have result := simulate outer (bound.trans hA) (F := F) (fun i hi => by
      have z := absorb hn (a := 1) (b := A) (u := x.length+2) (v := i)
        (by dsimp [N]; simp) (hi.trans bound)
      have size : (x.length+i+2)^b ≤ N^((1+A+1)*b) := by rw [pow_mul]; gcongr; omega
      exact mono (rf x i) (size.trans (Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega))))
      (fun _ => j) (fun _ => init)
    have initEq : join (fun _ : S => j) (fun _ : R => j) = fun _ => j := by
      funext i; cases i <;> rfl
    rw [initEq] at result; exact result

/-- **Transitivity and decision preimages for implicit reductions.**
Call a reduction a polynomial-length implicitly readable map preserving membership in both
directions. Two such reductions compose. If the target language has an implicitly readable
one-bit characteristic word, the source has one too. Both conclusions use one fixed finite
register directory for all words and all bit queries, including end-of-word replies.

Source: Arora–Barak, 8 January 2007 web draft, §4.4, Lemma 4.15(a,b), pp. 84–85,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source states logspace many-one
transitivity and closure of L under those reductions. These are their indexed-register forms. -/
theorem reduction_laws (A B C : List Bool → Prop) :
    ((∃ f, Implicit f ∧ ∀ x, A x ↔ B (f x)) → (∃ g, Implicit g ∧ ∀ y, B y ↔ C (g y)) →
      ∃ h, Implicit h ∧ ∀ x, A x ↔ C (h x)) ∧
    ((∃ f, Implicit f ∧ ∀ x, A x ↔ B (f x)) →
      (∃ b : List Bool → Bool, Implicit (fun x => [b x]) ∧ ∀ x, B x ↔ b x = true) →
      ∃ a : List Bool → Bool, Implicit (fun x => [a x]) ∧ ∀ x, A x ↔ a x = true) := by
  constructor
  · rintro ⟨f,hf,mf⟩ ⟨g,hg,mg⟩; exact ⟨g ∘ f,compose_implicit hf hg,fun x => (mf x).trans (mg _)⟩
  · rintro ⟨f,hf,mf⟩ ⟨b,hb,mb⟩; exact ⟨b ∘ f,compose_implicit hf hb,fun x => (mf x).trans (mb _)⟩

/-- **A digit-width budget for polynomial output addresses.**
Suppose the input length is $n$, the requested bit address satisfies $j\le(n+2)^c$, and a
counter is bounded by $(n+j+2)^a$. Then its value fits in
$1+a(c+2)\lceil\log_2(n+2)\rceil$ binary bits. With a fixed number of registers this bounds
all counter storage logarithmically, even when one reader computes another reader's input.

Source: explicit counter accounting for Arora–Barak, 8 January 2007 web draft, §4.4, proof of
Lemma 4.15, pp. 84–85, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives
a logarithmic space order, not this numerical register-width bound. -/
theorem counter_fits {n j v a c : ℕ} (hj : j ≤ (n + 2) ^ c) (hv : v ≤ (n + j + 2) ^ a) :
    v < 2 ^ (1 + a * (c + 2) * Nat.clog 2 (n + 2)) := by
  have h := absorb (N := n+2) (u := j) (v := n+2) (a := c) (b := 1) (by omega) hj (by simp)
  have scale : n+j+2 ≤ (n+2)^(c+2) := by
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h
  have bound : v ≤ 2 ^ (a*(c+2)*Nat.clog 2 (n+2)) := by
    calc v ≤ ((n+2)^(c+2))^a := hv.trans (Nat.pow_le_pow_left scale a)
         _ ≤ ((2^(Nat.clog 2 (n+2)))^(c+2))^a := by gcongr; exact Nat.le_pow_clog (by decide) _
         _ = _ := by rw [←pow_mul,←pow_mul]; congr 1; ring
  rw [pow_add,pow_one]; have := Nat.two_pow_pos (a*(c+2)*Nat.clog 2 (n+2)); omega

end Cslib.Complexity.ImplicitReader
