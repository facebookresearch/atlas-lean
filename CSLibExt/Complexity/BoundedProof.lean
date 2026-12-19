/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Modal.Hilbert

/-! # Binary certificates for a unary proof-length bound

Use the native Hilbert calculus for normal modal logic K with no extra axioms. A proof word is
a list of *written formulas*, newest first. It need not contain a proof tree or justifications:
for modus ponens the checker searches earlier lines, which may be reused. The bound is on bits
of this actual word, not the number of lines irrespective of their size.
-/

@[expose] public section
namespace Cslib.Complexity.BoundedProof
open Cslib.Modal
private abbrev W := List Bool
private abbrev F := Formula (List Bool)
private def nameCode : W → W | [] => [false] | b::s => true::b::nameCode s
private def readName : W → Option (W × W)
  | false::s => some ([],s) | true::b::s => (readName s).map fun (x,t) => (b::x,t) | _ => none
private theorem name_ok (x s : W) : readName (nameCode x ++ s) = some (x,s) := by
  induction x with | nil => rfl | cons b x ih => simp [nameCode,readName,ih]

/-- **A self-delimiting formula word.**
Use two-bit constructor tags for bottom, binary-named atoms, implication and box; after the
atom tag, each name bit is escaped and the end of the name marked. Subformulas follow their
constructor in left-to-right preorder. No table of shared subformulas is assumed.

Source: Arora and Barak, joint 8 January 2007 draft, §2.7.2, p. 58,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source uses a bounded proof language. The formula encoding for modal K is specified here. -/
@[no_expose] def formulaCode : Formula (List Bool) → List Bool
  | .bot => [false,false] | .atom a => false::true::nameCode a
  | .imp a b => true::false::(formulaCode a ++ formulaCode b)
  | .box a => true::true::formulaCode a
private def readF : ℕ → W → Option (F × W)
  | k+1,true::false::s => do
      let (a,r) ← readF k s; let (b,t) ← readF k r; return (.imp a b,t)
  | k+1,true::true::s => (readF k s).map fun (a,r) => (.box a,r)
  | _+1,false::true::s => (readName s).map fun (a,r) => (.atom a,r)
  | _+1,false::false::s => some (.bot,s)
  | _,_ => none
private theorem read_ok (a : F) (s : W) (k : ℕ) (le : (formulaCode a).length ≤ k) :
    readF k (formulaCode a ++ s) = some (a,s) := by
  induction a generalizing s k with
  | bot => cases k <;> simp_all [formulaCode,readF]
  | atom a => cases k <;> simp_all [formulaCode,readF,name_ok]
  | box a ih => cases k with
    | zero => simp [formulaCode] at le
    | succ k => simp [formulaCode] at le; simp [formulaCode,readF,ih s k (by omega)]
  | imp a b ia ib => cases k with
    | zero => simp [formulaCode] at le
    | succ k => simp [formulaCode] at le
                simp [formulaCode,readF,List.append_assoc,ia _ k (by omega),ib _ k (by omega)]
private def dump (ls : List F) := ls.flatMap formulaCode
private def parse (limit : ℕ) : ℕ → W → Option (List F)
  | _,[] => some []
  | 0,_::_ => none
  | k+1,b::s => do let (a,t) ← readF limit (b::s); let r ← parse limit k t; return a::r
private theorem parse_ok (ls : List F) (k n : ℕ) (hk : ls.length ≤ k) (hn : (dump ls).length ≤ n) :
    parse n k (dump ls) = some ls := by
  induction ls generalizing k with
  | nil => cases k <;> rfl
  | cons a ls ih =>
    change (formulaCode a ++ dump ls).length ≤ n at hn
    rw [List.length_append] at hn; cases k with
    | zero => simp at hk
    | succ k =>
      have form := read_ok a (dump ls) n (by omega)
      have rest := ih k (by simpa using hk) (by omega)
      have ne : formulaCode a ++ dump ls ≠ [] := by cases a <;> simp [formulaCode]
      change parse n (k+1) (formulaCode a ++ dump ls) = _
      generalize eq : formulaCode a ++ dump ls = w at form ne ⊢
      cases w with | nil => contradiction | cons b s => simp [parse,form,rest]
private theorem line_count (ls : List F) : ls.length ≤ (dump ls).length := by
  induction ls with | nil => rfl
                    | cons a ls ih => cases a <;> simp [dump,formulaCode] at * <;> omega
private inductive Scheme : F → Prop where
  | k (a b) : Scheme (.imp a (.imp b a))
  | s (a b c) : Scheme (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))
  | classicalAx (a) : Scheme (.imp a.neg.neg a)
  | modal (a b) : Scheme (Formula.axiomK a b)
private def kTest : F → Bool | .imp a (.imp _ c) => a == c | _ => false
private def sTest : F → Bool
  | .imp (.imp a (.imp b c)) (.imp (.imp a' b') (.imp a'' c')) =>
    a == a' && b == b' && a == a'' && c == c'
  | _ => false
private def dTest : F → Bool | .imp (.imp (.imp a .bot) .bot) c => a == c | _ => false
private def mTest : F → Bool
  | .imp (.box (.imp a b)) (.imp (.box c) (.box d)) => a == c && b == d
  | _ => false
private def ax (a : F) := kTest a || sTest a || dTest a || mTest a
private theorem schemes (a : F) : ax a = true ↔ Scheme a := by
  constructor
  · simp only [ax,Bool.or_eq_true]; rintro (((h|h)|h)|h)
    · unfold kTest at h; split at h <;> simp_all; grind [Scheme.k]
    · unfold sTest at h; split at h <;> simp_all; grind [Scheme.s]
    · unfold dTest at h; split at h
      · obtain rfl := beq_iff_eq.mp h; exact Scheme.classicalAx _
      · contradiction
    · unfold mTest at h; split at h
      · obtain ⟨rfl,rfl⟩ := (show _ ∧ _ by simpa only [Bool.and_eq_true,beq_iff_eq] using h)
        exact Scheme.modal _ _
      · contradiction
  · intro h; cases h with
    | k a b => simp [ax,kTest]
    | s a b c => simp [ax,sTest]
    | classicalAx a => simp [ax,dTest,Formula.neg]
    | modal a b => simp [ax,mTest,Formula.axiomK]
private def reason (earlier : List F) (p : F) := Scheme p ∨
  (∃ a ∈ earlier, Formula.imp a p ∈ earlier) ∨ (∃ a ∈ earlier, p = .box a)
private def lineCheck (xs : List F) (p : F) := ax p || (xs.any fun f => match f with
  | .imp a b => b == p && xs.contains a | _ => false) || match p with
  | .box a => xs.contains a | _ => false
private theorem line_ok (xs : List F) (p : F) : lineCheck xs p = true ↔ reason xs p := by
  have mp : (xs.any fun f => match f with | .imp a b => b == p && xs.contains a | _ => false) =
      true ↔ ∃ a ∈ xs, Formula.imp a p ∈ xs := by
    rw [List.any_eq_true]; constructor
    · rintro ⟨f,h,v⟩; cases f <;> simp_all; grind
    · rintro ⟨a,ha,h⟩; exact ⟨.imp a p,h,by simp [ha]⟩
  simp only [lineCheck,Bool.or_eq_true,schemes,mp,reason,or_assoc]
  apply or_congr_right; apply or_congr_right; cases p <;> simp
private def valid : List F → Prop | [] => True | a::r => valid r ∧ reason r a
private def validB : List F → Bool | [] => true | a::r => lineCheck r a && validB r
private theorem valid_ok (ls : List F) : validB ls = true ↔ valid ls := by
  induction ls with
  | nil => simp [validB,valid]
  | cons a r ih => simp [validB,valid,line_ok,ih,and_comm]
private theorem monotone_reason {a : F} {l r : List F} (sub : l ⊆ r) (h : reason l a) :
    reason r a := by
  rcases h with ax | ⟨p,hp,hi⟩ | ⟨p,hp,eq⟩
  · exact Or.inl ax
  · exact Or.inr (Or.inl ⟨p,sub hp,sub hi⟩)
  · exact Or.inr (Or.inr ⟨p,sub hp,eq⟩)
private theorem valid_append {l r : List F} (hl : valid l) (hr : valid r) : valid (l++r) := by
  induction l with
  | nil => exact hr
  | cons a l ih => exact ⟨ih hl.1,monotone_reason (fun _ h => List.mem_append_left _ h) hl.2⟩
private theorem derives {ls : List F} (h : valid ls) : ∀ p ∈ ls, Derivable ∅ p := by
  induction ls with
  | nil => simp
  | cons a r ih => intro p hp; have tail := ih h.1
                   rcases List.mem_cons.mp hp with rfl | mem
                   · rcases h.2 with ax | ⟨b,hb,hi⟩ | ⟨b,hb,rfl⟩
                     · cases ax with
                       | k a b => exact .ax1 a b
                       | s a b c => exact .ax2 a b c
                       | classicalAx a => exact .dne a
                       | modal a b => exact .distrib a b
                     · exact .mp (tail _ hi) (tail _ hb)
                     · exact .nec (tail _ hb)
                   · exact tail _ mem
private theorem lines_of {p : F} (h : Derivable ∅ p) : ∃ r, valid (p::r) := by
  induction h with
  | ax1 a b => exact ⟨[],trivial,Or.inl (.k a b)⟩
  | ax2 a b c => exact ⟨[],trivial,Or.inl (.s a b c)⟩
  | dne a => exact ⟨[],trivial,Or.inl (.classicalAx a)⟩
  | distrib a b => exact ⟨[],trivial,Or.inl (.modal a b)⟩
  | extra e => exact e.elim
  | @mp a b _ _ hi ha =>
    obtain ⟨l,hl⟩ := hi; obtain ⟨r,hr⟩ := ha
    refine ⟨(.imp a b :: l) ++ (a::r),valid_append hl hr,Or.inr (Or.inl ⟨a,?_,?_⟩)⟩ <;> simp
  | nec _ ih => obtain ⟨r,hr⟩ := ih; exact ⟨_ ,hr,Or.inr (Or.inr ⟨_,by simp,rfl⟩)⟩

/-- **Bit encoding of a list of proof lines.**
Concatenate the self-delimiting words `formulaCode` of the formulas in the list, in their
stored order. Any list of formulas is encoded; no validity is required.

Source: Arora and Barak, joint 8 January 2007 draft, §2.7.2, p. 58,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source imposes a bit budget on the proof. Here the encoding fixes the bit length of each
line. -/
@[no_expose] def proofWord (ls : List (Formula (List Bool))) : List Bool := dump ls

/-- **Theorems with a prescribed proof budget in modal K.**
A formula has a valid list derivation concluding it, with at most $n$ bits in its written
formulas. Valid lines are one of the four native Hilbert schemes, modus ponens on two
earlier lines, or necessitation of an earlier line. There are no extra axioms or hypotheses.
The list is stored with the conclusion first, so each line's justification refers only to
lines strictly later in the list (earlier in the derivation). A line may serve as a premise
any number of times, and its bits are counted once.

Source: Arora and Barak, joint 8 January 2007 draft, §2.7.2, p. 58,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
Here the displayed bounded provability problem is instantiated with normal modal logic K. -/
@[no_expose] def Bounded (p : Formula (List Bool)) (n : ℕ) : Prop :=
  ∃ ls : List (Formula (List Bool)), valid (p::ls) ∧ (proofWord (p::ls)).length ≤ n

/-- **Forgetting the budget recovers ordinary Hilbert derivability.**
For every formula with binary-named atoms, some budget suffices iff it is derivable in native
normal modal logic K with no extra axioms. This asserts neither a fixed polynomial upper bound
on proofs of all theorems nor a polynomial-time proof finder.

Source: Arora and Barak, joint 8 January 2007 draft, §2.7.2, p. 58,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source considers formal provability with a length bound. The equivalence with native
modal-K derivability when the bound is unrestricted is proved here. -/
theorem exists_budget (p : Formula (List Bool)) : (∃ n, Bounded p n) ↔ Derivable ∅ p := by
  constructor
  · rintro ⟨_,ls,h,_⟩; exact derives h p (by simp)
  · intro h; obtain ⟨r,hr⟩ := lines_of h; exact ⟨_,r,hr,le_rfl⟩

/-- **A formula paired with its unary proof budget.**
Place the self-delimiting conclusion before a suffix of exactly $n$ ones.

Source: Arora and Barak, joint 8 January 2007 draft, §2.7.2, p. 58,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source supplies the proof-length budget in unary. The framing of the pair is defined here. -/
@[no_expose] def instanceWord (p : Formula (List Bool)) (n : ℕ) :=
  formulaCode p ++ List.replicate n true
private def header (x : W) : Option (F × ℕ) := do
  let (p,t) ← readF x.length x
  if t.all id && instanceWord p t.length == x then some (p,t.length) else none
private theorem header_ok (p : F) (n : ℕ) : header (instanceWord p n) = some (p,n) := by
  let t := List.replicate n true
  have eq := read_ok p t (instanceWord p n).length (by simp [instanceWord])
  change readF _ (instanceWord p n) = _ at eq
  simp [header,eq,t]
private theorem header_sound {x : W} {p : F} {n : ℕ} (h : header x = some (p, n)) :
    x = instanceWord p n := by
  unfold header at h; cases eq : readF x.length x with
  | none => simp [eq] at h
  | some z =>
    obtain ⟨a,s⟩ := z
    obtain ⟨⟨_,e⟩,rfl,rfl⟩ : (false ∉ s ∧ instanceWord a s.length = x) ∧ a = p ∧ s.length = n :=
      by simpa [eq] using h
    exact e.symm

/-- **Check a proof word against a unary-budget instance.**
Inputs that are not of the form `instanceWord p n` (ill-formed formulas, budget suffixes
containing zero) are rejected, as is any witness longer than the budget. Decode all lines,
check the last-derived formula, and search only already justified lines for possible
premises. No certificate annotations are assumed for finding the two modus ponens premises.
No bound on the running time of this check is proved.

Source: verifier for Arora–Barak, joint 8 January 2007 draft, §2.7.2, displayed THEOREMS on
p. 58, <https://theory.cs.princeton.edu/complexity/book.pdf>. The formal system instantiated
here is propositional modal K, not Peano arithmetic or set theory. -/
@[no_expose] def verify (x w : List Bool) : Bool := match header x with
  | none => false
  | some (p,n) => if !(w.drop n).isEmpty then false else match parse n n w with
    | some (a::r) => a == p && proofWord (a::r) == w && validB (a::r)
    | _ => false

/-- **Bounded Hilbert provability has exactly the advertised binary certificates.**
On every input word, some certificate passes iff the input encodes a formula and a unary
bound admitting a valid derivation within that bound. Every passing certificate is itself
within the input's length, including on malformed attempts. No running-time bound is proved
for `verify`, and no algorithm for deciding bounded provability without the proof is given.

Source: Arora–Barak, joint 8 January 2007 draft, §2.7.2, p. 58,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The concrete proof system, word format
and line-by-line correctness proof are supplied here; no hardness result is asserted. -/
theorem bounded_iff (x : List Bool) :
    ((∃ w, verify x w = true) ↔ ∃ p n, x = instanceWord p n ∧ Bounded p n) ∧
    ∀ w, verify x w = true → w.length ≤ x.length := by
  have only (w : W) (ok : verify x w = true) :
      ∃ p n, x = instanceWord p n ∧ Bounded p n ∧ w.length ≤ n := by
    unfold verify at ok; cases e : header x with
    | none => simp [e] at ok
    | some z => obtain ⟨p,n⟩ := z; simp only [e] at ok; split_ifs at ok with bad
                have le : w.length ≤ n := by simpa using bad
                cases ep : parse n n w with
                | none => simp [ep] at ok
                | some ls => cases ls with
                  | nil => simp [ep] at ok
                  | cons a r => simp only [ep,Bool.and_eq_true,beq_iff_eq] at ok
                                obtain ⟨⟨rfl,code⟩,v⟩ := ok
                                exact ⟨_,_,header_sound e,⟨r,valid_ok _|>.mp v,code ▸ le⟩,le⟩
  refine ⟨⟨fun ⟨w,h⟩ => by obtain ⟨p,n,e,ok,_⟩ := only w h; exact ⟨p,n,e,ok⟩,?_⟩,?_⟩
  · rintro ⟨p,n,rfl,r,h,le⟩; let w := proofWord (p::r)
    have eq := parse_ok (p::r) n n ((line_count _).trans le) le
    refine ⟨w,?_⟩; change (dump (p::r)).length ≤ n at le
    simp [verify,header_ok,w,proofWord,eq,le,valid_ok,h]
  · intro w h; obtain ⟨p,n,rfl,_,le⟩ := only w h; simp [instanceWord]; omega

end Cslib.Complexity.BoundedProof
