/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-! # Linear-workspace exhaustive satisfiability for explicitly named variables

Only names occurring in the formula get assignment bits. The machine rescans its read-only
clauses for each assignment and implements a binary carry on the same name directory. An
unusually long name does not allocate an array indexed by its numeric value.
-/

@[expose] public section
namespace Cslib.Complexity.SatOdometer

/-- **A CNF over binary string variable names.**
Each literal is a name and a required Boolean value. A clause is a list of literals and a
formula is a list of clauses. The resource theorem applies in particular when there are at most
three literals per clause. No density, order or uniqueness condition is imposed on the names.

Source: Arora and Barak, joint 8 January 2007 draft, §4.2, Example 4.6, p. 78,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source cycles through truth assignments for 3SAT; binary variable names are used here. -/
abbrev Formula := List (List (List Bool × Bool))
private abbrev Row := List (List Bool × Bool)
private def fields (l : Row) := l.map Prod.fst
private def footprint (xs : List (List Bool)) := (xs.map (fun w => 2*w.length+2)).sum
private def gather : List (List Bool) → List (List Bool) → List (List Bool)
  | [],d => d
  | x::xs,d => gather xs (if x ∈ d then d else x::d)
private theorem gathered (xs d : List (List Bool)) (hd : d.Nodup) :
    (gather xs d).Nodup ∧ (∀ v, v ∈ gather xs d ↔ v ∈ xs ∨ v ∈ d) ∧
      footprint (gather xs d) ≤ footprint xs + footprint d := by
  induction xs generalizing d with
  | nil => simp [gather,hd,footprint]
  | cons x xs ih => by_cases e : x ∈ d
                    · simp only [gather,ite_eq_left e]; obtain ⟨nd,mem,cap⟩ := ih d hd
                      refine ⟨nd,fun v => by rw [mem]; simp; grind,?_⟩
                      simp [footprint] at *; omega
                    · simp only [gather,ite_eq_right e]
                      obtain ⟨nd,mem,cap⟩ := ih (x::d) (by simp [e,hd])
                      refine ⟨nd,fun v => by rw [mem]; simp; grind,?_⟩
                      simp [footprint] at *; omega

/-- **Directory of the distinct names occurring in the input.**
Scan literals in clause order. Insert a name only on its first occurrence, at the front of the
directory. There is no slot for any absent variable, even when a name would denote a very
large integer in ordinary binary notation.

Source: Arora and Barak, joint 8 January 2007 draft, §4.2, Example 4.6, p. 78,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source counts the variables of the formula; the directory for sparse names is defined
here. -/
@[no_expose] def names (f : Formula) : List (List Bool) := gather (fields f.flatten) []
private def blank (ns : List (List Bool)) : Row := ns.map fun w => (w,false)
private def value : Row → ℕ
  | [] => 0 | (_,b)::r => b.toNat+2*value r
private def carry : Row → Option Row
  | [] => none
  | (x,false)::r => some ((x,true)::r)
  | (x,true)::r => (carry r).map ((x,false)::·)
private theorem value_lt (r : Row) : value r < 2^r.length := by
  induction r with
  | nil => decide
  | cons a r ih => rcases a with ⟨x,b⟩; cases b <;> simp [value,Nat.pow_succ] <;> omega
private theorem blank_ok (ns : List (List Bool)) :
    fields (blank ns) = ns ∧ value (blank ns) = 0 := by
  induction ns with
  | nil => decide
  | cons x ns ih => exact ⟨congrArg (x::·) ih.1,by change 0+2*value (blank ns) = 0; rw [ih.2]⟩
private theorem carry_ok (r : Row) : match carry r with
    | none => value r+1 = 2^r.length
    | some u => fields u = fields r ∧ value u = value r+1 := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨x,b⟩ := p; cases b
    · simp [carry,fields,value]; omega
    · cases eq : carry r with
      | none => simp only [eq] at ih; simp [carry,eq,value,Nat.pow_succ]; omega
      | some u =>
        simp only [eq] at ih
        simpa [carry,eq,fields,value] using And.intro ih.1
          (show 2*value u = 1+2*value r+1 by omega)
private theorem same_row (r u : Row) (n : fields r = fields u) (v : value r = value u) : r = u := by
  induction r generalizing u with
  | nil => cases u <;> simp_all [fields]
  | cons p r ih => cases u with
    | nil => simp [fields] at n
    | cons a u => rcases p with ⟨x,b⟩; rcases a with ⟨y,c⟩
                  simp only [fields,List.map_cons,List.cons.injEq] at n
                  obtain ⟨rfl,h⟩ := n
                  cases b <;> cases c <;> simp [value] at v <;>
                    first | omega | congr 2; apply ih u h; omega
private def readName (x : List Bool) : Row → Bool
  | [] => false | (w,b)::r => if w = x then b else readName x r
private theorem read_map (a : List Bool → Bool) (ns : List (List Bool)) (x : List Bool)
    (mem : x ∈ ns) :
    readName x (ns.map fun w => (w,a w)) = a x := by
  induction ns with
  | nil => simp at mem
  | cons u ns ih => by_cases e : u = x <;> simp_all [readName,eq_comm]
private def test (f : Formula) (r : Row) := f.all fun c => c.any fun (x,b) => readName x r == b

/-- **Satisfiability with a single valuation shared by all occurrences.**
Every clause must contain a literal whose required bit is the value of its variable name under
one common assignment. In particular an empty clause is false and the empty formula is true.

Source: Arora and Barak, joint 8 January 2007 draft, §4.2, Example 4.6, p. 78,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The valuation semantics here give all occurrences of a name the same Boolean value. -/
def Satisfiable (f : Formula) := ∃ a : List Bool → Bool, ∀ c ∈ f, ∃ l ∈ c, a l.1 = l.2
private theorem has_row (f : Formula) :
    Satisfiable f ↔ ∃ r, fields r = names f ∧ test f r = true := by
  constructor
  · rintro ⟨a,h⟩; refine ⟨(names f).map (fun w => (w,a w)),by simp [fields,Function.comp_def],?_⟩
    simp only [test,List.all_eq_true,List.any_eq_true,beq_iff_eq]; intro c hc
    obtain ⟨l,hl,v⟩ := h c hc; obtain ⟨x,b⟩ := l
    have mem : x ∈ names f := ((gathered (fields f.flatten) [] (by simp)).2.1 x).mpr
      (Or.inl (List.mem_map.mpr ⟨(x,b),List.mem_flatten.mpr ⟨c,hc,hl⟩,rfl⟩))
    exact ⟨(x,b),hl,(read_map a _ x mem).trans v⟩
  · rintro ⟨r,_,ok⟩
    exact ⟨fun x => readName x r,by simpa [test,List.all_eq_true,List.any_eq_true] using ok⟩

/-- **One scan and carry, with absorbing answers.**
The state is either a finished Boolean or a directory containing one current bit per name.
Recheck the read-only matrix using that directory. On failure increment little-endian bits
with carry, or reject on overflow. No checked assignment is appended to the state.

Source: Arora and Barak, joint 8 January 2007 draft, §4.2, Example 4.6, p. 78,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source reuses one work tape; the explicit scanning and carry operations are defined here. -/
@[no_expose] def tick (f : Formula) :
    Bool ⊕ List (List Bool × Bool) → Bool ⊕ List (List Bool × Bool)
  | .inl b => .inl b
  | .inr r => if test f r then .inl true else match carry r with
    | none => .inl false | some u => .inr u
private def iter {A : Type} (f : A → A) : ℕ → A → A
  | 0,s => s | i+1,s => f (iter f i s)
private theorem searched (f : Formula) (r : Row) (i : ℕ) :
    let st := iter (tick f) i (.inr r)
    match st with
    | .inr u => fields u = fields r ∧ value u = value r+i ∧
        ∀ a, fields a = fields r → value r ≤ value a → value a < value u → test f a = false
    | .inl b => (b = true ↔ ∃ a, fields a = fields r ∧ value r ≤ value a ∧ test f a = true) ∧
        (b = true ∨ 2^r.length ≤ value r+i) := by
  induction i with
  | zero => exact ⟨rfl,rfl,fun a _ l h => by omega⟩
  | succ i ih =>
    simp only [iter]; cases e : iter (tick f) i (.inr r) with
    | inl b => simp only [e] at ih; exact ⟨ih.1,ih.2.imp_right (fun h => by omega)⟩
    | inr u =>
      simp only [e] at ih; obtain ⟨keys,num,prev⟩ := ih
      have len : u.length = r.length := by simpa [fields] using congrArg List.length keys
      cases hit : test f u
      · cases eq : carry u with
        | none =>
          have last := carry_ok u; simp only [eq,len] at last
          simp only [tick,hit,eq,Bool.false_eq_true,ite_false]
          refine ⟨⟨False.elim,?_⟩,Or.inr (by omega)⟩
          rintro ⟨a,hn,lo,ok⟩
          have alen : a.length = r.length := by simpa [fields] using congrArg List.length hn
          have lt := value_lt a; rw [alen] at lt
          by_cases v : value a = value u
          · have same := same_row a u (hn.trans keys.symm) v; simp_all
          · have := prev a hn lo (by omega); simp_all
        | some a =>
          have succ := carry_ok u; simp only [eq] at succ
          simp only [tick,hit,eq,Bool.false_eq_true,ite_false]
          refine ⟨succ.1.trans keys,by omega,?_⟩
          intro v n lo hi; by_cases h : value v = value u
          · have same := same_row v u (n.trans keys.symm) h; simpa [same] using hit
          · exact prev v n lo (by omega)
      · simp only [tick,hit,ite_true]
        exact ⟨⟨fun _ => ⟨u,keys,by omega,hit⟩,fun _ => trivial⟩,Or.inl trivial⟩

/-- **The search state after a given number of complete assignment tests.**
Initialize one false value per distinct name; tick the deterministic scanner $i$ times. Once
an answer is reached, additional ticks leave it unchanged. Here $i$ is an observation index,
not a work tape holding a unary exponential countdown.

Source: Arora and Barak, joint 8 January 2007 draft, §4.2, Example 4.6, p. 78,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The transition clock counts complete assignment trials here. -/
@[no_expose] def after (f : Formula) (i : ℕ) : Bool ⊕ List (List Bool × Bool) :=
  iter (tick f) i (.inr (blank (names f)))

/-- **Binary index of the live assignment.**
Interpret directory bits from least significant to most significant, ignoring their names.
This index is for reasoning about the enumeration and need not be stored next to the bits.

Source: Arora and Barak, joint 8 January 2007 draft, §4.2, Example 4.6, p. 78,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The little-endian rank used to track the assignment is defined here. -/
@[no_expose] def rank (r : List (List Bool × Bool)) := value r

/-- **Linear-space search visits successive assignments and decides satisfiability.**
For every explicit formula and every live tick $i$, the state has precisely the original
name directory and binary rank $i$. After $2^k$ tests, where $k$ is the number of distinct
names, the returned Boolean is true exactly for satisfiable formulas. If the formula is not
satisfiable, no earlier tick has finished. The statements include zero variables and apply
without a three-literal width premise (in particular, to all 3-CNF inputs).

Source: Arora–Barak, joint 8 January 2007 draft, §4.2, Example 4.6, p. 78,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source's counter is implemented on
distinct occurring names; the rank and precise rejecting deadline are proved here. -/
theorem exhaustion (f : Formula) :
    (∀ i r, after f i = .inr r → r.map Prod.fst = names f ∧ rank r = i) ∧
    (∃ b : Bool, after f (2^(names f).length) = .inl b ∧ (b = true ↔ Satisfiable f)) ∧
    (¬Satisfiable f → ∀ i < 2^(names f).length, ∃ r, after f i = .inr r) := by
  let r := blank (names f)
  have init := blank_ok (names f); change fields r = _ ∧ value r = 0 at init
  have len : r.length = (names f).length := by simp [r,blank]
  have live (i u) (e : after f i = .inr u) : fields u = names f ∧ value u = i := by
    have h := searched f r i; change iter (tick f) i (.inr r) = .inr u at e; simp only [e] at h
    exact ⟨h.1.trans init.1,by omega⟩
  have final (i b) (e : after f i = .inl b) :
      (b = true ↔ Satisfiable f) ∧ (b = true ∨ 2^(names f).length ≤ i) := by
    have h := searched f r i; change iter (tick f) i (.inr r) = .inl b at e; simp only [e] at h
    rw [init.1,init.2,len] at h; simpa [has_row] using h
  refine ⟨live,?_,?_⟩
  · cases e : after f (2^(names f).length) with
    | inl b => exact ⟨b,rfl,(final _ _ e).1⟩
    | inr v => obtain ⟨keys,num⟩ := live _ _ e; have vl := value_lt v
               have eq : v.length = (names f).length := by
                 simpa [fields] using congrArg List.length keys
               rw [eq,num] at vl; omega
  · intro no i hi; cases e : after f i with
    | inr v => exact ⟨v,rfl⟩
    | inl b => have h := final _ _ e
               exact False.elim (h.2.elim (fun p => no (h.1.mp p)) (Nat.not_le_of_gt hi))

private def frame : List Bool → List Bool
  | [] => [false] | b::s => true :: b :: frame s
private theorem framed_len (s : List Bool) : (frame s).length = 2*s.length+1 := by
  induction s with | nil => rfl | cons b s ih => simp [frame,ih]; omega
private def packRow : Row → List Bool
  | [] => [] | (x,b)::r => frame x ++ b::packRow r
private theorem pack_len (r : Row) : (packRow r).length = footprint (fields r) := by
  induction r with
  | nil => rfl
  | cons a r ih => obtain ⟨x,b⟩ := a; simp [packRow,framed_len,fields,footprint] at *; omega
private def unframe : List Bool → Option (List Bool × List Bool)
  | false::s => some ([],s)
  | true::b::s => (unframe s).map fun (x,t) => (b::x,t)
  | _ => none
private theorem unframed (x r : List Bool) : unframe (frame x ++ r) = some (x,r) := by
  induction x with | nil => rfl | cons b x ih => simp [frame,unframe,ih]
private def unpack (fuel : ℕ) (s : List Bool) : Option Row := match s with
  | [] => some []
  | _::_ => match fuel with
    | 0 => none
    | k+1 => match unframe s with
      | some (key,b::r) => (unpack k r).map ((key,b)::·) | _ => none
private theorem unpacked (r : Row) (fuel : ℕ) (h : r.length ≤ fuel) :
    unpack fuel (packRow r) = some r := by
  induction r generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons a r ih => obtain ⟨x,b⟩ := a; cases fuel with
    | zero => simp at h
    | succ k => have hlen : r.length ≤ k := by simpa using h
                cases x <;> simp [unpack,packRow,frame,unframe,unframed,ih k hlen]
private theorem weight_app (r u : Row) :
    footprint (fields (r++u)) = footprint (fields r)+footprint (fields u) := by
  simp [footprint,fields]
private def carryWalk (back : Row) : Row → Option Row × ℕ
  | [] => (none,(packRow back).length)
  | (x,b)::r => let here := (packRow back).length + (packRow ((x,b)::r)).length
                 if b then let z := carryWalk ((x,false)::back) r; (z.1,max here z.2)
                 else (some (back.reverse ++ (x,true)::r),here)
private theorem carry_walk (back r : Row) :
    (carryWalk back r).1 = (carry r).map (back.reverse++·) ∧
    (carryWalk back r).2 = (packRow back).length+(packRow r).length := by
  induction r generalizing back with
  | nil => simp [carryWalk,carry,packRow]
  | cons a r ih => obtain ⟨x,b⟩ := a; cases b
                   · simp [carryWalk,carry]
                   · have h := ih ((x,false)::back)
                     simp only [carryWalk,carry,ite_true,h,List.reverse_cons,Option.map_map]
                     constructor
                     · cases carry r <;> simp
                     · simp [packRow,framed_len]; omega

/-- **Explicit bit encoding length of the read-only formula.**
Frame each variable name by tagging its bits and terminating it, then write the sign. Use a
literal marker before each such field and a zero marker at the end of each clause. The empty
input represents the empty conjunction. This length counts names by their bit lengths.

Source: Arora and Barak, joint 8 January 2007 draft, §4.2, Example 4.6, p. 78,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
This input encoding fixes the size used for the linear-space estimate. -/
@[no_expose] def inputTape (f : Formula) : List Bool := f.flatMap fun c =>
  (c.flatMap fun l => true::(frame l.1 ++ [l.2])) ++ [false]
private theorem input_bound (f : Formula) :
    footprint (fields f.flatten) ≤ (inputTape f).length := by
  have row (c : Row) :
      footprint (fields c) ≤ (c.flatMap fun l => true::(frame l.1 ++ [l.2])).length := by
    induction c with
    | nil => rfl
    | cons a c ih => obtain ⟨x,b⟩ := a; simp [fields,footprint,framed_len] at *; omega
  induction f with
  | nil => rfl
  | cons c f ih => simp only [List.flatten_cons,weight_app,inputTape,List.flatMap_cons,
                     List.length_append]
                   have := row c; unfold inputTape at ih; simp only [List.length_singleton]; omega

/-- **Lossless work tape at the start of an assignment scan.**
Encode a finished Boolean with a mode tag and a verdict bit. For a live row use the opposite
tag followed by its framed name/value entries. This is the writable payload; input positions
are read-only cursors. An upper bound for cursor storage is given separately below.

Source: Arora and Barak, joint 8 January 2007 draft, §4.2, Example 4.6, p. 78,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The work-tape representation for the assignment scan is specified here. -/
@[no_expose] def workTape : Bool ⊕ List (List Bool × Bool) → List Bool
  | .inl b => [false,b] | .inr r => true::packRow r
private theorem count_le (r : Row) : r.length ≤ (packRow r).length := by
  induction r with | nil => rfl | cons a r ih => obtain ⟨x,b⟩ := a; simp [packRow,framed_len]; omega
private def restore : List Bool → Option (Bool ⊕ Row)
  | false::[b] => some (.inl b) | true::s => (unpack s.length s).map Sum.inr | _ => none

/-- **A single assignment directory suffices, including throughout a carry.**
For all formulas and observation ticks, the work tape is lossless and uses at most $N+2$ bits,
where $N$ is the input length. The directory contains exactly the names occurring in the input,
without duplicates. On a live row the implementation that transfers low bits into a reversed
prefix returns the same next row as the odometer; even at its peak the two pieces together
occupy at most $N$ bits. Charges count serialized fields, not Lean heap objects or elapsed time.

Source: Arora–Barak, joint 8 January 2007 draft, §4.2, Example 4.6, p. 78,
<https://theory.cs.princeton.edu/complexity/book.pdf>. These representation bounds are for the
explicit directory format. The source does not specify this format or the constants. -/
theorem workspace (f : Formula) (i : ℕ) : Function.Injective workTape ∧ (names f).Nodup ∧
    (∀ x, x ∈ names f ↔ ∃ c ∈ f, ∃ b, (x,b) ∈ c) ∧
    (workTape (after f i)).length ≤ (inputTape f).length+2 := by
  have round (s : Bool ⊕ Row) : restore (workTape s) = some s := by
    cases s with | inl b => rfl | inr r => simp [workTape,restore,unpacked r _ (count_le r)]
  have spec := gathered (fields f.flatten) [] (by simp)
  refine ⟨fun a b eq => Option.some.inj (by rw [←round a,←round b,eq]),spec.1,?_,?_⟩
  · intro x; unfold names; rw [spec.2.1]; simp [fields]
  · cases eq : after f i with
    | inl b => simp [workTape]
    | inr r =>
      have keys : fields r = names f := ((exhaustion f).1 _ _ eq).1
      have cap := spec.2.2; change footprint (names f) ≤ _ at cap
      simp only [workTape,List.length_cons,pack_len,keys]; have := input_bound f
      simp only [footprint,List.map_nil,List.sum_nil,Nat.add_zero] at cap
      dsimp [footprint] at *; omega

private def compareWords : List Bool → List Bool → Bool
  | [],[] => true
  | b::s,c::t => if b = c then compareWords s t else false
  | _,_ => false
private theorem cmp_ok (a b : List Bool) : compareWords a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [compareWords]
  | cons c a ih => cases b with
    | nil => simp [compareWords]
    | cons d b => by_cases eq : c = d <;> simp [compareWords,eq,ih]
-- Compare two current names and discard them before probing the following entry.
private def probe (x : List Bool) : Row → Bool × ℕ
  | [] => (false,0)
  | (y,b)::r => let live := 2*x.length+2*y.length+4
                 if compareWords y x then (b,live) else
                   let t := probe x r; (t.1,max live t.2)
private theorem probe_ok (x : List Bool) (r : Row) :
    (probe x r).1 = readName x r ∧ (probe x r).2 ≤ 2*x.length+2+footprint (fields r) := by
  induction r with
  | nil => simp [probe,readName]
  | cons p r ih =>
    obtain ⟨y,b⟩ := p
    by_cases eq : y = x <;> simp [probe,readName,cmp_ok,eq,fields,footprint,ih.1] at * <;> omega
private def scanClause (r : Row) : Row → Bool × ℕ
  | [] => (false,0)
  | (x,b)::ls => let p := probe x r
                  if p.1 = b then (true,p.2) else
                    let tail := scanClause r ls; (tail.1,max p.2 tail.2)
private theorem clause_ok (r c : Row) :
    ((scanClause r c).1 = true ↔ ∃ l ∈ c, readName l.1 r = l.2) ∧
    (scanClause r c).2 ≤ footprint (fields c)+footprint (fields r) := by
  induction c with
  | nil => simp [scanClause,footprint,fields]
  | cons a c ih =>
    obtain ⟨x,b⟩ := a; have h := probe_ok x r
    by_cases eq : readName x r = b
    · simp [scanClause,h.1,eq,footprint,fields] at *; omega
    · simp [scanClause,h.1,eq,footprint,fields,ih.1] at *; omega
private def scan (r : Row) : Formula → Bool × ℕ
  | [] => (true,0)
  | c::f => let p := scanClause r c
            if p.1 then let rest := scan r f; (rest.1,max p.2 rest.2) else (false,p.2)
private theorem scan_ok (r : Row) (f : Formula) :
    (scan r f).1 = test f r ∧ (scan r f).2 ≤ footprint (fields f.flatten)+footprint (fields r) := by
  induction f with
  | nil => simp [scan,test,fields,footprint]
  | cons c f ih =>
    have h := clause_ok r c
    have eq : (scanClause r c).1 = c.any (fun l => readName l.1 r == l.2) := by
      apply Bool.eq_iff_iff.mpr; simpa [List.any_eq_true] using h.1
    cases v : (scanClause r c).1 <;>
      simp [scan,test,v,←eq,ih.1,List.flatten_cons,weight_app] at * <;> omega

/-- **Check one assignment, then perform one bounded-memory binary carry.**
The caller supplies the read-only formula and one live directory. Scan clause by clause,
probing names by bit comparisons, stopping early when truth is determined. On failure move
reset low bits to a reversed prefix and then restore their order. Return the next state and
an allowance for the live field payloads: original directory plus comparison scratch, or
original and output directories plus the two pieces of the carry. No history of earlier rows
is part of this allowance. Input and directory cursors are charged separately below.

Source: Arora and Barak, joint 8 January 2007 draft, §4.2, Example 4.6, p. 78,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source reuses the space for successive valuations. The explicit scan-and-carry procedure
is defined here. -/
@[no_expose] def sweep (f : Formula) (r : List (List Bool × Bool)) :
    (Bool ⊕ List (List Bool × Bool)) × ℕ :=
  let (b,scratch) := scan r f
  let own := (packRow r).length
  if b then (.inl true,own+scratch+2) else
    let (z,high) := carryWalk [] r
    (z.elim (.inl false) Sum.inr,max (own+scratch) (2*own+high)+2)

/-- **The scan-and-carry implementation agrees with the search and uses linear space.**
For every input, observation index and directory actually live at that index, the scan returns
exactly the specified next state. Field payload plus six unary cursor slots costs at most
$9N+8$ bits for $N$ input bits. The slots allow positions through the read-only clause stream,
current literal, directory and two compared names, plus a carry position, each at most $N$ and
using at most $N+1$ bits. This measures the specified working registers, not Lean heap usage.

Source: linear workspace conclusion of Arora–Barak, joint 8 January 2007 draft, §4.2,
Example 4.6, p. 78, <https://theory.cs.princeton.edu/complexity/book.pdf>. The conservative
constant includes copied field data, rather than treating a variable name as a unit-cost address. -/
theorem sweep_bound (f : Formula) (i : ℕ) (r : List (List Bool × Bool))
    (live : after f i = .inr r) :
    (sweep f r).1 = tick f (.inr r) ∧
      (sweep f r).2 + 6*((inputTape f).length+1) ≤ 9*(inputTape f).length+8 := by
  have keys : fields r = names f := ((exhaustion f).1 _ _ live).1
  have budget := (gathered (fields f.flatten) [] (by simp)).2.2
  change footprint (names f) ≤ footprint (fields f.flatten)+0 at budget
  have len := pack_len r; have inp := input_bound f
  have sc := scan_ok r f; have cw := carry_walk [] r
  simp only [List.reverse_nil,List.nil_append,List.length_nil,packRow,Nat.zero_add] at cw
  have bound := sc.2; rw [keys] at len bound
  cases good : test f r with
  | true => simp [sweep,sc.1,good,tick]; omega
  | false =>
    simp only [sweep,sc.1,good,Bool.false_eq_true,ite_false,tick,cw.2]; constructor
    · cases eq : carry r <;> simp [eq] at cw <;> simp [cw.1]
    · omega

end Cslib.Complexity.SatOdometer
