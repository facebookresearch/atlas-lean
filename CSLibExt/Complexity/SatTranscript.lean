/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Logics.Propositional.CNF.Semantics
public import Mathlib.Data.Fintype.Pi

/-!
# Removing adaptive satisfiability queries by a two-block transcript

The checker constructs each next query from the answers it has actually replayed. It never
consults a satisfiability oracle. A positive answer comes with its own satisfying assignment;
a purported negative answer must survive every assignment in the universal block. After a query
exceeds the cap, no remaining certificate field is inspected.
-/

@[expose] public section

namespace Cslib.Complexity.SatTranscript

open Cslib.Logic.LegacyPL Cslib.Complexity.Classes
private abbrev Word := List Bool
private abbrev Hist := List (Word × Bool)
private abbrev Next := Word × Hist → Word
private abbrev Out := Word × Hist → Bool

-- The encoding is self-delimiting per literal. A zero at the start of a token ends a clause.
private def lit (p : ℕ × Bool) := [true,p.2] ++ List.replicate p.1 true ++ [false]
private def clause (c : CNFClause) := c.flatMap lit ++ [false]

/-- **A serial binary code for Boolean CNF queries.**
A positive token tag starts a literal, followed by its polarity and its zero-terminated unary
variable index. A zero tag ends the current clause. The empty word is the empty conjunction;
a lone clause terminator is an empty (false) clause. Variables are numbered from zero.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§5.5, proof of Theorem 5.15, pp. 98–99, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The level-two argument uses a SAT oracle for Boolean formulas. The finite serial encoding used
for queries is defined here. -/
@[no_expose] def encode (f : CNF) : List Bool := f.flatMap clause

private inductive Mode where
  | ready (boundary : Bool)
  | sign
  | unary (pol : Bool) (idx : ℕ)
  | dead
private abbrev St := Mode × Bool
private def step (v : ℕ → Bool) (s : St) (b : Bool) : St := match s.1 with
  | .dead => (.dead,false)
  | .ready _ => if b then (.sign,s.2) else if s.2 then (.ready true,false) else (.dead,false)
  | .sign => (.unary b 0,s.2)
  | .unary pol j => if b then (.unary pol (j+1),s.2) else (.ready false,s.2 || v j == pol)
private def eval (v : ℕ → Bool) (q : Word) :=
  match (q.foldl (step v) (.ready true,false)).1 with | .ready true => true | _ => false
private theorem dead (v : ℕ → Bool) (l : Word) :
    l.foldl (step v) (.dead,false) = (.dead,false) := by
  induction l <;> simp_all [step]
private theorem unary (v : ℕ → Bool) (n j : ℕ) (p h : Bool) :
    (List.replicate n true).foldl (step v) (.unary p j,h) = (.unary p (j+n),h) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,step,ih,Nat.add_comm,Nat.add_left_comm]
private theorem literal (v : ℕ → Bool) (p : ℕ × Bool) (b h : Bool) :
    (lit p).foldl (step v) (.ready b,h) = (.ready false,h || v p.1 == p.2) := by
  simp [lit,List.foldl_append,step,unary]
private def clauseVal (v : ℕ → Bool) (c : CNFClause) := c.any fun p => v p.1 == p.2
private theorem oneClause (v : ℕ → Bool) (c : CNFClause) (b h : Bool) :
    (clause c).foldl (step v) (.ready b,h) =
      if h || clauseVal v c then (.ready true,false) else (.dead,false) := by
  induction c generalizing b h with
  | nil => cases h <;> rfl
  | cons p c ih =>
    rw [show clause (p::c) = lit p ++ clause c by simp [clause,List.append_assoc],
      List.foldl_append,literal,ih]
    change (if ((h || (v p.1 == p.2)) || clauseVal v c) then _ else _) =
      (if (h || ((v p.1 == p.2) || clauseVal v c)) then _ else _)
    rw [Bool.or_assoc]
private theorem encoded_eval (v : ℕ → Bool) (f : CNF) :
    eval v (encode f) = true ↔ f.Satisfies v := by
  induction f with
  | nil => simp [eval,encode,CNF.Satisfies]
  | cons c f ih =>
    have cv : clauseVal v c = true ↔ c.Satisfies v := by simp [clauseVal,CNFClause.Satisfies]
    rw [CNF.satisfies_cons,←cv,←ih]
    unfold eval; rw [show encode (c::f) = clause c ++ encode f from rfl,List.foldl_append,oneClause]
    cases e : clauseVal v c <;> simp [dead]

private def atBit {k : ℕ} (v : Fin k → Bool) (i : ℕ) := if h : i < k then v ⟨i,h⟩ else false

/-- **The satisfiability oracle for serial CNF queries.**
On a bitstring $q$, the oracle accepts if some assignment with $|q|$ addressable bits passes
the streaming query evaluator. Unterminated tokens and unsatisfied clauses fail. Unary indexing
ensures all variables in a formula's code fit in this assignment, without a binary-index promise.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§5.5, proof of Theorem 5.15, pp. 98–99, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The level-two argument uses a SAT oracle for Boolean formulas. The satisfiability predicate
for this serial encoding is defined here. -/
@[no_expose] def sat (q : List Bool) : Bool :=
  decide (∃ v : Fin q.length → Bool, eval (atBit v) q = true)

private theorem index_bound {p : ℕ × Bool} {c : CNFClause} {f : CNF} (hc : c ∈ f) (hp : p ∈ c) :
    p.1 < (encode f).length := by
  have len {A} (m : A → Word) {l : List A} {a : A} (h : a ∈ l) :
      (m a).length ≤ (l.flatMap m).length := by
    induction l with
    | nil => simp at h
    | cons x l ih =>
      rw [List.flatMap_cons,List.length_append]; rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h; omega
  have h₁ := len lit hp; have h₂ := len clause hc; simp [lit,clause,encode] at *; omega

/-- **The query code preserves ordinary CNF satisfiability.**
For every finite CNF over natural-numbered variables, the serial query is accepted exactly if
some Boolean valuation satisfies it. This also covers empty clauses, repeated variables, and
arbitrary variable names; extending a finite witness by false does not change its query result.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§5.5, proof of Theorem 5.15, pp. 98–99, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The level-two argument uses a SAT oracle for Boolean formulas. The correctness of the concrete
encoding for CNF satisfiability is proved here. -/
theorem sat_encode (f : CNF) : sat (encode f) = true ↔ ∃ v, f.Satisfies v := by
  simp only [sat,decide_eq_true_eq,encoded_eval]; constructor
  · rintro ⟨v,h⟩; exact ⟨_,h⟩
  · rintro ⟨v,h⟩; refine ⟨fun i => v i.val,?_⟩; intro c hc
    obtain ⟨p,hp,ok⟩ := h c hc
    exact ⟨p,hp,by simpa [CNFLiteral.Satisfies,atBit,index_bound hc hp] using ok⟩

private abbrev Rows (t k : ℕ) := Fin t → Fin k → Bool
private def test (q : Word) {cap} (v : Fin cap → Bool) := eval
  (fun j => if j < q.length then atBit v j else false) q
private theorem yes_iff (q : Word) {cap} (h : q.length ≤ cap) :
    sat q = true ↔ ∃ v : Fin cap → Bool, test q v = true := by
  rw [sat,decide_eq_true_eq]; constructor
  · rintro ⟨v,hv⟩; refine ⟨fun i => atBit v i.val,?_⟩; unfold test
    convert hv using 2; funext j
    by_cases hj : j < q.length
    · simp [hj,atBit,lt_of_lt_of_le hj h]
    · simp [hj,atBit]
  · rintro ⟨v,hv⟩; refine ⟨fun i => atBit v i.val,?_⟩; exact hv

/-- **Replay of a SAT-oracle computation without using the oracle.**
Fix a query-length cap, a next-query directory, a final decision function, the input, initial
history and round budget. Each round consumes a guessed answer and one assignment row: an
existential row must satisfy a claimed yes query; a universal row must not satisfy a claimed no
query. The next query sees this very answer. An oversized query stops before appending anything.
The counter charges one control test per attempted round and one scan per in-cap query bit.

Source: Arora–Barak, joint 8 January 2007 web draft, §5.5, Theorem 5.15 proof, pp. 98–99,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The capped history and scan count are
the implementation here. Directory and history manipulation costs are not included. -/
@[no_expose] def replay (cap : ℕ)
    (next : List Bool × List (List Bool × Bool) → List Bool)
    (final : List Bool × List (List Bool × Bool) → Bool) (x : List Bool) :
    (t : ℕ) → List (List Bool × Bool) → (Fin t → Bool) → (Fin t → Fin cap → Bool) →
      (Fin t → Fin cap → Bool) → Bool × ℕ
  | 0,h,_,_,_ => (final (x,h),0)
  | t+1,h,a,u,v => let q := next (x,h)
                   if q.length ≤ cap then
                     let b := a 0
                     let ok := if b then test q (u 0) else !(test q (v 0))
                     let r := replay cap next final x t (h++[(q,b)]) (a ∘ Fin.succ)
                       (u ∘ Fin.succ) (v ∘ Fin.succ)
                     (ok && r.1,1+q.length+r.2)
                   else (final (x,h),1)

private theorem transcriptsAux (cap : ℕ) (next : Next) (final : Out) (x : Word)
    (t : ℕ) (h : Hist) :
    evalOracle cap next final sat x t h = true ↔ ∃ a u, ∀ v,
      (replay cap next final x t h a u v).1 = true := by
  induction t generalizing h with
  | zero => simp [replay,evalOracle]
  | succ t ih =>
    let q := next (x,h)
    by_cases inCap : q.length ≤ cap
    · change evalOracle cap next final sat x (t+1) h = true ↔ _
      simp only [evalOracle,replay,show (next (x,h)).length ≤ cap from inCap,ite_true,
        Bool.and_eq_true]
      change evalOracle cap next final sat x t (h++[(q,sat q)]) = true ↔ _
      rw [ih]; constructor
      · rintro ⟨a,u,pass⟩; cases e : sat q with
        | true =>
          obtain ⟨first,hf⟩ := (yes_iff q inCap).mp e
          refine ⟨Fin.cons true a,Fin.cons first u,fun v => ?_⟩
          simpa [q,Fin.cons,Function.comp_def,e] using And.intro hf (pass (v ∘ Fin.succ))
        | false =>
          have no (v : Fin cap → Bool) : test q v = false := by
            cases ev : test q v with
            | false => rfl
            | true => exact Bool.noConfusion (e.symm.trans ((yes_iff q inCap).mpr ⟨v,ev⟩))
          refine ⟨Fin.cons false a,Fin.cons (fun _ => false) u,fun v => ?_⟩
          simpa [Fin.cons,Function.comp_def,e,no,q] using pass (v ∘ Fin.succ)
      · rintro ⟨a,u,pass⟩
        have agree : a 0 = sat q := by
          cases ea : a 0 with
          | false =>
            cases es : sat q with
            | false => rfl
            | true => obtain ⟨w,hw⟩ := (yes_iff q inCap).mp es
                      have bad := (pass (Fin.cons w (fun _ _ => false))).1
                      simp [q,ea,Fin.cons,hw] at bad
          | true =>
            have pos := (pass (fun _ _ => false)).1
            apply Eq.symm; apply (yes_iff q inCap).mpr; exact ⟨u 0,by simpa [ea,q] using pos⟩
        refine ⟨a ∘ Fin.succ,u ∘ Fin.succ,fun v => ?_⟩
        have hh := (pass (Fin.cons (fun _ => false) v)).2
        simpa [q,agree,Fin.cons,Function.comp_def] using hh
    · simp [evalOracle,replay,show ¬(next (x,h)).length ≤ cap from inCap]

/-- **Adaptive SAT answers are equivalent to two bounded Boolean quantifier blocks.**
On input $x$ and starting history $h$, run the specified query and final functions for at most
$t$ rounds with query cap $k$. Acceptance by the real oracle is equivalent to choosing $t$
answer bits and $tk$ positive witness bits that pass against all $tk$ negative challenge bits.
Every replay charges at most $t(k+1)$ control tests and scanned query bits. This does not charge
the separately supplied directories or the cost of encoding and copying the history.

Source: Arora–Barak, 8 January 2007 joint web draft, §5.5, Theorem 5.15 proof, pp. 98–99,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The displayed level-two transcript is
proved here for a concrete capped evaluator and serial CNF, not for all levels of the hierarchy. -/
theorem transcript_iff (k t : ℕ) (next : List Bool × List (List Bool × Bool) → List Bool)
    (final : List Bool × List (List Bool × Bool) → Bool) (x : List Bool)
    (h : List (List Bool × Bool)) :
    (evalOracle k next final sat x t h = true ↔ ∃ a u, ∀ v, (replay k next final x t h a u v).1)
    ∧ ∀ a u v, (replay k next final x t h a u v).2 ≤ t * (k + 1) := by
  refine ⟨transcriptsAux ..,?_⟩
  induction t generalizing h with
  | zero => simp [replay]
  | succ t ih =>
    intro a u v; by_cases le : (next (x,h)).length ≤ k <;> simp only [replay,le,↓reduceIte]
    · have tail := ih (h++[(next (x,h),a 0)]) (a ∘ Fin.succ) (u ∘ Fin.succ) (v ∘ Fin.succ)
      rw [Nat.succ_mul]; omega
    · rw [Nat.succ_mul]; omega

/-- **Oracle-machine language membership with the SAT calls removed.**
For a language $L$ decided by a nondeterministic polynomial-time machine with this SAT oracle,
keep its original polynomials $p,k$, query and output directories, and bounded nondeterministic
choice string. On each input $x$ acceptance is exactly the existential choice of that string,
$p(|x|)$ answers and one $k(|x|)$-bit row per answer, followed by universal challenge rows.
The matrix replays the adaptive computation on the encoded input and choice string.

Source: Arora–Barak, joint 8 January 2007 web draft, §5.5, proof of Theorem 5.15, pp. 98–99,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This specializes the two-block formula
to polynomial-time query directories; it does not identify an independently defined PH class. -/
theorem language_transcript {L} (hL : L ∈ NPWithOracle sat) :
    ∃ p k : Polynomial ℕ, ∃ next : List Bool × List (List Bool × Bool) → List Bool,
      ∃ final : List Bool × List (List Bool × Bool) → Bool,
      MetaMathlibExt.ComplexityTheory.IsPolyTime next ∧
      MetaMathlibExt.ComplexityTheory.IsPolyTime final ∧
      ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ ∃ a u, ∀ v,
        (replay (k.eval x.length) next final (MetaMathlibExt.BitstringEncoding.bitEncode (x,w))
          (p.eval x.length) [] a u v).1 = true := by
  obtain ⟨p,k,next,final,hn,hf,ok⟩ := hL
  refine ⟨p,k,next,final,hn,hf,fun x => ?_⟩; rw [ok]; simp_rw [(transcript_iff ..).1]

private def specializeClause {k} (u : Fin k → Bool) : CNFClause → Option CNFClause
  | [] => some []
  | (j,b)::c => if h : j < k then
                  if u ⟨j,h⟩ = b then none else specializeClause u c
                else (specializeClause u c).map ((j-k,b) :: ·)
private def valPair {k} (u : Fin k → Bool) (v : ℕ → Bool) (j : ℕ) :=
  if h : j < k then u ⟨j,h⟩ else v (j-k)
private theorem clause_restrict {k} (u : Fin k → Bool) (v : ℕ → Bool) (c : CNFClause) :
    c.Satisfies (valPair u v) ↔ ∀ r ∈ specializeClause u c, CNFClause.Satisfies v r := by
  induction c with
  | nil => simp [specializeClause]
  | cons p c ih =>
    rcases p with ⟨j,b⟩
    rw [CNFClause.satisfies_cons,ih]; simp only [CNFLiteral.Satisfies,specializeClause,valPair]
    by_cases h : j < k
    · simp only [h,↓reduceDIte]; split_ifs <;> simp_all
    · cases specializeClause u c <;> simp [h]; grind
private theorem restricted {k} (u : Fin k → Bool) (v : ℕ → Bool) (f : CNF) :
    CNF.Satisfies v (f.filterMap (specializeClause u)) ↔ f.Satisfies (valPair u v) := by
  change (∀ c ∈ _, CNFClause.Satisfies v c) ↔ ∀ c ∈ f, CNFClause.Satisfies _ c
  simp_rw [clause_restrict]; constructor
  · intro h c hc r hr; exact h _ (List.mem_filterMap.mpr ⟨c,hc,hr⟩)
  · intro h r hr; obtain ⟨c,hc,he⟩ := List.mem_filterMap.mp hr; exact h c hc r he
private theorem size_restrict {k} (u : Fin k → Bool) (c r : CNFClause)
    (eq : specializeClause u c = some r) : (clause r).length ≤ (clause c).length := by
  induction c generalizing r with
  | nil => simp [specializeClause] at eq; subst r; rfl
  | cons p c ih =>
    rcases p with ⟨j,b⟩; simp only [specializeClause] at eq
    have len (p : ℕ × Bool) (c : CNFClause) :
        (clause (p::c)).length = (clause c).length + p.1+3 := by
      simp [clause,lit]; omega
    rw [len]; split_ifs at eq with h ok
    · have := ih _ eq; omega
    · cases e : specializeClause u c with
      | none => simp [e] at eq
      | some c' =>
        simp only [e,Option.map_some,Option.some.injEq] at eq; subst r
        rw [len]; have := ih _ e; omega
private theorem word_restrict {k} (u : Fin k → Bool) (f : CNF) :
    (encode (f.filterMap (specializeClause u))).length ≤ (encode f).length := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    change _ ≤ (clause c ++ encode f).length; rw [List.length_append]
    cases he : specializeClause u c with
    | none => simp only [List.filterMap_cons,he]; omega
    | some r => simp only [List.filterMap_cons,he]; change (clause r ++ _).length ≤ _
                rw [List.length_append]; exact Nat.add_le_add (size_restrict _ _ _ he) ih

/-- **A single negative SAT answer checks the universal block of a negated CNF.**
Fix the number $k$ of leading existential variables in a CNF counterexample formula. Choose
those bits, remove clauses they satisfy and their false literals, and renumber the remaining
variables from zero. The resulting single query is no longer than the original code. Some choice
gets a negative SAT answer exactly when some initial assignment makes the original CNF false
for every assignment to the remaining variables.

Source: Arora–Barak, joint 8 January 2007 web draft, §5.5, proof of Theorem 5.15, pp. 98–99,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The converse direction here starts from
a CNF counterexample matrix; it does not assume or construct a general NP-completeness reduction. -/
theorem one_query (k : ℕ) (f : CNF) : ∃ query : (Fin k → Bool) → List Bool,
    (∀ u, (query u).length ≤ (encode f).length) ∧ ∀ u, sat (query u) = false ↔
      ∀ v : ℕ → Bool, ¬f.Satisfies (fun j => if h : j < k then u ⟨j,h⟩ else v (j-k)) := by
  refine ⟨fun u => encode (f.filterMap (specializeClause u)),fun u => word_restrict u f,fun u => ?_⟩
  rw [← Bool.not_eq_true,sat_encode]; push Not
  exact forall_congr' fun v => not_congr (restricted u v f)

end Cslib.Complexity.SatTranscript
