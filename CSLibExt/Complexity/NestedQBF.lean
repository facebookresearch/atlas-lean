/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.TQBFDefs
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Linarith

/-! # Lowering nested Boolean quantification to a closed prenex three-literal matrix

Source scopes use de Bruijn indices, with zero naming the nearest binder. The first pass
allocates disjoint ranges for the two sides of a connective and pushes negation into leaves.
The second pass appends a single existential block for a topologically numbered gate program.
-/
@[expose] public section
namespace Cslib.Complexity.NestedQBF
open Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete
open MetaMathlibExt.BitstringEncoding
private abbrev Val := ℕ → Bool
private abbrev Pref := List (Bool × ℕ)
private def combine (both : Bool) (P R : Prop) := if both then P ∧ R else P ∨ R
private def sign (p : Bool) (P : Prop) := if p then ¬P else P

/-- **Scoped Boolean formulas with quantifiers anywhere in the parse tree.**
At scope $n$ an atom refers to one of $n$ variables; constants and negation are allowed. A
binary node is conjunction when its flag is true, disjunction otherwise. A binder is existential
when flagged true and universal otherwise, extending the scope by one; zero is its bound index.
Thus moving a binder cannot accidentally change which occurrence it originally bound.

Source: Arora and Barak, joint 8 January 2007 draft, §4.3, footnote 1 and Example 4.10, p. 80,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The draft permits nested quantifiers. The syntax here records scope in the types of the
variables. -/
inductive Formula : ℕ → Type where
  | atom {n} : Fin n → Formula n
  | const {n} : Bool → Formula n
  | neg {n} : Formula n → Formula n
  | bin {n} : Bool → Formula n → Formula n → Formula n
  | bind {n} : Bool → Formula (n+1) → Formula n

/-- **Truth under a valuation of the variables in scope.**
An existential node permits one of the two Boolean choices and a universal node requires both;
the selected bit shadows index zero while all outer variables shift up one position. Negation
applies to the whole subgame beneath it, not just to the matrix leaves.

Source: Arora and Barak, joint 8 January 2007 draft, §4.3, footnote 1 and Example 4.10, p. 80,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source uses the usual Boolean quantifier semantics. Here truth is evaluated under an
explicit valuation. -/
@[no_expose] def Holds {n} : Formula n → (Fin n → Bool) → Prop
  | .atom i,v => v i = true | .const b,_ => b = true | .neg f,v => ¬ Holds f v
  | .bin b f g,v => combine b (Holds f v) (Holds g v)
  | .bind b f,v => combine (!b) (Holds f (Fin.cases true v)) (Holds f (Fin.cases false v))

/-- **Number of constructor occurrences in the source formula.**
Count constants, variable leaves, connectives, negations and binder nodes once each. Indices
in a closed source are bounded by this size. It is the structural parameter for the compiler.

Source: Arora and Barak, joint 8 January 2007 draft, §4.3, footnote 1 and Example 4.10, p. 80,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source states polynomial-time normalization. This node count is the size convention for
the bounds proved here. -/
def nodes {n} : Formula n → ℕ
  | .atom _ | .const _ => 1 | .neg f | .bind _ f => nodes f+1 | .bin _ f g => nodes f+nodes g+1
private inductive T where | lit (j : ℕ) (b : Bool) | c (b : Bool) | op (b : Bool) (l r : T)
private def tv : T → Val → Prop
  | .lit j b,a => a j = b | .c b,_ => b = true | .op b l r,a => combine b (tv l a) (tv r a)
private def safe : T → ℕ → Prop
  | .lit j _,k => j < k | .c _,_ => True | .op _ l r,k => safe l k ∧ safe r k
private theorem safe_le {t : T} {k m} (s : safe t k) (h : k ≤ m) : safe t m := by
  induction t with | lit _ _ => exact lt_of_lt_of_le s h | c _ => trivial
                   | op _ _ _ x y => exact ⟨x s.1,y s.2⟩
private theorem tv_congr {a a' : Val} {k} (eq : ∀ i < k, a i = a' i) {t : T} (s : safe t k) :
    tv t a ↔ tv t a' := by
  induction t with
  | lit j b => simp [tv,eq j s]
  | c _ => rfl
  | op b l r x y => cases b <;> simp [tv,combine,x s.1,y s.2]
private def game : Pref → (Val → Prop) → Val → Prop
  | [],F,a => F a | (e,j)::qs,F,a => combine (!e) (game qs F (Function.update a j true))
      (game qs F (Function.update a j false))
private theorem game_congr (p : Pref) {F G : Val → Prop} (eq : ∀ a, F a ↔ G a) (a : Val) :
    game p F a ↔ game p G a := by
  induction p generalizing a with | nil => exact eq a | cons x p ih =>
    obtain ⟨e,j⟩ := x; cases e <;> simp [game,combine,ih]
private theorem game_append (p q : Pref) (F : Val → Prop) (a : Val) :
    game (p++q) F a ↔ game p (game q F) a := by
  induction p generalizing a with | nil => rfl | cons x p ih =>
    obtain ⟨e,j⟩ := x; cases e <;> simp [game,combine,ih]
private theorem pull (p : Pref) (k : ℕ) (low : ∀ e ∈ p, k ≤ e.2) (b : Bool) (F K : Val → Prop)
    (stable : ∀ a j, k ≤ j → ∀ v, K (Function.update a j v) ↔ K a) (a : Val) :
    game p (fun x => combine b (F x) (K x)) a ↔ combine b (game p F a) (K a) := by
  induction p generalizing a with
  | nil => rfl
  | cons e p ih =>
    obtain ⟨ex,j⟩ := e; have ge := low (ex,j) (by simp)
    have h := ih (fun z hz => low z (by simp [hz]))
    simp only [game,h,stable a j ge]
    cases ex <;> cases b <;> simp [combine] <;> tauto
private theorem op_comm (b : Bool) (x y : Prop) : combine b x y ↔ combine b y x := by
  cases b <;> simp [combine,and_comm,or_comm]
private theorem pull_left (p : Pref) (k : ℕ) (low : ∀ e ∈ p, k ≤ e.2) (b : Bool) (K F : Val → Prop)
    (stable : ∀ a j, k ≤ j → ∀ v, K (Function.update a j v) ↔ K a) (a : Val) :
    game p (fun x => combine b (K x) (F x)) a ↔ combine b (K a) (game p F a) :=
  (game_congr p (fun _ => op_comm ..) a).trans ((pull p k low b F K stable a).trans (op_comm ..))
private def binds {n} : Formula n → ℕ
  | .atom _ | .const _ => 0 | .neg f => binds f | .bind _ f => binds f+1
  | .bin _ f g => binds f+binds g
private def pren {n} : (f : Formula n) → (Fin n → ℕ) → ℕ → Bool → Pref × T
  | .atom i,ρ,_,p => ([],.lit (ρ i) (!p)) | .const b,_,_,p => ([],.c (b.xor p))
  | .neg f,ρ,k,p => pren f ρ k (!p)
  | .bind e f,ρ,k,p => let (ps,t) := pren f (Fin.cases k ρ) (k+1) p; ((e.xor p,k)::ps,t)
  | .bin b f g,ρ,k,p => let (ps,l) := pren f ρ k p; let (qs,r) := pren g ρ (k+binds f) p
                        (ps++qs,.op (b.xor p) l r)
private theorem ranges {n} (f : Formula n) (ρ : Fin n → ℕ) (k : ℕ) (p : Bool)
    (old : ∀ i, ρ i < k) :
    ((pren f ρ k p).1.map Prod.snd = List.range' k (binds f)) ∧
    safe (pren f ρ k p).2 (k+binds f) := by
  induction f generalizing k p with
  | atom i => exact ⟨rfl,by simpa [pren,safe,binds] using old i⟩
  | const b => exact ⟨rfl,trivial⟩
  | neg f ih => exact ih _ _ _ old
  | bind e f ih =>
    have h := ih (Fin.cases k ρ) (k+1) p (Fin.cases (by simp)
      (fun i => by simpa using Nat.lt_succ_of_lt (old i)))
    simp only [pren,List.map_cons,h.1,binds]; rw [List.range'_succ]; simp only [true_and]
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h.2
  | bin b f g l r =>
    have a := l ρ k p old; have c := r ρ (k+binds f) p (fun i => (old i).trans_le (by omega))
    simp only [pren,binds,List.map_append,a.1,c.1,List.range'_append_1,true_and,safe]
    exact ⟨safe_le a.2 (by omega),by simpa [Nat.add_assoc] using c.2⟩
private theorem prefix_low {n} (f : Formula n) (ρ : Fin n → ℕ) (k : ℕ) (p : Bool)
    (old : ∀ i, ρ i < k) :
    ∀ e ∈ (pren f ρ k p).1, k ≤ e.2 := by
  intro e mem; have h := List.mem_map_of_mem (f := Prod.snd) mem; rw [(ranges f ρ k p old).1] at h
  exact (List.mem_range'_1.mp h).1
private theorem sign_join (p b : Bool) (X Y : Prop) :
    combine (b.xor p) (sign p X) (sign p Y) ↔ sign p (combine b X Y) := by
  classical
  cases p <;> cases b <;> simp [combine,sign]; tauto
private theorem pren_truth {n} (f : Formula n) (ρ : Fin n → ℕ) (k : ℕ) (p : Bool)
    (old : ∀ i, ρ i < k) (a : Val) : game (pren f ρ k p).1 (tv (pren f ρ k p).2) a ↔
    sign p (Holds f (fun i => a (ρ i))) := by
  induction f generalizing k p a with
  | atom i => cases p <;> cases h : a (ρ i) <;> simp [pren,game,tv,Holds,sign,h]
  | const b => cases p <;> cases b <;> simp [pren,game,tv,Holds,sign]
  | neg f ih => cases p <;> simp [pren,Holds,ih _ _ _ old,sign]
  | @bind n e f ih =>
    let τ : Fin (n+1) → ℕ := Fin.cases k ρ
    have bound : ∀ j, τ j < k+1 := Fin.cases (by simp [τ]) (fun i => by
      simpa [τ] using Nat.lt_succ_of_lt (old i))
    have update (v : Bool) :
        (fun j => Function.update a k v (τ j)) = Fin.cases v (fun i => a (ρ i)) := by
      funext j; refine Fin.cases ?_ (fun i => ?_) j
      · simp [τ]
      · simp [τ,Function.update_of_ne (Nat.ne_of_lt (old i))]
    simp only [pren,game]; change combine (!(e.xor p))
      (game (pren f τ (k+1) p).1 (tv (pren f τ (k+1) p).2) (Function.update a k true))
      (game (pren f τ (k+1) p).1 (tv (pren f τ (k+1) p).2) (Function.update a k false)) ↔ _
    rw [ih τ _ p bound,ih τ _ p bound,update,update]; conv_rhs => rw [Holds]
    cases e <;> cases p <;> simp [combine,sign]; tauto
  | bin b f g ih jh =>
    let v := k+binds f; let l := pren f ρ k p; let r := pren g ρ v p; let op := b.xor p
    have bound : ∀ i, ρ i < v := fun i => (old i).trans_le (by dsimp [v]; omega)
    have left := (ranges f ρ k p old).2
    change game (l.1++r.1) (fun x => combine op (tv l.2 x) (tv r.2 x)) a ↔ _
    rw [game_append]; calc
      _ ↔ game l.1 (fun x => combine op (tv l.2 x) (sign p (Holds g (fun i => x (ρ i))))) a := by
        apply game_congr; intro x
        rw [pull_left r.1 v (prefix_low g ρ v p bound) op (tv l.2) (tv r.2) (fun a j le z =>
          tv_congr (fun h lt => Function.update_of_ne (by omega : h ≠ j) ..) left),jh ρ v p bound]
      _ ↔ combine op (game l.1 (tv l.2) a) (sign p (Holds g (fun i => a (ρ i)))) := by
        apply pull l.1 k (prefix_low f ρ k p old) op (tv l.2) _ _ a
        intro x j le z
        have same : (fun i => Function.update x j z (ρ i)) = (fun i => x (ρ i)) := by
          funext i; exact Function.update_of_ne (by have := old i; omega : ρ i ≠ j) ..
        rw [same]
      _ ↔ _ := by rw [ih ρ k p old]; exact sign_join p b _ _

private inductive Op where | lit (j : ℕ) (s : Bool) | c (v : Bool) | gate (andGate : Bool) (l r : ℕ)
private def readOp : Op → Val → Bool
  | .lit j s,a => a j == s | .c v,_ => v
  | .gate b l r,a => if b then a l && a r else a l || a r
private def below : Op → ℕ → Prop
  | .lit j _,k => j < k | .c _,_ => True | .gate _ l r,k => l < k ∧ r < k
private theorem read_eq {k : ℕ} {a u : Val} (eq : ∀ j < k, a j = u j) {o : Op} (ok : below o k) :
    readOp o a = readOp o u := by
  cases o with | lit j s => simp [readOp,eq j ok] | c v => rfl
               | gate b l r => simp [readOp,eq l ok.1,eq r ok.2]
private def clauses (g : ℕ) : Op → CNF
  | .c b => [[(g,b)]]
  | .lit j b => [[(g,false),(j,b)],[(g,true),(j,!b)]]
  | .gate true l r => [[(g,false),(l,true)],[(g,false),(r,true)],[(g,true),(l,false),(r,false)]]
  | .gate false l r => [[(g,true),(l,false)],[(g,true),(r,false)],[(g,false),(l,true),(r,true)]]
private theorem clause_ok (g : ℕ) (o : Op) (a : Val) :
    (clauses g o).Satisfies a ↔ a g = readOp o a := by
  cases o with
  | c b => simp [clauses,readOp]
  | lit j b => cases b <;> cases h : a j <;> cases e : a g <;>
    simp only [clauses,readOp,CNF.satisfies_cons,CNF.satisfies_nil,CNFClause.satisfies_cons,
      CNFClause.satisfies_nil,CNFLiteral.satisfies_def,h,e] <;> decide
  | gate b l r => cases b <;> cases e : a g <;> cases u : a l <;> cases v : a r <;>
    simp only [clauses,readOp,CNF.satisfies_cons,CNF.satisfies_nil,CNFClause.satisfies_cons,
      CNFClause.satisfies_nil,CNFLiteral.satisfies_def,e,u,v] <;> decide
private def rules : ℕ → List Op → CNF
  | _,[] => [] | k,o::xs => clauses k o ++ rules (k+1) xs
private def ordered : ℕ → List Op → Prop
  | _,[] => True | k,o::xs => below o k ∧ ordered (k+1) xs
private theorem ordered_append (k : ℕ) (x y : List Op) :
    ordered k (x++y) ↔ ordered k x ∧ ordered (k+x.length) y := by
  induction x generalizing k with | nil => simp [ordered] | cons o x ih =>
    simp only [List.cons_append,ordered,ih,List.length_cons]
    rw [show k+1+x.length = k+(x.length+1) by omega]; tauto
private theorem rules_append (k : ℕ) (x y : List Op) :
    rules k (x++y) = rules k x++rules (k+x.length) y := by
  induction x generalizing k with
  | nil => simp [rules]
  | cons o x ih => simp [rules,ih,List.append_assoc,Nat.add_comm,Nat.add_left_comm]
private theorem sat_app (x y : CNF) (a : Val) :
    (x++y).Satisfies a ↔ x.Satisfies a ∧ y.Satisfies a :=
  List.forall_mem_append
private def tally : T → ℕ | .lit .. | .c _ => 1 | .op _ x y => tally x+tally y+1
private theorem positive (t : T) : 0 < tally t := by cases t <;> simp [tally]
private def ops : T → ℕ → List Op
  | .lit j b,_ => [.lit j b] | .c v,_ => [.c v]
  | .op b x y,k => ops x k ++ ops y (k+tally x) ++ [.gate b (k+tally x-1) (k+tally x+tally y-1)]
private theorem number (t : T) (k : ℕ) : (ops t k).length = tally t := by
  induction t generalizing k with
  | lit j s | c s => rfl
  | op _ _ _ x y => simp [ops,tally,x,y,Nat.add_assoc]
private theorem ordered_ops (t : T) (k : ℕ) (s : safe t k) : ordered k (ops t k) := by
  induction t generalizing k with
  | lit j v => exact ⟨s,trivial⟩
  | c v => exact ⟨trivial,trivial⟩
  | op b l r x y => have h := x k s.1; have j := y (k+tally l) (safe_le s.2 (by omega))
                    have pl := positive l; have pr := positive r
                    simp only [ops,ordered_append,number,List.length_append,ordered,below,and_true]
                    exact ⟨⟨h,j⟩,by omega,by omega⟩
-- The following extension lemma builds witnesses for all gate variables, keeping every
-- external value fixed, including unconstrained bits outside the allocated interval.
private theorem extend (xs : List Op) (k : ℕ) (a : Val) (legal : ordered k xs) : ∃ u : Val,
    (∀ j, j < k ∨ k+xs.length ≤ j → u j = a j) ∧ (rules k xs).Satisfies u := by
  induction xs generalizing k a with
  | nil => exact ⟨a,fun _ _ => rfl,by simp [rules]⟩
  | cons o xs ih =>
    let a' := Function.update a k (readOp o a)
    obtain ⟨u,keep,ok⟩ := ih (k+1) a' legal.2
    have same (j) (lt : j < k) : u j = a j :=
      (keep j (Or.inl (by omega))).trans (Function.update_of_ne (by omega) ..)
    refine ⟨u,?_,(sat_app ..).mpr ⟨(clause_ok ..).mpr ?_,ok⟩⟩
    · intro j h; rcases h with lt | ge
      · exact same j lt
      · have l : k+1+xs.length ≤ j := by simp only [List.length_cons] at ge; omega
        exact (keep j (Or.inr l)).trans (Function.update_of_ne (by omega) ..)
    · rw [keep k (Or.inl (by omega)),read_eq same legal.1]; simp [a']
private theorem value (t : T) (k : ℕ) (a : Val) (ok : (rules k (ops t k)).Satisfies a) :
    a (k+tally t-1) = true ↔ tv t a := by
  induction t generalizing k with
  | c b => simpa [ops,rules,clauses,tv,tally] using
      congrArg (· = true) (show a k = b by simpa [rules,ops,clauses] using ok)
  | lit j s =>
    have h := ((clause_ok k (.lit j s) a).mp (by simpa [ops,rules] using ok))
    simp [tally,tv,h,readOp]
  | op b l r x y =>
    simp only [ops,rules_append,sat_app,number,List.length_append,rules,List.append_nil] at ok
    obtain ⟨⟨lo,hi⟩,out⟩ := ok
    have id := (clause_ok ..).mp out
    have root : k+tally (.op b l r)-1 = k+(tally l+tally r) := by simp only [tally]; omega
    rw [root,id]; cases b <;> simp only [readOp,tv,combine,ite_true,Bool.false_eq_true,ite_false,
      Bool.and_eq_true,Bool.or_eq_true,x _ lo,y _ hi]
private def witnesses (k l : ℕ) : Pref := (List.range' k l).map (fun i => (true,i))
private theorem witness_spec (k l : ℕ) (F : Val → Prop) (a : Val) : game (witnesses k l) F a ↔
    ∃ u, (∀ i, i < k ∨ k+l ≤ i → u i = a i) ∧ F u := by
  induction l generalizing k a with
  | zero =>
    simp only [witnesses,List.range'_zero,List.map_nil,game,Nat.add_zero]; constructor
    · intro h; exact ⟨a,fun _ _ => rfl,h⟩
    · rintro ⟨u,same,h⟩; obtain rfl : u = a := funext (fun i => same i (by omega)); exact h
  | succ l ih =>
    change game ((List.range' k (l+1)).map _) F a ↔ _
    rw [List.range'_succ,List.map_cons]
    change (game (witnesses (k+1) l) F (Function.update a k true) ∨
      game (witnesses (k+1) l) F (Function.update a k false)) ↔ _
    rw [ih,ih]; constructor
    · rintro (⟨u,h,v⟩ | ⟨u,h,v⟩) <;>
        refine ⟨u,fun i ne => (h i (by omega)).trans (Function.update_of_ne (by omega) ..),v⟩
    · rintro ⟨u,same,v⟩
      have ext : ∀ i, i < k+1 ∨ k+1+l ≤ i → u i = Function.update a k (u k) i := by
        intro i bound; by_cases e : i = k
        · simp [e]
        · rw [Function.update_of_ne e]; exact same _ (by omega)
      cases e : u k <;> rw [e] at ext
      · exact Or.inr ⟨u,ext,v⟩
      · exact Or.inl ⟨u,ext,v⟩
private def cnf (t : T) (k : ℕ) : CNF := [(k+tally t-1,true)] :: rules k (ops t k)
private theorem lower (t : T) (k : ℕ) (a : Val) (s : safe t k) :
    game (witnesses k (tally t)) (fun v => (cnf t k).Satisfies v) a ↔ tv t a := by
  rw [witness_spec]; constructor
  · rintro ⟨u,keep,sat⟩; have h : u (k+tally t-1) = true ∧ (rules k (ops t k)).Satisfies u := by
      simpa only [cnf,CNF.satisfies_cons,CNFClause.satisfies_cons,CNFClause.satisfies_nil,or_false,
        CNFLiteral.satisfies_def] using sat
    exact (tv_congr (fun i lt => keep i (Or.inl lt)) s).mp ((value t k u h.2).mp h.1)
  · intro yes; obtain ⟨u,keep,sat⟩ := extend (ops t k) k a (ordered_ops t k s)
    rw [number] at keep
    have hit := (value t k u sat).mpr ((tv_congr (fun i lt => keep i (Or.inl lt)) s).mpr yes)
    exact ⟨u,keep,(CNF.satisfies_cons ..).mpr ⟨by simpa using hit,sat⟩⟩
private def shape {n} (f : Formula n) := pren f (fun i => i.val) n false

/-- **Compile a closed nested formula to one quantifier prefix and a width-three CNF.**
Allocate the source binders in preorder, giving sibling subtrees disjoint name ranges and
dualizing binders encountered under negative polarity. Number the gates of the resulting
literal matrix in postorder and append their existential binders *after* every original
choice. Emit each gate's local clauses and a unit clause for the root. No truth-table expansion
or duplicated branch of a quantified subformula is needed.

Source: Arora–Barak, joint 8 January 2007 draft, §4.3, footnote 1 and Example 4.10, printed
p. 80, <https://theory.cs.princeton.edu/complexity/book.pdf>. The concrete compiler is supplied here. -/
@[no_expose] def compile (f : Formula 0) : List (Bool × ℕ) × CNF :=
  let (qs,t) := shape f; (qs++witnesses (binds f) (tally t),cnf t (binds f))
private theorem native (p : Pref) (φ : CNF) (a : Val) :
    EvalQBF p φ a ↔ game p (φ.Satisfies ·) a := by
  induction p generalizing a with
  | nil => rfl
  | cons h p ih => obtain ⟨e,i⟩ := h; cases e <;> simp [game,combine,EvalQBF,ih]
private theorem truth (f : Formula 0) (a : Val) :
    EvalQBF (compile f).1 (compile f).2 a ↔ Holds f Fin.elim0 := by
  have s := (ranges f (fun i => i.val) 0 false (fun i => i.elim0)).2
  rw [native]; change game ((shape f).1++_) _ _ ↔ _; rw [game_append]
  calc _ ↔ game (shape f).1 (tv (shape f).2) a :=
          game_congr _ (fun v => lower _ _ v (by simpa [shape] using s)) _
       _ ↔ _ := by
         have h := pren_truth f (fun i => i.val) 0 false (fun i => i.elim0) a
         have emp : (fun i : Fin 0 => a i.val) = Fin.elim0 := funext (fun i => i.elim0)
         simpa [shape,sign,emp] using h

private theorem slim {n} (f : Formula n) (ρ : Fin n → ℕ) (k : ℕ) (p : Bool) :
    binds f + tally (pren f ρ k p).2 ≤ nodes f := by
  induction f generalizing k p with
  | atom i | const v => exact le_rfl
  | neg f ih => have := ih ρ k (!p); simp only [binds,pren,nodes]; omega
  | bind e f ih => have := ih (Fin.cases k ρ) (k+1) p; simp only [binds,pren,nodes]; omega
  | bin b f g l r =>
    have x := l ρ k p; have y := r ρ (k+binds f) p; simp only [pren,binds,tally,nodes]; omega
private theorem local_size (k : ℕ) (o : Op) (ok : below o k) : (clauses k o).length ≤ 3 ∧
    ∀ c ∈ clauses k o, c.length ≤ 3 ∧ ∀ l ∈ c, l.1 ≤ k := by
  cases o with
  | c b => simp [clauses]; grind
  | lit j b => change j < k at ok; simp [clauses]; grind
  | gate b x y => change x < k ∧ y < k at ok; cases b <;> simp [clauses] <;> grind
private theorem rule_size (k : ℕ) (xs : List Op) (ok : ordered k xs) :
    (rules k xs).length ≤ 3*xs.length ∧
    ∀ c ∈ rules k xs, c.length ≤ 3 ∧ ∀ l ∈ c, l.1 < k+xs.length := by
  induction xs generalizing k with
  | nil => simp [rules]
  | cons o xs ih =>
    obtain ⟨len,locals⟩ := local_size k o ok.1; obtain ⟨cnt,rest⟩ := ih (k+1) ok.2
    simp only [rules,List.length_append,List.length_cons,List.mem_append]; refine ⟨by omega,?_⟩
    intro c hc; rcases hc with a | b
    · obtain ⟨le,h⟩ := locals c a; exact ⟨le,fun l hl => by have := h l hl; omega⟩
    · obtain ⟨le,h⟩ := rest c b; exact ⟨le,fun l hl => by have := h l hl; omega⟩
private theorem synopsis (f : Formula 0) :
    let ep := compile f
    ep.1.map Prod.snd = List.range ep.1.length ∧ ep.1.length ≤ nodes f ∧
      ep.2.length ≤ 3*nodes f+1 ∧ ∀ c ∈ ep.2, c.length ≤ 3 ∧ ∀ l ∈ c, l.1 < ep.1.length := by
  let x := shape f; let k := binds f; let t := x.2
  obtain ⟨names,good⟩ := ranges f (fun i => i.val) 0 false (fun i => i.elim0)
  change x.1.map Prod.snd = List.range' 0 k at names; change safe t (0+k) at good
  rw [Nat.zero_add] at good; have size := slim f (fun i => i.val) 0 false
  change k+tally t ≤ nodes f at size
  have qlen : x.1.length = k := by simpa using congrArg List.length names
  have len : (compile f).1.length = k+tally t := by
    change (x.1++witnesses k (tally t)).length = _; simp [witnesses,qlen]
  obtain ⟨cnt,all⟩ := rule_size k (ops t k) (ordered_ops t k good); rw [number] at cnt all
  change (compile f).1.map Prod.snd = _ ∧ _; rw [len]; constructor
  · change (x.1++witnesses k (tally t)).map Prod.snd = List.range _
    simp only [List.map_append,names,witnesses,List.map_map,Function.comp_def,List.range_eq_range']
    simpa using List.range'_append_1 (s := 0) (m := k) (n := tally t)
  · refine ⟨size,?_,?_⟩
    · change (rules k (ops t k)).length+1 ≤ _; omega
    · change ∀ c ∈ cnf t k, c.length ≤ 3 ∧ ∀ l ∈ c, l.1 < k+tally t
      intro c mem; rcases List.mem_cons.mp mem with rfl | rest
      · refine ⟨by simp,fun l hl => ?_⟩
        obtain rfl : l = (k+tally t-1,true) := List.mem_singleton.mp hl
        change k+tally t-1 < k+tally t; have := positive t; omega
      · exact all c rest

/-- **The resulting native three-literal QBF has exactly the source truth value.**
For every closed source tree the compiler binds each output variable exactly once, using a
contiguous range. Every clause has width at most three, every occurrence is in scope, there
are at most as many binders as source nodes and at most three times as many clauses plus one.
The native prefix evaluator agrees with source truth for every initial assignment. Encoding
the result with the repository's own binary encoder also gives a yes instance of its TQBF
language exactly for true inputs. No preservation of the original number of alternations is
asserted: final existential gate witnesses can depend on preceding universal choices.

Source: Arora–Barak, joint 8 January 2007 draft, §4.3, footnote 1 and Example 4.10, p. 80,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is a normal-form theorem, not a
hardness or completeness assertion. -/
theorem correct (f : Formula 0) :
    let ep := compile f
    ep.1.map Prod.snd = List.range ep.1.length ∧ ep.1.length ≤ nodes f ∧ ep.2.length ≤ 3*nodes f+1 ∧
      (∀ c ∈ ep.2, c.length ≤ 3 ∧ ∀ l ∈ c, l.1 < ep.1.length) ∧
      (∀ a, EvalQBF ep.1 ep.2 a ↔ Holds f Fin.elim0) ∧
      (tqbfDec (bitEncode ep) = true ↔ Holds f Fin.elim0) := by
  obtain ⟨names,length,sz,good⟩ := synopsis f
  refine ⟨names,length,sz,good,truth f,?_⟩
  simp only [tqbfDec,bitDecode_bitEncode,decide_eq_true_eq]; rw [names]
  exact ⟨fun h => (truth f _).mp h.2.2,fun h =>
    ⟨List.Perm.refl _,fun c hc => (good c hc).2,(truth f _).mpr h⟩⟩
private theorem list_bits {A : Type} [MetaMathlibExt.BitstringEncoding A] (xs : List A) (u : ℕ)
    (h : ∀ x ∈ xs, (bitEncode x).length ≤ u) : (bitEncode xs).length ≤ xs.length*(2*u+1) := by
  change (((xs.map bitEncode).map delimit).flatten).length ≤ _
  induction xs with
  | nil => simp
  | cons x xs ih => have le := h x (by simp); have tail := ih (fun y hy => h y (by simp [hy]))
                    simp only [List.map_cons,List.flatten_cons,List.length_append,length_delimit,
                      List.length_cons,Nat.succ_mul xs.length]; omega
private def ticks {n} : Formula n → ℕ
  | .atom i => i.val+1 | .const _ => 1 | .neg f => ticks f+2 | .bind _ f => ticks f+4
  | .bin _ l r => ticks l+ticks r+16*(nodes l+nodes r+2)
private theorem node_pos {n} (f : Formula n) : 0 < nodes f := by cases f <;> simp [nodes]
private theorem visits {n} (f : Formula n) : ticks f ≤ (n+1)*nodes f+40*(nodes f)^2 := by
  induction f with
  | atom i => simp [ticks,nodes]; omega
  | const _ => simp [ticks,nodes]
  | neg f ih => simp only [ticks,nodes]; nlinarith only [ih,Nat.zero_le (nodes f)]
  | bind e f ih => simp only [ticks,nodes]; nlinarith only [ih,Nat.zero_le (nodes f)]
  | bin b f g l r => simp only [ticks,nodes]
                     nlinarith only [l,r,Nat.zero_le (nodes f*nodes g),node_pos f,node_pos g]
private theorem bytes (f : Formula 0) : (bitEncode (compile f)).length ≤ 160*(nodes f+1)^2 := by
  let N := nodes f; let p := (compile f).1; let cs := (compile f).2
  obtain ⟨names,len,num,width⟩ := synopsis f
  change p.map Prod.snd = List.range p.length at names; change p.length ≤ N at len
  change cs.length ≤ 3*N+1 at num; change ∀ c ∈ cs, c.length ≤ 3 ∧ ∀ l ∈ c, l.1 < p.length at width
  have natlen {i : ℕ} (h : i ≤ N) : (bitEncode i).length ≤ N := by
    rw [MetaMathlibExt.BinaryNatEncoding.length_bitEncode,Nat.size_le]
    exact h.trans_lt Nat.lt_two_pow_self
  have lp := list_bits p (N+3) (by
    intro x hx; have mem := List.mem_map_of_mem (f := Prod.snd) hx; rw [names,List.mem_range] at mem
    change (delimit [x.1]++bitEncode x.2).length ≤ _; rw [List.length_append,length_delimit]
    have := natlen (mem.le.trans len); simp only [List.length_singleton]; omega)
  have lc := list_bits cs (3*(4*N+5)) (by
    intro c hc; obtain ⟨w,indices⟩ := width c hc
    have l := list_bits c (2*N+2) (by
      intro x hx; change (delimit (bitEncode x.1)++[x.2]).length ≤ _
      rw [List.length_append,length_delimit]
      have := natlen ((indices x hx).le.trans len); simp only [List.length_singleton]; omega)
    exact l.trans (by nlinarith only [Nat.mul_le_mul_right (2*(2*N+2)+1) w]))
  change (delimit (bitEncode p)++bitEncode cs).length ≤ _; rw [List.length_append,length_delimit]
  have a := Nat.mul_le_mul_right (2*(N+3)+1) len
  have b := Nat.mul_le_mul_right (2*(3*(4*N+5))+1) num
  change _ ≤ 160*(N+1)^2; nlinarith only [lp,lc,a,b,Nat.zero_le N,Nat.zero_le (N^2)]

/-- **Charged polynomial normalization cost, including the actual emitted binary packet.**
Charge one visit per enclosing binder traversed at an index lookup, constant control work at
leaves and unary nodes, and sixteen word operations per subtree node plus fixed overhead at
each binary join for name counts, auxiliary-code assembly and list copies. Finally charge one
unit per emitted binary bit. The underlying address words store indices bounded by source
size. This is a syntax-construction and serialization model, not Lean wall time or a uniform
multitape time theorem; evaluating the truth of the result is not part of construction.

Source: Arora and Barak, joint 8 January 2007 draft, §4.3, footnote 1 and Example 4.10, p. 80,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source states polynomial-time normalization. The syntax and packet-emission charges are
specified here. -/
@[no_expose] def charge (f : Formula 0) : ℕ := ticks f+(bitEncode (compile f)).length

/-- **Both construction charge and output bit length are bounded by a quadratic.**
For every closed source tree with $N$ nodes the binary target length is at most $160(N+1)^2$;
including the syntax-construction visits gives total charge at most $202(N+1)^2$. This bounds
compilation on well-scoped syntax, not parsing arbitrary strings or deciding quantified truth.

Source: Arora and Barak, joint 8 January 2007 draft, §4.3, footnote 1 and Example 4.10, p. 80,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source asserts a polynomial bound; the explicit quadratic estimates in this model are
proved here. -/
theorem cost_bound (f : Formula 0) : (bitEncode (compile f)).length ≤ 160*(nodes f+1)^2 ∧
    charge f ≤ 202*(nodes f+1)^2 := by
  refine ⟨bytes f,?_⟩; unfold charge
  nlinarith only [bytes f,visits f,Nat.zero_le (nodes f),Nat.zero_le ((nodes f)^2)]

end Cslib.Complexity.NestedQBF
