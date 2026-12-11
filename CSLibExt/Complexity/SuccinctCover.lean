/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Checking a bounded selection of succinct sets on all Boolean valuations

The universe consists of assignments, not a list of elements in the input. The existential
row selects catalog positions once and for all. The universal row challenges that same choice
with an assignment. Both rows can have exactly the length of the encoded instance.
-/
@[expose] public section
namespace Cslib.Complexity.SuccinctCover
private abbrev W := List Bool

/-- **A catalog of sets of Boolean valuations, represented by DNFs.**
A literal gives a variable number and the required bit. A term is a conjunction, a catalog
entry is a disjunction of terms, and the catalog retains duplicates in distinct positions.
Well-formed instances below allow at most three literals per term, including the empty term.

Source: Arora and Barak, 8 January 2007 joint draft, §5.2.2, Example 5.9, p. 95,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source uses 3-DNF formulas to specify sets of valuations. The nested-list representation
is defined here. -/
abbrev Catalog := List (List (List (ℕ × Bool)))
private def entry (a : ℕ → Bool) (d : List (List (ℕ × Bool))) : Bool :=
  d.any fun t => t.all fun l => a l.1 == l.2
private def wf (n : ℕ) (f : Catalog) : Prop :=
  ∀ d ∈ f, ∀ t ∈ d, t.length ≤ 3 ∧ ∀ l ∈ t, l.1 < n
private def good (n : ℕ) (f : Catalog) := f.all fun d => d.all fun t =>
  decide (t.length ≤ 3) && t.all fun l => decide (l.1 < n)
private theorem good_iff (n : ℕ) (f : Catalog) : good n f = true ↔ wf n f := by
  simp [good,wf,List.all_eq_true]

/-- **Solvability of a succinct cover instance.**
Require well-formed 3-DNFs on the first $n$ variables and a single set of at most $k$ distinct
catalog positions. Every assignment must satisfy some selected entry. Arbitrary total valuations
on natural-numbered variables are used: well-formed terms read only the first $n$ bits.

Source: Arora–Barak, joint 8 January 2007 draft, §5.2.2, Example 5.9, p. 95,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the membership side, not hardness. -/
@[no_expose] def Solvable (n k : ℕ) (f : Catalog) : Prop := wf n f ∧
  ∃ S : Finset (Fin f.length), S.card ≤ k ∧ ∀ a : ℕ → Bool, ∃ i ∈ S, entry a f[i] = true
private def unary (v : ℕ) (s : W) := List.replicate v true ++ false::s
private def natRead : W → Option (ℕ × W)
  | [] => none | false::s => some (0,s) | true::s => (natRead s).map fun (n,t) => (n+1,t)
private theorem nat_ok (v : ℕ) (s : W) : natRead (unary v s) = some (v,s) := by
  induction v with | zero => rfl | succ v ih => change (natRead (unary v s)).map _ = _; simp [ih]
private def put {A : Type} (field : A → W → W) : List A → W → W
  | [],s => false::s | a::r,s => true :: field a (put field r s)
private def takeList {A : Type} (field : W → Option (A × W)) : ℕ → W → Option (List A × W)
  | _,false::s => some ([],s)
  | k+1,true::s => do let (a,s) ← field s; let (r,t) ← takeList field k s; return (a::r,t)
  | _,_ => none
private theorem takes {A : Type} (p : A → W → W) (d : W → Option (A × W)) (ls : List A) (s : W)
    (k : ℕ) (l : ls.length ≤ k) (h : ∀ a ∈ ls, ∀ t, d (p a t) = some (a, t)) :
    takeList d k (put p ls s) = some (ls,s) := by
  induction ls generalizing k with
  | nil => cases k <;> rfl
  | cons a ls ih => cases k with
    | zero => simp at l
    | succ k =>
      simp [put,takeList,h a (by simp),ih k (by simpa using l) (fun a ha => h a (by simp [ha]))]
private def litPut (l : ℕ × Bool) (s : W) := l.2 :: unary l.1 s
private def litRead : W → Option ((ℕ × Bool) × W)
  | [] => none | b::s => (natRead s).map fun (j,r) => ((j,b),r)
private def litSize (l : ℕ × Bool) := l.1+2
private def total {A : Type} (cost : A → ℕ) (l : List A) := (l.map (fun a => cost a+1)).sum+1
private theorem put_size {A} (p : A → W → W) (c : A → ℕ)
    (h : ∀ a r, (p a r).length = c a + r.length)
    (l : List A) (s : W) : (put p l s).length = total c l+s.length := by
  induction l with
  | nil => simp [put,total]; omega
  | cons a l ih => simp [put,h,ih,total]; omega
private theorem total_bound {A} (c : A → ℕ) (l : List A) :
    l.length ≤ total c l ∧ ∀ a ∈ l, c a ≤ total c l := by
  induction l with
  | nil => simp [total]
  | cons a l ih => simp only [List.length_cons,List.mem_cons,forall_eq_or_imp];
                   simp only [total,List.map_cons,List.sum_cons] at *
                   exact ⟨by omega,by omega,fun b hb => by have := ih.2 b hb; omega⟩
private def mass := total (total (total litSize))

/-- **Serialize the succinct instance without listing its universe.**
Store the variable count and budget in unary, then three nested terminated lists for entries,
terms and literals. A literal has one sign bit and a unary variable address. The format is
polynomial in explicit dimensions and term data; no $2^n$-element truth table is serialized.

Source: Arora and Barak, 8 January 2007 joint draft, §5.2.2, Example 5.9, p. 95,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source gives the succinct catalog but no binary layout for it. The framing is defined
here. -/
@[no_expose] def packet (n k : ℕ) (f : Catalog) : List Bool :=
  unary n (unary k (put (put (put litPut)) f []))
private theorem packet_size (n k : ℕ) (f : Catalog) : (packet n k f).length = n+k+2+mass f := by
  have lit (a s) : (litPut a s).length = litSize a+s.length := by simp [litPut,litSize,unary]; omega
  simp only [packet,unary,List.length_append,List.length_replicate,List.length_cons,
    put_size _ _ (put_size _ _ (put_size _ _ lit)),List.length_nil]; dsimp only [mass]; omega
private def decode (x : W) : Option (ℕ × ℕ × Catalog) := do
  let (n,r) ← natRead x; let (k,s) ← natRead r
  let N := x.length; let (f,t) ← takeList (takeList (takeList litRead N) N) N s
  if t.isEmpty && packet n k f == x then some (n,k,f) else none
private theorem decoded (n k : ℕ) (f : Catalog) : decode (packet n k f) = some (n,k,f) := by
  let x := packet n k f; let N := x.length
  have cap : mass f ≤ N := by dsimp [N,x]; rw [packet_size]; omega
  have fs := total_bound (total (total litSize)) f
  have parse := takes (put (put litPut)) (takeList (takeList litRead N) N) f [] N (fs.1.trans cap)
    (fun d hd s => by
      have bd := (fs.2 _ hd).trans cap; have ds := total_bound (total litSize) d
      apply takes _ _ _ _ _ (ds.1.trans bd); intro t ht r
      have bt := (ds.2 _ ht).trans bd; apply takes _ _ _ _ _ ((total_bound _ _).1.trans bt)
      rintro ⟨j,b⟩ _ u; simp [litPut,litRead,nat_ok])
  change decode x = _; unfold decode; change (do
    let (v,r) ← natRead (unary n (unary k (put (put (put litPut)) f [])))
    let (h,s) ← natRead r; let (g,t) ← takeList (takeList (takeList litRead N) N) N s
    if t.isEmpty && packet v h g == x then some (v,h,g) else none) = _
  simp [nat_ok,parse,x]
private theorem decode_sound {x n k f} (h : decode x = some (n, k, f)) : packet n k f = x := by
  unfold decode at h; cases e : natRead x with
  | none => simp [e] at h
  | some z => obtain ⟨v,r⟩ := z; cases e' : natRead r with
    | none => simp [e,e'] at h
    | some p => obtain ⟨b,s⟩ := p
                cases et : takeList (takeList (takeList litRead x.length) x.length) x.length s with
                | none => simp [e,e',et] at h
                | some u =>
                  obtain ⟨g,t⟩ := u
                  obtain ⟨⟨_,q⟩,rfl,rfl,rfl⟩ : (t = [] ∧ packet v b g = x) ∧
                      v = n ∧ b = k ∧ g = f := by simpa [e,e',et] using h
                  exact q
private def mask (m : ℕ) (u : W) := (List.finRange m).filter fun i => u[i.val]?.getD false
private def bits (v : W) (i : ℕ) := v[i]?.getD false
private def checked (n k : ℕ) (f : Catalog) (u v : W) :=
  let selected := mask f.length u
  good n f && decide (selected.length ≤ k) && selected.any fun i => entry (bits v) f[i]
private def pad (s : W) (N : ℕ) := s ++ List.replicate (N-s.length) false
private theorem in_pad {s : W} {i : ℕ} (h : i < s.length) (N : ℕ) : (pad s N)[i]? = s[i]? := by
  simp [pad,List.getElem?_append_left h]
private theorem pad_len {s : W} {N : ℕ} (h : s.length ≤ N) : (pad s N).length = N := by
  simp [pad]; omega
private theorem entry_congr {n : ℕ} {d : List (List (ℕ × Bool))} (h : ∀ t ∈ d, ∀ l ∈ t, l.1 < n)
    {a b : ℕ → Bool} (eq : ∀ i < n, a i = b i) : entry a d = entry b d := by
  apply Bool.eq_iff_iff.mpr; simp only [entry,List.any_eq_true,List.all_eq_true,beq_iff_eq]
  exact exists_congr fun t => and_congr_right fun ht => forall_congr' fun l =>
    forall_congr' fun hl => by rw [eq _ (h t ht l hl)]
private theorem instance_spec (n k : ℕ) (f : Catalog) (N : ℕ) (capN : n ≤ N) (capM : f.length ≤ N) :
    Solvable n k f ↔ ∃ u : W, u.length = N ∧ ∀ v : W, v.length = N → checked n k f u v = true := by
  have spec (u v : W) : checked n k f u v = true ↔ wf n f ∧ (mask f.length u).length ≤ k ∧
      ∃ i ∈ mask f.length u, entry (bits v) f[i] = true := by
    simp [checked,good_iff,List.any_eq_true,and_assoc]
  have mem (u : W) (i : Fin f.length) : i ∈ mask f.length u ↔ u[i.val]?.getD false = true := by
    simp [mask]
  constructor
  · rintro ⟨well,S,budget,cover⟩
    let s := List.ofFn fun i : Fin f.length => decide (i ∈ S)
    let u := pad s N
    have incl (i : Fin f.length) : i ∈ mask f.length u ↔ i ∈ S := by
      rw [mem]; dsimp only [u]; rw [in_pad (by simp [s] : i.val < s.length)]
      simp [s]
    have nd := (List.nodup_finRange f.length).filter (fun i => u[i.val]?.getD false)
    have card : (mask f.length u).length = S.card := by
      have eq : (mask f.length u).toFinset = S := Finset.ext fun i => by
        simpa only [List.mem_toFinset] using incl i
      rw [←eq]; exact (List.toFinset_card_of_nodup nd).symm
    refine ⟨u,pad_len (by simpa [s] using capM),fun v _ => (spec u v).mpr ⟨well,card ▸ budget,?_⟩⟩
    obtain ⟨i,hi,ok⟩ := cover (bits v); exact ⟨i,(incl i).mpr hi,ok⟩
  · rintro ⟨u,_,wins⟩
    obtain ⟨well,budget,_⟩ := (spec u _).mp (wins (List.replicate N false) (by simp))
    refine ⟨well,(mask f.length u).toFinset,le_trans (List.toFinset_card_le _) budget,fun a => ?_⟩
    let row := List.ofFn fun i : Fin n => a i.val; let v := pad row N
    obtain ⟨i,hi,ok⟩ := ((spec u v).mp (wins v (pad_len (by simpa [row] using capN)))).2.2
    have eq (j : ℕ) (hj : j < n) : bits v j = a j := by
      dsimp only [bits,v]; rw [in_pad (by simpa [row] using hj : j < row.length)]; simp [row,hj]
    refine ⟨i,by simpa using hi,?_⟩
    have same := entry_congr (d := f[i]) (fun t ht => (well f[i] (List.getElem_mem ..) t ht).2) eq
    exact same.symm.trans ok

/-- **Two-row verifier of an encoded succinct cover.**
Parse the catalog and reject invalid variable numbers, over-wide terms, malformed framing and
excess selections. On a valid mask and a single challenge valuation, return true precisely
when a selected formula has a satisfied term. Short rows default to false on missing positions;
the characterization theorem uses exact common row length, so every challenge is representable.

Source: Arora and Barak, 8 January 2007 joint draft, §5.2.2, Example 5.9, p. 95,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source requires one selection covering every valuation. This is the verifier for one
selection and one valuation. -/
@[no_expose] def judge (x u v : List Bool) : Bool := match decode x with
  | none => false | some (n,k,f) => checked n k f u v

/-- **A single polynomially bounded mask covers all valuations exactly for yes instances.**
For every bitstring, including malformed ones, a valid solvable instance is encoded iff one
mask succeeds against every challenge with both rows of length exactly the input length. The
mask is chosen before the challenge. A different singleton for each assignment would not show
that a fixed subfamily covers the universe. Neither the input nor this predicate lists the
exponentially many assignments explicitly.

Source: Arora–Barak, joint 8 January 2007 draft, §5.2.2, Example 5.9 (succinct set cover),
p. 95, <https://theory.cs.princeton.edu/complexity/book.pdf>. Only the existential-universal
membership construction is addressed; no hardness reduction is used. -/
theorem two_rows (x : List Bool) :
    (∃ n k f, packet n k f = x ∧ Solvable n k f) ↔ ∃ u : List Bool, u.length = x.length ∧
      ∀ v : List Bool, v.length = x.length → judge x u v = true := by
  cases dec : decode x with
  | none =>
    constructor
    · rintro ⟨n,k,f,rfl,_⟩; simp [decoded] at dec
    · rintro ⟨u,_,ok⟩
      have := ok (List.replicate x.length false) (by simp); simp [judge,dec] at this
  | some z =>
    obtain ⟨n,k,f⟩ := z; obtain rfl := decode_sound dec
    have h := packet_size n k f; have m := (total_bound (total (total litSize)) f).1
    change f.length ≤ mass f at m
    rw [show (∃ v b g, packet v b g = packet n k f ∧ Solvable v b g) ↔ Solvable n k f by
      constructor
      · rintro ⟨v,b,g,e,ok⟩; have eq := congrArg decode e
        rw [decoded,decoded] at eq; cases eq; exact ok
      · exact fun ok => ⟨n,k,f,rfl,ok⟩]
    simpa [judge,decoded] using instance_spec n k f (packet n k f).length (by omega) (by omega)

-- A stream decoder returns the actual number of bit reads. A successful scan leaves exactly
-- the unread suffix; on failure the one extra read may have encountered the end of the word.
private abbrev Reader (A : Type) := W → Option (A × W) × ℕ
private def budget {A} (r : Reader A) : Prop := ∀ s,
  match (r s).1 with
  | none => (r s).2 ≤ s.length+1
  | some (_,t) => (r s).2+t.length ≤ s.length
private def countNat : Reader ℕ
  | [] => (none,1)
  | false::s => (some (0,s),1)
  | true::s => let z := countNat s; (z.1.map (fun (n,t) => (n+1,t)),z.2+1)
private theorem count_nat (s : W) : (countNat s).1 = natRead s := by
  induction s with | nil => rfl | cons b s ih => cases b <;> simp [countNat,natRead,ih]
private theorem nat_budget : budget countNat := by
  intro s; induction s with
  | nil => exact le_rfl
  | cons b s ih => cases b with
    | false => simp [countNat]; omega
    | true => cases h : (countNat s).1 with
      | none => simp only [h] at ih; simp [countNat,h]; omega
      | some z => obtain ⟨v,t⟩ := z; simp only [h] at ih; simp [countNat,h]; omega
private def countLit : Reader (ℕ × Bool)
  | [] => (none,1)
  | b::s => let z := countNat s; (z.1.map (fun (j,t) => ((j,b),t)),1+z.2)
private theorem lit_budget : budget countLit := by
  intro s; cases s with
  | nil => exact le_rfl
  | cons b s => have hh := nat_budget s; cases h : (countNat s).1 with
    | none => simp only [h] at hh; simp [countLit,h]; omega
    | some z => obtain ⟨v,t⟩ := z; simp only [h] at hh; simp [countLit,h]; omega
private def countList {A : Type} (read : Reader A) : ℕ → Reader (List A)
  | _,false::s => (some ([],s),1)
  | k+1,true::s => let (p,c) := read s
                    match p with
                    | none => (none,c+1)
                    | some (v,r) => let z := countList read k r
                                    (z.1.map (fun (l,t) => (v::l,t)),1+c+z.2)
  | _,_ => (none,1)
private theorem counted {A : Type} (r : Reader A) (k : ℕ) (s : W) :
    (countList r k s).1 = takeList (fun t => (r t).1) k s := by
  induction k generalizing s with
  | zero => cases s with | nil => rfl | cons b s => cases b <;> rfl
  | succ k ih => cases s with
    | nil => rfl
    | cons b s => cases b with
      | false => rfl
      | true => cases e : (r s).1 with
        | none => simp [countList,takeList,e]
        | some z =>
          obtain ⟨a,t⟩ := z
          simp only [countList,takeList,e,ih,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
          cases takeList (fun t => (r t).1) k t <;> rfl
private theorem list_budget {A : Type} (read : Reader A) (hb : budget read) (k : ℕ) :
    budget (countList read k) := by
  intro s; induction k generalizing s with
  | zero => cases s with | nil => exact le_rfl | cons b s => cases b <;> simp [countList]; omega
  | succ k ih => cases s with
    | nil => exact le_rfl
    | cons b s => cases b with
      | false => simp [countList]; omega
      | true => have a := hb s; cases e : (read s).1 with
        | none => simp only [e] at a; simp [countList,e]; omega
        | some z => obtain ⟨v,t⟩ := z; simp only [e] at a; have b := ih t
                    cases h : (countList read k t).1 with
                    | none => simp only [h] at b; simp [countList,e,h]; omega
                    | some p => obtain ⟨l,y⟩ := p; simp only [h] at b; simp [countList,e,h]; omega
private def parsed (x : W) : Option (ℕ × ℕ × Catalog) × ℕ :=
  let a := countNat x
  match a.1 with
  | none => (none,a.2)
  | some (n,r) => let b := countNat r
                  match b.1 with
                  | none => (none,a.2+b.2)
                  | some (k,t) =>
                    let N := x.length
                    let c := countList (countList (countList countLit N) N) N t
                    (c.1.bind (fun (f,y) => if y.isEmpty && packet n k f == x then
                        some (n,k,f) else none),
                     a.2+b.2+c.2)
private theorem parser_ok (x : W) : (parsed x).1 = decode x ∧ (parsed x).2 ≤ x.length+1 := by
  let N := x.length; let R := countList (countList (countList countLit N) N) N
  have readL (s : W) : (countLit s).1 = litRead s := by
    cases s <;> simp [countLit,litRead,count_nat]
  have dec (s : W) : (R s).1 = takeList (takeList (takeList litRead N) N) N s := by
    simp only [R,counted,readL]
  have limits := list_budget _ (list_budget _ (list_budget _ lit_budget N) N) N
  have a := nat_budget x
  cases ea : (countNat x).1 with
  | none => simp only [ea] at a; simpa [parsed,decode,←count_nat,ea] using a
  | some z => obtain ⟨n,r⟩ := z; have b := nat_budget r; simp only [ea] at a
              cases eb : (countNat r).1 with
              | none => simp only [eb] at b; simp [parsed,decode,←count_nat,ea,eb]; omega
              | some p =>
                obtain ⟨k,t⟩ := p; simp only [eb] at b; have c := limits t
                have cap : (R t).2 ≤ t.length+1 := by
                  dsimp only [R]; split at c <;> omega
                constructor
                · simp only [parsed,decode,←count_nat,ea,eb,Option.bind_eq_bind,Option.bind_some]
                  change ((R t).1.bind _) = _; rw [dec]
                · simp only [parsed,ea,eb]
                  change (countNat x).2+(countNat r).2+(R t).2 ≤ x.length+1; omega
private theorem plus {A} (c : A → ℕ) (a : A) (xs : List A) :
    total c (a::xs) = c a+1+total c xs := by
  simp only [total,List.map_cons,List.sum_cons]; omega
private theorem lift_cost {A B : Type} (g : A → B) (u : A → ℕ) (v : B → ℕ) (s : List A) (k : ℕ)
    (pos : 1 ≤ k) (h : ∀ a ∈ s, v (g a) ≤ k * u a) : total v (s.map g) ≤ k*total u s := by
  induction s with
  | nil => simpa [total] using pos
  | cons a s ih => rw [List.map_cons,plus,plus,Nat.mul_add,Nat.mul_add,Nat.mul_one]
                   have ha := h a (by simp); have hs := ih (fun x hx => h x (by simp [hx])); omega
-- A full scan charges j+4 per literal with address j, plus each term's length and two
-- terminator/arity operations. These charges are independent of the challenge bits.
private def termBill (t : List (ℕ × Bool)) := total litSize t + 2*t.length + 1
private def bill : Catalog → ℕ
  | [] => 1 | d::f => total termBill d + bill f + 3
private theorem catalog_charge (f : Catalog) : bill f ≤ 5*mass f := by
  have term (t : List (ℕ × Bool)) : termBill t ≤ 4 * total litSize t := by
    have h := (total_bound litSize t).1
    have hpos : 0 < total litSize t := Nat.zero_lt_succ _
    dsimp [termBill]; omega
  induction f with
  | nil => simp [bill,mass,total]
  | cons d f ih =>
    have hd := lift_cost id (total litSize) termBill d 4 (by decide) (fun t _ => term t)
    simp only [List.map_id] at hd
    change total termBill d + bill f + 3 ≤ 5 * total (total (total litSize)) (d::f)
    rw [plus]; change bill f ≤ 5 * total (total (total litSize)) f at ih; omega

/-- **Audit one challenge without materializing the assignment universe.**
Parse the two unary fields and the three nested lists using counted stream reads. On valid
framing, charge a complete traversal of every DNF, with sequential access to challenge bit $j$
charged $j+1$, even for unselected entries; allow for two full scans of the indexed catalog
and mask and canonical re-encoding. Return the same verdict as the two-block predicate.
This model counts stream operations and indexed word arithmetic, not Lean execution time.

Source: Arora and Barak, 8 January 2007 joint draft, §5.2.2, Example 5.9, p. 95,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source states the quantified criterion. The stream-read and word-operation charges are
defined here. -/
@[no_expose] def audit (x u v : List Bool) : Bool × ℕ :=
  let (z,c) := parsed x
  let setup := 6*(x.length+1)^2
  match z with | none => (false,c+setup)
               | some (n,k,f) => (checked n k f u v,c+setup+bill f+2*(f.length+1)^2)

/-- **Each verification branch has polynomial cost in the encoded instance size alone.**
For every input word and every pair of attempted rows (with no length promise), the audit
agrees with the verification predicate and costs at most $15(N+1)^2$ for $N$ input bits.
Successful decoding bounds both catalog length and the total of all unary literal addresses
by $N$. Extra row suffixes are never scanned: only positions addressed by the input are read.

Source: explicit resource bound for the membership construction in Arora–Barak, 8 January 2007
joint draft, §5.2.2, Example 5.9, p. 95, <https://theory.cs.princeton.edu/complexity/book.pdf>.
This is a two-quantifier verifier in the stated program model, not canonical TM class membership. -/
theorem audit_bound (x u v : List Bool) : (audit x u v).1 = judge x u v ∧
    (audit x u v).2 ≤ 15*(x.length+1)^2 := by
  have eq := parser_ok x; cases h : (parsed x).1 with
  | none =>
    simp [audit,judge,←eq.1,h]; nlinarith only [eq.2,Nat.zero_le (x.length^2),Nat.zero_le x.length]
  | some z => obtain ⟨n,k,f⟩ := z; have e := decode_sound (h ▸ eq.1.symm)
              have len := packet_size n k f
              have m := (total_bound (total (total litSize)) f).1
              change f.length ≤ mass f at m; have bd := catalog_charge f
              rw [e] at len
              have sq := Nat.pow_le_pow_left (show f.length+1 ≤ x.length+1 by omega) 2
              simp [audit,judge,←eq.1,h]
              nlinarith only [eq.2,bd,sq,show mass f ≤ x.length by omega,
                Nat.zero_le (x.length^2),Nat.zero_le x.length]

private def keys (f : Catalog) := f.flatten.flatten.map Prod.fst
private def renamed (ids : List ℕ) (d : List (List (ℕ × Bool))) :=
  d.map fun t => t.map fun l => (ids.idxOf l.1,l.2)
private theorem occurs {f : Catalog} {d t l} (hd : d ∈ f) (ht : t ∈ d) (hl : l ∈ t) :
    l.1 ∈ keys f := List.mem_map.mpr ⟨l,List.mem_flatten.mpr
      ⟨t,List.mem_flatten.mpr ⟨d,hd,ht⟩,hl⟩,rfl⟩
private theorem eval_rename (ids : List ℕ) (d : List (List (ℕ × Bool))) (v : ℕ → Bool) :
    entry v (renamed ids d) = entry (fun j => v (ids.idxOf j)) d := by
  simp [entry,renamed,Function.comp_def]
private theorem eval_back {f : Catalog} {d} (mem : d ∈ f) (v : ℕ → Bool) :
    entry (fun j => v ((keys f)[j]?.getD 0)) (renamed (keys f) d) = entry v d := by
  rw [eval_rename]; apply Bool.eq_iff_iff.mpr
  simp only [entry,List.any_eq_true,List.all_eq_true,beq_iff_eq]
  apply exists_congr; intro t; apply and_congr_right; intro ht
  apply forall_congr'; intro l; apply forall_congr'; intro hl
  rw [List.getElem?_idxOf (occurs mem ht hl)]; rfl
private theorem renamed_wf {n : ℕ} {f : Catalog} (ok : wf n f) :
    wf (keys f).length (f.map (renamed (keys f))) := by
  intro d hd t ht; obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hd; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  refine ⟨by simpa using (ok g hg s hs).1,?_⟩
  intro l hl; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
  exact List.idxOf_lt_length_iff.mpr (occurs hg hs ha)
private theorem indexed_map {A B : Type} (f : A → B) (ls : List A) {k : ℕ} {X : Type}
    (p : X → B → Prop) :
    (∃ S : Finset (Fin (ls.map f).length), S.card ≤ k ∧ ∀ x : X, ∃ i ∈ S, p x (ls.map f)[i]) ↔
    ∃ S : Finset (Fin ls.length), S.card ≤ k ∧ ∀ x : X, ∃ i ∈ S, p x (f ls[i]) := by
  classical
  let e : Fin (ls.map f).length ≃ Fin ls.length := finCongr (by simp)
  constructor
  · rintro ⟨S,le,h⟩; refine ⟨S.map e.toEmbedding,by simpa using le,fun x => ?_⟩
    obtain ⟨i,hi,val⟩ := h x
    exact ⟨e i,Finset.mem_map.mpr ⟨i,hi,rfl⟩,by simpa [e] using val⟩
  · rintro ⟨S,le,h⟩; refine ⟨S.map e.symm.toEmbedding,by simpa using le,fun x => ?_⟩
    obtain ⟨i,hi,val⟩ := h x
    exact ⟨e.symm i,Finset.mem_map.mpr ⟨i,hi,rfl⟩,by simpa [e] using val⟩

/-- **Remove unused universe coordinates before writing any unary address fields.**
For any catalog $f$ and budget $k$, renumber each variable by its first position in the list
of literal occurrences. Size the universe by the occurrence count and clamp the budget to the
catalog length. Duplicate occurrences can leave holes but equal names retain equal addresses.
Thus even an input naming one variable by a huge integer does not need a huge unary header.

Source: size-control convention for the membership construction in Arora–Barak, joint 8 January
2007 draft, §5.2.2, Example 5.9, p. 95, <https://theory.cs.princeton.edu/complexity/book.pdf>.
Variable renumbering and the packet representation are supplied here. -/
@[no_expose] def compact (k : ℕ) (f : Catalog) : List Bool :=
  packet (keys f).length (min k f.length) (f.map (renamed (keys f)))

/-- **Compact packets preserve all covers, independently of the original variable range.**
Suppose the supplied catalog really contains only terms of width at most three, with addresses
below the supplied $n$ (including the vacuous empty cases). For any budget $k$, the original
instance has a cover iff the compact packet passes the two-row test. Whether a selected family
covers every assignment is invariant under renumbering, not merely under testing a single
assignment. This theorem does not assume that $n$ or $k$ was originally in unary.

Source: Arora and Barak, 8 January 2007 joint draft, §5.2.2, Example 5.9, p. 95,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The variable renaming for this encoding and its cover-preservation proof are supplied here. -/
theorem compact_iff (n k : ℕ) (f : Catalog)
    (well : ∀ d ∈ f, ∀ t ∈ d, t.length ≤ 3 ∧ ∀ l ∈ t, l.1 < n) :
    Solvable n k f ↔ ∃ u : List Bool, u.length = (compact k f).length ∧ ∀ v : List Bool,
      v.length = (compact k f).length → judge (compact k f) u v = true := by
  let F := f.map (renamed (keys f)); let K := min k f.length; let N := (compact k f).length
  have le := packet_size (keys f).length K F; change N = _ at le
  have cap : F.length ≤ mass F := (total_bound ..).1
  have test := instance_spec (keys f).length K F N (by omega) (by omega)
  change Solvable n k f ↔ ∃ u, u.length = N ∧ ∀ v, v.length = N → judge (packet _ K F) u v = true
  simp only [judge,decoded]; rw [←test]
  unfold Solvable; have reduced := renamed_wf well
  change wf _ F at reduced
  simp only [show wf n f from well,reduced,true_and]
  rw [indexed_map (renamed (keys f)) f (k := K) (fun (a : ℕ → Bool) d => entry a d = true)]
  constructor
  · rintro ⟨S,le,cover⟩; refine ⟨S,le_min le (by simpa using Finset.card_le_univ S),fun a => ?_⟩
    obtain ⟨i,hi,hit⟩ := cover (fun j => a ((keys f).idxOf j))
    exact ⟨i,hi,by simpa only [eval_rename] using hit⟩
  · rintro ⟨S,le,cover⟩; refine ⟨S,le.trans (min_le_left ..),fun a => ?_⟩
    obtain ⟨i,hi,hit⟩ := cover (fun j => a ((keys f)[j]?.getD 0))
    exact ⟨i,hi,(eval_back (f := f) (d := f[i]) (List.getElem_mem ..) a).symm.trans hit⟩

/-- **Structural size of the succinct catalog without charging variable magnitudes.**
Count the three levels of terminated lists and one unit per literal field before charging for
its stored address. This depends only on the explicit catalog, term and literal counts, and
is linear in their sum. It can be used even for very sparse numerical variable names.

Source: Arora and Barak, 8 January 2007 joint draft, §5.2.2, Example 5.9, p. 95,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The structural token count used to bound the compact representation is defined here. -/
@[no_expose] def tokens (f : Catalog) := total (total (total (fun _ : ℕ × Bool => 1))) f
private theorem key_bound (f : Catalog) : (keys f).length ≤ tokens f := by
  let u := total (fun _ : ℕ × Bool => 1)
  have dnf (d : List (List (ℕ × Bool))) : d.flatten.length ≤ total u d := by
    induction d with
    | nil => simp [total]
    | cons a d ih =>
      rw [plus,List.flatten_cons,List.length_append]; have h : a.length ≤ u a := (total_bound ..).1
      omega
  induction f with
  | nil => simp [keys,tokens,total]
  | cons d f ih => change (keys (d::f)).length ≤ total (total u) (d::f)
                   change (keys f).length ≤ total (total u) f at ih
                   rw [plus]; simp only [keys,List.length_map,List.flatten_cons,
                     List.flatten_append,List.length_append]
                   simp only [keys,List.length_map] at ih; have := dnf d; omega

/-- **Compact encoding length is polynomial even for very large variable labels or budgets.**
For every catalog and budget, without any well-formedness assumption, the compact packet has
length at most $(L+4)^2$ where $L$ is its structural size. Every emitted address is bounded by
the number of literal occurrences. This bound is on the resulting encoding, not a bit-time
bound on computing a renaming; equivalence to the original problem uses the separate width
and variable-range hypotheses of the preceding theorem.

Source: Arora and Barak, 8 January 2007 joint draft, §5.2.2, Example 5.9, p. 95,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The compact encoding and its polynomial length bound are supplied here. -/
theorem compact_size (f : Catalog) (k : ℕ) : (compact k f).length ≤ (tokens f+4)^2 := by
  let ids := keys f; let K := ids.length+2
  have lit (l : ℕ × Bool) : litSize (ids.idxOf l.1,l.2) ≤ K*1 := by
    have := List.idxOf_le_length (l := ids) (a := l.1); dsimp [litSize,K]; omega
  have cap (d : List (List (ℕ × Bool))) : total (total litSize) (renamed ids d) ≤
      K*total (total (fun _ => 1)) d := by
    apply lift_cost _ _ _ d K (by dsimp [K]; omega); intro t _
    exact lift_cost _ _ _ t K (by dsimp [K]; omega) (fun l _ => lit l)
  have massCap : mass (f.map (renamed ids)) ≤ K*tokens f :=
    lift_cost _ _ _ f K (by dsimp [K]; omega) (fun d _ => cap d)
  have src : f.length ≤ tokens f := (total_bound ..).1
  have cnt : ids.length ≤ tokens f := key_bound f
  have mul := Nat.mul_le_mul_right (tokens f) (show K ≤ tokens f+2 by dsimp [K]; omega)
  change (packet ids.length (min k f.length) _).length ≤ _; rw [packet_size]
  nlinarith only [massCap,src,cnt,mul,Nat.min_le_right k f.length,Nat.zero_le (tokens f)]

end Cslib.Complexity.SuccinctCover
