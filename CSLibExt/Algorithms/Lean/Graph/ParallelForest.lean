/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Graph.Kruskal
public import Mathlib.Data.Nat.Log
import all CSLibExt.Algorithms.Lean.Graph.Kruskal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Parallel minimum spanning forest by independent connectivity tests

The semantics of a layer tabulate its cells from the previous immutable bank. One cell per
processor, concurrent reads, distinct writes. Word operations only address/index the banks or
compare endpoints/ordinals. Weights are arrays of bits, not unit-cost integers. Each new bank
records its actual number of cells in a chronological width ledger.

What the theorems certify is the shape of the schedule: the number of layers and the number of
cells in each. A layer's cell function is an arbitrary Lean function of the previous bank, so
the theorems do not bound the operations, reads or critical path inside a cell; the claim that
each cell uses a bounded number of Boolean, index-word and indexed-read operations rests on
inspection of the cell functions defined in this file, not on a proved certificate. The bounds
are in the dimensions $n$, $m$ and $2^b$; reading them as bounds in the encoded input length
requires $n$ to be polynomially bounded by that length and the weight bits to be explicitly
padded and addressable.
-/
@[expose] public section
namespace Cslib.Algorithms.Lean.ParallelForest
open Kruskal
private abbrev E := WeightedEdge
private def H (n : ℕ) := Nat.clog 2 n
private theorem room (n : ℕ) : n ≤ 2^(H n) := Nat.le_pow_clog (by decide) _
private theorem pad_le (n : ℕ) : 2^(H n) ≤ 2*(n+1) := by
  cases e : H n with
  | zero => simp; omega
  | succ k => by_cases h : 1 < n
              · have b := Nat.pow_pred_clog_lt_self 2 h; change 2^(H n).pred < n at b
                rw [e] at b; simp [Nat.pow_succ] at *; omega
              · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp [H] at e
private structure Bank (I A : Type) where
  get : I → A
  ledger : List ℕ
private def leaf {I A : Type} [Fintype I] (f : I → A) : Bank I A := ⟨f,[Fintype.card I]⟩
private def layer {I J A B : Type} [Fintype J] (b : Bank I A) (f : (I → A) → J → B) : Bank J B :=
  ⟨f b.get,b.ledger++[Fintype.card J]⟩
private def left {h : ℕ} (k : Fin (2 ^ h)) : Fin (2^(h+1)) := ⟨2*k,by rw [Nat.pow_succ]; omega⟩
private def right {h : ℕ} (k : Fin (2 ^ h)) : Fin (2^(h+1)) := ⟨2*k+1,by rw [Nat.pow_succ]; omega⟩
private def fold {I A : Type} [Fintype I] (op : A → A → A) :
    (h : ℕ) → Bank (I × Fin (2 ^ h)) A → Bank I A
  | 0,b => ⟨fun i => b.get (i,0),b.ledger⟩
  | h+1,b => fold op h (layer b fun g (i,k) => op (g (i,left k)) (g (i,right k)))
private def tree {A : Type} (op : A → A → A) (f : ℕ → A) : ℕ → ℕ → A
  | 0,i => f i | h+1,i => op (tree op f h (2*i)) (tree op f h (2*i+1))
private theorem pairs {A} (op : A → A → A) (f : ℕ → A) (h i : ℕ) :
    tree op (fun j => op (f (2*j)) (f (2*j+1))) h i = tree op f (h+1) i := by
  induction h generalizing i with | zero => rfl | succ h ih => simp [tree,ih]
private theorem fold_spec {I A : Type} [Fintype I] (op : A → A → A) (h : ℕ)
    (b : Bank (I × Fin (2 ^ h)) A) (f : I → ℕ → A) (eq : ∀ i j, b.get (i, j) = f i j) (i : I) :
    (fold op h b).get i = tree op (f i) h 0 := by
  induction h generalizing f with
  | zero => exact eq i 0
  | succ h ih => rw [fold,ih _ (fun a j => op (f a (2*j)) (f a (2*j+1))) (by
                   intro a k; simp [layer,left,right,eq]),pairs]
private def counts (p : ℕ) : ℕ → List ℕ
  | 0 => [] | h+1 => p*2^h :: counts p h
private theorem fold_cost {I A : Type} [Fintype I] (op : A → A → A) (h : ℕ)
    (b : Bank (I × Fin (2 ^ h)) A) :
    (fold op h b).ledger = b.ledger++counts (Fintype.card I) h := by
  induction h with | zero => simp [fold,counts] | succ h ih => simp [fold,ih,layer,counts]
private def first (a b : Ordering) := if a = .eq then b else a
private def word (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0,i => (f i).toNat
  | h+1,i => word f h (2*i)*2^(2^h)+word f h (2*i+1)
private theorem fits (f : ℕ → Bool) (h i : ℕ) : word f h i < 2^(2^h) := by
  induction h generalizing i with
  | zero => cases a : f i <;> simp [word,a]
  | succ h ih =>
    have a := ih (2*i); have b := ih (2*i+1)
    have mul := Nat.mul_le_mul_right (2^(2 ^ h)) (show word f h (2*i)+1 ≤ 2^(2^h) by omega)
    rw [Nat.pow_succ,show 2^h*2 = 2^h+2^h by omega,pow_add,word]; nlinarith only [mul,b]
private theorem comp (a b x y P : ℕ) (hx : x < P) (hy : y < P) :
    first (compare a b) (compare x y) = compare (a*P+x) (b*P+y) := by
  rcases lt_trichotomy a b with h | rfl | h
  · have hm := Nat.mul_le_mul_right P (show a+1 ≤ b by omega)
    have lt : a*P+x < b*P+y := by nlinarith only [hm,hx,Nat.zero_le y]
    simp [first,compare_lt_iff_lt.mpr h,compare_lt_iff_lt.mpr lt]
  · rcases lt_trichotomy x y with h | rfl | h
    · simp [first,compare_lt_iff_lt.mpr h,compare_lt_iff_lt.mpr (Nat.add_lt_add_left h _)]
    · simp [first]
    · simp [first,compare_gt_iff_gt.mpr h,compare_gt_iff_gt.mpr (Nat.add_lt_add_left h _)]
  · have hm := Nat.mul_le_mul_right P (show b+1 ≤ a by omega)
    have lt : b*P+y < a*P+x := by nlinarith only [hm,hy,Nat.zero_le x]
    simp [first,compare_gt_iff_gt.mpr h,compare_gt_iff_gt.mpr lt]
private theorem ordering (f g : ℕ → Bool) (h i : ℕ) :
    tree first (fun j => compare (f j).toNat (g j).toNat) h i =
      compare (word f h i) (word g h i) := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => simp only [tree,word,ih]; apply comp <;> apply fits
private theorem tree_any (f : ℕ → Bool) (h i : ℕ) : tree (· || ·) f h i = true ↔
    ∃ j, i*2^h ≤ j ∧ j < (i+1)*2^h ∧ f j = true := by
  induction h generalizing i with
  | zero => simp only [tree,pow_zero,Nat.mul_one]; constructor
            · exact fun p => ⟨i,le_rfl,by omega,p⟩
            · rintro ⟨j,le,lt,v⟩
              obtain rfl : j = i := by omega
              exact v
  | succ h ih => simp only [tree,Bool.or_eq_true,ih,Nat.pow_succ]
                 have mid : (2*i+1)*2^h = 2*(i*2^h)+2^h := by ring
                 have lo : 2*i*2^h = 2*(i*2^h) := by ring
                 have hi : (2*i+1+1)*2^h = 2*((i+1)*2^h) := by ring
                 rw [mid,lo,hi]; constructor
                 · rintro (⟨j,l,u,h⟩ | ⟨j,l,u,h⟩) <;> exact ⟨j,by nlinarith,by nlinarith,h⟩
                 · rintro ⟨j,l,u,hit⟩; by_cases e : j < 2*(i*2^h)+2^h
                   · exact Or.inl ⟨j,by nlinarith,e,hit⟩
                   · exact Or.inr ⟨j,by omega,by nlinarith,hit⟩
private theorem padded {n} (p : Fin n → Bool) :
    tree (· || ·) (fun j => if h : j < n then p ⟨j,h⟩ else false) (H n) 0 = true ↔
      ∃ i, p i = true := by
  rw [tree_any]; simp only [Nat.zero_mul,Nat.zero_add,Nat.one_mul,zero_le,true_and]
  constructor
  · rintro ⟨j,_,hit⟩; split at hit
    · exact ⟨_,hit⟩
    · contradiction
  · rintro ⟨i,hit⟩; exact ⟨i.val,i.isLt.trans_le (room _),by simpa using hit⟩

/-- **Bit-addressed weighted edge table for a parallel computation.**
An input table has $m$ records with endpoints among $n$ vertices. The third field reads the bits
of the weight in most-significant-first order. At width parameter $b$ read exactly $2^b$ bits:
leading zeroes pad shorter weights. Row position breaks ties. Random reads of fields and bits
are permitted; weights need not fit an index word. Loops and parallel records are allowed.

Source: Arora and Barak, joint 8 January 2007 draft, §6.5.1, Example 6.20, p. 109,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source states that minimum spanning trees can be computed in parallel. The unsorted edge
table and weight-bit format are specified here. -/
abbrev Table (n m : ℕ) := Fin m → Fin n × Fin n × (ℕ → Bool)
private def edge {n m} (X : Table n m) (b : ℕ) (i : Fin m) : E n :=
  ⟨i.val,(X i).1,(X i).2.1,word (X i).2.2 b 0⟩
private def allE {n m} (X : Table n m) (b : ℕ) := List.ofFn (edge X b)
private def before {n} (f e : E n) := decide (¬ KeyLE e.key f.key)
private def prior {n m} (X : Table n m) (b : ℕ) (i : Fin m) :=
  (allE X b).filter (before · (edge X b i))
private def matchEnds {n} (u v s t : Fin n) := (u == s && v == t) || (u == t && v == s)
private abbrev Row (n m : ℕ) := Fin m × Fin n × Fin n
private def keys {n m} (X : Table n m) (b : ℕ) : Bank (Fin m × Fin m) Ordering :=
  fold first b (leaf fun ((a,f),j) => compare ((X f).2.2 j).toNat ((X a).2.2 j).toNat)
private theorem keys_ok {n m} (X : Table n m) (b : ℕ) (a f : Fin m) :
    (keys X b).get (a,f) = compare (edge X b f).weight (edge X b a).weight := by
  exact (fold_spec _ _ _ (fun (a,f) j => compare ((X f).2.2 j).toNat ((X a).2.2 j).toNat)
    (fun _ _ => rfl) (a,f)).trans (ordering ..)
private def earlier (o : Ordering) (j i : ℕ) := o == .lt || (o == .eq && j < i)
private theorem earlier_ok {n} (f e : E n) :
    earlier (compare f.weight e.weight) f.ordinal e.ordinal = before f e := by
  apply Bool.eq_iff_iff.mpr
  simp only [earlier,before,KeyLE,WeightedEdge.key,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,compare_lt_iff_lt,compare_eq_iff_eq,decide_eq_true_eq]
  constructor
  · intro h; apply decide_eq_true; omega
  · intro h; have := of_decide_eq_true h; omega
private def seed {n m} (X : Table n m) (b : ℕ) : Bank (Row n m) Bool :=
  fold (· || ·) (H m) (layer (keys X b) fun K ((a,u,v),j) => if h : j.val < m then
    let f : Fin m := ⟨j,h⟩
    earlier (K (a,f)) f a && matchEnds u v (X f).1 (X f).2.1 else false)
private def initial {n m} (X : Table n m) (b : ℕ) :=
  layer (seed X b) fun K (a,u,v) => u == v || K (a,u,v)
private theorem initial_ok {n m} (X : Table n m) (b : ℕ) (a : Fin m) (u v : Fin n) :
    (initial X b).get (a,u,v) = true ↔ u = v ∨ (edgeListGraph (prior X b a)).Adj u v := by
  let f := fun (i : Fin m) => earlier ((keys X b).get (a,i)) i a && matchEnds u v (X i).1 (X i).2.1
  have h : (seed X b).get (a,u,v) = true ↔ ∃ i, f i = true := by
    rw [seed,fold_spec _ _ _ (fun (t : Row n m) j => if h : j < m then
      earlier ((keys X b).get (t.1,⟨j,h⟩)) j t.1 && matchEnds t.2.1 t.2.2 (X ⟨j,h⟩).1 (X ⟨j,h⟩).2.1
      else false) (fun _ _ => rfl)]; exact padded f
  change (u == v || (seed X b).get (a,u,v)) = true ↔ _
  rw [Bool.or_eq_true,beq_iff_eq,h]; by_cases same : u = v
  · simp [same]
  · simp only [same,false_or,edgeListGraph]
    simp only [prior,List.mem_filter,allE,List.mem_ofFn,matchEnds,Bool.and_eq_true,
      Bool.or_eq_true,beq_iff_eq,f,keys_ok]
    constructor
    · rintro ⟨i,le,ends⟩
      exact ⟨same,edge X b i,⟨⟨i,rfl⟩,(earlier_ok (edge X b i) (edge X b a)) ▸ le⟩,ends⟩
    · rintro ⟨_,e,⟨⟨i,rfl⟩,lo⟩,ends⟩
      exact ⟨i,(earlier_ok (edge X b i) (edge X b a)).symm ▸ lo,ends⟩
private def square {n m} (p : Bank (Row n m) Bool) : Bank (Row n m) Bool :=
  fold (· || ·) (H n) (layer p fun K ((a,u,v),j) => if h : j.val < n then
    K (a,u,⟨j,h⟩) && K (a,⟨j,h⟩,v) else false)
private def passes {n m} (X : Table n m) (b : ℕ) : ℕ → Bank (Row n m) Bool
  | 0 => initial X b | h+1 => square (passes X b h)
private theorem walk_ok {n m} (X : Table n m) (b t : ℕ) (a : Fin m) (u v : Fin n) :
    (passes X b t).get (a,u,v) = true ↔
      ∃ w : (edgeListGraph (prior X b a)).Walk u v, w.length ≤ 2^t := by
  induction t generalizing u v with
  | zero => rw [passes,initial_ok]; constructor
            · rintro (rfl | adj)
              · exact ⟨.nil,by simp⟩
              · exact ⟨adj.toWalk,by simp⟩
            · rintro ⟨w,le⟩; by_cases z : w.length = 0
              · exact Or.inl (SimpleGraph.Walk.length_eq_zero_iff.mp z).eq
              · exact Or.inr (w.adj_of_length_eq_one (by omega))
  | succ t ih =>
    rw [passes,square,fold_spec _ _ _ (fun (row : Row n m) j => if h : j < n then
      (passes X b t).get (row.1,row.2.1,⟨j,h⟩) && (passes X b t).get (row.1,⟨j,h⟩,row.2.2)
      else false) (fun _ _ => rfl),padded (fun k : Fin n =>
        (passes X b t).get (a,u,k) && (passes X b t).get (a,k,v))]
    simp only [Bool.and_eq_true,ih,Nat.pow_succ]; constructor
    · rintro ⟨k,⟨p,hp⟩,q,hq⟩; exact ⟨p.append q,by rw [SimpleGraph.Walk.length_append]; omega⟩
    · rintro ⟨p,le⟩; exact ⟨p.getVert (2^t),⟨p.take _,by simp⟩,p.drop _,by simp; omega⟩
private def finish {n m} (X : Table n m) (b : ℕ) : Bank (Fin m) Bool :=
  layer (passes X b (H n)) fun K i => !K (i,(X i).1,(X i).2.1)

/-- **Test all edge records at once, with no sequential sort or union-find stage.**
For each candidate compare every other record's weight by balanced binary comparisons, breaking
ties by original index. Build all adjacency tables below these thresholds in parallel. Repeated
Boolean squaring with a balanced OR over middle vertices decides endpoint connectivity. Select
the candidate exactly when those endpoints are still separate. Output is one bit per input row.

Source: parallel minimum spanning tree assertion in Arora–Barak, joint 8 January 2007 draft,
§6.5.1, Example 6.20, p. 109, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The threshold method, handling of ties and explicit schedule are supplied here. -/
@[no_expose] def select {n m} (X : Table n m) (b : ℕ) : Fin m → Bool := (finish X b).get
private theorem pick {n m} (X : Table n m) (b : ℕ) (i : Fin m) : select X b i = true ↔
    ¬ Connected (prior X b i) (X i).1 (X i).2.1 := by
  rw [connected_iff_reachable_edgeListGraph]
  have eq : (passes X b (H n)).get (i,(X i).1,(X i).2.1) = true ↔ _ := walk_ok ..
  change (!_) = true ↔ _; rw [Bool.not_eq_true',←Bool.not_eq_true]
  constructor
  · intro no path; obtain ⟨w,hw⟩ := path.exists_isPath
    exact no (eq.mpr ⟨w,(by simpa using hw.length_lt : w.length < n).le.trans (room n)⟩)
  · rintro no yes; obtain ⟨w,_⟩ := eq.mp yes; exact no ⟨w⟩

private def raw {n m} (X : Table n m) (b : ℕ) (i : Fin m) : RawEdge :=
  ⟨(X i).1,(X i).2.1,word (X i).2.2 b 0⟩

/-- **Mathematical weighted multigraph represented by the input rows.**
Interpret each padded weight bit row as an unsigned integer, preserve its endpoints and use
the input row number as its ordinal. This is a specification for comparing the output mask
to a minimum forest; computing this list of huge integers is not a step of the parallel pass.

Source: Arora and Barak, joint 8 January 2007 draft, §6.5.1, Example 6.20, p. 109,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source mentions a parallel minimum spanning tree algorithm. Here the input table is
interpreted as a finite weighted multigraph. -/
@[no_expose] def graph {n m} (X : Table n m) (b : ℕ) : Graph n := ⟨List.ofFn (raw X b)⟩
private theorem valid_from {n m} (X : Table n m) (b o : ℕ) :
    validEdgesFrom n o (List.ofFn (raw X b)) =
    List.ofFn (fun i => {edge X b i with ordinal := o+i.val}) := by
  induction m generalizing o with
  | zero => simp [validEdgesFrom]
  | succ m ih =>
    have dec : decodeAt n o (raw X b 0) = some {edge X b 0 with ordinal := o} := by
      unfold decodeAt; split <;> rename_i hs
      · split <;> rename_i ht
        · rfl
        · exact False.elim (ht (X 0).2.1.isLt)
      · exact False.elim (hs (X 0).1.isLt)
    rw [List.ofFn_succ,List.ofFn_succ,validEdgesFrom,dec]
    apply congrArg (List.cons _)
    change validEdgesFrom n (o+1) (List.ofFn (raw (fun i : Fin m => X i.succ) b)) = _
    rw [ih]; apply congrArg List.ofFn; funext i
    simp [edge,Fin.val_succ,Nat.add_right_comm,Nat.add_assoc]
private theorem valid_eq {n m} (X : Table n m) (b : ℕ) : validEdges (graph X b) = allE X b := by
  change validEdgesFrom n 0 (List.ofFn (raw X b)) = List.ofFn (edge X b); rw [valid_from]
  apply congrArg List.ofFn; funext i; simp [edge]
private theorem strict {n m} (X : Table n m) (b : ℕ) :
    (orderedEdges (graph X b)).Pairwise fun f e => ¬ KeyLE e.key f.key := by
  have nonrep : (allE X b).Pairwise fun f e => f.ordinal ≠ e.ordinal := by
    apply List.pairwise_ofFn.mpr; intro i j h; exact Nat.ne_of_lt h
  have perm : (orderedEdges (graph X b)).Perm (allE X b) := by
    rw [←valid_eq]; exact List.mergeSort_perm _ _
  have distinct := (perm.pairwise_iff (fun h => Ne.symm h)).mpr nonrep
  have order := pairwise_sortEdges (validEdges (graph X b))
  exact (order.and distinct).imp (fun {f e} ⟨le,ne⟩ h => by
    simp only [KeyLE,WeightedEdge.key] at le h; omega)
private def chosen {n m} (X : Table n m) (b : ℕ) (e : E n) :=
  if h : e.ordinal < m then select X b ⟨e.ordinal,h⟩ else false
private theorem prefix_test {n m} (X : Table n m) (b : ℕ) (pre suf : List (E n)) (e : E n)
    (all : orderedEdges (graph X b) = pre ++ e :: suf) : chosen X b e = true ↔
    ¬ Connected pre e.source e.target := by
  have sorted := strict X b; rw [all,List.pairwise_append] at sorted
  have perm : (pre ++ e :: suf).Perm (allE X b) := by
    rw [←all,←valid_eq]; exact List.mergeSort_perm _ _
  have em : e ∈ allE X b := perm.mem_iff.mp (by simp)
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp em
  have same (f : E n) : f ∈ prior X b i ↔ f ∈ pre := by
    simp only [prior,List.mem_filter,before,decide_eq_true_eq,←perm.mem_iff,
      List.mem_append,List.mem_cons]
    constructor
    · rintro ⟨(h | rfl | h),lt⟩
      · exact h
      · exact False.elim (lt (Or.inr ⟨rfl,le_rfl⟩))
      · have back := (List.pairwise_cons.mp sorted.2.1).1 f h
        exact False.elim (back ((keyLE_total f.key (edge X b i).key).resolve_right lt))
    · intro h; exact ⟨Or.inl h,sorted.2.2 _ h _ (by simp)⟩
  have eg : edgeListGraph (prior X b i) = edgeListGraph pre := by
    ext u v; simp only [edgeListGraph,same]
  change (if h : i.val < m then select X b ⟨i.val,h⟩ else false) = true ↔ _
  rw [dite_eq_left i.isLt]
  simpa only [edge,connected_iff_reachable_edgeListGraph,eg] using pick X b i
private theorem scan_pick {n m} (X : Table n m) (b : ℕ) (rest pre : List (E n)) (s : State n)
    (eq : orderedEdges (graph X b) = pre ++ rest)
    (inv : ∀ u v, UnionFind.Equivalent s.forest u v ↔ Connected pre u v) :
    (scan s rest).chosenRev = (rest.filter (chosen X b)).reverse++s.chosenRev := by
  induction rest generalizing pre s with
  | nil => rfl
  | cons e rest ih =>
    have pick := prefix_test X b pre rest e eq
    have next (u v) : UnionFind.Equivalent (s.step e).forest u v ↔ Connected (pre++[e]) u v := by
      have equiv := connectedRev_equivalence pre.reverse
      simp only [Connected,List.reverse_append,List.reverse_singleton,List.cons_append,
        List.nil_append,ConnectedRev]
      by_cases cross : UnionFind.Equivalent s.forest e.source e.target
      · simp only [State.step,cross,ite_true]; rw [inv]; change _ ↔ _
        have inside := (inv _ _).mp cross
        constructor
        · exact Or.inl
        · rintro (h | ⟨a,b⟩ | ⟨a,b⟩)
          · exact h
          · exact equiv.trans (equiv.trans a inside) (equiv.symm b)
          · exact equiv.trans (equiv.trans a (equiv.symm inside)) (equiv.symm b)
      · simp only [State.step,cross,ite_false,UnionFind.equivalent_union_iff,inv,Connected]
    rw [scan,ih (pre++[e]) (s.step e) (by simpa [List.append_assoc] using eq) next]
    by_cases linked : UnionFind.Equivalent s.forest e.source e.target
    · have no : ¬chosen X b e = true := fun ok => pick.mp ok ((inv _ _).mp linked)
      simp [State.step,linked,List.filter_cons_of_neg no]
    · have yes := pick.mpr (fun h => linked ((inv _ _).mpr h))
      simp [State.step,linked,yes,List.append_assoc]
private theorem greedy_eq {n m} (X : Table n m) (b : ℕ) :
    kruskal (graph X b) = (orderedEdges (graph X b)).filter (chosen X b) := by
  have h := scan_pick X b (orderedEdges (graph X b)) [] ⟨initialForest n,[]⟩ rfl (by
    intro u v; simp [Connected,ConnectedRev,initialForest,UnionFind.Equivalent,UnionFind.find])
  simp [kruskal,h]

/-- **The selected input edges form a minimum-weight spanning forest.**
For every unsorted table and padded width, each output bit is true exactly for the edge of
that ordinal in the native minimum spanning forest. Reading these marked records in the
native key order gives a spanning forest of the represented multigraph, of total weight at
most that of every competing spanning forest. Equal weights, parallel edges and isolated
vertices require no special promises. A connected input therefore yields a minimum tree.
Sorting is used only to state and prove agreement, not by the mask-producing algorithm.

Source: parallel minimum spanning tree assertion of Arora–Barak, joint 8 January 2007 draft,
§6.5.1, Example 6.20, p. 109, <https://theory.cs.princeton.edu/complexity/book.pdf>.
Correctness uses the repository's Kruskal minimum-spanning-forest theorem. -/
theorem optimal {n m} (X : Table n m) (b : ℕ) :
    let G := graph X b
    let F := (orderedEdges G).filter (fun e =>
      if h : e.ordinal < m then select X b ⟨_,h⟩ else false)
    (∀ i : Fin m, select X b i = true ↔ ∃ e ∈ kruskal G, e.ordinal = i.val) ∧
    IsSpanningForest G F ∧ ∀ L, IsSpanningForest G L → totalWeight F ≤ totalWeight L := by
  let G := graph X b; change _ ∧ IsSpanningForest G ((orderedEdges G).filter (chosen X b)) ∧ _
  refine ⟨?_,?_,?_⟩
  · intro i; rw [greedy_eq]; constructor
    · intro yes; refine ⟨edge X b i,List.mem_filter.mpr ⟨?_,by simpa [chosen,edge] using yes⟩,rfl⟩
      apply (mem_sortEdges_iff _ _).mpr; rw [valid_eq]; exact List.mem_ofFn.mpr ⟨i,rfl⟩
    · rintro ⟨e,em,ord⟩; have sel := (List.mem_filter.mp em).2
      simpa [chosen,ord] using sel
  · rw [←greedy_eq]; exact kruskal_isSpanningForest G
  · intro L ok; change totalWeight ((orderedEdges G).filter (chosen X b)) ≤ _
    rw [←greedy_eq]; exact kruskal_minimal G L ok

private theorem count_len (r h : ℕ) : (counts r h).length = h := by
  induction h with | zero => rfl | succ h ih => simp [counts,ih]
private theorem count_le (r h : ℕ) : ∀ z ∈ counts r h, z ≤ r*2^h := by
  induction h with
  | zero => simp [counts]
  | succ h ih =>
    intro z hz
    have grow := Nat.mul_le_mul_left r (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ h))
    rcases List.mem_cons.mp hz with rfl | mem
    · exact grow
    · exact (ih z mem).trans grow
private def baseCost (n m b : ℕ) :=
  [m*m*2^b]++counts (m*m) b++[m*(n*n)*2^(H m)]++counts (m*(n*n)) (H m)++[m*(n*n)]
private def blockCost (n m : ℕ) := [m*(n*n)*2^(H n)]++counts (m*(n*n)) (H n)
private theorem init_cost {n m} (X : Table n m) (b : ℕ) :
    (initial X b).ledger = baseCost n m b := by
  simp only [initial,seed,keys,baseCost,layer,leaf,fold_cost,Fintype.card_prod,
    Fintype.card_fin,List.append_assoc]
private theorem step_cost {n m} (p : Bank (Row n m) Bool) :
    (square p).ledger = p.ledger++blockCost n m := by
  simp [square,blockCost,layer,fold_cost,List.append_assoc,Row]
private theorem pass_cost {n m} (X : Table n m) (b t : ℕ) : (passes X b t).ledger =
    baseCost n m b++(List.replicate t (blockCost n m)).flatten := by
  induction t with
  | zero => simp [passes,init_cost]
  | succ t ih => rw [passes,step_cost,ih,List.replicate_succ',List.flatten_append]; simp

/-- **Layer widths of the schedule computing the edge mask.**
The list records, in order, the number of cells in each layer of the schedule whose last bank
is `select`: the bit comparisons and their tree reductions, all threshold adjacency tests and
unions, the repeated Boolean squares and the final indexed reads. These are shape counts only:
the list does not record or bound the operations performed inside a cell.

Source: Arora and Barak, joint 8 January 2007 draft, §6.5.1, Example 6.20, p. 109,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source asserts fast parallel computation. The layer widths counted here describe this
particular schedule. -/
@[no_expose] def widths {n m} (X : Table n m) (b : ℕ) : List ℕ := (finish X b).ledger

/-- **Layer count and layer widths of the parallel mask schedule.**
For every table `X` of $m$ edges on $n$ vertices and every width parameter $b$, the width list
`widths X b` of the schedule computing `select X b` has exactly
$b+\lceil\log_2 m\rceil+4+\lceil\log_2 n\rceil(1+\lceil\log_2 n\rceil)$ entries
(with $\lceil\log_2 0\rceil = 0$), and every entry is at most $2(n+m+2^b+2)^4$. These are
proved shape counts of the schedule, in the dimensions $n$, $m$ and $2^b$; the theorem does not
bound the operations, reads or critical path inside a cell.

Source: Arora–Barak, joint 8 January 2007 draft, §6.5.1, Example 6.20, p. 109,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source states the existence of a
fast parallel algorithm, not these particular threshold circuits or layer counts. -/
theorem resources {n m} (X : Table n m) (b : ℕ) :
    (widths X b).length = b+Nat.clog 2 m+4+Nat.clog 2 n*(1+Nat.clog 2 n) ∧
    ∀ z ∈ widths X b, z ≤ 2*(n+m+2^b+2)^4 := by
  simp only [widths,finish,layer,Fintype.card_fin,pass_cost]
  constructor
  · simp [baseCost,blockCost,List.length_flatten,count_len,H,Nat.add_comm,Nat.add_left_comm,
      Nat.add_assoc]; omega
  · let U := n+m+2^b+2; let r := m*(n*n)
    have nonneg := Nat.zero_le (2^b)
    have N : n ≤ U := by dsimp [U]; omega
    have M : m ≤ U := by dsimp [U]; omega
    have W : 2^b ≤ U := by dsimp [U]; omega
    have P : 1 ≤ U := by dsimp [U]; omega
    have R : r ≤ U^3 := by
      simpa only [r,pow_succ,pow_zero,one_mul,Nat.mul_assoc] using
        Nat.mul_le_mul M (Nat.mul_le_mul N N)
    have maxR : r ≤ 2*U^4 := by have := Nat.pow_le_pow_right P (by decide : 3 ≤ 4); omega
    have head : m*m*2^b ≤ 2*U^4 := by
      have q := Nat.mul_le_mul (Nat.mul_le_mul M M) W
      have := Nat.pow_le_pow_right P (by decide : 3 ≤ 4)
      simp only [pow_succ,pow_zero,one_mul] at *; omega
    have pad (k : ℕ) (h : k+1 ≤ U) : r*2^(H k) ≤ 2*U^4 := by
      have bound := Nat.mul_le_mul R ((pad_le k).trans (Nat.mul_le_mul_left 2 h))
      calc _ ≤ U^3*(2*U) := bound
           _ = _ := by ring
    have pc := pad n (by dsimp [U]; omega); have pe := pad m (by dsimp [U]; omega)
    have small : m ≤ 2*U^4 := by
      have := Nat.pow_le_pow_right P (by decide : 1 ≤ 4); simp at this; omega
    intro z hz; change z ≤ 2*U^4
    simp only [List.mem_append,List.mem_singleton] at hz
    rcases hz with (base | cycle) | rfl
    · simp only [baseCost,List.mem_append,List.mem_singleton] at base
      rcases base with (((rfl | cmp) | rfl) | edgeFold) | rfl
      · exact head
      · exact (count_le _ _ z cmp).trans head
      · exact pe
      · exact (count_le _ _ z edgeFold).trans pe
      · exact maxR
    · obtain ⟨xs,hx,hz⟩ := List.mem_flatten.mp cycle
      obtain rfl : xs = blockCost n m := (List.mem_replicate.mp hx).2
      rcases List.mem_append.mp hz with singleton | reduce
      · obtain rfl : z = r*2^(H n) := List.mem_singleton.mp singleton; exact pc
      · exact (count_le _ _ z reduce).trans pc
    · exact small

end Cslib.Algorithms.Lean.ParallelForest
