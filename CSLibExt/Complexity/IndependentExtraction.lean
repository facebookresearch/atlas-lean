/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith

/-! # Extracting an independent set with a threshold decision oracle

A query holds a fresh compact induced matrix, not the original matrix with deleted vertices
made isolated. The list associating row numbers with original labels stays with the caller.
-/
@[expose] public section
namespace Cslib.Complexity.IndependentExtraction
private abbrev W := List Bool
private def fits {A} (G : A → A → Bool) (v : List A) (k : ℕ) :=
  ∃ s : List A, s.Sublist v ∧ k ≤ s.length ∧ s.Pairwise (fun x y => G x y = false)
private theorem empty {A} (G : A → A → Bool) (v : List A) : fits G v 0 :=
  ⟨[],by simp,by simp,by simp⟩
private theorem upper {A} {G : A → A → Bool} {v k} (h : fits G v k) : k ≤ v.length := by
  obtain ⟨s,sub,le,_⟩ := h; exact le.trans sub.length_le
private def matrix {A} (G : A → A → Bool) (vs : List A) := vs.flatMap fun x => vs.map (G x)
private def frame (n k : ℕ) (body : W) :=
  List.replicate n true++false::(List.replicate k true++false::body)

/-- **Serialize an independent-set decision query.**
For $n$ vertices and threshold $k$, write two terminated unary fields, followed by all $n^2$
adjacency bits in row-major order. The labels on the wire are always $0,\ldots,n-1$. Only
queries on symmetric, loopless matrices need to be answered correctly by the search routine.

Source: Arora and Barak, joint 8 January 2007 draft, §1.1.2, Example 1.1, p. 13,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source defines the graph-and-threshold decision problem. Its binary query encoding is
specified here. -/
@[no_expose] def packet {n : ℕ} (G : Fin n → Fin n → Bool) (k : ℕ) : List Bool :=
  frame n k (matrix G (List.finRange n))

/-- **Contract of the threshold decision subroutine.**
On each valid encoded simple graph and every threshold, the answer is true just when there
is an independent sublist of at least that length in the list of vertex indices. Any vertex
subset can be listed in this order. No solution labels are returned; malformed packets are
never needed and the contract does not constrain the answer on them.

Source: Arora and Barak, joint 8 January 2007 draft, §1.1.2, Example 1.1, p. 13,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source asks whether the graph has an independent set meeting a threshold. This is the
contract used for the encoded oracle queries. -/
@[no_expose] def Decides (D : List Bool → Bool) : Prop := ∀ n (G : Fin n → Fin n → Bool) k,
  (∀ x y, G x y = G y x) → (∀ x, G x x = false) →
  (D (packet G k) = true ↔ fits G (List.finRange n) k)
private def request {A} (G : A → A → Bool) (v : List A) (k : ℕ) := frame v.length k (matrix G v)
private theorem mapFits {A B} (G : B → B → Bool) (f : A → B) (v : List A) (k : ℕ) :
    fits (fun x y => G (f x) (f y)) v k ↔ fits G (v.map f) k := by
  constructor
  · rintro ⟨s,sub,le,ok⟩; exact ⟨s.map f,sub.map f,by simpa using le,List.pairwise_map.mpr ok⟩
  · rintro ⟨s,sub,le,ok⟩; obtain ⟨r,rel,rfl⟩ := List.sublist_map_iff.mp sub
    exact ⟨r,rel,by simpa using le,List.pairwise_map.mp ok⟩
private theorem ask {A} (G : A → A → Bool) (sym : ∀ x y, G x y = G y x) (irr : ∀ x, G x x = false)
    {D} (dec : Decides D) (v : List A) (k : ℕ) : D (request G v k) = true ↔ fits G v k := by
  let E := fun (i j : Fin v.length) => G (v.get i) (v.get j)
  have code : packet E k = request G v k := by
    unfold packet request matrix; congr 1
    have mapped (l : List (Fin v.length)) : matrix G (l.map v.get) = matrix E l := by
      simp only [matrix,List.flatMap_map,List.map_map,Function.comp_def,E]
    simpa only [List.map_get_finRange,matrix] using (mapped (List.finRange v.length)).symm
  rw [←code,dec _ _ _ (fun i j => sym ..) (fun i => irr ..)]
  simpa only [List.map_get_finRange] using mapFits G v.get (List.finRange v.length) k
private theorem req_len {A} (G : A → A → Bool) (v : List A) (k : ℕ) :
    (request G v k).length = v.length^2+v.length+k+2 := by
  simp [request,frame,matrix,List.length_flatMap,pow_two]; omega
private def optimum {A} (G : A → A → Bool) (D : W → Bool) (v : List A) : ℕ → ℕ × List W
  | 0 => (0,[]) | t+1 => let q := request G v (t+1)
                          if D q then (t+1,[q]) else
                            let (k,qs) := optimum G D v t; (k,q::qs)
private theorem best {A} (G : A → A → Bool) {D} (ok : ∀ v k, D (request G v k) = true ↔ fits G v k)
    (v : List A) (t : ℕ) :
    let (k,qs) := optimum G D v t
    fits G v k ∧ k ≤ t ∧ (∀ m ≤ t, fits G v m → m ≤ k) ∧ qs.length ≤ t ∧
      ∀ q ∈ qs, q.length ≤ v.length^2+v.length+t+2 := by
  induction t with
  | zero => exact ⟨empty ..,le_rfl,fun _ le _ => le,le_rfl,by simp⟩
  | succ t ih =>
    by_cases h : D (request G v (t+1)) = true
    · simp only [optimum,h,ite_true]; exact ⟨(ok ..).mp h,le_rfl,fun _ le _ => le,by simp,
        fun q mem => by obtain rfl := List.mem_singleton.mp mem; rw [req_len]⟩
    · simp only [optimum,h,Bool.false_eq_true,ite_false]; obtain ⟨feas,cap,max',cnt,sizes⟩ := ih
      have upperK {m} (le : m ≤ t+1) (fm : fits G v m) : m ≤ t := by
        by_contra! high; obtain rfl : m = t+1 := by omega
        exact h ((ok ..).mpr fm)
      refine ⟨feas,by omega,fun m le fm => max' m (upperK le fm) fm,by simp; omega,?_⟩
      intro q mem; rcases List.mem_cons.mp mem with rfl | mem
      · rw [req_len]
      · exact (sizes _ mem).trans (by omega)
private def extract {A} (G : A → A → Bool) (D : W → Bool) : ℕ → List A → ℕ → List A × List W
  | 0,_,_ | _,[],_ | _,_,0 => ([],[])
  | fuel+1,x::v,k+1 => let q := request G v (k+1)
                       if D q then let (s,tr) := extract G D fuel v (k+1); (s,q::tr)
                       else let (s,tr) := extract G D fuel (v.filter (fun y => !G x y)) k
                            (x::s,q::tr)
private theorem forced {A} {G : A → A → Bool} {x v k} (p : fits G (x::v) (k + 1))
    (no : ¬fits G v (k+1)) : fits G (v.filter (fun y => !G x y)) k := by
  obtain ⟨s,sub,le,pair⟩ := p; rcases List.sublist_cons_iff.mp sub with old | ⟨r,rfl,subTail⟩
  · exact False.elim (no ⟨_,old,le,pair⟩)
  · obtain ⟨all,tail⟩ := List.pairwise_cons.mp pair
    have eq : r.filter (fun y => !G x y) = r :=
      List.filter_eq_self.mpr (fun y h => by simp [all y h])
    refine ⟨r,?_,by simpa using le,tail⟩
    have sf := subTail.filter (fun y => !G x y); rwa [eq] at sf
private theorem build {A} (G : A → A → Bool) {D} (ok : ∀ v k, D (request G v k) = true ↔ fits G v k)
    (f : ℕ) (v : List A) (k : ℕ) (cap : v.length ≤ f) (feas : fits G v k) :
    let (s,tr) := extract G D f v k
    s.Sublist v ∧ s.length = k ∧ s.Pairwise (fun x y => G x y = false) ∧ tr.length ≤ v.length ∧
      ∀ q ∈ tr, q.length ≤ v.length^2+v.length+k+2 := by
  induction f generalizing v k with
  | zero => have len := upper feas; obtain rfl : v = [] := List.length_eq_zero_iff.mp (by omega)
            have e : k = 0 := by simpa using len
            simp [e,extract]
  | succ f ih => cases v with
    | nil =>
      have z := upper feas; have ke : k = 0 := by simpa using z
      simp [extract,ke]
    | cons x v => cases k with
      | zero => simp [extract]
      | succ k => simp only [List.length_cons] at cap ⊢
                  by_cases h : D (request G v (k+1)) = true
                  · obtain ⟨sub,len,pair,cnt,size⟩ := ih v _ (by omega) ((ok ..).mp h)
                    simp only [extract,h,ite_true,List.length_cons]
                    refine ⟨sub.cons _,len,pair,by omega,?_⟩
                    intro q mem; rcases List.mem_cons.mp mem with rfl | mem
                    · rw [req_len]; nlinarith
                    · have := size _ mem; nlinarith
                  · let rest := v.filter (fun y => !G x y)
                    have small : rest.length ≤ v.length := List.length_filter_le ..
                    obtain ⟨sub,len,pair,cnt,size⟩ := ih rest k (by omega)
                      (forced feas (fun a => h ((ok ..).mpr a)))
                    have sub' : rest.Sublist v := List.filter_sublist
                    dsimp only [rest] at len cnt small
                    simp only [extract,h,Bool.false_eq_true,ite_false,List.length_cons]
                    refine ⟨(sub.trans sub').cons_cons _,by omega,?_,by omega,?_⟩
                    · apply List.pairwise_cons.mpr; refine ⟨?_,pair⟩; intro y hy
                      have val := (List.mem_filter.mp (sub.subset hy)).2; simpa using val
                    · intro q mem; rcases List.mem_cons.mp mem with rfl | mem
                      · rw [req_len]; nlinarith
                      · have sq := Nat.pow_le_pow_left small 2; have := size _ mem; nlinarith

/-- **Recover original vertex labels using only yes/no threshold answers.**
First find the largest feasible cardinality by descending through the positive thresholds. For
that target, ask whether deleting the next vertex still leaves a solution. If so discard it;
otherwise keep it and remove its neighbours. Every query serializes only the current induced
subgraph with compact local indices. The output includes the actual query transcript, in order.

Source: decision-to-search assertion in Arora–Barak, joint 8 January 2007 draft, §1.1.2,
Example 1.1, p. 13, <https://theory.cs.princeton.edu/complexity/book.pdf>. The deletion and
forced-inclusion procedure and query format are specified here. -/
@[no_expose] def recover {n : ℕ} (G : Fin n → Fin n → Bool) (D : List Bool → Bool) :
    List (Fin n) × List (List Bool) :=
  let v := List.finRange n; let (k,pre) := optimum G D v n; let (s,tr) := extract G D n v k
  (s,pre++tr)

/-- **All returned labels are compatible and their number is maximum.**
Assume the input adjacency bits are symmetric and have a zero diagonal, and the subroutine
correctly decides threshold independent set on encoded simple graphs. The returned original
vertices are distinct and have no mutual edge. Every independent subset of vertices has
cardinality at most the output length, even if other maximum solutions tie. The routine makes
at most $2n$ adaptive Boolean queries and each actual query uses at most $n^2+2n+2$ bits.
This is an oracle construction, not an unconditional polynomial-time independent-set solver.

Source: Arora–Barak, joint 8 January 2007 draft, §1.1.2, Example 1.1, p. 13,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The explicit bounds are proved here. -/
theorem maximum {n : ℕ} (G : Fin n → Fin n → Bool) (D : List Bool → Bool)
    (sym : ∀ i j, G i j = G j i) (irr : ∀ i, G i i = false) (correct : Decides D) :
    let (s,tr) := recover G D
    s.Nodup ∧ s.Pairwise (fun i j => G i j = false) ∧
      (∀ X : Finset (Fin n), (∀ i ∈ X, ∀ j ∈ X, i ≠ j → G i j = false) → X.card ≤ s.length) ∧
      tr.length ≤ 2*n ∧ ∀ q ∈ tr, q.length ≤ n^2+2*n+2 := by
  let v := List.finRange n; have good := ask G sym irr correct
  obtain ⟨feas,cap,max',cnt,sizes⟩ := best G good v n
  obtain ⟨sub,len,pair,num,req⟩ := build G good n v _ (by simp [v]) feas
  change _ ∧ _ ∧ _ ∧ _ ∧ _; refine ⟨sub.nodup (List.nodup_finRange _),pair,?_,?_,?_⟩
  · intro X hx; change X.card ≤ (extract G D n v (optimum G D v n).1).1.length; rw [len]
    let r := v.filter (fun i => i ∈ X)
    have nd : r.Nodup := (List.nodup_finRange n).filter _
    have set : r.toFinset = X := by ext i; simp [r,v]
    have card : X.card = r.length := by rw [←set,List.toFinset_card_of_nodup nd]
    apply max' _ (by simpa using X.card_le_univ)
    refine ⟨r,List.filter_sublist,card.le,?_⟩
    exact nd.pairwise_of_forall_ne (fun i hi j hj ne =>
      hx i (of_decide_eq_true (List.mem_filter.mp hi).2) j
        (of_decide_eq_true (List.mem_filter.mp hj).2) ne)
  · rw [List.length_append]
    have lens : v.length = n := List.length_finRange
    change (optimum G D v n).2.length+(extract G D n v (optimum G D v n).1).2.length ≤ _
    omega
  · intro q mem; rcases List.mem_append.mp mem with a | a
    · have le := sizes q a; simp only [v,List.length_finRange] at le; omega
    · have le := req q a; simp only [v,List.length_finRange] at le cap; omega

end Cslib.Complexity.IndependentExtraction
