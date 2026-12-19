/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # The first periodic clock of a unary acceptance stream -/

@[expose] public section
namespace LassoOnset
open Finset

/-- **A lasso observation reads a stem label until the chosen stem ends, then a cyclic label.**
The cycle is indexed by absolute clock modulo its positive length. Rotating the
stored labels accounts for any desired entry phase.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic runs and acceptance, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
deterministic runs and final-state bits. Defined here. -/
def observe (stem : Finset Nat) (h : Nat) {p : Nat} (g : Fin (p + 1) → Bool) (i : Nat) :=
  if i < h then decide (i ∈ stem) else g ⟨i%(p+1),Nat.mod_lt _ (by omega)⟩

/-- **The onset is one past the last mismatch with the backward extension of the cycle.**
It is zero if the stem agrees everywhere. The same observed stream can begin
repeating before its state run reaches the cycle.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic runs and acceptance, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
acceptance labels on states. Defined here. -/
def onset (stem : Finset Nat) (h : Nat) {p : Nat} (g : Fin (p + 1) → Bool) :=
  ((range h).filter (fun i => decide (i ∈ stem) ≠ g ⟨i%(p+1),Nat.mod_lt _ (by omega)⟩)).sup (·+1)

/-- **Every valid positive lag has the same least onset, with exact counts for all stem labels.**
Fix the cycle labels and vary the subset of the $h$ stem states that accept. A lag
works from a clock precisely when it preserves the cycle and the clock is at least
the observed onset. Exactly one stem starts repeating at zero. For each $k < h$ there
are $2^k$ stems whose first periodic clock is $k+1$, regardless of the cycle labels.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic runs and acceptance, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies unary state transitions. The label enumeration is local. Proved here. -/
theorem spectrum (h p : Nat) (g : Fin (p + 1) → Bool) :
    let tail := fun i => g ⟨i%(p+1),Nat.mod_lt _ (by omega)⟩
    let period := fun (f : Nat → Bool) m d => ∀ i≥m,f (i+d)=f i
    let all' := (range h).powerset
    (∀ S ∈ all',∀ m d,0 < d → (period (observe S h g) m d ↔ period tail 0 d ∧ onset S h g ≤ m)) ∧
      (all'.filter (fun S => onset S h g=0)).card=1 ∧
      ∀ k < h,(all'.filter (fun S => onset S h g=k+1)).card=2^k := by
  classical
  intro tail period all'
  let diff (S : Finset Nat) := (range h).filter (fun i => decide (i ∈ S)≠tail i)
  have occ (S) : onset S h g=(diff S).sup (·+1) := rfl
  have match' (S m) : onset S h g ≤ m ↔ ∀ i≥m,observe S h g i=tail i := by
    rw [occ,Finset.sup_le_iff]; simp only [diff,mem_filter,mem_range]; constructor
    · intro bound i le; by_cases hi : i < h
      · rw [observe,ite_eq_left hi]; by_contra ne; have := bound i ⟨hi,ne⟩; omega
      · simp [observe,hi,tail]
    · intro ok i ⟨lt,ne⟩; by_contra! bad; exact ne (by simpa [observe,lt] using ok i (by omega))
  have lap (i j) : tail (i+(p+1)*j)=tail i := by simp [tail,Nat.add_mul_mod_self_left]
  have iterate {f : Nat → Bool} {m d} (z : period f m d) (i) (im : m ≤ i) (t) : f (i+t*d)=f i := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.succ_mul,←Nat.add_assoc,z _ (by omega),ih]
  constructor
  · intro S _ m d pd; constructor
    · intro z
      have after (i) (ih : h ≤ i) : observe S h g i=tail i := by simp [observe,tail,ih.not_gt]
      have cyclic : period tail 0 d := by
        intro i _; let t := (p+1)*(h+m+1); have le : h+m ≤ t := by dsimp [t]; nlinarith
        have e := z (i+t) (by omega); rw [after _ (by omega),after _ (by omega)] at e
        simpa only [show i+t+d=i+d+t by omega,lap,t] using e
      refine ⟨cyclic,(match' S m).2 ?_⟩; intro i im
      have far : h ≤ i+h*d := by nlinarith
      rw [←iterate z i im h,after _ far,iterate cyclic i (by omega) h]
    · rintro ⟨cyc,bound⟩ i im; have ok := (match' S m).1 bound
      rw [ok _ (by omega),ok _ im,cyc _ (by omega)]
  have flip (S : Finset Nat) : diff (diff S)=S ∩ range h := by
    ext i; by_cases hi : i < h <;> by_cases si : i ∈ S <;> cases e : tail i <;> simp [diff,hi,si,e]
  have target (i : Nat) : (all'.filter (fun S => onset S h g=i)).card=
      (all'.filter (fun S => S.sup (·+1)=i)).card := by
    apply card_bij' (fun S _ => diff S) (fun T _ => diff T)
    · intro S sm; obtain ⟨a,b⟩ := mem_filter.mp sm
      exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),b⟩
    · intro T tm; obtain ⟨a,b⟩ := mem_filter.mp tm
      exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),by
        rw [occ,flip,inter_eq_left.mpr (mem_powerset.mp a),b]⟩
    all_goals intro S sm; rw [flip,inter_eq_left.mpr (mem_powerset.mp (mem_filter.mp sm).1)]
  constructor
  · rw [target]; have e : all'.filter (fun S => S.sup (·+1)=0)={∅} := by
                  ext S; simp [all']; grind
    rw [e,card_singleton]
  · intro k kh; rw [target]
    have e : all'.filter (fun S => S.sup (·+1)=k+1)=(range k).powerset.image (insert k) := by
      ext S; simp only [mem_filter,mem_powerset,mem_image,all']; constructor
      · rintro ⟨sub,v⟩
        have lim {i} (m : i ∈ S) : i ≤ k := by have l := le_sup (f:=(·+1)) m; omega
        have km : k ∈ S := by
          by_contra no
          have z : S.sup (·+1) ≤ k := Finset.sup_le (fun i im => by have := lim im; grind)
          omega
        refine ⟨S.erase k,?_,insert_erase km⟩; intro i im
        obtain ⟨ne,m⟩ := mem_erase.mp im; have := lim m; exact mem_range.mpr (by omega)
      · rintro ⟨T,sub,rfl⟩; constructor
        · exact insert_subset (mem_range.mpr kh) (sub.trans (range_mono kh.le))
        · apply le_antisymm (Finset.sup_le (by
            intro i m; rcases mem_insert.mp m with rfl|im <;> grind))
          exact le_sup (f:=(·+1)) (mem_insert_self ..)
    rw [e,card_image_of_injOn,card_powerset,card_range]; intro x xm y ym e
    have nx : k ∉ x := fun m => (lt_irrefl k) (mem_range.mp (mem_powerset.mp xm m))
    have ny : k ∉ y := fun m => (lt_irrefl k) (mem_range.mp (mem_powerset.mp ym m))
    simpa [nx,ny] using congrArg (·.erase k) e

/-- **Every stem labelling in the onset law is realized by a unary DFA with $h+p+1$ states.**
For a stem of $h$ states, a cycle of $p+1$ states, any cycle labels and any stem labelling,
some DFA over a one-letter alphabet, whose states are the numbers below $h+p+1$, accepts the
word of length $i$ exactly when the specified observation at time $i$ is true, including when
the cycle length is one or when the stem is empty.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic runs and acceptance, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
deterministic word evaluation. Proved here. -/
theorem realize (h p : Nat) (g : Fin (p + 1) → Bool) (S : Finset Nat) :
    ∃ M : DFA Unit (Fin (h+(p+1))),∀ i,List.replicate i () ∈ M.accepts ↔ observe S h g i=true := by
  let k := p+1
  let at' (i : Nat) : Nat := if i < h then i else h+(i-h)%k
  have lim (i) : at' i < h+k := by
    have z := Nat.mod_lt (i-h) (show 0 < k by dsimp [k]; omega); dsimp [at']; split_ifs <;> omega
  let state (i : Nat) : Fin (h+(p+1)) := ⟨at' i,lim i⟩
  have step (i) : at' (at' i+1)=at' (i+1) := by
    by_cases e : i < h
    · simp only [at',ite_eq_left e]
    · have ge : h ≤ i := by omega
      have le : ¬h+(i-h)%k+1 < h := by omega
      have later : ¬i+1 < h := by omega
      simp only [at',ite_eq_right e,ite_eq_right le,ite_eq_right later]
      rw [show h+(i-h)%k+1-h=(i-h)%k+1 by omega,show i+1-h=(i-h)+1 by omega]
      simp [Nat.add_mod]
  let M : DFA Unit (Fin (h+(p+1))) := ⟨fun q _ => state (q.val+1),state 0,
    {q | observe S h g q.val=true}⟩
  have st (i) : M.eval (List.replicate i ())=state i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [List.replicate_succ',DFA.eval_append_singleton,ih]; exact Fin.ext (step i)
  refine ⟨M,?_⟩; intro i; rw [DFA.mem_accepts,st]; change observe S h g (at' i)=true ↔ _
  by_cases e : i < h
  · simp only [at',ite_eq_left e]
  · have ge : h ≤ i := by omega
    have modEq : (h+(i-h)%k)%k=i%k := by rw [Nat.add_mod_mod,show h+(i-h)=i by omega]
    dsimp only [at']; rw [ite_eq_right e]; dsimp only [observe]
    rw [ite_eq_right e,ite_eq_right (by omega)]
    have e : (⟨(h+(i-h)%k)%k,Nat.mod_lt _ (show 0<k by omega)⟩ : Fin k)=
        ⟨i%k,Nat.mod_lt _ (show 0<k by omega)⟩ := Fin.ext modEq
    rw [e]

end LassoOnset
