/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Deterministic threshold testing for finite NFA multiplicities -/

@[expose] public section
namespace RunThreshold
open Finset

/-- **An exact path-count vector adds predecessor multiplicities at each destination.**
One path along an allowed transition has one extension to that destination. The initial
vector can count multiple copies at a state, and need not arise from a unique start.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
NFA runs, pp. 1–3, and §4.5, subset construction, pp. 5–6,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the state transitions of an NFA. Defined here. -/
def push {A Q : Type*} [Fintype Q] (M : NFA A Q) [∀ p a, DecidablePred (· ∈ M.step p a)]
    (v : Q → Nat) (a : A) (q : Q) := ∑ p, if q ∈ M.step p a then v p else 0

/-- **Saturation at $k$ records a natural count in the finite interval from zero through $k$.**
Counts below the cap are unchanged; the top value means at least the cap.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
NFA runs, pp. 1–3, and §4.5, subset construction, pp. 5–6,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives the
finite-state setting. Defined here. -/
def sat (k n : Nat) : Fin (k+1) := ⟨min k n,by omega⟩

/-- **The capped deterministic machine tests a pooled terminal threshold.**
The selected endpoints need not be the original NFA's final set. Its threshold is tested
on the sum of capped entries; equivalence to exact path counts holds up to the chosen cap.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
NFA runs, pp. 1–3, and §4.5, subset construction, pp. 5–6,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes subset determinization. Defined here. -/
def machine {A Q : Type*} [Fintype Q] (M : NFA A Q) [∀ p a, DecidablePred (· ∈ M.step p a)]
    (v : Q → Nat) (T : Finset Q) (k h : Nat) : DFA A (Q → Fin (k+1)) where
  step u a q := sat k (push M (fun p => (u p).val) a q)
  start q := sat k (v q)
  accept := {u | h≤∑ q ∈ T,(u q).val}

/-- **Saturating the per-state counts preserves every pooled threshold up to the cap.**
For each word the deterministic state contains the exact path counts clipped at $k$. The
same final verdict results if an exact prefix is saturated before reading any remaining
suffix. With $q$ NFA states the full vector carrier has $(k+1)^q$ states; not every state
must be reachable. Zero thresholds, zero caps and empty endpoint sets are allowed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
NFA runs, pp. 1–3, and §4.5, subset construction, pp. 5–6,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives the
NFA computation model. Proved here. -/
theorem exact {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : NFA A Q)
    [∀ p a, DecidablePred (· ∈ M.step p a)]
    (v : Q → Nat) (T : Finset Q) (k h : Nat) (hk : h ≤ k) (w : List A) :
    let D := machine M v T k h
    D.eval w=(fun q => sat k (w.foldl (push M) v q)) ∧
    (w ∈ D.accepts ↔ h≤∑ q ∈ T,w.foldl (push M) v q) ∧
    (∀ s, D.evalFrom (D.eval w) s ∈ D.accept ↔ h≤∑ q ∈ T,(w++s).foldl (push M) v q) ∧
    Fintype.card (Q → Fin (k+1))=(k+1)^Fintype.card Q := by
  classical
  intro D
  have sumcap (S : Finset Q) (f : Q → Nat) : min k (∑ q ∈ S,min k (f q))=min k (∑ q ∈ S,f q) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert x S no ih => simp only [sum_insert no]; omega
  have step' (u : Q → Nat) (a : A) :
      D.step (fun q => sat k (u q)) a=(fun q => sat k (push M u a q)) := by
    funext q; apply Fin.ext; change min k (∑ p, if q ∈ M.step p a then min k (u p) else 0)=_
    have eq (p : Q) : (if q ∈ M.step p a then min k (u p) else 0)=
        min k (if q ∈ M.step p a then u p else 0) := by split <;> simp_all
    simp only [eq]; exact sumcap ..
  have run (s : List A) (u : Q → Nat) : D.evalFrom (fun q => sat k (u q)) s=
      fun q => sat k (s.foldl (push M) u q) := by
    induction s generalizing u with
    | nil => rfl
    | cons a s ih => rw [DFA.evalFrom_cons,step']; exact ih _
  have verdict (u : Q → Nat) : (fun q => sat k (u q)) ∈ D.accept ↔ h≤∑ q ∈ T,u q := by
    change h≤(∑ q ∈ T,min k (u q)) ↔ _; have := sumcap T u; omega
  refine ⟨run w v,?_,?_,by simp⟩
  · change D.evalFrom (fun q => sat k (v q)) w ∈ D.accept ↔ _; rw [run,verdict]
  · intro s; change D.evalFrom (D.evalFrom (fun q => sat k (v q)) w) s ∈ D.accept ↔ _
    rw [run,run,verdict,List.foldl_append]

/-- **The explicit run list extends each history by each allowed next state exactly once.**
Entries store their current endpoint and their earlier states in reverse order. Repeated
initial entries count with their multiplicity, just as multiple initial copies do in a vector.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
NFA runs, pp. 1–3, and §4.5, subset construction, pp. 5–6,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
specifies nondeterministic transitions. Defined here. -/
noncomputable def expand {A Q : Type*} [Fintype Q] (M : NFA A Q)
    [∀ p a, DecidablePred (· ∈ M.step p a)] (xs : List (Q × List Q)) (a : A) :=
  xs.flatMap (fun (p,s) => ((Finset.univ.filter (fun q => q ∈ M.step p a)).toList.map
    (fun q => (q,p::s))))

/-- **The exact vector counts the endpoints in the explicit run list for every input word.**
In particular, beginning with one entry per chosen initial state counts complete state
histories, rather than just distinct terminal states. No epsilon transitions are used.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
NFA runs, pp. 1–3, and §4.5, subset construction, pp. 5–6,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes NFA computation paths. Proved here. -/
theorem histories {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : NFA A Q)
    [∀ p a, DecidablePred (· ∈ M.step p a)] (xs : List (Q × List Q)) (w : List A) (q : Q) :
    ((w.foldl (expand M) xs).map Prod.fst).count q=
      w.foldl (push M) (fun p => (xs.map Prod.fst).count p) q := by
  classical
  have one (vs : List (Q × List Q)) (a : A) (r : Q) :
      ((expand M vs a).map Prod.fst).count r=push M (fun p => (vs.map Prod.fst).count p) a r := by
    induction vs with
    | nil => simp [expand,push]
    | cons ps vs ih =>
      obtain ⟨p,s⟩ := ps; let T := univ.filter (fun q => q ∈ M.step p a)
      have head : (T.toList.map (fun q => (q,p::s))).map Prod.fst=T.toList := by
        simp only [List.map_map]; exact List.map_id _
      change ((T.toList.map (fun q => (q,p::s))++expand M vs a).map Prod.fst).count r=_
      rw [List.map_append,List.count_append,head,ih,List.Nodup.count (Finset.nodup_toList _)]
      have term (x : Q) : (if r ∈ M.step x a then ((p,s)::vs).map Prod.fst |>.count x else 0)=
          (if x=p then (if r ∈ M.step p a then 1 else 0) else 0)+
          (if r ∈ M.step x a then (vs.map Prod.fst).count x else 0) := by
        by_cases eq : x=p
        · subst x; by_cases h : r ∈ M.step p a <;> simp [h,Nat.add_comm]
        · by_cases h : r ∈ M.step x a <;> simp [h,eq,Ne.symm eq]
      unfold push; simp only [term,Finset.sum_add_distrib]; simp [T]
  induction w generalizing xs with
  | nil => rfl
  | cons a w ih =>
    simp only [List.foldl_cons,ih]
    exact congrArg (fun u => w.foldl (push M) u q) (funext (one xs a))

end RunThreshold
