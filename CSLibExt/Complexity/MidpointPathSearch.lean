/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Savitch
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Recomputing a specified vertex of a midpoint reachability witness

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.1, Theorem 2.41 and Algorithm 2.42, pp. 32–33. Vadhan proves a deterministic decision
algorithm with a machine-space bound. The finite code here reconstructs a path and measures the
peak number of explicit search frames. It does not prove a whole-machine space or time bound.
-/

public section

namespace Cslib.Complexity.MidpointPathSearch

open Savitch Relation
variable {V : Type*} [DecidableEq V] (R : V → V → Prop) [DecidableRel R] (pool : List V)

-- A pushed frame really supplies the endpoints of the child. It stores the parent's ordered
-- endpoints, the scanned midpoint, and a bit selecting which of the two halves to inspect.
private abbrev Frame (V : Type*) := V × V × V × Bool
private def ends (root : V × V) : List (Frame V) → V × V
  | [] => root
  | (x,y,z,b) :: _ => if b then (z,y) else (x,z)
private abbrev Measured (A : Type*) := A × ℕ

-- Tail scan: the list tail is a cursor into the common read-only enumeration, not a new list.
private def scan (test : V → Measured Bool) : List V → ℕ → Measured (Option V)
  | [], p => (none,p)
  | z::zs, p => let r := test z
                 if r.1 then (some z,max p r.2) else scan test zs (max p r.2)

omit [DecidableEq V] in
private theorem scan_spec (test : V → Measured Bool) (pred : V → Bool) (M : ℕ)
    (ok : ∀ z, (test z).1 = pred z ∧ (test z).2 ≤ M) (l : List V) {p : ℕ} (hp : p ≤ M) :
    (scan test l p).1 = l.find? pred ∧ (scan test l p).2 ≤ M := by
  induction l generalizing p with
  | nil => exact ⟨rfl,hp⟩
  | cons z l ih =>
    have hb := max_le hp (ok z).2
    cases hz : pred z <;> simp [scan, (ok z).1, hz, ih hb, hb]

private def findMid (root : V × V) (st : List (Frame V)) (l : List V)
    (call : List (Frame V) → Measured Bool) : Measured (Option V) :=
  let (x,y) := ends root st
  scan (fun z ↦
    let a := call ((x,y,z,false)::st)
    if a.1 then let b := call ((x,y,z,true)::st); (b.1, max a.2 b.2) else (false,a.2)) l
    (st.length + 1)

private def check (root : V × V) : ℕ → List (Frame V) → Measured Bool
  | 0, st => let (x,y) := ends root st; (decide (x = y ∨ R x y), st.length + 1)
  | k+1, st => let r := findMid root st pool (check root k); (r.1.isSome,r.2)

private def point (root : V × V) : ℕ → List (Frame V) → ℕ → Measured (Option V)
  | 0, st, i => let (x,y) := ends root st
                (if x = y ∨ R x y then some (if i = 0 then x else y) else none, st.length + 1)
  | k+1, st, i =>
    let (x,y) := ends root st
    let p := findMid root st pool (check R pool root k)
    match p.1 with
    | none => (none,p.2)
    | some z =>
      let b := decide (2^k < i)
      let r := point root k ((x,y,z,b)::st) (if b then i - 2^k else i)
      (r.1,max p.2 r.2)

/-- **Indexed midpoint witness with a measured stack.** For a decidable digraph, a fixed read-only
vertex enumeration, depth $k$ and endpoints $s,t$, return one vertex at position $i$ of the chosen
walk (valid indices $0$ through $2^k$) or `none` if the dyadic search fails. The second component
records the peak number of active frames, including the root, in all searches actually executed.
The path is never materialized; calls for successive indices can stream its vertices in order.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.1, Theorem 2.41 and Algorithm 2.42, pp. 32–33, decide reachability; indexed witness
recomputation and the explicit vertex-frame counter are formalized here. -/
def lookup (k : ℕ) (x y : V) (i : ℕ) : Option V × ℕ := point R pool (x,y) k [] i

variable [Fintype V]

private def mid (k : ℕ) (x y : V) := pool.find? fun z ↦ reachIn R k x z && reachIn R k z y
private theorem mid_iff (all : ∀ z, z ∈ pool) (k : ℕ) (x y : V) :
    (mid R pool k x y).isSome = reachIn R (k+1) x y := by
  apply Bool.eq_iff_iff.mpr; simp [mid, List.find?_isSome, reachIn, all]

private theorem mid_good {k : ℕ} {x y z : V} (h : mid R pool k x y = some z) :
    reachIn R k x z = true ∧ reachIn R k z y = true := by
  have hh := List.find?_some (p := fun a ↦ reachIn R k x a && reachIn R k a y) (l := pool) h
  exact Bool.and_eq_true_iff.mp hh

private theorem mid_spec (root : V × V) (st : List (Frame V)) (k : ℕ)
    (call : List (Frame V) → Measured Bool) (ih : ∀ st',
      (call st').1 = reachIn R k (ends root st').1 (ends root st').2 ∧
      (call st').2 ≤ st'.length + k + 1) :
    let r := findMid root st pool call
    r.1 = mid R pool k (ends root st).1 (ends root st).2 ∧ r.2 ≤ st.length + (k+1) + 1 := by
  dsimp only [findMid,mid]; apply scan_spec _ _ _ _ _ (by omega)
  intro z
  let p := ends root st
  let l := (p.1,p.2,z,false)::st
  let r := (p.1,p.2,z,true)::st
  have hL := ih l; have hR := ih r
  change (call l).1 = reachIn R k p.1 z ∧ (call l).2 ≤ st.length + 1 + k + 1 at hL
  change (call r).1 = reachIn R k z p.2 ∧ (call r).2 ≤ st.length + 1 + k + 1 at hR
  change ((if (call l).1 then ((call r).1,max (call l).2 (call r).2) else (false,(call l).2)).1 =
    (reachIn R k p.1 z && reachIn R k z p.2)) ∧ _
  have bl : (call l).2 ≤ st.length + (k+1) + 1 := by omega
  have br : (call r).2 ≤ st.length + (k+1) + 1 := by omega
  rw [← hL.1, ← hR.1]; split <;> rename_i e
  · simpa [e] using (show max (call l).2 (call r).2 ≤ _ from max_le bl br)
  · simpa [e] using bl

private theorem check_spec (all : ∀ z, z ∈ pool) (root : V × V) (k : ℕ) (st : List (Frame V)) :
    (check R pool root k st).1 = reachIn R k (ends root st).1 (ends root st).2 ∧
    (check R pool root k st).2 ≤ st.length + k + 1 := by
  induction k generalizing st with
  | zero => exact ⟨rfl,by simp [check]⟩
  | succ k ih =>
    obtain ⟨hv,hp⟩ := mid_spec R pool root st k _ ih
    exact ⟨(congrArg Option.isSome hv).trans (mid_iff R pool all k ..), hp⟩

-- The canonical sequence is a mathematical specification only. Repeating an endpoint costs
-- zero graph edges; no loop edge is required for such padding.
private def canonical : ℕ → V → V → ℕ → V
  | 0,x,y,i => if i = 0 then x else y
  | k+1,x,y,i => let z := (mid R pool k x y).getD x
                 if i ≤ 2^k then canonical k x z i else canonical k z y (i-2^k)

private theorem point_spec (all : ∀ z, z ∈ pool) (root : V × V) (k : ℕ) (st : List (Frame V))
    (i : ℕ) : let p := ends root st
    (point R pool root k st i).1 = (if reachIn R k p.1 p.2 then some (canonical R pool k p.1 p.2 i)
      else none) ∧ (point R pool root k st i).2 ≤ st.length + k + 1 := by
  dsimp only; induction k generalizing st i with
  | zero => simp [point,canonical,reachIn]
  | succ k ih =>
    obtain ⟨hv,hp⟩ := mid_spec R pool root st k _ (check_spec R pool all root k)
    rw [← mid_iff R pool all]; simp only [point, hv, canonical]
    cases hm : mid R pool k (ends root st).1 (ends root st).2 with
    | none => simpa [hm] using hp
    | some z =>
      obtain ⟨hl,hr⟩ := mid_good R pool hm
      by_cases h : i ≤ 2^k
      · have H := ih (((ends root st).1,(ends root st).2,z,false)::st) i
        simp [ends] at hl hr
        have hb : decide (2^k < i) = false := decide_eq_false (not_lt.mpr h)
        simp only [ends, Bool.false_eq_true, ite_false, hl, hb, h, ite_true,
          Option.isSome_some, Option.getD_some, sup_le_iff, List.length_cons] at H ⊢
        exact ⟨H.1,hp,by omega⟩
      · have H := ih (((ends root st).1,(ends root st).2,z,true)::st) (i-2^k)
        simp [ends] at hr
        have hb : decide (2^k < i) = true := decide_eq_true (not_le.mp h)
        simp only [ends, ite_true, hr, hb, h, ite_false, Option.isSome_some,
          Option.getD_some, sup_le_iff, List.length_cons] at H ⊢
        exact ⟨H.1,hp,by omega⟩

private theorem canonical_spec (all : ∀ z, z ∈ pool) (k : ℕ) (x y : V) (ok : reachIn R k x y) :
    let w := canonical R pool k x y
    w 0 = x ∧ w (2^k) = y ∧ ∀ i < 2^k, w i = w (i+1) ∨ R (w i) (w (i+1)) := by
  induction k generalizing x y with
  | zero =>
    have h : x = y ∨ R x y := by simpa [reachIn] using ok
    refine ⟨rfl,rfl,fun i hi ↦ ?_⟩; obtain rfl : i = 0 := by simpa using hi
    exact h
  | succ k ih =>
    have hm := mid_iff R pool all k x y; rw [ok] at hm
    cases he : mid R pool k x y with
    | none => simp [he] at hm
    | some z =>
      obtain ⟨hl,hr⟩ := mid_good R pool he
      obtain ⟨left0,leftEnd,leftStep⟩ := ih x z hl
      obtain ⟨right0,rightEnd,rightStep⟩ := ih z y hr
      have hpos : 0 < 2^k := pow_pos (by decide) _
      simp only [canonical,he,Option.getD_some,zero_le,ite_true,pow_succ]
      refine ⟨left0,?_,fun i hi ↦ ?_⟩
      · simpa only [ite_eq_right (by omega : ¬2^k*2 ≤ 2^k),
          show 2^k*2-2^k = 2^k by omega] using rightEnd
      · by_cases h : i < 2^k
        · simpa only [ite_eq_left h.le, ite_eq_left (by omega : i+1 ≤ 2^k)] using leftStep i h
        · by_cases eq : i = 2^k
          · subst i; simp only [le_rfl, ite_true, ite_eq_right (by omega : ¬2^k+1 ≤ 2^k),
              Nat.add_sub_cancel_left,leftEnd]; simpa [right0] using rightStep 0 hpos
          · have hlt : i - 2^k < 2^k := by omega
            simpa only [ite_eq_right (by omega : ¬i ≤ 2^k), ite_eq_right (by omega : ¬i+1 ≤ 2^k),
              show i+1-2^k = i-2^k+1 by omega] using rightStep _ hlt

omit [Fintype V] in
/-- **Consistent streamed witness and measured space.** For a complete vertex enumeration,
the indexed evaluator returns a vertex at every index of an accepted depth-$k$ request, and
`none` on rejection. All valid outputs form one sequence from $x$ to $y$: each adjacent pair
is either equal (padding) or a directed edge. The measured peak is at most $k+1$ frames,
including all midpoint scans and both reachability subcalls, not just the output recursion.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.1, Theorem 2.41 and Algorithm 2.42, pp. 32–33, give a decision algorithm; here its
bounded-walk specification is used to certify indexed output and peak frames. -/
theorem lookup_spec [Finite V] (all : ∀ z, z ∈ pool) (k : ℕ) (x y : V) :
    (∀ i, (lookup R pool k x y i).2 ≤ k + 1) ∧
    (∀ i, (lookup R pool k x y i).1.isSome = true ↔ RelatesWithinSteps R x y (2^k)) ∧
    (RelatesWithinSteps R x y (2^k) → ∃ w : ℕ → V, (∀ i, (lookup R pool k x y i).1 = some (w i)) ∧
      w 0 = x ∧ w (2^k) = y ∧ ∀ i < 2^k, w i = w (i+1) ∨ R (w i) (w (i+1))) := by
  let _ := Fintype.ofFinite V
  have h (i : ℕ) : (lookup R pool k x y i).1 = (if reachIn R k x y then
      some (canonical R pool k x y i) else none) ∧ (lookup R pool k x y i).2 ≤ k + 1 := by
    have H := point_spec R pool all (x,y) k [] i
    exact ⟨H.1, by simpa only [lookup,List.length_nil,Nat.zero_add] using H.2⟩
  refine ⟨fun i ↦ (h i).2, fun i ↦ ?_, fun ok ↦ ?_⟩
  · rw [(h i).1, Option.isSome_ite]; exact reachIn_iff_relatesWithinSteps k x y
  · have hc := (reachIn_iff_relatesWithinSteps k x y).2 ok
    exact ⟨canonical R pool k x y,fun i ↦ (h i).1.trans (ite_eq_left hc),
      canonical_spec R pool all k x y hc⟩

private def emitLoop {S : Type*} (get : ℕ → Measured (Option V)) (put : S → V → S) :
    ℕ → ℕ → S → ℕ → Measured (Option S)
  | 0, _, s, peak => (some s,peak)
  | n+1, i, s, peak => let r := get i
                       match r.1 with
                       | none => (none,max peak r.2)
                       | some v => emitLoop get put n (i+1) (put s v) (max peak r.2)

/-- **Stream the padded certificate to a sink.** Given a decidable graph and an enumeration,
recompute one vertex at a time in index order, starting at zero and ending at $2^k$. The sink
receives those vertices successively. Return its final state, or `none` on a failed lookup,
together with the peak frame count over the calls made. The sink owns its own storage.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.1, Theorem 2.41 and Algorithm 2.42, pp. 32–33, concern decision; this output loop is an
indexed-witness extension, not a machine-space simulation. -/
def emit {S : Type*} (k : ℕ) (x y : V) (put : S → V → S) (s : S) : Option S × ℕ :=
  emitLoop (lookup R pool k x y) put (2^k+1) 0 s 0

omit [DecidableEq V] [Fintype V] in
private theorem loop_ok {S : Type*} (get : ℕ → Measured (Option V)) (put : S → V → S)
    (w : ℕ → V) (M : ℕ) (good : ∀ i, (get i).1 = some (w i)) (bound : ∀ i, (get i).2 ≤ M)
    (n i : ℕ) (s : S) (p : ℕ) (hp : p ≤ M) :
    (emitLoop get put n i s p).1 = some ((List.range' i n).foldl (fun a j ↦ put a (w j)) s) ∧
      (emitLoop get put n i s p).2 ≤ M := by
  induction n generalizing i s p with
  | zero => exact ⟨rfl,hp⟩
  | succ n ih =>
    simp only [emitLoop, good, List.range'_succ, List.foldl_cons]
    exact ih _ _ _ (max_le hp (bound i))

omit [Fintype V] in
/-- **Streaming correctness and peak vertex frames.** For a complete enumeration, the sink on
success receives one coherent padded edge walk, in order, with both endpoints included. On
rejection it receives nothing. In both cases the emitter's measured peak is at most $k+1$;
that bound does not count anything the caller chooses to retain in the sink.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.1, Theorem 2.41, pp. 32–33, bounds space for the decision problem; here frame usage and the
stream produced by a separate witness evaluator are verified. -/
theorem emit_spec [Finite V] {S : Type*} (all : ∀ z, z ∈ pool) (k : ℕ) (x y : V)
    (put : S → V → S) (s : S) :
    let r := emit R pool k x y put s
    r.2 ≤ k + 1 ∧ (¬RelatesWithinSteps R x y (2^k) → r.1 = none) ∧
      (RelatesWithinSteps R x y (2^k) → ∃ w : ℕ → V, w 0 = x ∧ w (2^k) = y ∧
        (∀ i < 2^k, w i = w (i+1) ∨ R (w i) (w (i+1))) ∧
        r.1 = some ((List.range' 0 (2^k+1)).foldl (fun a j ↦ put a (w j)) s)) := by
  obtain ⟨hb,ha,hw⟩ := lookup_spec R pool all k x y
  by_cases ok : RelatesWithinSteps R x y (2^k)
  · obtain ⟨w,hout,hx,hy,hedges⟩ := hw ok
    obtain ⟨hfinal,hpeak⟩ := loop_ok _ put w _ hout hb (2^k+1) 0 s 0 (by omega)
    exact ⟨hpeak,fun h ↦ (h ok).elim,fun _ ↦ ⟨w,hx,hy,hedges,hfinal⟩⟩
  · have hn : (lookup R pool k x y 0).1 = none := by
      cases h : (lookup R pool k x y 0).1 with
      | none => rfl
      | some z => exact (ok ((ha 0).mp (by simp [h]))).elim
    simp only [emit,emitLoop,hn,Nat.zero_max]; exact ⟨hb 0,fun _ ↦ trivial,fun h ↦ (ok h).elim⟩

/-- **Unbounded finite-graph reachability at a dyadic cutoff.** Let $N$ be the number of vertices.
For a list containing every vertex and depth $k=\lceil\log_2(N-1)\rceil$ (natural subtraction),
the indexed evaluator at index $0$ returns a vertex exactly when $y$ is reachable from $x$ by a
directed walk, the empty walk included. At every index its measured peak frame count is at most
$\lceil\log_2 N\rceil+1$. This is not a Lean runtime heap bound or a Turing-machine space
simulation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.1, proof of Theorem 2.41 after Algorithm 2.42, p. 33: running IsPath with the number of
vertices as the length bound decides S-T Connectivity, with log n levels of recursion. This
theorem states that cutoff, in the form $2^k \ge N-1$, and the corresponding bound for this
evaluator's frame counter; the machine-space bound of Theorem 2.41 is not formalized. -/
theorem finite_cutoff (all : ∀ z, z ∈ pool) (x y : V) :
    let N := Fintype.card V
    let k := Nat.clog 2 (N-1)
    ((lookup R pool k x y 0).1.isSome = true ↔ ReflTransGen R x y) ∧
      ∀ i, (lookup R pool k x y i).2 ≤ Nat.clog 2 N + 1 := by
  intro N k; obtain ⟨cost,spec,_⟩ := lookup_spec R pool all k x y
  constructor
  · rw [spec]; constructor
    · rintro ⟨_,_,h⟩; exact h.reflTransGen
    · intro h; obtain ⟨n,hn,hlt⟩ := h.relatesInSteps_lt_encard
      have hu := Set.encard_le_encard (Set.subset_univ {z | ReflTransGen R x z})
      have hu' : (Set.univ : Set V).encard = (N : ENat) := by simp [N]
      have hc : n < N := by exact_mod_cast hlt.trans_le (hu.trans_eq hu')
      exact ⟨n,(show n ≤ N-1 by omega).trans (Nat.le_pow_clog (by decide) _),hn⟩
  · intro i; exact (cost i).trans (Nat.succ_le_succ (Nat.clog_mono_right _ (Nat.sub_le ..)))

end Cslib.Complexity.MidpointPathSearch
