/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.CycleInventoryTransport.Median
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Realizing a signed flow by funded unit moves

Edge $i$ leads from $i-1$ to $i$, with indices modulo the cycle length. Its signed flow is
positive in that direction. If at least one edge has flow zero, a nonzero balanced residual
always has a funded move: otherwise a positive residual propagates backward all around the
cycle, or a negative residual propagates forward. Neither can pass the zero edge.
-/

public section

namespace Cslib.Algorithms.Lean.CycleInventoryTransport

open Finset

variable {n : ℕ}

private abbrev V (n : ℕ) := Fin (n + 3)

/-- **An original cycle-edge move.** The edge index $i$ names the incoming edge from
$i-1$ to $i$, modulo the number of sites. The direction bit is true for this forward
direction, false for its reverse. The cycle has at least three sites.

Source: Delon et al., [§2.2.3](https://arxiv.org/pdf/0906.5499v3#page=5), for circular
bins including the wraparound neighbors. The unit-move representation is used here. -/
abbrev Move (n : ℕ) := Fin (n + 3) × Bool

/-- **Balance at every site.** Starting inventory plus net inflow on the incoming edge
must equal target inventory plus net outflow on the outgoing edge. A signed flow can use
either direction on each edge.

Source: the conservation equations for the circular-bin problem of Delon et al.,
[§2.2.3](https://arxiv.org/pdf/0906.5499v3#page=5), are expressed here on integer inventories. -/
@[expose] def Balanced (a b : Fin (n + 3) → ℕ) (f : Fin (n + 3) → ℤ) :=
  ∀ i, (a i : ℤ) + f i = b i + f (i+1)

/-- **Source of a unit move.** Read the original site at which the unit must be available.

Source: the circular bins of Delon et al., [§2.2.3](https://arxiv.org/pdf/0906.5499v3#page=5),
with incoming-edge indexing here. -/
@[expose] def source (e : Move n) := if e.2 then e.1-1 else e.1

/-- **Destination of a unit move.** Read the original neighboring site receiving the unit.

Source: Delon et al., [§2.2.3](https://arxiv.org/pdf/0906.5499v3#page=5), for circular-bin
adjacency. The directed representation is used here. -/
@[expose] def destination (e : Move n) := if e.2 then e.1 else e.1-1

/-- **Exactly the original cycle edges are available.** An ordered pair of sites is the
source and destination of a move precisely when Mathlib's cycle graph makes them adjacent.
This includes both orders of the wraparound edge.

Source: Delon et al., [§2.2.3](https://arxiv.org/pdf/0906.5499v3#page=5), for circular-bin
adjacency; the identification with `SimpleGraph.cycleGraph` is proved here. -/
theorem adjacent_iff (u v : Fin (n + 3)) : (SimpleGraph.cycleGraph (n + 3)).Adj u v ↔
    ∃ e : Move n, source e = u ∧ destination e = v := by
  rw [SimpleGraph.cycleGraph_adj]; constructor
  · rintro (h | h)
    · exact ⟨(u,false),rfl,by change u - 1 = v; rw [← h]; abel⟩
    · exact ⟨(v,true),by change v - 1 = u; rw [← h]; abel,rfl⟩
  · rintro ⟨⟨i,b⟩,rfl,rfl⟩; cases b <;> simp [source,destination]

private def unit (e : Move n) (i : V n) : ℤ := if i = e.1 then (if e.2 then 1 else -1) else 0
private def pay (a : V n → ℕ) (e : Move n) (i : V n) :=
  if i = destination e then a i+1 else if i = source e then a i-1 else a i

/-- **Replay a script without borrowing.** Reject the first move for which the source
has no unit in hand. Otherwise transfer one unit on each named edge and return the final
nonnegative inventory.

Source: constructive realization here of transport on the circular bins of Delon et al.,
[§2.2.3](https://arxiv.org/pdf/0906.5499v3#page=5). -/
def replay (a : Fin (n + 3) → ℕ) : List (Move n) → Option (Fin (n + 3) → ℕ)
  | [] => some a
  | e::es => if 0 < a (source e) then replay (pay a e) es else none

/-- **Toll paid by a script.** Charge the toll of the original edge on each unit move
regardless of direction. Crossing the same edge twice is charged twice.

Source: Delon et al., [§2.2.2, (10)](https://arxiv.org/pdf/0906.5499v3#page=5), weight
intervals by length. Here each discrete edge has its own nonnegative integer toll. -/
@[expose] def bill (w : Fin (n + 3) → ℕ) (xs : List (Move n)) : ℤ :=
  (xs.map fun e => (w e.1 : ℤ)).sum

private theorem paid (a : V n → ℕ) (e : Move n) (fund : 0 < a (source e)) (x : V n) :
    (pay a e x : ℤ) = a x + unit e x - unit e (x+1) := by
  obtain ⟨i,b⟩ := e
  have neq : i ≠ i-1 := by
    intro h; have hh := eq_sub_iff_add_eq.mp h; simp at hh
  have iff : x + 1 = i ↔ x = i-1 := eq_sub_iff_add_eq.symm
  cases b <;> by_cases eq : x = i <;> by_cases near : x = i-1 <;>
    simp_all [source,destination,pay,unit]; omega

/-- **Every funded script has a balanced net flow that lower-bounds its bill.** The
net flow cancels opposite trips; its charge cannot exceed the actual paid tolls.

Source: the cumulative-difference cost in Delon et al., [§2.2.2](https://arxiv.org/pdf/0906.5499v3#page=5).
The bound for individual funded scripts is proved here. -/
theorem replay_lower (w : Fin (n + 3) → ℕ) {a b : Fin (n + 3) → ℕ} {xs}
    (ok : replay a xs = some b) : ∃ f, Balanced a b f ∧ charge w f ≤ bill w xs := by
  induction xs generalizing a with
  | nil =>
    have eq : a = b := Option.some.inj ok; subst b
    exact ⟨0,fun _ => by simp,by simp [charge,bill]⟩
  | cons e es ih =>
    rw [replay] at ok; split at ok
    next fund =>
      obtain ⟨f,bal,cost⟩ := ih ok; refine ⟨fun x => unit e x + f x,?_,?_⟩
      · intro i; dsimp only; have h := bal i; rw [paid a e fund] at h; omega
      · have ch : charge w (unit e) = (w e.1 : ℤ) := by cases e with | mk i b => cases b <;>
            simp [charge,unit,apply_ite abs,mul_ite]
        calc _ ≤ ∑ i, ((w i : ℤ) * |unit e i| + (w i : ℤ) * |f i|) := by
               apply sum_le_sum; intro i _; rw [← mul_add]; gcongr; exact abs_add_le ..
             _ = charge w (unit e) + charge w f := sum_add_distrib
             _ ≤ bill w (e::es) := by rw [ch]; simpa [bill] using add_le_add_left cost (w e.1 : ℤ)
    next => contradiction

private def available (a : V n → ℕ) (f : V n → ℤ) (e : Move n) :=
  0 < a (source e) ∧ (if e.2 then 0 < f e.1 else f e.1 < 0)
private instance (a : V n → ℕ) (f : V n → ℤ) (e) : Decidable (available a f e) := by
  unfold available; infer_instance
private def pick (a : V n → ℕ) (f : V n → ℤ) :=
  ((List.finRange (n + 3)).product [true,false]).find? fun e => decide (available a f e)
private theorem picked {a : V n → ℕ} {f e} (h : pick a f = some e) : available a f e := by
  unfold pick at h; have found := List.find?_some h; exact of_decide_eq_true found

private theorem propagate {P : V n → Prop} (step : ∀ i, P i → P (i + 1))
    {i} (hi : P i) (j) : P j := by
  have all (k : V n) : P (i+k) := by
    induction k using Fin.induction with
    | zero => simpa using hi
    | succ k ih => simpa only [add_assoc,Fin.coeSucc_eq_succ] using step _ ih
  simpa using all (j-i)

private theorem stalled {a b : V n → ℕ} {f : V n → ℤ} (bal : Balanced a b f) (unused : ∃ i, f i = 0)
    (no : pick a f = none) : ∀ i, f i = 0 := by
  obtain ⟨z,hz⟩ := unused
  have blocked (e : Move n) : ¬ available a f e := by
    obtain ⟨i,d⟩ := e
    have m : (i,d) ∈ (List.finRange (n + 3)).product [true,false] := by cases d <;> simp
    exact fun h => List.find?_eq_none.mp no _ m (decide_eq_true h)
  have p (i : V n) (hi : f i ≤ 0) : f (i+1) ≤ 0 := by
    by_contra! pos; have m := blocked (i+1,true); simp [available,source,pos] at m
    have := bal i; omega
  have q (i : V n) (hi : f i < 0) : f (i+1) < 0 := by
    have m := blocked (i,false); simp [available,source,hi] at m; have := bal i; omega
  intro i; have le := propagate p hz.le i; apply le_antisymm le
  by_contra! neg; exact (propagate q neg z).ne hz

private def rest (f : V n → ℤ) (e : Move n) (i : V n) := f i - unit e i
private def volume (f : V n → ℤ) := ∑ i, (f i).natAbs

private theorem decrease {a : V n → ℕ} {f e} (ok : available a f e) :
    (∀ i, |rest f e i| + (if i = e.1 then (1 : ℤ) else 0) = |f i|) ∧
    (∀ i, f i = 0 → rest f e i = 0) := by
  obtain ⟨j,d⟩ := e
  constructor
  · intro i; by_cases eq : i = j
    · subst i; cases d
      · have neg : f j < 0 := ok.2
        simp only [rest,unit,ite_true,Bool.false_eq_true,ite_false,sub_neg_eq_add]
        rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)]; omega
      · have pos : 0 < f j := ok.2
        simp only [rest,unit,ite_true]
        rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)]; omega
    · simp [rest,unit,eq]
  · intro i z; by_cases eq : i = j
    · subst i; cases d <;> simp_all [available]
    · simp [rest,unit,eq,z]

private theorem one_less {a : V n → ℕ} {f e} (ok : available a f e) (w : V n → ℕ) :
    charge w (rest f e) + w e.1 = charge w f := by
  have aux (i) := congrArg (fun z : ℤ => (w i : ℤ)*z) ((decrease ok).1 i)
  have s := Finset.sum_congr (s₂ := univ) rfl (fun i _ => aux i)
  simpa [charge,mul_add,mul_ite,sum_add_distrib] using s

-- Exactly one residual unit is removed per iteration.
private def emit : ℕ → (V n → ℕ) → (V n → ℤ) → List (Move n)
  | 0,_,_ => []
  | k+1,a,f => match pick a f with
    | none => []
    | some e => e :: emit k (pay a e) (rest f e)

/-- **Construct funded moves from a balanced flow with an unused edge.** Execute one
remaining trip at a time from an occupied site, in the direction prescribed by its signed
net traffic. The residual absolute volume bounds the number of iterations.

Source: the circular cut in Delon et al., [§2.2.3, (13)](https://arxiv.org/pdf/0906.5499v3#page=5),
motivates leaving an edge unused. The integral no-borrow realization is proved here. -/
def realize (a : Fin (n + 3) → ℕ) (f : Fin (n + 3) → ℤ) : List (Move n) := emit (volume f) a f

/-- **Realization has exactly the net-flow cost.** For a balanced signed integer flow
with a zero edge, the constructed script replays to the specified target and pays precisely
the sum of the tolls weighted by absolute net traffic.

Source: proved here for the circular transport objective in Delon et al.,
[§2.2.2, (10)](https://arxiv.org/pdf/0906.5499v3#page=5). -/
theorem realize_spec (a b : Fin (n + 3) → ℕ) (f : Fin (n + 3) → ℤ) (w : Fin (n + 3) → ℕ)
    (bal : Balanced a b f) (unused : ∃ i, f i = 0) :
    replay a (realize a f) = some b ∧ bill w (realize a f) = charge w f := by
  have finish {a f} (bal : Balanced a b f) (zero : ∀ i, f i = 0) :
      replay a [] = some b ∧ bill w [] = charge w f := by
    have eq : a = b := by funext i; have h := bal i; simpa [zero] using h
    simp [replay,bill,charge,eq,zero]
  have run (k : ℕ) (a f) (bal : Balanced a b f) (unused : ∃ i, f i = 0) (fuel : volume f ≤ k) :
      replay a (emit k a f) = some b ∧ bill w (emit k a f) = charge w f := by
    induction k generalizing a f with
    | zero =>
      apply finish bal; intro i
      have bd : (f i).natAbs ≤ volume f := single_le_sum (fun j _ => Nat.zero_le (f j).natAbs)
        (mem_univ i)
      omega
    | succ k ih =>
      rw [emit]; split
      next no => exact finish bal (stalled bal unused no)
      next e he =>
        have ok := picked he
        have bal' : Balanced (pay a e) b (rest f e) := by
          intro i; rw [paid a e ok.1]; dsimp [rest]; have b0 := bal i; omega
        obtain ⟨z,hz⟩ := unused
        have dec := one_less ok (fun _ => 1)
        have sz : ((volume (rest f e) : ℕ) : ℤ) + 1 = volume f := by
          simpa [volume,charge,Nat.cast_sum,Int.natCast_natAbs] using dec
        have prev := ih (pay a e) (rest f e) bal' ⟨z,(decrease ok).2 z hz⟩ (by omega)
        refine ⟨by simpa [replay,ok.1] using prev.1,?_⟩
        change (w e.1 : ℤ) + bill w _ = _; rw [prev.2,add_comm]; exact one_less ok w
  exact run _ a f bal unused le_rfl

/-- **Zero traffic leaves the cut edge entirely unused.** Realizing a balanced flow with
a zero on edge $i$ never crosses that edge, not even once in each direction.

Source: Delon et al., [§2.2.3, (13)](https://arxiv.org/pdf/0906.5499v3#page=5), for cutting
the circle. The no-crossing certificate for the operational script is proved here. -/
theorem realize_avoids {a b : Fin (n + 3) → ℕ} {f} (bal : Balanced a b f) {i} (zero : f i = 0) :
    ∀ e ∈ realize a f, e.1 ≠ i := by
  let w (j : Fin (n + 3)) : ℕ := if j = i then 1 else 0
  have free := (realize_spec a b f w bal ⟨i,zero⟩).2
  have ch : charge w f = 0 := by simp [charge,w,ite_mul,zero]
  rw [ch] at free
  have aux (xs : List (Move n)) (h : bill w xs = 0) : ∀ e ∈ xs, e.1 ≠ i := by
    induction xs with
    | nil => simp
    | cons e xs ih =>
      change (w e.1 : ℤ) + bill w xs = 0 at h
      have nn : 0 ≤ bill w xs := List.sum_nonneg (by
        simp only [List.mem_map]; rintro _ ⟨_,_,rfl⟩; positivity)
      have wt := Int.natCast_nonneg (w e.1)
      intro d m; rcases List.mem_cons.mp m with rfl | old
      · intro eq; have one : (w d.1 : ℤ) = 1 := by simp [w,eq]
        omega
      · exact ih (by omega) d old
  exact aux _ free

end Cslib.Algorithms.Lean.CycleInventoryTransport
