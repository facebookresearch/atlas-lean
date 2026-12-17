/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.ArithmeticCircuit
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.SetNotation
import Mathlib.Order.CompleteLattice.Finset

/-!
# Gate tapes

A gate tape lists wire values, each a function `(I → F) → F` of the input assignment, together
with a single arithmetic gate for each wire that computes it from constants, inputs and earlier
wires on every input assignment. `GateTape.Builds s n t` says that every tape whose wires include
`s` extends, with at most `n` more gates, to a tape whose wires include `t`; these bounds compose
in sequence and in parallel. `GateTape.exists_arithmeticCircuit` turns a tape into an arithmetic
circuit with one gate per wire of the tape.
-/

namespace Cslib.Complexity.Algebraic

universe u

@[expose] public section

/-- **Wire value.** The value of a wire is a function of the input assignment
$x : I \to F$. -/
public abbrev WireValue (I : Type) (F : Type u) := (I → F) → F

/-- **Gate tape.** A gate tape over $F$ with inputs indexed by $I$ consists of a size
$s \in \mathbb{N}$ and a wire value $v_i$ for each $i \in \mathbb{N}$ such that for every $i < s$
some arithmetic gate over $F$ with inputs indexed by $I$ and $i$ prior nodes evaluates to
$v_i(x)$ on every input assignment $x$ when node $j$ takes the value $v_j(x)$. -/
public structure GateTape (I : Type) (F : Type u) [Add F] [Sub F] [Mul F] where
  size : ℕ
  value : ℕ → WireValue I F
  valid (i : ℕ) (hi : i < size) : ∃ g : ArithmeticGate F I i,
    ∀ x, g.evaluate x (fun j => value j x) = value i x

namespace GateTape

variable {F : Type u} [Add F] [Sub F] [Mul F] {I : Type}

/-- **Wires of a gate tape.** The wires of a gate tape $p$ of size $s$ are the wire values $f$
such that some arithmetic operand with $s$ nodes (a constant, an input or one of the nodes
$i < s$) evaluates to $f(x)$ on every input assignment $x$ when node $j$ takes the value
$v_j(x)$. -/
public def wires (p : GateTape I F) : Set (WireValue I F) :=
  {f | ∃ a : ArithmeticOperand F I p.size, ∀ x, a.evaluate x (fun j => p.value j x) = f x}

/-- **Nodes are wires.** For a gate tape $p$ of size $s$ and $i < s$, the value $v_i$ is a wire
of $p$. -/
public theorem value_mem_wires (p : GateTape I F) {i : ℕ} (hi : i < p.size) :
    p.value i ∈ wires p := ⟨.node ⟨i, hi⟩, fun _ => rfl⟩

/-- **Constants are wires.** For a gate tape $p$ and $a \in F$, the constant wire value $a$ is a
wire of $p$. -/
public theorem constant_mem_wires (p : GateTape I F) (a : F) : (fun _ => a) ∈ wires p :=
  ⟨.constant a, fun _ => rfl⟩

/-- **Inputs are wires.** For a gate tape $p$ and $i \in I$, the wire value $x \mapsto x_i$ is a
wire of $p$. -/
public theorem input_mem_wires (p : GateTape I F) (i : I) : (fun x => x i) ∈ wires p :=
  ⟨.input i, fun _ => rfl⟩

/-- **Appending a gate.** Let $p$ be a gate tape of size $s$ and let $g$ be an arithmetic gate
with $s$ prior nodes that evaluates to $f(x)$ on every input assignment $x$ when node $j$ takes
the value $v_j(x)$. Then some gate tape $q$ of size $s + 1$ has every wire of $p$ among its wires,
and $f$ too. -/
public theorem exists_append_gate (p : GateTape I F) (g : ArithmeticGate F I p.size)
    (f : WireValue I F) (hg : ∀ x, g.evaluate x (fun j => p.value j x) = f x) :
    ∃ q : GateTape I F, q.size = p.size + 1 ∧ wires p ⊆ wires q ∧ f ∈ wires q := by
  let v (i : ℕ) := if i = p.size then f else p.value i
  have old {i : ℕ} (hi : i < p.size) : v i = p.value i := by simp [v, hi.ne]
  have last : v p.size = f := by simp [v]
  let q : GateTape I F := {
    size := p.size + 1
    value := v
    valid := by
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · obtain ⟨a, ha⟩ := p.valid i h
        exact ⟨a, fun x => by simpa only [old h, old (Nat.lt_trans (Fin.isLt _) h)] using ha x⟩
      · exact ⟨g, fun x => by simpa only [old (Fin.isLt _), last] using hg x⟩ }
  refine ⟨q, rfl, ?_, ?_⟩
  · rintro _ ⟨a, ha⟩
    cases a with
    | constant c => exact ⟨.constant c, ha⟩
    | input i => exact ⟨.input i, ha⟩
    | node i =>
      refine ⟨.node ⟨i, Nat.lt_succ_of_lt i.isLt⟩, fun x => ?_⟩
      exact (congrFun (old i.isLt) x).trans (ha x)
  · simpa only [q, last] using value_mem_wires q (i := p.size) (Nat.lt_succ_self _)

/-- **Building wires with gates.** For sets $s$ and $t$ of wire values and $n \in \mathbb{N}$,
$s$ builds $t$ with $n$ gates if every gate tape $p$ whose wires include $s$ extends to a gate
tape $q$ of size at most $|p| + n$ whose wires include those of $p$ and $t$. -/
public def Builds (s : Set (WireValue I F)) (n : ℕ) (t : Set (WireValue I F)) : Prop :=
  ∀ p : GateTape I F, s ⊆ wires p → ∃ q : GateTape I F,
    q.size ≤ p.size + n ∧ wires p ⊆ wires q ∧ t ⊆ wires q

namespace Builds

/-- **Subsets build for free.** A set of wire values builds each of its subsets with $0$
gates. -/
public theorem of_subset {s t : Set (WireValue I F)} (h : t ⊆ s) : Builds s 0 t :=
  fun p hp => ⟨p, by simp, Set.Subset.rfl, h.trans hp⟩

/-- **Monotonicity of building.** If $s$ builds $t$ with $n$ gates, $n \le m$ and
$t' \subseteq t$, then $s$ builds $t'$ with $m$ gates. -/
public theorem mono {s t t' : Set (WireValue I F)} {n m : ℕ}
    (h : Builds s n t) (hn : n ≤ m) (ht : t' ⊆ t) : Builds s m t' := by
  intro p hp
  obtain ⟨q, hq, hkeep, htq⟩ := h p hp
  exact ⟨q, by omega, hkeep, ht.trans htq⟩

/-- **Building in sequence.** If $s$ builds $t$ with $n$ gates and $t$ builds $v$ with $m$
gates, then $s$ builds $v$ with $n + m$ gates. -/
public theorem trans {s t v : Set (WireValue I F)} {n m : ℕ}
    (a : Builds s n t) (b : Builds t m v) : Builds s (n + m) v := by
  intro p hp
  obtain ⟨q, hq, hpq, ht⟩ := a p hp
  obtain ⟨r, hr, hqr, hv⟩ := b q ht
  exact ⟨r, by omega, hpq.trans hqr, hv⟩

/-- **Building in parallel.** If $s$ builds $t$ with $n$ gates and $v$ with $m$ gates, then
$s$ builds $t \cup v$ with $n + m$ gates. -/
public theorem union {s t v : Set (WireValue I F)} {n m : ℕ}
    (a : Builds s n t) (b : Builds s m v) : Builds s (n + m) (t ∪ v) := by
  intro p hp
  obtain ⟨q, hq, hpq, ht⟩ := a p hp
  obtain ⟨r, hr, hqr, hv⟩ := b q (hp.trans hpq)
  exact ⟨r, by omega, hpq.trans hqr, Set.union_subset (ht.trans hqr) hv⟩

/-- **Building a finite family.** For a finite type $J$, if $s$ builds $t_j$ with $n_j$ gates for
every $j \in J$, then $s$ builds $\bigcup_j t_j$ with $\sum_j n_j$ gates. -/
public theorem iUnion {J : Type} [Fintype J] {s : Set (WireValue I F)}
    {t : J → Set (WireValue I F)} {n : J → ℕ} (h : ∀ j, Builds s (n j) (t j)) :
    Builds s (∑ j, n j) (⋃ j, t j) := by
  classical
  suffices ∀ a : Finset J, Builds s (∑ j ∈ a, n j) (⋃ j ∈ a, t j) by
    simpa using this Finset.univ
  intro a
  induction a using Finset.induction_on with
  | empty => simpa using (of_subset (s := s) (Set.empty_subset s))
  | @insert j a hj ih =>
    simpa [hj] using union (h j) ih

end Builds

/-- **Binary gate operation.** Addition, subtraction or multiplication. -/
public inductive BinOp | add | sub | mul

/-- **Action of a binary gate operation.** The operation applied pointwise to two wire
values. -/
public def BinOp.act (op : BinOp) (a b : WireValue I F) : WireValue I F :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b

/-- **One gate.** For a binary gate operation $\circ$, a set $s$ of wire values builds
$\{a \circ b\}$ with one gate whenever $a, b \in s$. -/
public theorem Builds.act {s : Set (WireValue I F)} (op : BinOp) {a b : WireValue I F}
    (ha : a ∈ s) (hb : b ∈ s) : Builds s 1 {op.act a b} := by
  intro p hp
  obtain ⟨v, hv⟩ := hp ha
  obtain ⟨w, hw⟩ := hp hb
  let g : ArithmeticGate F I p.size := match op with
    | .add => .add v w
    | .sub => .sub v w
    | .mul => .mul v w
  have hg (x) : g.evaluate x (fun j => p.value j x) = op.act a b x := by
    cases op <;> simp [g, ArithmeticGate.evaluate, BinOp.act, hv, hw]
  obtain ⟨q, hq, hkeep, hout⟩ := exists_append_gate p g _ hg
  exact ⟨q, hq.le, hkeep, Set.singleton_subset_iff.mpr hout⟩

/-- **Circuits from gate tapes.** For a gate tape $p$ of size $s$ and wires $f_o$ of $p$ indexed
by $o \in O$, some arithmetic circuit over $F$ with inputs indexed by $I$ and outputs indexed by
$O$ has size $s$ and evaluates to $f_o(x)$ at output $o$ on every input assignment $x$. -/
public theorem exists_arithmeticCircuit {O : Type} (p : GateTape I F) (out : O → WireValue I F)
    (hout : ∀ o, out o ∈ wires p) :
    ∃ c : ArithmeticCircuit F I O, c.size = p.size ∧ ∀ x o, c.evaluate x o = out o x := by
  choose gates hg using p.valid
  choose outputs ho using hout
  let c : ArithmeticCircuit F I O := ⟨p.size, fun i => gates i i.isLt, outputs⟩
  refine ⟨c, rfl, fun x o => ?_⟩
  have node (i : ℕ) (hi : i < p.size) : c.evaluateNode x ⟨i, hi⟩ = p.value i x := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      rw [ArithmeticCircuit.evaluateNode]
      exact (congrArg ((gates i hi).evaluate x)
        (funext fun j => ih j j.isLt (j.isLt.trans hi))).trans (hg i hi x)
  exact (congrArg ((outputs o).evaluate x) (funext fun j => node j j.isLt)).trans (ho o x)

end GateTape

end

end Cslib.Complexity.Algebraic
