/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Three simultaneous messages for a binary circuit with cut wires

One player reports the signals on the cut wires. A second, who cannot see the selector input,
reports the data bits at the leaves of the selected output's residual cone. A third reports
the selector and output index. None of the three messages depends on the other messages.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, joint author draft
of 8 January 2007, §13.4.3 following Lemma 13.14, p. 247, and §13.5.2, p. 249,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This implements the protocol given the
cut and its residual depth, not the edge-deletion lemma or a circuit lower bound.
-/

public section

namespace ComplexityTheory.CutMessages

/-- **A port in the residual circuit.**
A port reads a cut signal, a bit of the data word, a bit of the selector, or a binary gate.
Gate identifiers can be shared. The source of each cut wire is specified in the original circuit.

Source: Arora and Barak, 8 January 2007 draft, §13.4.3, p. 247 and §13.5.2, p. 249,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The tagged ports represent the residual
input wires and the values supplied in place of the deleted edges. -/
abbrev Port (n b c : ℕ) (V : Type*) := Fin c ⊕ (Fin n ⊕ (Fin b ⊕ V))

/-- **A depth certificate for the circuit remaining after the cut.**
Boundary ports have depth zero. A gate has residual depth at most $h+1$ if both its incoming
ports have depth at most $h$. The condition is checked separately at each requested output.

Source: Arora and Barak, 8 January 2007 draft, §13.4.3, p. 247,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The bound is measured after treating
cut wires as terminal ports; gates themselves have fan-in two. -/
@[expose] def shallow {n b c : ℕ} {V : Type*} (pins : V → Bool → Port n b c V) :
    ℕ → Port n b c V → Prop
  | 0, .inr (.inr (.inr _)) => False
  | h+1, .inr (.inr (.inr v)) => ∀ t, shallow pins h (pins v t)
  | _, _ => True

/-- **The message of the player who sees the data and the output index.**
Given a data word $x$, a path budget $h$, a starting port and a binary path $p$ of length $h$,
follow the incoming gate port chosen by the next entry of $p$ at each gate. At a data port the
value is the data bit $x_i$, whatever entries of $p$ remain. At a cut or selector port the value
is `false`, and it is also `false` if the path budget expires at a gate. The message does not
depend on selector bits or cut values. Repeated visits to a data leaf are allowed.

Source: Arora and Barak, 8 January 2007 draft, §13.5.2, p. 249,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Unfolding the residual binary cone makes
the data player's $2^h$-bit upper bound explicit with a fixed-length message. -/
def dataMessage {n b c : ℕ} {V : Type*} (pins : V → Bool → Port n b c V) (x : Fin n → Bool) :
    (h : ℕ) → Port n b c V → (Fin h → Bool) → Bool
  | _, .inr (.inl i), _ => x i
  | h+1, .inr (.inr (.inr v)), p => dataMessage pins x h (pins v (p 0)) (Fin.tail p)
  | _, _, _ => false

/-- **Decode a cut-wire message and a residual-cone message.**
Given cut values, selector bits $j$, a depth budget $h$, a starting port (the output index is
resolved to a port before this decoder is called) and a residual-cone message
$m:\{0,1\}^h\to\{0,1\}$, replay the cone. At a cut port return its cut value and at a selector
port the selector bit. At a data port return $m$ evaluated on the all-false remaining path,
whatever $m$ gives on other paths. At a gate with budget $h+1$, decode both incoming ports with
budget $h$, the port chosen by $t$ getting the message $p\mapsto m(t,p)$, and apply the gate's
Boolean operation to the two results. At a gate with budget zero return `false`; this case is
unreachable for outputs satisfying the residual depth certificate.

Source: Arora and Barak, 8 January 2007 draft, §13.5.2, p. 249,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the public reconstruction from
the three simultaneous messages, with no bound on the referee's local computation. -/
def decode {n b c : ℕ} {V : Type*} (pins : V → Bool → Port n b c V)
    (op : V → Bool → Bool → Bool) (cut : Fin c → Bool) (j : Fin b → Bool) :
    (h : ℕ) → Port n b c V → ((Fin h → Bool) → Bool) → Bool
  | _, .inl e, _ => cut e
  | _, .inr (.inl _), m => m (fun _ ↦ false)
  | _, .inr (.inr (.inl a)), _ => j a
  | 0, .inr (.inr (.inr _)), _ => false
  | h+1, .inr (.inr (.inr v)), m =>
    let child t := decode pins op cut j h (pins v t) (fun p ↦ m (Fin.cons t p))
    op v (child false) (child true)

private def wire {n b : ℕ} {V : Type*} (x : Fin n → Bool) (j : Fin b → Bool) (v : V → Bool) :
    Fin n ⊕ (Fin b ⊕ V) → Bool := Sum.elim x (Sum.elim j v)

/-- **A wire cut yields an asymmetric simultaneous protocol.**
Suppose the named cut wires have specified original drivers and the supplied gate evaluation
satisfies every binary gate equation on every data word and selector. Assume each addressed
output has residual depth at most $h$. The three messages depend respectively on $(x,j)$,
$(x,i)$ and $(i,j)$: send the $c$ driver values, the $2^h$ cone bits, and the $o+b$ index and
selector bits. The referee reconstructs the true output for all inputs, including repeated
cut drivers and shared subcircuits. The target output space has $2^o$ slots.

Source: Arora and Barak, 8 January 2007 draft, §13.4.3, p. 247 and §13.5.2, p. 249,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft's asymptotic message bounds
use a small cut leaving logarithmic residual depth. The theorem takes those two structural
parameters as inputs and proves the finite protocol, not the existence of the cut. -/
theorem simultaneous {n b c o h : ℕ} {V : Type*} (pins : V → Bool → Port n b c V)
    (op : V → Bool → Bool → Bool) (src : Fin c → Fin n ⊕ (Fin b ⊕ V))
    (output : (Fin o → Bool) → Port n b c V) (val : (Fin n → Bool) → (Fin b → Bool) → V → Bool)
    (gates : ∀ x j v, let w := Sum.elim x (Sum.elim j (val x j))
      let read := Sum.elim (fun e ↦ w (src e)) w
      val x j v = op v (read (pins v false)) (read (pins v true)))
    (depth : ∀ i, shallow pins h (output i)) :
    let send₁ := fun x j e ↦ Sum.elim x (Sum.elim j (val x j)) (src e)
    let send₂ := fun x i ↦ dataMessage pins x h (output i)
    let send₃ := fun (i : Fin o → Bool) (j : Fin b → Bool) ↦ (i, j)
    Fintype.card (Fin h → Bool) = 2 ^ h ∧ ∀ x j i,
      decode pins op (send₁ x j) (send₃ i j).2 h (output (send₃ i j).1) (send₂ x i) =
        Sum.elim (send₁ x j) (Sum.elim x (Sum.elim j (val x j))) (output i) := by
  dsimp only
  refine ⟨by simp, ?_⟩; intro x j i
  let w := wire x j (val x j)
  let cut e := w (src e)
  let read := Sum.elim cut w
  suffices main : ∀ (d) (u : Port n b c V), shallow pins d u →
      decode pins op cut j d u (dataMessage pins x d u) = read u from main h _ (depth i)
  intro d; induction d with
  | zero =>
    intro u hh; rcases u with e | a | a | v <;> first | rfl | exact hh.elim
  | succ d ih =>
    intro u hh; rcases u with e | a | a | v <;> try rfl
    change op v _ _ = val x j v
    rw [gates x j v]
    congr 1
    · simpa [Fin.tail_cons, read, cut, w, wire, dataMessage] using ih _ (hh false)
    · simpa [Fin.tail_cons, read, cut, w, wire, dataMessage] using ih _ (hh true)

end ComplexityTheory.CutMessages
