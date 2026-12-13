/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CommunicationComplexityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# COMMUNICATION COMPLEXITY belongs to NP

A certificate is a protocol tree written in preorder: a leaf with output `c` is `[false, c]`, and
an inner node of player `o` (`false` for the first player, `true` for the second) that sends the
`i`-th entry of a list `s` on input `i` is `true :: o :: delimit s` (`Verification.CTree.enc`;
entries past the end of `s` read `false`). The verifier `Verification.verifier` is built from
finite-state scans (`Cslib.Complexity.PolynomialEncoding.StreamScan.polyScan`), composed and
iterated with `MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate`; it needs no new machine.

* Keeping the first entry of each list specializes the tree to one input pair (`specBits`);
  dropping the first entry of the first player's lists moves to the next row, and of the second
  player's lists to the next column (`shiftBits`).
* A pass of `red` replaces every inner node with two leaf children by the leaf that it selects,
  so a specialized tree of depth `d` is a single leaf after `d` passes (`evalBits`).
* The depth check runs these passes on the certificate with a binary counter set to `K`. It
  accepts exactly the trees of depth at most `K` (`exists_tree_of_red`, `depthRes_dstate`).
* The row loop checks the entries of one row and counts them against `n` (`rowRes`); the matrix
  loop runs it on every row (`mIter`).

`Verification.sound` and `Verification.complete` relate the verifier to the decision problem.
Pruning a protocol to the input pairs that reach each node leaves at most `m n` leaves
(`protLeaves_prune_le`), so some accepted certificate has at most `10 (|x| + 1)²` bits.

Source: S. Hirahara, R. Ilango and B. Loff, "Communication complexity is NP-hard",
arXiv:2507.10426 (2025), §1, state that the problem is in NP; the proof here is derived.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CommunicationComplexity

namespace Verification

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Recursive (bitsVal)
open Cslib.Complexity.Karp.EmitSS (bitsVal_nil bitsVal_cons)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (firstFrame afterFrame firstFrame_delimit
  afterFrame_delimit length_frames length_afterFrame_le polyFirstFrame polyAfterFrame polyPack
  length_bitEncode_bits decodeNat_eq_zero_iff bool_eq_of_decode)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)

/-! ### Certificate trees -/

/-- A protocol tree whose inner nodes carry their owner (`false` for the first player, `true`
for the second) and the bits they send, as a list indexed by the owner's input. -/
inductive CTree where
  | leaf (c : Bool)
  | node (o : Bool) (s : List Bool) (l r : CTree)

namespace CTree

/-- Evaluation on row `x` and column `y`; entries past the end of a list read `false`. -/
def eval : CTree → ℕ → ℕ → Bool
  | leaf c, _, _ => c
  | node o s l r, x, y => if s.getD (if o then y else x) false then r.eval x y else l.eval x y

/-- Depth of the tree. -/
def depth : CTree → ℕ
  | leaf _ => 0
  | node _ _ l r => max l.depth r.depth + 1

/-- Evaluation that reads the first entry of each list. -/
def evalH : CTree → Bool
  | leaf c => c
  | node _ s l r => if s.headD false then r.evalH else l.evalH

/-- Drop the first entry of the lists of the inner nodes owned by `o₀`. -/
def shift (o₀ : Bool) : CTree → CTree
  | leaf c => leaf c
  | node o s l r => node o (if o = o₀ then s.tail else s) (l.shift o₀) (r.shift o₀)

/-- Replace each inner node with two leaf children by the leaf that `evalH` selects. -/
def reduce : CTree → CTree
  | leaf c => leaf c
  | node _ s (leaf a) (leaf b) => leaf (if s.headD false then b else a)
  | node o s l r => node o s l.reduce r.reduce

/-- The protocol of `Protocol m n` that a certificate tree describes. -/
def toProtocol (m n : ℕ) : CTree → Protocol m n
  | leaf c => .output c
  | node false s l r => .alice (fun x => s.getD x false) (l.toProtocol m n) (r.toProtocol m n)
  | node true s l r => .bob (fun y => s.getD y false) (l.toProtocol m n) (r.toProtocol m n)

theorem eval_toProtocol (m n : ℕ) (t : CTree) (x : Fin m) (y : Fin n) :
    (t.toProtocol m n).eval x y = t.eval x y := by
  induction t with
  | leaf c => rfl
  | node o s l r ihl ihr =>
    cases o <;> simp [toProtocol, Protocol.eval, eval, ihl, ihr]

theorem depth_toProtocol (m n : ℕ) (t : CTree) : (t.toProtocol m n).depth = t.depth := by
  induction t with
  | leaf c => rfl
  | node o s l r ihl ihr => cases o <;> simp [toProtocol, Protocol.depth, depth, ihl, ihr]

theorem shift_shift_comm (a b : Bool) (t : CTree) :
    (t.shift a).shift b = (t.shift b).shift a := by
  induction t with
  | leaf c => rfl
  | node o s l r ihl ihr =>
    simp only [shift, ihl, ihr, node.injEq, true_and, and_true]
    split_ifs <;> simp_all

theorem shift_false_iterate (t : CTree) (k : ℕ) :
    (shift false)^[k] t = match t with
      | leaf c => leaf c
      | node o s l r => node o (if o = false then s.drop k else s) ((shift false)^[k] l)
          ((shift false)^[k] r) := by
  induction k generalizing t with
  | zero => cases t with
    | leaf c => rfl
    | node o s l r => cases o <;> rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    cases t with
    | leaf c => rfl
    | node o s l r =>
      simp only [Function.iterate_succ_apply']
      cases o <;> simp [shift, List.tail_drop]

theorem shift_true_iterate (t : CTree) (k : ℕ) :
    (shift true)^[k] t = match t with
      | leaf c => leaf c
      | node o s l r => node o (if o = true then s.drop k else s) ((shift true)^[k] l)
          ((shift true)^[k] r) := by
  induction k generalizing t with
  | zero => cases t with
    | leaf c => rfl
    | node o s l r => cases o <;> rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    cases t with
    | leaf c => rfl
    | node o s l r =>
      simp only [Function.iterate_succ_apply']
      cases o <;> simp [shift, List.tail_drop]

theorem evalH_shift_iterate (t : CTree) (x y : ℕ) :
    ((shift true)^[y] ((shift false)^[x] t)).evalH = t.eval x y := by
  induction t with
  | leaf c => rw [shift_false_iterate, shift_true_iterate]; rfl
  | node o s l r ihl ihr =>
    rw [shift_false_iterate, shift_true_iterate]
    cases o <;> simp [evalH, eval, ihl, ihr, List.headD_eq_head?_getD, List.head?_drop,
      List.getD_eq_getElem?_getD]

theorem evalH_reduce (t : CTree) : t.reduce.evalH = t.evalH := by
  induction t with
  | leaf c => rfl
  | node o s l r ihl ihr =>
    rcases l with a | ⟨ol, sl, ll, lr⟩ <;> rcases r with b | ⟨or, sr, rl, rr⟩ <;>
      simp_all [reduce, evalH]

theorem depth_reduce (t : CTree) : t.reduce.depth = t.depth - 1 := by
  induction t with
  | leaf c => rfl
  | node o s l r ihl ihr =>
    rcases l with a | ⟨ol, sl, ll, lr⟩ <;> rcases r with b | ⟨or, sr, rl, rr⟩ <;>
      simp_all [reduce, depth]

theorem reduce_iterate_of_depth_le (t : CTree) {k : ℕ} (h : t.depth ≤ k) :
    reduce^[k] t = leaf t.evalH := by
  induction k generalizing t with
  | zero =>
    cases t with
    | leaf c => rfl
    | node o s l r => simp [depth] at h
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih t.reduce (by rw [depth_reduce]; omega), evalH_reduce]

end CTree

/-! ### Nodes and tokens -/

/-- A node of a certificate tree in preorder. -/
inductive Node where
  | leaf (c : Bool)
  | inner (o : Bool) (s : List Bool)

/-- A node of a tree specialized to one input pair: an inner node with the bit it sends, or a
leaf. -/
inductive Tok where
  | inner (h : Bool)
  | leaf (c : Bool)

/-- Bits of a node. -/
def Node.enc : Node → List Bool
  | .leaf c => [false, c]
  | .inner o s => true :: o :: delimit s

/-- The token of a node: an inner node sends the first entry of its list. -/
def Node.spec : Node → Tok
  | .leaf c => .leaf c
  | .inner _ s => .inner (s.headD false)

/-- Drop the first entry of the list of an inner node owned by `o₀`. -/
def Node.shift (o₀ : Bool) : Node → Node
  | .leaf c => .leaf c
  | .inner o s => .inner o (if o = o₀ then s.tail else s)

/-- Bits of a token. -/
def Tok.enc : Tok → List Bool
  | .inner h => [true, h]
  | .leaf c => [false, c]

/-- Preorder nodes of a tree. -/
def CTree.nodes : CTree → List Node
  | .leaf c => [.leaf c]
  | .node o s l r => .inner o s :: (l.nodes ++ r.nodes)

/-- Bits of a certificate tree. -/
def CTree.enc (t : CTree) : List Bool := t.nodes.flatMap Node.enc

/-- Tokens of a tree specialized by the first entries of its lists. -/
def CTree.toks (t : CTree) : List Tok := t.nodes.map Node.spec

theorem CTree.nodes_shift (o₀ : Bool) (t : CTree) :
    (t.shift o₀).nodes = t.nodes.map (Node.shift o₀) := by
  induction t with
  | leaf c => rfl
  | node o s l r ihl ihr => simp [shift, nodes, ihl, ihr, Node.shift]

/-- One reduction pass on tokens: every inner token followed by two leaf tokens becomes the
selected leaf. -/
def red : List Tok → List Tok
  | .inner h :: .leaf a :: .leaf b :: ts => .leaf (if h then b else a) :: red ts
  | t :: ts => t :: red ts
  | [] => []

theorem red_inner_leaf_inner (h a h' : Bool) (ts : List Tok) :
    red (.inner h :: .leaf a :: .inner h' :: ts) = .inner h :: .leaf a :: red (.inner h' :: ts) :=
  rfl

theorem red_inner_inner (h h' : Bool) (ts : List Tok) :
    red (.inner h :: .inner h' :: ts) = .inner h :: red (.inner h' :: ts) := rfl

@[simp] theorem red_nil : red [] = [] := rfl

theorem CTree.toks_leaf (c : Bool) : (CTree.leaf c).toks = [.leaf c] := rfl

theorem CTree.toks_node (o : Bool) (s : List Bool) (l r : CTree) :
    (CTree.node o s l r).toks = .inner (s.headD false) :: (l.toks ++ r.toks) := by
  simp [CTree.toks, CTree.nodes, Node.spec]

theorem red_toks_append (t : CTree) (ts : List Tok) :
    red (t.toks ++ ts) = t.reduce.toks ++ red ts := by
  induction t generalizing ts with
  | leaf c => rfl
  | node o s l r ihl ihr =>
    rcases l with a | ⟨ol, sl, ll, lr⟩
    · rcases r with b | ⟨or, sr, rl, rr⟩
      · rfl
      · have := ihr ts
        simp only [CTree.toks_node, CTree.toks_leaf, List.cons_append, List.nil_append,
          List.append_assoc] at this ⊢
        rw [red_inner_leaf_inner, this]
        simp [CTree.reduce, CTree.toks_node, CTree.toks_leaf]
    · have e : (CTree.node ol sl ll lr).toks =
          .inner (sl.headD false) :: (ll.toks ++ lr.toks) := CTree.toks_node ..
      have hr : (CTree.node o s (CTree.node ol sl ll lr) r).reduce =
          .node o s (CTree.node ol sl ll lr).reduce r.reduce := by
        rcases r with b | ⟨or, sr, rl, rr⟩ <;> rfl
      calc red ((CTree.node o s (CTree.node ol sl ll lr) r).toks ++ ts)
          = .inner (s.headD false) :: red ((CTree.node ol sl ll lr).toks ++ (r.toks ++ ts)) := by
            rw [CTree.toks_node, List.cons_append, List.append_assoc, e, List.cons_append,
              red_inner_inner]
        _ = _ := by rw [ihl, ihr, hr, CTree.toks_node]; simp

theorem red_iterate_toks (t : CTree) (k : ℕ) : red^[k] t.toks = (CTree.reduce^[k] t).toks := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    simpa using red_toks_append t []

/-! ### Preorder validity -/

/-- `Pend k ts`: reading the tokens `ts` completes exactly `k` pending subtrees. -/
inductive Pend : ℕ → List Tok → Prop
  | nil : Pend 0 []
  | leaf {k : ℕ} {ts : List Tok} (c : Bool) : Pend k ts → Pend (k + 1) (.leaf c :: ts)
  | inner {k : ℕ} {ts : List Tok} (h : Bool) : Pend (k + 2) ts → Pend (k + 1) (.inner h :: ts)

theorem pend_of_red : ∀ (ts : List Tok) (k : ℕ), Pend k (red ts) → Pend k ts
  | .inner h :: .leaf a :: .leaf b :: ts, k, hp => by
    simp only [red] at hp
    cases hp with
    | leaf c hp => exact .inner h (.leaf a (.leaf b (pend_of_red ts _ hp)))
  | .inner h :: .leaf a :: .inner h' :: ts, k, hp => by
    simp only [red] at hp
    cases hp with
    | inner _ hp =>
      cases hp with
      | leaf _ hp => exact .inner h (.leaf a (pend_of_red (.inner h' :: ts) _ hp))
  | .inner h :: .leaf a :: [], k, hp => by
    simp only [red] at hp
    exact hp
  | .inner h :: .inner h' :: ts, k, hp => by
    simp only [red] at hp
    cases hp with
    | inner _ hp => exact .inner h (pend_of_red (.inner h' :: ts) _ hp)
  | .inner h :: [], k, hp => by simpa [red] using hp
  | .leaf c :: ts, k, hp => by
    simp only [red] at hp
    cases hp with
    | leaf _ hp => exact .leaf c (pend_of_red ts _ hp)
  | [], k, hp => by simpa [red] using hp

theorem exists_trees_of_pend : ∀ (ns : List Node) (k : ℕ), Pend k (ns.map Node.spec) →
    ∃ ts : List CTree, ts.length = k ∧ ns = ts.flatMap CTree.nodes
  | [], k, hp => by
    cases hp
    exact ⟨[], rfl, rfl⟩
  | .leaf c :: ns, k, hp => by
    cases hp with
    | leaf _ hp =>
      obtain ⟨ts, hl, rfl⟩ := exists_trees_of_pend ns _ hp
      exact ⟨.leaf c :: ts, by simp [hl], rfl⟩
  | .inner o s :: ns, k, hp => by
    cases hp with
    | inner _ hp =>
      obtain ⟨ts, hl, rfl⟩ := exists_trees_of_pend ns _ hp
      match ts, hl with
      | l :: r :: ts, hl =>
        exact ⟨.node o s l r :: ts, by simpa using hl, by simp [CTree.nodes]⟩

/-- Nodes whose specialized tokens reduce to one leaf are the preorder nodes of a tree. -/
theorem exists_tree_of_red (ns : List Node) (k : ℕ) (c : Bool)
    (h : red^[k] (ns.map Node.spec) = [.leaf c]) : ∃ t : CTree, ns = t.nodes := by
  have hp : Pend 1 (ns.map Node.spec) := by
    have : ∀ (j : ℕ) (ts : List Tok), Pend 1 (red^[j] ts) → Pend 1 ts := fun j => by
      induction j with
      | zero => exact fun _ h => h
      | succ j ih => exact fun ts h => pend_of_red ts 1 (ih (red ts) h)
    exact this k _ (h ▸ .leaf c .nil)
  obtain ⟨ts, hl, rfl⟩ := exists_trees_of_pend ns 1 hp
  match ts, hl with
  | [t], _ => exact ⟨t, by simp⟩

/-! ### Small certificates -/

section Small

variable {m n : ℕ}

/-- Number of leaves of a protocol. -/
def protLeaves : Protocol m n → ℕ
  | .output _ => 1
  | .alice _ p q => protLeaves p + protLeaves q
  | .bob _ p q => protLeaves p + protLeaves q

open Classical in
/-- Prune a protocol to the input pairs of `S`: an inner node at which no pair of `S` takes one
branch is replaced by its other branch. -/
noncomputable def prune : Protocol m n → Finset (Fin m × Fin n) → Protocol m n
  | .output b, _ => .output b
  | .alice s p q, S =>
    if S.filter (fun z => ¬ s z.1 = true) = ∅ then prune q (S.filter fun z => s z.1 = true)
    else if S.filter (fun z => s z.1 = true) = ∅ then
      prune p (S.filter fun z => ¬ s z.1 = true)
    else .alice s (prune p (S.filter fun z => ¬ s z.1 = true))
      (prune q (S.filter fun z => s z.1 = true))
  | .bob s p q, S =>
    if S.filter (fun z => ¬ s z.2 = true) = ∅ then prune q (S.filter fun z => s z.2 = true)
    else if S.filter (fun z => s z.2 = true) = ∅ then
      prune p (S.filter fun z => ¬ s z.2 = true)
    else .bob s (prune p (S.filter fun z => ¬ s z.2 = true))
      (prune q (S.filter fun z => s z.2 = true))

theorem eval_prune (P : Protocol m n) (S : Finset (Fin m × Fin n)) (z : Fin m × Fin n)
    (hz : z ∈ S) : (prune P S).eval z.1 z.2 = P.eval z.1 z.2 := by
  classical
  obtain ⟨a, b⟩ := z
  induction P generalizing S with
  | output b => rfl
  | alice s p q ihp ihq =>
    have h₀ : s a = false → (a, b) ∈ S.filter (fun z => ¬ s z.1 = true) := fun h => by
      simp [hz, h]
    have h₁ : s a = true → (a, b) ∈ S.filter (fun z => s z.1 = true) := fun h => by simp [hz, h]
    simp only [prune]
    cases hs : s a
    · have hm := h₀ hs
      split_ifs with ha hb
      · exact absurd (Finset.eq_empty_iff_forall_notMem.mp ha (a, b)) (by simp [hz, hs])
      · simpa [Protocol.eval, hs] using ihp _ hm
      · simpa [Protocol.eval, hs] using ihp _ hm
    · have hm := h₁ hs
      split_ifs with ha hb
      · simpa [Protocol.eval, hs] using ihq _ hm
      · exact absurd (Finset.eq_empty_iff_forall_notMem.mp hb (a, b)) (by simp [hz, hs])
      · simpa [Protocol.eval, hs] using ihq _ hm
  | bob s p q ihp ihq =>
    have h₀ : s b = false → (a, b) ∈ S.filter (fun z => ¬ s z.2 = true) := fun h => by
      simp [hz, h]
    have h₁ : s b = true → (a, b) ∈ S.filter (fun z => s z.2 = true) := fun h => by simp [hz, h]
    simp only [prune]
    cases hs : s b
    · have hm := h₀ hs
      split_ifs with ha hb
      · exact absurd (Finset.eq_empty_iff_forall_notMem.mp ha (a, b)) (by simp [hz, hs])
      · simpa [Protocol.eval, hs] using ihp _ hm
      · simpa [Protocol.eval, hs] using ihp _ hm
    · have hm := h₁ hs
      split_ifs with ha hb
      · simpa [Protocol.eval, hs] using ihq _ hm
      · exact absurd (Finset.eq_empty_iff_forall_notMem.mp hb (a, b)) (by simp [hz, hs])
      · simpa [Protocol.eval, hs] using ihq _ hm

theorem depth_prune_le (P : Protocol m n) (S : Finset (Fin m × Fin n)) :
    (prune P S).depth ≤ P.depth := by
  induction P generalizing S with
  | output b => exact le_rfl
  | alice s p q ihp ihq =>
    simp only [prune, Protocol.depth]
    split_ifs
    · exact (ihq _).trans (by omega)
    · exact (ihp _).trans (by omega)
    · simp only [Protocol.depth]; have := ihp (S.filter fun z => ¬ s z.1 = true)
      have := ihq (S.filter fun z => s z.1 = true); omega
  | bob s p q ihp ihq =>
    simp only [prune, Protocol.depth]
    split_ifs
    · exact (ihq _).trans (by omega)
    · exact (ihp _).trans (by omega)
    · simp only [Protocol.depth]; have := ihp (S.filter fun z => ¬ s z.2 = true)
      have := ihq (S.filter fun z => s z.2 = true); omega

theorem protLeaves_prune_le (P : Protocol m n) (S : Finset (Fin m × Fin n)) (hS : S.Nonempty) :
    protLeaves (prune P S) ≤ S.card := by
  classical
  induction P generalizing S with
  | output b => exact hS.card_pos
  | alice s p q ihp ihq =>
    have hc := S.card_filter_add_card_filter_not (fun z => s z.1 = true)
    simp only [prune]
    split_ifs with ha hb
    · rw [ha, Finset.card_empty] at hc
      exact (ihq _ (Finset.nonempty_iff_ne_empty.mpr fun h => by
        rw [h, Finset.card_empty] at hc; exact hS.card_pos.ne' (by omega))).trans (by omega)
    · rw [hb, Finset.card_empty] at hc
      exact (ihp _ (Finset.nonempty_iff_ne_empty.mpr ha)).trans (by omega)
    · simp only [protLeaves]
      have := ihp _ (Finset.nonempty_iff_ne_empty.mpr ha)
      have := ihq _ (Finset.nonempty_iff_ne_empty.mpr hb)
      omega
  | bob s p q ihp ihq =>
    have hc := S.card_filter_add_card_filter_not (fun z => s z.2 = true)
    simp only [prune]
    split_ifs with ha hb
    · rw [ha, Finset.card_empty] at hc
      exact (ihq _ (Finset.nonempty_iff_ne_empty.mpr fun h => by
        rw [h, Finset.card_empty] at hc; exact hS.card_pos.ne' (by omega))).trans (by omega)
    · rw [hb, Finset.card_empty] at hc
      exact (ihp _ (Finset.nonempty_iff_ne_empty.mpr ha)).trans (by omega)
    · simp only [protLeaves]
      have := ihp _ (Finset.nonempty_iff_ne_empty.mpr ha)
      have := ihq _ (Finset.nonempty_iff_ne_empty.mpr hb)
      omega

/-- The certificate tree of a protocol: each inner node lists the bits it sends. -/
def ofProtocol : Protocol m n → CTree
  | .output b => .leaf b
  | .alice s p q => .node false (List.ofFn s) (ofProtocol p) (ofProtocol q)
  | .bob s p q => .node true (List.ofFn s) (ofProtocol p) (ofProtocol q)

theorem eval_ofProtocol (P : Protocol m n) (x : Fin m) (y : Fin n) :
    (ofProtocol P).eval x y = P.eval x y := by
  induction P with
  | output b => rfl
  | alice s p q ihp ihq => simp [ofProtocol, CTree.eval, Protocol.eval, ihp, ihq,
      List.getD_eq_getElem?_getD]
  | bob s p q ihp ihq => simp [ofProtocol, CTree.eval, Protocol.eval, ihp, ihq,
      List.getD_eq_getElem?_getD]

theorem depth_ofProtocol (P : Protocol m n) : (ofProtocol P).depth = P.depth := by
  induction P with
  | output b => rfl
  | alice s p q ihp ihq => simp [ofProtocol, CTree.depth, Protocol.depth, ihp, ihq]
  | bob s p q ihp ihq => simp [ofProtocol, CTree.depth, Protocol.depth, ihp, ihq]

theorem length_enc_node (o : Bool) (s : List Bool) (l r : CTree) :
    (CTree.node o s l r).enc.length = 2 * s.length + 3 + l.enc.length + r.enc.length := by
  simp [CTree.enc, CTree.nodes, Node.enc, List.flatMap_append]
  omega

theorem length_enc_ofProtocol (P : Protocol m n) :
    (ofProtocol P).enc.length + (2 * (m + n) + 3) ≤ 2 * protLeaves P * (2 * (m + n) + 3) := by
  induction P with
  | output b =>
    have : (ofProtocol (.output b : Protocol m n)).enc.length = 2 := rfl
    simp only [this, protLeaves]
    omega
  | alice s p q ihp ihq =>
    simp only [ofProtocol, protLeaves, length_enc_node, List.length_ofFn]
    nlinarith
  | bob s p q ihp ihq =>
    simp only [ofProtocol, protLeaves, length_enc_node, List.length_ofFn]
    nlinarith

/-- A protocol has a certificate tree of no larger depth, with the same outputs, whose encoding
has at most `2 + 2 m n (2 (m + n) + 3)` bits. -/
theorem exists_small_tree (P : Protocol m n) :
    ∃ t : CTree, t.depth ≤ P.depth ∧ (∀ (x : Fin m) (y : Fin n), t.eval x y = P.eval x y) ∧
      t.enc.length ≤ 2 + 2 * (m * n) * (2 * (m + n) + 3) := by
  classical
  by_cases hmn : m * n = 0
  · refine ⟨.leaf false, Nat.zero_le _, fun x y => ?_, ?_⟩
    · rcases Nat.mul_eq_zero.mp hmn with rfl | rfl
      · exact x.elim0
      · exact y.elim0
    · have h₁ : (CTree.leaf false).enc.length = 2 := rfl
      omega
  · have hne : (Finset.univ : Finset (Fin m × Fin n)).Nonempty := by
      have hm : 0 < m := Nat.pos_of_ne_zero fun h => hmn (by simp [h])
      have hn : 0 < n := Nat.pos_of_ne_zero fun h => hmn (by simp [h])
      exact ⟨(⟨0, hm⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
    refine ⟨ofProtocol (prune P Finset.univ), ?_, fun x y => ?_, ?_⟩
    · rw [depth_ofProtocol]; exact depth_prune_le _ _
    · rw [eval_ofProtocol]; exact eval_prune P _ (x, y) (Finset.mem_univ _)
    · have h₁ := length_enc_ofProtocol (prune P Finset.univ)
      have h₂ := protLeaves_prune_le P Finset.univ hne
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h₂
      nlinarith

end Small

/-! ### Scans -/

section Scans

open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan polyAppend)
open MetaMathlibExt.ComplexityTheory

theorem scan_nil {Q : Type} (step : Q → Bool → Q × List Bool) (finish : Q → List Bool) (q : Q) :
    scan step finish q [] = finish q := rfl

theorem scan_cons {Q : Type} (step : Q → Bool → Q × List Bool) (finish : Q → List Bool) (q : Q)
    (b : Bool) (u : List Bool) :
    scan step finish q (b :: u) = (step q b).2 ++ scan step finish (step q b).1 u := rfl

/-- A scan that emits only at the end emits the output of its final state. -/
theorem scan_silent {Q : Type} (step : Q → Bool → Q) (finish : Q → List Bool) (q : Q)
    (u : List Bool) : scan (fun q b => (step q b, [])) finish q u = finish (u.foldl step q) := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih => simp [scan_cons, ih]

/-- A scan whose steps emit nothing emits the output of its final state. -/
theorem scan_silent' {Q : Type} (step : Q → Bool → Q × List Bool) (finish : Q → List Bool)
    (hs : ∀ q b, (step q b).2 = []) (q : Q) (u : List Bool) :
    scan step finish q u = finish (u.foldl (fun q b => (step q b).1) q) := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih => simp [scan_cons, hs, ih]

/-- Output length of a scan, bounded by a weight on its states. -/
theorem length_scan_le {Q : Type} (step : Q → Bool → Q × List Bool) (finish : Q → List Bool)
    (w : Q → ℕ) (hs : ∀ q b, (step q b).2.length + w (step q b).1 ≤ w q + 1)
    (hf : ∀ q, (finish q).length ≤ w q) :
    ∀ (u : List Bool) (q : Q), (scan step finish q u).length ≤ w q + u.length
  | [], q => by simpa [scan_nil] using hf q
  | b :: u, q => by
    have := length_scan_le step finish w hs hf u (step q b).1
    have := hs q b
    simp only [scan_cons, List.length_append, List.length_cons]
    omega

/-! #### Frames -/

/-- A frame followed by a rest. -/
abbrev pk (a b : List Bool) : List Bool := delimit a ++ b

theorem pk_ne_nil (a b : List Bool) : pk a b ≠ [] := by
  cases a <;> simp [pk, delimit]

theorem length_pk (a b : List Bool) : (pk a b).length = 2 * a.length + 1 + b.length := by
  simp [pk]

/-! #### Bounded iteration -/

/-- Iterating a polynomial-time map `3 |u| + 1` times is polynomial-time when each step adds
at most a constant number of bits. -/
theorem polyIter {f : List Bool → List Bool} (hf : IsPolyTime f) (c : ℕ)
    (hc : ∀ u, (f u).length ≤ u.length + c) : IsPolyTime (fun u => f^[3 * u.length + 1] u) := by
  have h := hf.iterate (3 * c) fun u => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := hc u
    omega
  simpa [length_bitEncode_bits] using h

/-! #### One-bit tests and their combinations -/

def bit2Step : Option (Bool × Option Bool) → Bool → Option (Bool × Option Bool) × List Bool
  | none, a => (some (a, none), [])
  | some (a, none), b => (some (a, some b), [])
  | some (a, some b), _ => (some (a, some b), [])

/-- The output of `bit2 op` from the bits read, `false` for a missing bit. -/
def bit2Fin (op : Bool → Bool → Bool) : Option (Bool × Option Bool) → List Bool
  | none => [op false false]
  | some (a, none) => [op a false]
  | some (a, some b) => [op a b]

/-- Apply `op` to the first two bits. -/
def bit2 (op : Bool → Bool → Bool) : List Bool → List Bool := scan bit2Step (bit2Fin op) none

theorem bit2_cons_cons (op : Bool → Bool → Bool) (a b : Bool) (u : List Bool) :
    bit2 op (a :: b :: u) = [op a b] := by
  have : ∀ v, scan bit2Step (bit2Fin op) (some (a, some b)) v = [op a b] := fun v => by
    induction v with
    | nil => rfl
    | cons c v ih => simpa [scan_cons, bit2Step] using ih
  simpa [bit2, scan_cons, bit2Step] using this u

theorem polyBit2 (op : Bool → Bool → Bool) {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun u => bit2 op (f u ++ g u)) :=
  (polyAppend hf hg).comp (polyScan _ _ _)

/-- `[u = []]`. -/
def isNil : List Bool → List Bool := scan (fun _ _ => (false, [])) (fun q => [q]) true

theorem isNil_eq (u : List Bool) : isNil u = [decide (u = [])] := by
  cases u with
  | nil => rfl
  | cons b u =>
    have h₁ := scan_silent (fun _ _ => false) (fun q => [q]) false u
    have h₂ : ∀ v : List Bool, v.foldl (fun _ _ => false) false = false := fun v => by
      induction v with
      | nil => rfl
      | cons c v ih => simpa using ih
    simp only [isNil, scan_cons]
    rw [h₁, h₂ u]
    simp

/-- `[true]` when every bit is `false`. -/
def isZero : List Bool → List Bool := scan (fun q b => (q && !b, [])) (fun q => [q]) true

theorem isZero_eq (u : List Bool) : isZero u = [u.all (fun b => !b)] := by
  rw [isZero, scan_silent (fun q b => q && !b) (fun q => [q]) true u]
  congr 1
  have h : ∀ q, u.foldl (fun q b => q && !b) q = (q && u.all fun b => !b) := by
    induction u with
    | nil => simp
    | cons b u ih => intro q; simp [ih, Bool.and_assoc]
  simpa using h true

/-- `[true]` exactly on the bits of one leaf token. -/
def isLeafStep : Fin 4 → Bool → Fin 4 × List Bool
  | 0, b => (if b then 3 else 1, [])
  | 1, _ => (2, [])
  | _, _ => (3, [])

/-- `[true]` exactly on `[false, c]`, the bits of one leaf token. -/
def isLeaf : List Bool → List Bool := scan isLeafStep (fun q => [decide (q = 2)]) 0

theorem isLeaf_singleton (u : List Bool) : ∃ a, isLeaf u = [a] :=
  ⟨_, scan_silent' isLeafStep _ (fun q b => by rcases q with ⟨_ | _ | _ | _, _⟩ <;> rfl) 0 u⟩

theorem isLeaf_dead (u : List Bool) :
    scan isLeafStep (fun q => [decide (q = 2)]) 3 u = [false] := by
  induction u with
  | nil => rfl
  | cons b u ih => simpa [scan_cons, isLeafStep] using ih

/-- Whether a token list is a single leaf. -/
def oneLeaf : List Tok → Bool
  | [.leaf _] => true
  | _ => false

theorem isLeaf_encToks (ts : List Tok) : isLeaf (ts.flatMap Tok.enc) = [oneLeaf ts] := by
  rcases ts with _ | ⟨t, _ | ⟨t', ts⟩⟩
  · rfl
  · cases t <;> simp [isLeaf, Tok.enc, scan_cons, isLeafStep, scan_nil, oneLeaf]
  · cases t <;> cases t' <;>
      simp [isLeaf, Tok.enc, scan_cons, isLeafStep, isLeaf_dead, oneLeaf]

/-! #### Little-endian counters -/

theorem bitsVal_eq_zero_iff (l : List Bool) : bitsVal l = 0 ↔ l.all (fun b => !b) = true := by
  induction l with
  | nil => simp [bitsVal_nil]
  | cons b l ih => cases b <;> simp [bitsVal_cons, ih]

/-- The value of a normalized payload, read as a little-endian counter, is the value that
`Computability.decodeNat` gives the payload. -/
theorem bitsVal_normalizeNat (l : List Bool) :
    bitsVal (normalizeNat l) = Computability.decodeNat l := by
  rw [normalizeNat_eq_encode_decode, MetaMathlibExt.TM2Recursive.bitsVal_encodeNat]

/-- Decrement a little-endian counter (a zero counter becomes all ones). -/
def dec : List Bool → List Bool
  | [] => []
  | true :: l => false :: l
  | false :: l => true :: dec l

theorem bitsVal_dec (l : List Bool) (h : bitsVal l ≠ 0) : bitsVal (dec l) = bitsVal l - 1 := by
  induction l with
  | nil => simp [bitsVal_nil] at h
  | cons b l ih =>
    cases b
    · have hl : bitsVal l ≠ 0 := by simpa [bitsVal_cons] using h
      simp [dec, bitsVal_cons, ih hl]
      omega
    · simp [dec, bitsVal_cons]

/-- Read a mode bit, then copy (mode `true`) or decrement (mode `false`) a counter. -/
def decStep : Option Bool → Bool → Option Bool × List Bool
  | none, m => (some (!m), [])
  | some true, b => (some (!b), [!b])
  | some false, b => (some false, [b])

/-- `condDec (m :: k)` is `k` when `m` holds and `dec k` otherwise. -/
def condDec : List Bool → List Bool := scan decStep (fun _ => []) none

theorem condDec_cons (m : Bool) (k : List Bool) : condDec (m :: k) = if m then k else dec k := by
  have h₀ : ∀ k, scan decStep (fun _ => []) (some false) k = k := fun k => by
    induction k with
    | nil => rfl
    | cons b k ih => simp [scan_cons, decStep, ih]
  have h₁ : ∀ k, scan decStep (fun _ => []) (some true) k = dec k := fun k => by
    induction k with
    | nil => rfl
    | cons b k ih => cases b <;> simp [scan_cons, decStep, ih, h₀, dec]
  cases m <;> simp [condDec, scan_cons, decStep, h₀, h₁]

theorem length_condDec_le (u : List Bool) : (condDec u).length ≤ u.length := by
  have := length_scan_le decStep (fun _ => []) (fun _ => 0)
    (fun q b => by rcases q with _ | _ | _ <;> simp [decStep]) (fun _ => by simp) u none
  simpa [condDec] using this

/-! #### The reduction pass on token bits -/

/-- The tokens held back by the reduction pass: an inner token and possibly a leaf after it. -/
abbrev Buf := Option (Bool × Option Bool)

/-- The tokens held back. -/
def tflush : Buf → List Tok
  | none => []
  | some (h, none) => [.inner h]
  | some (h, some a) => [.inner h, .leaf a]

/-- One token of the reduction pass: the tokens it emits and those it holds back. -/
def tstep : Buf → Tok → Buf × List Tok
  | none, .leaf c => (none, [.leaf c])
  | none, .inner h => (some (h, none), [])
  | some (h, none), .leaf a => (some (h, some a), [])
  | some (h, none), .inner h' => (some (h', none), [.inner h])
  | some (h, some a), .leaf b => (none, [.leaf (if h then b else a)])
  | some (h, some a), .inner h' => (some (h', none), [.inner h, .leaf a])

theorem tstep_red (q : Buf) (t : Tok) (ts : List Tok) :
    (tstep q t).2 ++ red (tflush (tstep q t).1 ++ ts) = red (tflush q ++ t :: ts) := by
  rcases q with _ | ⟨h, _ | a⟩ <;> cases t <;> rfl

/-- The token with the given two bits. -/
def mkTok : Bool → Bool → Tok
  | true, h => .inner h
  | false, c => .leaf c

theorem mkTok_enc (t : Tok) : ∃ b₀ b, t.enc = [b₀, b] ∧ mkTok b₀ b = t := by
  cases t with
  | inner h => exact ⟨true, h, rfl, rfl⟩
  | leaf c => exact ⟨false, c, rfl, rfl⟩

/-- `tstep` on bits: the first bit of a token is held in the state. -/
def redStep : Option Bool × Buf → Bool → (Option Bool × Buf) × List Bool
  | (none, q), b => ((some b, q), [])
  | (some b₀, q), b =>
    ((none, (tstep q (mkTok b₀ b)).1), (tstep q (mkTok b₀ b)).2.flatMap Tok.enc)

/-- One reduction pass on the bits of a token list. -/
def redBits : List Bool → List Bool :=
  scan redStep (fun p => (tflush p.2).flatMap Tok.enc) (none, none)

theorem redBits_toks (ts : List Tok) :
    redBits (ts.flatMap Tok.enc) = (red ts).flatMap Tok.enc := by
  have key : ∀ (ts : List Tok) (q : Buf),
      scan redStep (fun p => (tflush p.2).flatMap Tok.enc) (none, q) (ts.flatMap Tok.enc) =
        (red (tflush q ++ ts)).flatMap Tok.enc := by
    intro ts
    induction ts with
    | nil =>
      intro q
      rcases q with _ | ⟨h, _ | a⟩ <;> rfl
    | cons t ts ih =>
      intro q
      obtain ⟨b₀, b, he, hm⟩ := mkTok_enc t
      rw [List.flatMap_cons, he, List.cons_append, List.cons_append, List.nil_append, scan_cons,
        scan_cons]
      simp only [redStep, hm, List.nil_append, ih, ← tstep_red q t ts, List.flatMap_append]
  simpa [redBits, tflush] using key ts none

theorem length_redBits (u : List Bool) : (redBits u).length ≤ u.length := by
  have hw : ∀ (q : Buf) (t : Tok), (tstep q t).2.length + (tflush (tstep q t).1).length ≤
      (tflush q).length + 1 := by
    intro q t
    rcases q with _ | ⟨h, _ | a⟩ <;> cases t <;> simp [tstep, tflush]
  have hl : ∀ ts : List Tok, (ts.flatMap Tok.enc).length = 2 * ts.length := fun ts => by
    induction ts with
    | nil => rfl
    | cons t ts ih => cases t <;> simp [Tok.enc, ih] <;> omega
  have := length_scan_le redStep (fun p => (tflush p.2).flatMap Tok.enc)
    (fun p => (if p.1.isSome then 1 else 0) + 2 * (tflush p.2).length)
    (fun p b => by
      rcases p with ⟨_ | b₀, q⟩
      · simp [redStep]; omega
      · have := hw q (mkTok b₀ b)
        simp only [redStep, hl, Option.isSome_none]
        simp
        omega)
    (fun p => by simp [hl]) u (none, none)
  simpa [redBits, tflush] using this

/-! #### Scans over certificate nodes -/

/-- States of the scans that read certificate nodes. -/
inductive NS
  | start | leafBit | owner | vec0 | vecHead | vecMark | vecBit
  deriving DecidableEq

instance instFintypeNS : Fintype NS where
  elems := ⟨↑[NS.start, .leafBit, .owner, .vec0, .vecHead, .vecMark, .vecBit], by decide⟩
  complete q := by cases q <;> decide

/-- Emit the token of each node: its leaf, or `[true, h]` with `h` the first entry of its
list. -/
def specStep : NS → Bool → NS × List Bool
  | .start, b => (if b then .owner else .leafBit, [])
  | .leafBit, c => (.start, [false, c])
  | .owner, _ => (.vec0, [])
  | .vec0, b => if b then (.vecHead, []) else (.start, [true, false])
  | .vecHead, h => (.vecMark, [true, h])
  | .vecMark, b => (if b then .vecBit else .start, [])
  | .vecBit, _ => (.vecMark, [])

/-- The token bits of the tree specialized by the first entries of its lists. -/
def specBits : List Bool → List Bool := scan specStep (fun _ => []) .start

theorem specBits_nodes (ns : List Node) :
    specBits (ns.flatMap Node.enc) = (ns.map Node.spec).flatMap Tok.enc := by
  have skip : ∀ (s u : List Bool),
      scan specStep (fun _ => []) .vecMark (delimit s ++ u) = scan specStep (fun _ => []) .start u
    := by
    intro s u
    induction s with
    | nil => rfl
    | cons c s ih => simpa [delimit, scan_cons, specStep] using ih
  have one : ∀ (nd : Node) (u : List Bool), scan specStep (fun _ => []) .start (nd.enc ++ u) =
      nd.spec.enc ++ scan specStep (fun _ => []) .start u := by
    intro nd u
    cases nd with
    | leaf c => rfl
    | inner o s =>
      cases s with
      | nil => rfl
      | cons h s =>
        simp only [Node.enc, delimit, List.cons_append, scan_cons, specStep, ↓reduceIte,
          List.nil_append, skip, Node.spec, List.headD_cons, Tok.enc]
  induction ns with
  | nil => rfl
  | cons nd ns ih =>
    simp only [specBits] at ih ⊢
    rw [List.flatMap_cons, one, ih, List.map_cons, List.flatMap_cons]

/-- Copy each node, dropping the first entry of the list of a node owned by `o₀`. -/
def shiftStep (o₀ : Bool) : NS → Bool → NS × List Bool
  | .start, b => (if b then .owner else .leafBit, [b])
  | .leafBit, c => (.start, [c])
  | .owner, o => (if o = o₀ then .vec0 else .vecMark, [o])
  | .vec0, b => if b then (.vecHead, []) else (.start, [false])
  | .vecHead, _ => (.vecMark, [])
  | .vecMark, b => (if b then .vecBit else .start, [b])
  | .vecBit, c => (.vecMark, [c])

/-- Drop the first entry of the lists of the inner nodes owned by `o₀`. -/
def shiftBits (o₀ : Bool) : List Bool → List Bool := scan (shiftStep o₀) (fun _ => []) .start

theorem shiftBits_nodes (o₀ : Bool) (ns : List Node) :
    shiftBits o₀ (ns.flatMap Node.enc) = (ns.map (Node.shift o₀)).flatMap Node.enc := by
  have copy : ∀ (s u : List Bool), scan (shiftStep o₀) (fun _ => []) .vecMark (delimit s ++ u) =
      delimit s ++ scan (shiftStep o₀) (fun _ => []) .start u := by
    intro s u
    induction s with
    | nil => rfl
    | cons c s ih => simpa [delimit, scan_cons, shiftStep] using ih
  have one : ∀ (nd : Node) (u : List Bool), scan (shiftStep o₀) (fun _ => []) .start
      (nd.enc ++ u) = (nd.shift o₀).enc ++ scan (shiftStep o₀) (fun _ => []) .start u := by
    intro nd u
    cases nd with
    | leaf c => rfl
    | inner o s =>
      by_cases ho : o = o₀
      · subst ho
        cases s with
        | nil => simp [Node.enc, Node.shift, delimit, scan_cons, shiftStep]
        | cons h s => simp [Node.enc, Node.shift, delimit, scan_cons, shiftStep, copy]
      · simp [Node.enc, Node.shift, scan_cons, shiftStep, ho, copy]
  induction ns with
  | nil => rfl
  | cons nd ns ih =>
    simp only [shiftBits] at ih ⊢
    rw [List.flatMap_cons, one, ih, List.map_cons, List.flatMap_cons]

theorem length_shiftBits (o₀ : Bool) (u : List Bool) : (shiftBits o₀ u).length ≤ u.length := by
  have := length_scan_le (shiftStep o₀) (fun _ => []) (fun _ => 0)
    (fun q b => by cases q <;> cases b <;> simp [shiftStep])
    (fun _ => by simp) u .start
  simpa [shiftBits] using this

/-- Parse certificate nodes; a complete list of nodes ends in `.start`. -/
def wfStep : NS → Bool → NS
  | .start, b => if b then .owner else .leafBit
  | .leafBit, _ => .start
  | .owner, _ => .vecMark
  | .vecMark, b => if b then .vecBit else .start
  | .vecBit, _ => .vecMark
  | q, _ => q

/-- `[true]` exactly on the bits of a list of certificate nodes. -/
def wfBits (u : List Bool) : List Bool :=
  scan (fun q b => (wfStep q b, [])) (fun q => [decide (q = .start)]) .start u

theorem wfBits_eq (u : List Bool) : wfBits u = [decide (u.foldl wfStep .start = .start)] :=
  scan_silent _ _ _ _

theorem foldl_wfStep_nodes (ns : List Node) : (ns.flatMap Node.enc).foldl wfStep .start = .start :=
  by
  have skip : ∀ s : List Bool, (delimit s).foldl wfStep .vecMark = .start := fun s => by
    induction s with
    | nil => rfl
    | cons c s ih => simpa [delimit, wfStep] using ih
  induction ns with
  | nil => rfl
  | cons nd ns ih =>
    rw [List.flatMap_cons, List.foldl_append]
    cases nd with
    | leaf c => simpa [Node.enc, wfStep] using ih
    | inner o s => simpa [Node.enc, wfStep, skip] using ih

theorem exists_nodes_of_wf (u : List Bool) (h : u.foldl wfStep .start = .start) :
    ∃ ns : List Node, u = ns.flatMap Node.enc := by
  have key : ∀ (u : List Bool) (q : NS), u.foldl wfStep q = .start →
      match q with
      | .start => ∃ ns : List Node, u = ns.flatMap Node.enc
      | .leafBit => ∃ (c : Bool) (ns : List Node), u = c :: ns.flatMap Node.enc
      | .owner => ∃ (o : Bool) (s : List Bool) (ns : List Node),
          u = o :: (delimit s ++ ns.flatMap Node.enc)
      | .vecMark => ∃ (s : List Bool) (ns : List Node), u = delimit s ++ ns.flatMap Node.enc
      | .vecBit => ∃ (c : Bool) (s : List Bool) (ns : List Node),
          u = c :: (delimit s ++ ns.flatMap Node.enc)
      | .vec0 => False
      | .vecHead => False := by
    intro u
    induction u with
    | nil =>
      intro q hq
      simp only [List.foldl_nil] at hq
      subst hq
      exact ⟨[], rfl⟩
    | cons b u ih =>
      intro q hq
      simp only [List.foldl_cons] at hq
      have := ih _ hq
      cases q with
      | start =>
        cases b
        · obtain ⟨c, ns, rfl⟩ := this
          exact ⟨.leaf c :: ns, rfl⟩
        · obtain ⟨o, s, ns, rfl⟩ := this
          exact ⟨.inner o s :: ns, rfl⟩
      | leafBit =>
        obtain ⟨ns, rfl⟩ := this
        exact ⟨b, ns, rfl⟩
      | owner =>
        obtain ⟨s, ns, rfl⟩ := this
        exact ⟨b, s, ns, rfl⟩
      | vecMark =>
        cases b
        · obtain ⟨ns, rfl⟩ := this
          exact ⟨[], ns, rfl⟩
        · obtain ⟨c, s, ns, rfl⟩ := this
          exact ⟨c :: s, ns, rfl⟩
      | vecBit =>
        obtain ⟨s, ns, rfl⟩ := this
        exact ⟨b, s, ns, rfl⟩
      | vec0 => exact this
      | vecHead => exact this
  exact key u .start h

/-! #### Instances -/

/-- States of the scan that checks the bits of a matrix. -/
inductive RS
  | closed | opn | c1 | c2 | c3 | c4 | c5 | dead
  deriving DecidableEq

instance instFintypeRS : Fintype RS where
  elems := ⟨↑[RS.closed, .opn, .c1, .c2, .c3, .c4, .c5, .dead], by decide⟩
  complete q := by cases q <;> decide

/-- Parse the bits of a matrix; a complete matrix ends in `.closed`. -/
def rsStep : RS → Bool → RS
  | .closed, b => if b then .c1 else .closed
  | .opn, b => if b then .c1 else .closed
  | .c1, b => if b then .c2 else .dead
  | .c2, b => if b then .c3 else .dead
  | .c3, _ => .c4
  | .c4, b => if b then .c5 else .dead
  | .c5, b => if b then .dead else .opn
  | .dead, _ => .dead

/-- The raw bits of a matrix: each entry `b` is `[true, true, true, b, true, false]`, and each
row ends with `false`. -/
def rowsBits (rows : List (List Bool)) : List Bool :=
  rows.flatMap fun r => Cslib.Complexity.DenseSAT.Converter.encFst r ++ [false]

theorem bitEncode_rows (rows : List (List Bool)) : bitEncode rows = rowsBits rows := by
  change ((rows.map bitEncode).map delimit).flatten = _
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    simp only [List.map_cons, List.flatten_cons, ih, rowsBits, List.flatMap_cons]
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_list,
      Cslib.Complexity.DenseSAT.Converter.delimit_eq,
      Cslib.Complexity.DenseSAT.Converter.flatMap_delimit_encSnd]

/-- `[true]` exactly on the bits of a matrix. -/
def rowsOK (u : List Bool) : List Bool :=
  scan (fun q b => (rsStep q b, [])) (fun q => [decide (q = .closed)]) .closed u

theorem rowsOK_eq (u : List Bool) : rowsOK u = [decide (u.foldl rsStep .closed = .closed)] :=
  scan_silent _ _ _ _

theorem foldl_rsStep_rows (rows : List (List Bool)) :
    (rowsBits rows).foldl rsStep .closed = .closed := by
  have row : ∀ (r : List Bool) (q : RS), (q = .closed ∨ q = .opn) →
      (Cslib.Complexity.DenseSAT.Converter.encFst r ++ [false]).foldl rsStep q = .closed := by
    intro r
    induction r with
    | nil => rintro q (rfl | rfl) <;> rfl
    | cons b r ih =>
      rintro q (rfl | rfl) <;>
        simpa [Cslib.Complexity.DenseSAT.Converter.encFst, rsStep] using ih .opn (Or.inr rfl)
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    rw [rowsBits, List.flatMap_cons, List.foldl_append, row r .closed (Or.inl rfl)]
    exact ih

theorem exists_rows_of_rs (u : List Bool) (h : u.foldl rsStep .closed = .closed) :
    ∃ rows, u = rowsBits rows := by
  open Cslib.Complexity.DenseSAT.Converter in
  have key : ∀ (u : List Bool) (q : RS), u.foldl rsStep q = .closed →
      match q with
      | .closed => ∃ rows, u = rowsBits rows
      | .opn => ∃ r rows, u = encFst r ++ false :: rowsBits rows
      | .c1 => ∃ b r rows, u = [true, true, b, true, false] ++ encFst r ++ false :: rowsBits rows
      | .c2 => ∃ b r rows, u = [true, b, true, false] ++ encFst r ++ false :: rowsBits rows
      | .c3 => ∃ b r rows, u = [b, true, false] ++ encFst r ++ false :: rowsBits rows
      | .c4 => ∃ r rows, u = [true, false] ++ encFst r ++ false :: rowsBits rows
      | .c5 => ∃ r rows, u = [false] ++ encFst r ++ false :: rowsBits rows
      | .dead => False := by
    intro u
    induction u with
    | nil =>
      intro q hq
      simp only [List.foldl_nil] at hq
      subst hq
      exact ⟨[], rfl⟩
    | cons b u ih =>
      intro q hq
      simp only [List.foldl_cons] at hq
      have := ih _ hq
      cases q with
      | closed =>
        cases b
        · obtain ⟨rows, rfl⟩ := this; exact ⟨[] :: rows, rfl⟩
        · obtain ⟨c, r, rows, rfl⟩ := this
          exact ⟨(c :: r) :: rows, by simp [rowsBits, encFst]⟩
      | opn =>
        cases b
        · obtain ⟨rows, rfl⟩ := this; exact ⟨[], rows, rfl⟩
        · obtain ⟨c, r, rows, rfl⟩ := this; exact ⟨c :: r, rows, by simp [encFst]⟩
      | c1 =>
        cases b
        · exact this.elim
        · obtain ⟨c, r, rows, rfl⟩ := this; exact ⟨c, r, rows, rfl⟩
      | c2 =>
        cases b
        · exact this.elim
        · obtain ⟨c, r, rows, rfl⟩ := this; exact ⟨c, r, rows, rfl⟩
      | c3 => obtain ⟨r, rows, rfl⟩ := this; exact ⟨b, r, rows, rfl⟩
      | c4 =>
        cases b
        · exact this.elim
        · obtain ⟨r, rows, rfl⟩ := this; exact ⟨r, rows, rfl⟩
      | c5 =>
        cases b
        · obtain ⟨r, rows, rfl⟩ := this; exact ⟨r, rows, rfl⟩
        · exact this.elim
      | dead => exact this
  exact key u .closed h

theorem bitDecode_list_eq_some {α : Type} [BitstringEncoding α]
    (hα : ∀ (b : List Bool) (a : α), bitDecode b = some a → b = bitEncode a)
    {u : List Bool} {as : List α} (h : bitDecode u = some as) : u = bitEncode as := by
  change (undelimitBlocks u).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, ha⟩ := Option.bind_eq_some_iff.mp h
  have hu := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have key : ∀ {bs : List (List Bool)} {as : List α},
      List.Forall₂ (fun b a => bitDecode b = some a) bs as → bs = as.map bitEncode := by
    intro bs as hf
    induction hf with
    | nil => rfl
    | cons hab _ ih => simp [hα _ _ hab, ih]
  rw [hu, key (List.mapM_eq_some_iff_forall₂.mp ha)]
  rfl

/-- Decoding a pair whose first component is a complete frame. -/
theorem bitDecode_pair_delimit {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (p r : List Bool) : bitDecode (α := α × β) (delimit p ++ r) =
      (bitDecode (α := α) p).bind fun a => (bitDecode (α := β) r).map fun b => (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (block, rest) =>
      match bitDecode (α := α) block, bitDecode (α := β) rest with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  dsimp only
  cases h₁ : bitDecode (α := α) p <;> cases h₂ : bitDecode (α := β) r <;> simp

theorem decode_instance (x : List Bool) (n K : ℕ) (rows : List (List Bool)) :
    bitDecode (α := CommunicationComplexityInstance) x = some (n, rows, K) ↔
      ∃ N Kb, x = delimit N ++ (delimit (rowsBits rows) ++ Kb) ∧
        Computability.decodeNat N = n ∧ Computability.decodeNat Kb = K := by
  constructor
  · intro h
    obtain ⟨N, x₁, rfl, hN, h₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
    obtain ⟨Rr, Kb, rfl, hR, hK⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h₁
    have hR' := bitDecode_list_eq_some
      (fun b a hb => bitDecode_list_eq_some (fun _ _ => bool_eq_of_decode) hb) hR
    rw [bitEncode_rows] at hR'
    subst hR'
    exact ⟨N, Kb, rfl, Option.some.inj hN, Option.some.inj hK⟩
  · rintro ⟨N, Kb, rfl, rfl, rfl⟩
    rw [← bitEncode_rows, bitDecode_pair_delimit, bitDecode_pair_delimit, bitDecode_bitEncode]
    rfl

end Scans

/-! ### The verifier -/

section Verifier

open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan polyAppend)
open Cslib.Complexity.DenseSAT.Converter (encSnd)
open MetaMathlibExt.ComplexityTheory

/-! #### Basic facts -/

theorem bit2_cons (op : Bool → Bool → Bool) (a : Bool) (v : List Bool) :
    bit2 op (a :: v) = [op a (v.headD false)] := by
  cases v with
  | nil => rfl
  | cons b v => exact bit2_cons_cons op a b v

theorem bit2_eq_singleton (op : Bool → Bool → Bool) (u : List Bool) :
    bit2 op u = [(bit2 op u).headD false] := by
  have : ∀ (u : List Bool) q, ∃ b, scan bit2Step (bit2Fin op) q u = [b] := by
    intro u
    induction u with
    | nil => intro q; rcases q with _ | ⟨a, _ | b⟩ <;> exact ⟨_, rfl⟩
    | cons c u ih =>
      intro q
      rcases q with _ | ⟨a, _ | b⟩ <;> simpa [scan_cons, bit2Step] using ih _
  obtain ⟨b, hb⟩ := this u none
  simp only [bit2, hb, List.headD_cons]

/-- Bits of a token list. -/
abbrev encT (ts : List Tok) : List Bool := ts.flatMap Tok.enc

theorem length_encT (ts : List Tok) : (encT ts).length = 2 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [Tok.enc, ih] <;> omega

theorem depth_lt_length_nodes (t : CTree) : t.depth < t.nodes.length := by
  induction t with
  | leaf c => simp [CTree.depth, CTree.nodes]
  | node o s l r ihl ihr => simp [CTree.depth, CTree.nodes]; omega

theorem redBits_iterate (ts : List Tok) (k : ℕ) : redBits^[k] (encT ts) = encT (red^[k] ts) := by
  induction k generalizing ts with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, redBits_toks, ih]

theorem oneLeaf_toks (t : CTree) : oneLeaf t.toks = decide (t.depth = 0) := by
  cases t with
  | leaf c => rfl
  | node o s l r =>
    rw [CTree.toks_node]
    rfl

theorem specBits_enc (t : CTree) : specBits t.enc = encT t.toks := specBits_nodes _

theorem shiftBits_enc (o₀ : Bool) (t : CTree) : shiftBits o₀ t.enc = (t.shift o₀).enc := by
  rw [CTree.enc, shiftBits_nodes, CTree.enc, CTree.nodes_shift]

/-! #### Evaluating a specialized tree -/

/-- Run `3 |u| + 1` reduction passes. -/
def evalBits (u : List Bool) : List Bool := redBits^[3 * u.length + 1] u

theorem evalBits_toks (t : CTree) : evalBits (encT t.toks) = [false, t.evalH] := by
  rw [evalBits, redBits_iterate, red_iterate_toks, CTree.reduce_iterate_of_depth_le]
  · rfl
  · have := depth_lt_length_nodes t
    rw [length_encT, CTree.toks, List.length_map]
    omega

/-- `[true]` when the tree, specialized by the first entries of its lists, outputs the payload
bit of `cell`. -/
def cellOK (T cell : List Bool) : List Bool :=
  bit2 (fun e c => e == c) (bit2 (fun _ b => b) (evalBits (specBits T)) ++ cell)

theorem cellOK_enc (t : CTree) (c : Bool) : cellOK t.enc [c] = [t.evalH == c] := by
  rw [cellOK, specBits_enc, evalBits_toks, bit2_cons_cons]
  rfl

/-! #### The depth check -/

/-- One pass of the depth check on `pk tokens (pk counter [fail])`: reduce the tokens and, unless
they are one leaf, decrement the counter, failing if it is zero. -/
def dstep (s : List Bool) : List Bool :=
  pk (redBits (firstFrame s)) (pk (condDec (isLeaf (firstFrame s) ++ firstFrame (afterFrame s)))
    (bit2 (· || ·) (afterFrame (afterFrame s) ++
      bit2 (fun lf z => !lf && z) (isLeaf (firstFrame s) ++ isZero (firstFrame (afterFrame s))))))

/-- A state of the depth check: the tokens of `t`, the counter `k` and the fail flag `f`. -/
def dstate (t : CTree) (k : List Bool) (f : Bool) : List Bool := pk (encT t.toks) (pk k [f])

theorem dstep_dstate (t : CTree) (k : List Bool) (f : Bool) :
    dstep (dstate t k f) = dstate t.reduce (if t.depth = 0 then k else dec k)
      (f || (decide (t.depth ≠ 0) && k.all fun b => !b)) := by
  have h₁ : redBits (encT t.toks) = encT t.reduce.toks := by
    rw [redBits_toks]; simpa using congrArg encT (red_toks_append t [])
  simp only [dstep, dstate, firstFrame_delimit, afterFrame_delimit, h₁, isLeaf_encToks,
    oneLeaf_toks, List.singleton_append, condDec_cons, isZero_eq, bit2_cons_cons]
  by_cases h : t.depth = 0 <;> simp [h]

/-- Counter and flag after `d` decrementing passes. -/
def dRun : ℕ → List Bool → Bool → List Bool × Bool
  | 0, k, f => (k, f)
  | d + 1, k, f => dRun d (dec k) (f || k.all fun b => !b)

theorem dRun_true (d : ℕ) (k : List Bool) : (dRun d k true).2 = true := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp [dRun, ih]

theorem dRun_false (d : ℕ) (k : List Bool) : (dRun d k false).2 = false ↔ d ≤ bitsVal k := by
  induction d generalizing k with
  | zero => simp [dRun]
  | succ d ih =>
    simp only [dRun, Bool.false_or]
    by_cases hz : bitsVal k = 0
    · rw [(bitsVal_eq_zero_iff k).mp hz, dRun_true, hz]; simp
    · have : k.all (fun b => !b) = false := by
        simpa using (not_congr (bitsVal_eq_zero_iff k)).mp hz
      rw [this, ih, bitsVal_dec k hz]
      omega

theorem dstep_iterate (t : CTree) (k : List Bool) (f : Bool) (e : ℕ) :
    dstep^[t.depth + e] (dstate t k f) =
      dstate (CTree.leaf t.evalH) (dRun t.depth k f).1 (dRun t.depth k f).2 := by
  induction h : t.depth generalizing t k f with
  | zero =>
    obtain ⟨c, rfl⟩ : ∃ c, t = .leaf c := by
      cases t with
      | leaf c => exact ⟨c, rfl⟩
      | node => simp [CTree.depth] at h
    induction e with
    | zero => rfl
    | succ e ih =>
      rw [Nat.zero_add] at ih ⊢
      rw [Function.iterate_succ_apply', ih, dstep_dstate]
      simp [CTree.depth, CTree.reduce, CTree.evalH, dRun]
  | succ d ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply, dstep_dstate]
    have hr : t.reduce.depth = d := by rw [CTree.depth_reduce, h]; rfl
    rw [ih t.reduce _ _ hr, CTree.evalH_reduce, h]
    simp [dRun]

/-- Run the depth check for `3 |s| + 1` passes. -/
def dIter (s : List Bool) : List Bool := dstep^[3 * s.length + 1] s

/-- `[true]` when the tokens reduce to one leaf without the counter running out. -/
def depthRes (s : List Bool) : List Bool :=
  bit2 (fun lf fl => lf && !fl) (isLeaf (firstFrame (dIter s)) ++ afterFrame (afterFrame (dIter s)))

theorem depthRes_dstate (t : CTree) (k : List Bool) :
    depthRes (dstate t k false) = [decide (t.depth ≤ bitsVal k)] := by
  have hN : t.depth ≤ 3 * (dstate t k false).length + 1 := by
    have := depth_lt_length_nodes t
    simp only [dstate, length_pk, length_encT, CTree.toks, List.length_map]
    omega
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hN
  have hd : dIter (dstate t k false) = dstate (.leaf t.evalH) (dRun t.depth k false).1
      (dRun t.depth k false).2 := by rw [dIter, he, dstep_iterate]
  rw [depthRes, hd]
  simp only [dstate, firstFrame_delimit, afterFrame_delimit, CTree.toks_leaf, isLeaf_encToks,
    oneLeaf, List.singleton_append, bit2_cons_cons, Bool.true_and]
  cases h : (dRun t.depth k false).2
  · simp [(dRun_false _ _).mp h]
  · have : ¬ t.depth ≤ bitsVal k := fun hle => by simp [(dRun_false _ _).mpr hle] at h
    simp [this]

theorem firstFrame_dstep_iterate (s : List Bool) (j : ℕ) :
    firstFrame (dstep^[j] s) = redBits^[j] (firstFrame s) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    simp [dstep]

theorem exists_tree_of_depthRes (ns : List Node) (k : List Bool) (f : Bool)
    (h : (depthRes (pk (encT (ns.map Node.spec)) (pk k [f]))).headD false = true) :
    ∃ t : CTree, ns = t.nodes := by
  set s := pk (encT (ns.map Node.spec)) (pk k [f])
  obtain ⟨a, ha⟩ := isLeaf_singleton (firstFrame (dIter s))
  rw [depthRes, ha, List.singleton_append, bit2_cons] at h
  simp only [List.headD_cons, Bool.and_eq_true] at h
  rw [dIter, firstFrame_dstep_iterate, firstFrame_delimit, redBits_iterate, isLeaf_encToks,
    h.1] at ha
  generalize hr : red^[3 * s.length + 1] (ns.map Node.spec) = r at ha
  match r, ha with
  | [.leaf c], _ => exact exists_tree_of_red ns _ c hr

/-! #### The row loop -/

/-- One step of the row loop on `pk tree (pk entries (pk counter [flag]))`: check the first entry
against the tree, decrement the counter (which must not be zero), drop the entry and shift the
second player's lists. -/
def rstep (s : List Bool) : List Bool :=
  pk (shiftBits true (firstFrame s))
    (pk (afterFrame (firstFrame (afterFrame s)))
      (pk (condDec (isNil (firstFrame (afterFrame s)) ++ firstFrame (afterFrame (afterFrame s))))
        (bit2 (· && ·) (afterFrame (afterFrame (afterFrame s)) ++
          bit2 (· || ·) (isNil (firstFrame (afterFrame s)) ++
            bit2 (fun z e => !z && e) (isZero (firstFrame (afterFrame (afterFrame s))) ++
              cellOK (firstFrame s) (firstFrame (firstFrame (afterFrame s)))))))))

/-- A state of the row loop: the tree, the entries left, the counter and the flag. -/
def rstate (t : CTree) (row k : List Bool) (f : Bool) : List Bool :=
  pk t.enc (pk (encSnd row) (pk k [f]))

theorem encSnd_cons (c : Bool) (row : List Bool) : encSnd (c :: row) = pk [c] (encSnd row) := rfl

theorem rstep_nil (t : CTree) (k : List Bool) (f : Bool) :
    rstep (rstate t [] k f) = rstate (t.shift true) [] k f := by
  have h₀ : encSnd [] = [] := rfl
  simp [rstep, rstate, shiftBits_enc, h₀, isNil_eq, condDec_cons, bit2_cons]

theorem rstep_cons (t : CTree) (c : Bool) (row k : List Bool) (f : Bool) :
    rstep (rstate t (c :: row) k f) =
      rstate (t.shift true) row (dec k) (f && (!(k.all fun b => !b) && (t.evalH == c))) := by
  have hn : isNil (pk [c] (encSnd row)) = [false] := by
    rw [isNil_eq, decide_eq_false (pk_ne_nil _ _)]
  simp only [rstep, rstate, firstFrame_delimit, afterFrame_delimit, shiftBits_enc, encSnd_cons, hn,
    List.singleton_append, condDec_cons, isZero_eq, cellOK_enc, bit2_cons_cons]
  simp

/-- Counter and flag after the row loop. -/
def rowRun : CTree → List Bool → List Bool → Bool → List Bool × Bool
  | _, [], k, f => (k, f)
  | t, c :: row, k, f => rowRun (t.shift true) row (dec k) (f && (!(k.all fun b => !b) &&
      (t.evalH == c)))

theorem rstep_iterate (t : CTree) (row k : List Bool) (f : Bool) (e : ℕ) :
    rstep^[row.length + e] (rstate t row k f) =
      rstate ((CTree.shift true)^[row.length + e] t) [] (rowRun t row k f).1
        (rowRun t row k f).2 := by
  induction row generalizing t k f with
  | nil =>
    induction e generalizing t with
    | zero => rfl
    | succ e ih =>
      simp only [List.length_nil, Nat.zero_add] at ih ⊢
      rw [Function.iterate_succ_apply, rstep_nil, ih, ← Function.iterate_succ_apply]
      rfl
  | cons c row ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, rstep_cons, ih,
      Function.iterate_succ_apply]
    rfl

theorem rowRun_false (t : CTree) (row k : List Bool) : (rowRun t row k false).2 = false := by
  induction row generalizing t k with
  | nil => rfl
  | cons c row ih => simp [rowRun, ih]

theorem rowRun_spec (t : CTree) (row k : List Bool) :
    ((rowRun t row k true).2 && (rowRun t row k true).1.all fun b => !b) = true ↔
      row.length = bitsVal k ∧
        ∀ (i : ℕ) (hi : i < row.length), ((CTree.shift true)^[i] t).evalH = row[i] := by
  induction row generalizing t k with
  | nil =>
    simp only [rowRun, Bool.true_and, List.length_nil, Nat.not_lt_zero, IsEmpty.forall_iff,
      implies_true, and_true, ← bitsVal_eq_zero_iff]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  | cons c row ih =>
    simp only [rowRun, Bool.true_and]
    by_cases hz : bitsVal k = 0
    · rw [(bitsVal_eq_zero_iff k).mp hz, Bool.not_true, Bool.false_and, rowRun_false]
      simp [hz]
    · have hk : k.all (fun b => !b) = false := by
        simpa using (not_congr (bitsVal_eq_zero_iff k)).mp hz
      rw [hk, Bool.not_false, Bool.true_and]
      by_cases he : t.evalH = c
      · rw [he, beq_self_eq_true, ih, bitsVal_dec k hz]
        constructor
        · rintro ⟨hl, hall⟩
          refine ⟨by simp; omega, fun i hi => ?_⟩
          cases i with
          | zero => exact he
          | succ i =>
            simpa [Function.iterate_succ_apply] using hall i (by simpa using hi)
        · rintro ⟨hl, hall⟩
          refine ⟨by simp at hl; omega, fun i hi => ?_⟩
          have := hall (i + 1) (by simpa using hi)
          rwa [Function.iterate_succ_apply, List.getElem_cons_succ] at this
      · have : (t.evalH == c) = false := by simpa using he
        rw [this, rowRun_false]
        simp only [Bool.false_and, Bool.false_eq_true, false_iff, not_and]
        intro _ hall
        have := hall 0 (by simp)
        rw [List.getElem_cons_zero] at this
        exact he this

/-- Run the row loop for `3 |s| + 1` steps. -/
def rIter (s : List Bool) : List Bool := rstep^[3 * s.length + 1] s

/-- `[true]` when the row loop ends with its flag set and its counter at zero. -/
def rowRes (s : List Bool) : List Bool :=
  bit2 (· && ·) (afterFrame (afterFrame (afterFrame (rIter s))) ++
    isZero (firstFrame (afterFrame (afterFrame (rIter s)))))

theorem rowRes_rstate (t : CTree) (row k : List Bool) :
    rowRes (rstate t row k true) =
      [(rowRun t row k true).2 && (rowRun t row k true).1.all fun b => !b] := by
  have hN : row.length ≤ 3 * (rstate t row k true).length + 1 := by
    simp only [rstate, length_pk, encSnd, List.length_flatMap]
    simp
    omega
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hN
  rw [rowRes, rIter, he, rstep_iterate]
  simp [rstate, isZero_eq, bit2_cons_cons]

/-! #### The matrix loop -/

/-- One step of the matrix loop on `pk tree (pk rows (pk n [flag]))`: run the row loop on the
first row, drop it and shift the first player's lists. -/
def mstep (s : List Bool) : List Bool :=
  pk (shiftBits false (firstFrame s))
    (pk (afterFrame (firstFrame (afterFrame s)))
      (pk (firstFrame (afterFrame (afterFrame s)))
        (bit2 (· && ·) (afterFrame (afterFrame (afterFrame s)) ++
          bit2 (· || ·) (isNil (firstFrame (afterFrame s)) ++
            rowRes (pk (firstFrame s) (pk (firstFrame (firstFrame (afterFrame s)))
              (pk (firstFrame (afterFrame (afterFrame s))) [true]))))))))

/-- A state of the matrix loop: the tree, the rows left, the row length and the flag. -/
def mstate (t : CTree) (rows : List (List Bool)) (k : List Bool) (f : Bool) : List Bool :=
  pk t.enc (pk (rowsBits rows) (pk k [f]))

theorem rowsBits_cons (r : List Bool) (rows : List (List Bool)) :
    rowsBits (r :: rows) = pk (encSnd r) (rowsBits rows) := by
  simp [rowsBits, pk, Cslib.Complexity.DenseSAT.Converter.delimit_eq,
    Cslib.Complexity.DenseSAT.Converter.flatMap_delimit_encSnd]

theorem mstep_nil (t : CTree) (k : List Bool) (f : Bool) :
    mstep (mstate t [] k f) = mstate (t.shift false) [] k f := by
  have h₀ : rowsBits [] = [] := rfl
  simp [mstep, mstate, shiftBits_enc, h₀, isNil_eq, bit2_cons]

theorem mstep_cons (t : CTree) (r : List Bool) (rows : List (List Bool)) (k : List Bool)
    (f : Bool) : mstep (mstate t (r :: rows) k f) = mstate (t.shift false) rows k
      (f && ((rowRun t r k true).2 && (rowRun t r k true).1.all fun b => !b)) := by
  have hn : isNil (rowsBits (r :: rows)) = [false] := by
    rw [isNil_eq, rowsBits_cons, decide_eq_false (pk_ne_nil _ _)]
  simp only [mstep, mstate, firstFrame_delimit, afterFrame_delimit, shiftBits_enc, hn,
    List.singleton_append]
  rw [rowsBits_cons, firstFrame_delimit, afterFrame_delimit, ← rstate, rowRes_rstate,
    bit2_cons_cons, bit2_cons_cons]
  simp

/-- Flag after the matrix loop. -/
def mRun : CTree → List (List Bool) → List Bool → Bool → Bool
  | _, [], _, f => f
  | t, r :: rows, k, f => mRun (t.shift false) rows k
      (f && ((rowRun t r k true).2 && (rowRun t r k true).1.all fun b => !b))

theorem mstep_iterate (t : CTree) (rows : List (List Bool)) (k : List Bool) (f : Bool) (e : ℕ) :
    mstep^[rows.length + e] (mstate t rows k f) =
      mstate ((CTree.shift false)^[rows.length + e] t) [] k (mRun t rows k f) := by
  induction rows generalizing t f with
  | nil =>
    induction e generalizing t with
    | zero => rfl
    | succ e ih =>
      simp only [List.length_nil, Nat.zero_add] at ih ⊢
      rw [Function.iterate_succ_apply, mstep_nil, ih, ← Function.iterate_succ_apply]
      rfl
  | cons r rows ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, mstep_cons, ih,
      Function.iterate_succ_apply]
    rfl

theorem mRun_false (t : CTree) (rows : List (List Bool)) (k : List Bool) :
    mRun t rows k false = false := by
  induction rows generalizing t with
  | nil => rfl
  | cons r rows ih => simp [mRun, ih]

theorem mRun_spec (t : CTree) (rows : List (List Bool)) (k : List Bool) :
    mRun t rows k true = true ↔ ∀ (x : ℕ) (hx : x < rows.length), rows[x].length = bitsVal k ∧
      ∀ (y : ℕ) (hy : y < rows[x].length),
        ((CTree.shift true)^[y] ((CTree.shift false)^[x] t)).evalH = rows[x][y] := by
  induction rows generalizing t with
  | nil => simp [mRun]
  | cons r rows ih =>
    simp only [mRun, Bool.true_and]
    cases h : ((rowRun t r k true).2 && (rowRun t r k true).1.all fun b => !b)
    · rw [mRun_false]
      simp only [Bool.false_eq_true, false_iff, not_forall]
      refine ⟨0, by simp, fun h0 => ?_⟩
      have := (rowRun_spec t r k).mpr ⟨h0.1, fun i hi => h0.2 i hi⟩
      simp_all
    · rw [ih]
      have hr := (rowRun_spec t r k).mp h
      constructor
      · intro hall x hx
        cases x with
        | zero => exact ⟨hr.1, fun y hy => hr.2 y hy⟩
        | succ x =>
          have := hall x (by simpa using hx)
          simpa [Function.iterate_succ_apply, CTree.shift_shift_comm] using this
      · intro hall x hx
        have := hall (x + 1) (by simpa using hx)
        simpa [Function.iterate_succ_apply] using this

/-- Run the matrix loop for `3 |s| + 1` steps. -/
def mIter (s : List Bool) : List Bool := mstep^[3 * s.length + 1] s

theorem length_rowsBits_ge (rows : List (List Bool)) : rows.length ≤ (rowsBits rows).length := by
  induction rows with
  | nil => rfl
  | cons r rows ih => rw [rowsBits_cons, length_pk]; simp; omega

theorem mIter_mstate (t : CTree) (rows : List (List Bool)) (k : List Bool) :
    afterFrame (afterFrame (afterFrame (mIter (mstate t rows k true)))) = [mRun t rows k true] := by
  have hN : rows.length ≤ 3 * (mstate t rows k true).length + 1 := by
    have := length_rowsBits_ge rows
    simp only [mstate, length_pk]
    omega
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hN
  rw [mIter, he, mstep_iterate]
  simp [mstate]

end Verifier

/-! ### Membership in NP -/

section NP

open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan polyAppend unframeBits
  unframeBits_encode polyBlocks polyEncoded polyUndelimitIsSome)
open Cslib.Complexity.DenseSAT.Converter (encSnd encFst)
open MetaMathlibExt.ComplexityTheory

/-- `[true]` when the first frame is complete. -/
def frameOK (u : List Bool) : List Bool := [(undelimit u).isSome]

/-- `[true]` exactly on `pk N (pk (rowsBits rows) Kb)` with `Kb ≠ []`. -/
def okX (x : List Bool) : List Bool :=
  bit2 (· && ·) (frameOK x ++ bit2 (· && ·) (frameOK (afterFrame x) ++
    bit2 (fun a z => a && !z) (rowsOK (firstFrame (afterFrame x)) ++
      isNil (afterFrame (afterFrame x)))))

theorem okX_iff (x : List Bool) : (okX x).headD false = true ↔
    ∃ N rows Kb, x = pk N (pk (rowsBits rows) Kb) ∧ Kb ≠ [] := by
  constructor
  · intro h
    simp only [okX, frameOK, List.singleton_append, bit2_cons, rowsOK_eq, isNil_eq,
      List.headD_cons, Bool.and_eq_true, Option.isSome_iff_exists, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at h
    obtain ⟨⟨⟨N, x₁⟩, h₁⟩, ⟨⟨Rr, Kb⟩, h₂⟩, h₃, h₄⟩ := h
    rw [Cslib.CookLevin.undelimit_eq_some_iff] at h₁
    subst h₁
    change undelimit (afterFrame (pk N x₁)) = _ at h₂
    rw [afterFrame_delimit, Cslib.CookLevin.undelimit_eq_some_iff] at h₂
    subst h₂
    change (firstFrame (afterFrame (pk N (pk Rr Kb)))).foldl rsStep .closed = .closed at h₃
    change ¬ afterFrame (afterFrame (pk N (pk Rr Kb))) = [] at h₄
    simp only [firstFrame_delimit, afterFrame_delimit] at h₃ h₄
    obtain ⟨rows, rfl⟩ := exists_rows_of_rs Rr h₃
    exact ⟨N, rows, Kb, rfl, h₄⟩
  · rintro ⟨N, rows, Kb, rfl, hK⟩
    have hu : ∀ a b : List Bool, undelimit (pk a b) = some (a, b) := undelimit_delimit
    simp [okX, frameOK, hu, firstFrame_delimit, afterFrame_delimit, rowsOK_eq, isNil_eq, bit2_cons,
      foldl_rsStep_rows, hK]

/-- The verifier on `pk x w`. -/
def core (v : List Bool) : List Bool :=
  bit2 (· && ·) (okX (firstFrame v) ++ bit2 (· && ·) (wfBits (afterFrame v) ++
    bit2 (· && ·) (depthRes (pk (specBits (afterFrame v))
        (pk (normalizeNat (afterFrame (afterFrame (firstFrame v)))) [false])) ++
      afterFrame (afterFrame (afterFrame (mIter (pk (afterFrame v)
        (pk (firstFrame (afterFrame (firstFrame v)))
          (pk (normalizeNat (firstFrame (firstFrame v))) [true])))))))))

theorem core_pk (x w : List Bool) : (core (pk x w)).headD false =
    ((okX x).headD false && ((wfBits w).headD false &&
      ((depthRes (pk (specBits w) (pk (normalizeNat (afterFrame (afterFrame x))) [false]))).headD
          false &&
        (afterFrame (afterFrame (afterFrame (mIter (pk w (pk (firstFrame (afterFrame x))
          (pk (normalizeNat (firstFrame x)) [true]))))))).headD false)))
    := by
  rw [core, firstFrame_delimit, afterFrame_delimit, okX, bit2_eq_singleton _ (frameOK x ++ _),
    ← okX, wfBits_eq, depthRes, bit2_eq_singleton _ (isLeaf _ ++ _), ← depthRes]
  simp [bit2_cons]

theorem sound (x w : List Bool) (h : (core (pk x w)).headD false = true) :
    ∃ n rows K, bitDecode (α := CommunicationComplexityInstance) x = some (n, rows, K) ∧
      WellFormed (n, rows, K) ∧ CommunicationComplexityFeasible (n, rows, K) := by
  rw [core_pk] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hx, hw, hd, hm⟩ := h
  obtain ⟨N, rows, Kb, rfl, hK⟩ := (okX_iff x).mp hx
  rw [wfBits_eq] at hw
  obtain ⟨ns, rfl⟩ := exists_nodes_of_wf w (by simpa using hw)
  simp only [firstFrame_delimit, afterFrame_delimit, specBits_nodes] at hd hm
  obtain ⟨t, rfl⟩ := exists_tree_of_depthRes ns _ false hd
  change (depthRes (dstate t (normalizeNat Kb) false)).headD false = true at hd
  rw [depthRes_dstate, bitsVal_normalizeNat] at hd
  change
    (afterFrame (afterFrame (afterFrame (mIter (mstate t rows (normalizeNat N) true))))).headD
      false = true at hm
  rw [mIter_mstate, List.headD_cons, mRun_spec, bitsVal_normalizeNat] at hm
  refine ⟨Computability.decodeNat N, rows, Computability.decodeNat Kb,
    (decode_instance _ _ _ _).mpr ⟨N, Kb, rfl, rfl, rfl⟩, ⟨fun r hr => ?_, ?_⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    exact (hm i hi).1
  · exact Nat.pos_of_ne_zero fun h0 => hK ((decodeNat_eq_zero_iff Kb).mp h0)
  · refine ⟨t.toProtocol _ _, by rw [CTree.depth_toProtocol]; simpa using hd, fun x y => ?_⟩
    rw [CTree.eval_toProtocol, ← CTree.evalH_shift_iterate]
    have hy : (y : ℕ) < rows[(x : ℕ)].length := by rw [(hm x x.2).1]; exact y.2
    rw [(hm x x.2).2 y hy]
    simp [entry, List.getD_eq_getElem?_getD, hy]

theorem length_rowsBits (rows : List (List Bool)) (n : ℕ) (h : ∀ r ∈ rows, r.length = n) :
    (rowsBits rows).length = rows.length * (6 * n + 1) := by
  induction rows with
  | nil => simp [rowsBits]
  | cons r rows ih =>
    have hl : (encSnd r).length = 3 * r.length := by
      rw [← Cslib.Complexity.DenseSAT.Converter.bitEncode_list, length_bitEncode_bits]
    rw [rowsBits_cons, length_pk, hl, ih fun r' hr' => h r' (List.mem_cons_of_mem _ hr'),
      h r (List.mem_cons_self ..), List.length_cons]
    ring

theorem complete (x : List Bool) (n K : ℕ) (rows : List (List Bool))
    (hx : bitDecode (α := CommunicationComplexityInstance) x = some (n, rows, K))
    (hwf : WellFormed (n, rows, K)) (hf : CommunicationComplexityFeasible (n, rows, K)) :
    ∃ w : List Bool, w.length ≤ 10 * (x.length + 1) ^ 2 ∧ (core (pk x w)).headD false = true := by
  obtain ⟨N, Kb, rfl, rfl, rfl⟩ := (decode_instance _ _ _ _).mp hx
  obtain ⟨P, hPd, hPe⟩ := hf
  obtain ⟨t, htd, hte, htl⟩ := exists_small_tree P
  dsimp only at hPd hPe htl hte
  have hK : Kb ≠ [] := fun h => by
    have h2 := hwf.2
    dsimp only at h2
    rw [h, (decodeNat_eq_zero_iff []).mpr rfl] at h2
    exact absurd h2 (lt_irrefl 0)
  refine ⟨t.enc, ?_, ?_⟩
  · have hlen := length_rowsBits rows _ hwf.1
    have hx : 2 * (rows.length * (6 * Computability.decodeNat N + 1)) ≤
        (delimit N ++ (delimit (rowsBits rows) ++ Kb)).length := by
      simp only [List.length_append, length_delimit, hlen]; omega
    generalize (delimit N ++ (delimit (rowsBits rows) ++ Kb)).length = L at hx ⊢
    generalize rows.length = m at hx htl
    generalize Computability.decodeNat N = n at hx htl
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add] at htl ⊢
      nlinarith
    · have h₁ : m ≤ L := by nlinarith
      have h₂ : n ≤ L := by nlinarith
      have h₃ : m * n ≤ L := by nlinarith
      nlinarith
  · change (core (pk (pk N (pk (rowsBits rows) Kb)) t.enc)).headD false = true
    rw [core_pk]
    simp only [firstFrame_delimit, afterFrame_delimit, specBits_enc, Bool.and_eq_true]
    refine ⟨(okX_iff _).mpr ⟨N, rows, Kb, rfl, hK⟩, ?_, ?_, ?_⟩
    · rw [wfBits_eq, CTree.enc, foldl_wfStep_nodes]; rfl
    · change (depthRes (dstate t (normalizeNat Kb) false)).headD false = true
      rw [depthRes_dstate, bitsVal_normalizeNat]
      simpa using htd.trans hPd
    · change
        (afterFrame (afterFrame (afterFrame (mIter (mstate t rows (normalizeNat N) true))))).headD
          false = true
      rw [mIter_mstate, List.headD_cons, mRun_spec, bitsVal_normalizeNat]
      intro i hi
      have hl : rows[i].length = Computability.decodeNat N := hwf.1 _ (List.getElem_mem hi)
      refine ⟨hl, fun j hj => ?_⟩
      rw [CTree.evalH_shift_iterate]
      have := hte ⟨i, hi⟩ ⟨j, hl ▸ hj⟩
      simp only at this
      rw [this, hPe]
      simp [entry, List.getD_eq_getElem?_getD, hj]


/-! #### Polynomial time -/

theorem length_bit2 (op : Bool → Bool → Bool) (u : List Bool) : (bit2 op u).length = 1 := by
  rw [bit2_eq_singleton]; rfl

theorem length_isLeaf (u : List Bool) : (isLeaf u).length = 1 := by
  obtain ⟨a, ha⟩ := isLeaf_singleton u; rw [ha]; rfl

theorem polyBit2One (op : Bool → Bool → Bool) : IsPolyTime (bit2 op) := polyScan _ _ _

theorem isPolyTime_core : IsPolyTime core := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hRed : IsPolyTime redBits := polyScan _ _ _
  have hSpec : IsPolyTime specBits := polyScan _ _ _
  have hShift : ∀ o₀, IsPolyTime (shiftBits o₀) := fun _ => polyScan _ _ _
  have hDec : IsPolyTime condDec := polyScan _ _ _
  have hNil : IsPolyTime isNil := polyScan _ _ _
  have hZero : IsPolyTime isZero := polyScan _ _ _
  have hLeaf : IsPolyTime isLeaf := polyScan _ _ _
  have hNorm : IsPolyTime normalizeNat :=
    Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hWf : IsPolyTime wfBits := polyScan _ _ _
  have hRows : IsPolyTime rowsOK := polyScan _ _ _
  have hFrame : IsPolyTime frameOK := polyUndelimitIsSome.comp isPolyTime_singleton
  have hConst : ∀ c : List Bool, IsPolyTime (fun _ : List Bool => c) := fun c => by
    have h : scan (fun (_ : Unit) _ => ((), [])) (fun _ => c) () = fun _ => c := by
      funext u; exact scan_silent' _ _ (fun _ _ => rfl) _ _
    exact h ▸ polyScan _ _ _
  have hEval : IsPolyTime evalBits := polyIter hRed 0 fun u => by simpa using length_redBits u
  -- the depth check
  have hD : IsPolyTime dstep :=
    polyPack (hF.comp hRed)
      (polyPack ((polyAppend (hF.comp hLeaf) (hA.comp hF)).comp hDec)
      (polyBit2 _ (hA.comp hA) (polyBit2 _ (hF.comp hLeaf)
        ((hA.comp hF).comp hZero))))
  have hDI : IsPolyTime dIter := polyIter hD 5 fun u => by
    have h₁ := length_frames u
    have h₂ := length_frames (afterFrame u)
    have h₃ := length_redBits (firstFrame u)
    have h₄ := length_condDec_le (isLeaf (firstFrame u) ++ firstFrame (afterFrame u))
    simp only [List.length_append, length_isLeaf] at h₄
    simp only [dstep, length_pk, length_bit2]
    omega
  have hDR : IsPolyTime depthRes :=
    polyBit2 _ (hDI.comp (hF.comp hLeaf)) (hDI.comp (hA.comp hA))
  -- the row loop
  have hCell :
      IsPolyTime (fun s => cellOK (firstFrame s) (firstFrame (firstFrame (afterFrame s)))) :=
    (polyAppend ((hF.comp hSpec).comp (hEval.comp (polyBit2One _)))
      ((hA.comp hF).comp hF)).comp (polyBit2One _)
  have hR : IsPolyTime rstep :=
    polyPack (hF.comp (hShift true)) (polyPack ((hA.comp hF).comp hA)
      (polyPack ((polyAppend ((hA.comp hF).comp hNil)
        ((hA.comp hA).comp hF)).comp hDec)
        (polyBit2 _ ((hA.comp hA).comp hA) (polyBit2 _ ((hA.comp hF).comp hNil)
          (polyBit2 _ (((hA.comp hA).comp hF).comp hZero) hCell)))))
  have hRI : IsPolyTime rIter := polyIter hR 6 fun u => by
    have h₁ := length_frames u
    have h₂ := length_frames (afterFrame u)
    have h₃ := length_frames (afterFrame (afterFrame u))
    have h₄ := length_shiftBits true (firstFrame u)
    have h₅ := length_afterFrame_le (firstFrame (afterFrame u))
    have h₆ := length_condDec_le
      (isNil (firstFrame (afterFrame u)) ++ firstFrame (afterFrame (afterFrame u)))
    have h₇ : (isNil (firstFrame (afterFrame u))).length = 1 := by rw [isNil_eq]; rfl
    simp only [List.length_append, h₇] at h₆
    simp only [rstep, length_pk, length_bit2]
    omega
  have hRR : IsPolyTime rowRes :=
    polyBit2 _ (hRI.comp ((hA.comp hA).comp hA))
      (hRI.comp (((hA.comp hA).comp hF).comp hZero))
  -- the matrix loop
  have hM : IsPolyTime mstep :=
    polyPack (hF.comp (hShift false)) (polyPack ((hA.comp hF).comp hA)
      (polyPack ((hA.comp hA).comp hF)
        (polyBit2 _ ((hA.comp hA).comp hA) (polyBit2 _ ((hA.comp hF).comp hNil)
          ((polyPack hF (polyPack ((hA.comp hF).comp hF)
            (polyPack ((hA.comp hA).comp hF) (hConst [true])))).comp hRR)))))
  have hMI : IsPolyTime mIter := polyIter hM 4 fun u => by
    have h₁ := length_frames u
    have h₂ := length_frames (afterFrame u)
    have h₃ := length_frames (afterFrame (afterFrame u))
    have h₄ := length_shiftBits false (firstFrame u)
    have h₅ := length_afterFrame_le (firstFrame (afterFrame u))
    simp only [mstep, length_pk, length_bit2]
    omega
  -- the whole check
  have hX : IsPolyTime okX :=
    polyBit2 _ hFrame (polyBit2 _ (hA.comp hFrame) (polyBit2 _ ((hA.comp hF).comp hRows)
      ((hA.comp hA).comp hNil)))
  exact polyBit2 _ (hF.comp hX) (polyBit2 _ (hA.comp hWf)
    (polyBit2 _ ((polyPack (hA.comp hSpec) (polyPack (((hF.comp hA).comp hA).comp hNorm)
      (hConst [false]))).comp hDR)
      ((polyPack hA (polyPack ((hF.comp hA).comp hF)
        (polyPack ((hF.comp hF).comp hNorm) (hConst [true])))).comp
          (hMI.comp ((hA.comp hA).comp hA)))))

/-- The NP verifier: `core` on the instance and the certificate. -/
def verifier (p : List Bool × List Bool) : Bool := (core (pk p.1 p.2)).headD false

theorem isPolyTime_verifier : IsPolyTime verifier := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  refine polyEncoded (f := fun s => core (pk (unframeBits (firstFrame s))
    (unframeBits (afterFrame s))))
    ((polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp isPolyTime_core)
    fun p => ?_
  change core (pk (unframeBits (firstFrame (delimit (bitEncode p.1) ++ bitEncode p.2)))
    (unframeBits (afterFrame (delimit (bitEncode p.1) ++ bitEncode p.2)))) = [verifier p]
  simp only [firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  exact bit2_eq_singleton _ _

end NP

end Verification

open Verification in
/-- **COMMUNICATION COMPLEXITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem communicationComplexity_mem_NP :
    communicationComplexityDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verifier, isPolyTime_verifier, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  constructor
  · intro h
    unfold communicationComplexityDec at h
    split at h
    · rename_i i hi
      obtain ⟨n, rows, K⟩ := i
      have hc := of_decide_eq_true h
      exact complete x n K rows hi hc.1 hc.2
    · cases h
  · rintro ⟨w, -, hw⟩
    obtain ⟨n, rows, K, hd, hwf, hf⟩ := sound x w hw
    unfold communicationComplexityDec
    rw [hd]
    exact decide_eq_true ⟨hwf, hf⟩

end MetaMathlibExt.Complexity.NPComplete.CommunicationComplexity
