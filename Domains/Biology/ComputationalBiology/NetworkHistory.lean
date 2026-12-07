/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.WithBot
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith

/-!
# Valid network histories and blocking loops

Nodes (genes or proteins) descend from ancestral nodes by duplications, encoded in a binary
duplication forest whose leaves are labeled Present or Absent, and interactions are gained and
lost by flip edges between forest nodes. Such a network history is valid when its nodes and flips
can be given times at which every flip happens while both of its endpoints exist. Validity is
characterized combinatorially: a history is valid exactly when it has no blocking loop.

## Main definitions

- `DuplicationForest`: a finite forest, given by its parent map, in which every internal node has
  exactly two children and each leaf is Present or Absent.
- `History`: a duplication forest together with its flip edges, a graph of non-tree edges.
- `History.graph`: the network a history constructs on its Present leaves.
- `History.IsValid`: the history admits creation, duplication and flip times.
- `History.IsBlockingLoop`: `k` distinct flip edges `{u i, v i}` with `u (i + 1)` a proper
  ancestor of `v i`, indices modulo `k`.

## Main results

- `History.isValid_iff_forall_not_isBlockingLoop`: a network history is valid if and only if it
  has no blocking loop of any length `k ≥ 1`.

## References

R. Patro, E. Sefer, J. Malin, G. Marçais, S. Navlakha and C. Kingsford, *Parsimonious
reconstruction of network evolution*, Algorithms for Molecular Biology 7 (2012), 25, Methods,
"A framework for representing network histories", Eqs. (1)–(3) and Proposition 1.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.NetworkHistory

open Relation

/-- **Duplication forest** (Patro et al., *Algorithms Mol. Biol.* 7 (2012), 25, Methods). Finitely
many nodes, each with at most one parent (`parent u = some p`), such that following parents always
ends at a root. An internal node `u` duplicates into exactly two children `u_L ≠ u_R` and then
ceases to exist. The leaves labeled Present form the set `present`; the other leaves are Absent
(lost). -/
structure DuplicationForest (V : Type*) where
  /-- The parent of a node, `none` at a root. -/
  parent : V → Option V
  /-- Following parents always ends at a root. -/
  wellFounded : WellFounded fun u v => parent v = some u
  /-- An internal node has exactly two children. -/
  two_children : ∀ u, (∃ v, parent v = some u) →
    ∃ a b, a ≠ b ∧ ∀ v, parent v = some u ↔ v = a ∨ v = b
  /-- The leaves labeled Present. -/
  present : Set V
  /-- Only leaves are labeled Present. -/
  present_isLeaf : ∀ u ∈ present, ∀ v, parent v ≠ some u
  /-- There are finitely many nodes. -/
  finite : Finite V

/-- **Network history** (Patro et al., *Algorithms Mol. Biol.* 7 (2012), 25, Methods). A duplication
forest together with its flip edges: non-tree edges `{u, v}` between forest nodes, each toggling the
interaction between the lineages of `u` and `v`. -/
structure History (V : Type*) extends DuplicationForest V where
  /-- The flip edges. -/
  flips : SimpleGraph V
  /-- A flip edge is not a tree edge. -/
  flips_nontree : ∀ u v, flips.Adj u v → parent v ≠ some u

namespace History

variable {V : Type*} (H : History V)

/-- The set of flip edges joining a node of the path `P_u` from `u` to its root to a node of the
path `P_v` from `v` to its root. -/
private def joining (u v : V) : Set (Sym2 V) :=
  {e | e ∈ H.flips.edgeSet ∧ ∃ a b, ReflTransGen (fun x y => H.parent y = some x) a u ∧
    ReflTransGen (fun x y => H.parent y = some x) b v ∧ e = s(a, b)}

private theorem joining_comm (u v : V) : H.joining u v = H.joining v u := by
  ext e
  constructor <;>
  · rintro ⟨he, a, b, ha, hb, rfl⟩
    exact ⟨he, b, a, hb, ha, Sym2.eq_swap⟩

/-- **Graph constructed by a network history** (Patro et al., *Algorithms Mol. Biol.* 7 (2012), 25,
Methods). Its vertices are the Present leaves, and two distinct Present leaves `u` and `v` interact
exactly when an odd number of flip edges join a node of the path `P_u` from `u` to its root to a
node of the path `P_v` from `v` to its root. A history constructs a graph `G` on its Present leaves
when `G` is this graph. -/
def graph : SimpleGraph H.present where
  Adj u v := u ≠ v ∧ Odd {e | e ∈ H.flips.edgeSet ∧ ∃ a b,
    ReflTransGen (fun x y => H.parent y = some x) a u ∧
    ReflTransGen (fun x y => H.parent y = some x) b v ∧ e = s(a, b)}.ncard
  symm := ⟨fun u v h => ⟨h.1.symm, by
    have h₂ : Odd (H.joining u v).ncard := h.2
    change Odd (H.joining v u).ncard
    rwa [joining_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Valid network history** (Patro et al., *Algorithms Mol. Biol.* 7 (2012), 25, Methods,
Eqs. (1) and (2)). There are creation times `c u` and duplication times `d u` with `c u < d u` for
every node, where `d u = ⊤` (`∞`) exactly for the Present leaves and `d u = c v` for each child `v`
of `u`, and a time `t {u, w}` for every flip edge with `c u ≤ t {u, w} < d u` and
`c w ≤ t {u, w} < d w`: each interaction event happens while both of its endpoints exist. -/
def IsValid : Prop :=
  ∃ (c : V → ℝ) (d : V → WithTop ℝ) (t : Sym2 V → ℝ),
    (∀ u, (c u : WithTop ℝ) < d u) ∧
    (∀ u, d u = ⊤ ↔ u ∈ H.present) ∧
    (∀ u v, H.parent v = some u → d u = c v) ∧
    ∀ u w, H.flips.Adj u w →
      (c u ≤ t s(u, w) ∧ (t s(u, w) : WithTop ℝ) < d u) ∧
      (c w ≤ t s(u, w) ∧ (t s(u, w) : WithTop ℝ) < d w)

/-- **Blocking loop** (Patro et al., *Algorithms Mol. Biol.* 7 (2012), 25, Methods). A `k`-blocking
loop is a set of `k` flip edges `{u i, v i}`, `i : Fin k`, pairwise distinct, such that `u (i + 1)`
is a proper ancestor of `v i` in the forest for every `i`, the index `i + 1` taken modulo `k`
(`finRotate k i`). -/
def IsBlockingLoop (k : ℕ) (u v : Fin k → V) : Prop :=
  (∀ i, H.flips.Adj (u i) (v i)) ∧ Function.Injective (fun i => s(u i, v i)) ∧
    ∀ i, TransGen (fun x y => H.parent y = some x) (u (finRotate k i)) (v i)

/-! ### Proof of the characterization -/

/-- Proper ancestry. -/
private abbrev Anc : V → V → Prop := TransGen fun x y => H.parent y = some x

private theorem anc_irrefl (x : V) : ¬ H.Anc x x :=
  (H.wellFounded.transGen).irrefl.irrefl x

/-- A cyclic sequence of flip edges along which `u (i + 1)` is a proper ancestor of `v i`, given
by functions on `ℕ` of which the first `k` values count; the edges need not be distinct. -/
private def IsChain (k : ℕ) (u v : ℕ → V) : Prop :=
  (∀ i < k, H.flips.Adj (u i) (v i)) ∧ (∀ i, i + 1 < k → H.Anc (u (i + 1)) (v i)) ∧
    H.Anc (u 0) (v (k - 1))

/-- Along a proper ancestor, duplication comes no later than creation. -/
private theorem dup_le_create {c : V → ℝ} {d : V → WithTop ℝ} (hc : ∀ u, (c u : WithTop ℝ) < d u)
    (hd : ∀ u v, H.parent v = some u → d u = c v) {x y : V} (h : H.Anc x y) :
    d x ≤ c y := by
  induction h with
  | single h => exact (hd _ _ h).le
  | tail _ h ih => exact (ih.trans (hc _).le).trans (hd _ _ h).le

/-- A valid history has no chain of flip edges of positive length. -/
private theorem not_isChain_of_isValid (hH : H.IsValid) {k : ℕ} (hk : 1 ≤ k) (u v : ℕ → V) :
    ¬ H.IsChain k u v := by
  obtain ⟨c, d, t, hc, -, hd, ht⟩ := hH
  rintro ⟨hadj, hstep, hclose⟩
  -- Along the chain, the duplication times of the `u i` decrease strictly.
  have key : ∀ i < k, ∀ j, H.Anc (u j) (v i) → d (u j) < d (u i) := fun i hi j hj =>
    calc d (u j) ≤ c (v i) := H.dup_le_create hc hd hj
      _ ≤ t s(u i, v i) := by exact_mod_cast (ht _ _ (hadj i hi)).2.1
      _ < d (u i) := (ht _ _ (hadj i hi)).1.2
  obtain ⟨i, hi, hmin⟩ := (Finset.range k).exists_min_image (fun i => d (u i))
    ⟨0, Finset.mem_range.2 hk⟩
  rw [Finset.mem_range] at hi
  by_cases hlast : i + 1 < k
  · exact (key i hi (i + 1) (hstep i hlast)).not_ge (hmin _ (Finset.mem_range.2 hlast))
  · have hi' : i = k - 1 := by omega
    subst hi'
    exact (key _ hi 0 hclose).not_ge (hmin _ (Finset.mem_range.2 hk))

private theorem val_finRotate {k : ℕ} (i : Fin k) :
    ((finRotate k i : Fin k) : ℕ) = if (i : ℕ) + 1 < k then (i : ℕ) + 1 else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := i.2; omega⟩
  rw [coe_finRotate]
  split_ifs with h₁ h₂ h₂ <;> simp_all [Fin.ext_iff]
  omega

/-- A segment of a chain that closes up is a chain. -/
private theorem isChain_segment {k : ℕ} {u v : ℕ → V} (h : H.IsChain k u v) {s n : ℕ}
    (hsn : s + n ≤ k) (hclose : H.Anc (u s) (v (s + (n - 1)))) :
    H.IsChain n (fun i => u (s + i)) (fun i => v (s + i)) :=
  ⟨fun i hi => h.1 _ (by omega), fun i hi => by simpa [add_assoc] using h.2.1 (s + i) (by omega),
    by simpa using hclose⟩

/-- A chain of positive length contains a blocking loop: a shortest chain has distinct edges. -/
private theorem exists_isBlockingLoop_of_isChain {k : ℕ} (hk : 1 ≤ k) {u v : ℕ → V}
    (h : H.IsChain k u v) : ∃ k, 1 ≤ k ∧ ∃ u v : Fin k → V, H.IsBlockingLoop k u v := by
  classical
  have hex : ∃ k, 1 ≤ k ∧ ∃ u v : ℕ → V, H.IsChain k u v := ⟨k, hk, u, v, h⟩
  obtain ⟨hk₀, u, v, h⟩ := Nat.find_spec hex
  set k := Nat.find hex
  have hmin : ∀ n, 1 ≤ n → n < k → ∀ u v : ℕ → V, ¬ H.IsChain n u v :=
    fun n hn hnk u v hc => Nat.find_min hex hnk ⟨hn, u, v, hc⟩
  obtain ⟨hadj, hstep, hclose⟩ := h
  refine ⟨k, hk₀, fun i => u i, fun i => v i, fun i => hadj i i.2, ?_, fun i => ?_⟩
  · intro i j hij
    by_contra hne
    -- Two equal edges of a shortest chain would close up a shorter chain.
    wlog hlt : (i : ℕ) < j generalizing i j
    · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Fin.val_ne_of_ne hne).symm)
    have hjk := j.2
    rcases Sym2.eq_iff.1 hij with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · -- Same orientation: the segment from `i` to `j - 1` closes up.
      simp only at hu
      refine hmin (j - i) (by omega) (by omega) _ _ (isChain_segment H ⟨hadj, hstep, hclose⟩
        (s := i) (n := j - i) (by omega) ?_)
      have h₂ := hstep (j - 1) (by omega)
      rw [show (j : ℕ) - 1 + 1 = j by omega] at h₂
      rw [show (i : ℕ) + (j - i - 1) = j - 1 by omega, hu]
      exact h₂
    · -- Opposite orientation: the segment from `i + 1` to `j - 1` closes up.
      simp only at hu hv
      have h₁ := hstep i (by omega)
      rw [hv] at h₁
      have hij2 : (i : ℕ) + 1 < j := by
        by_contra hle
        rw [show (i : ℕ) + 1 = j by omega] at h₁
        exact H.anc_irrefl _ h₁
      refine hmin (j - i - 1) (by omega) (by omega) _ _ (isChain_segment H ⟨hadj, hstep, hclose⟩
        (s := i + 1) (n := j - i - 1) (by omega) ?_)
      have h₂ := hstep (j - 1) (by omega)
      rw [show (j : ℕ) - 1 + 1 = j by omega] at h₂
      rw [show (i : ℕ) + 1 + (j - i - 1 - 1) = j - 1 by omega]
      exact h₁.trans h₂
  · change H.Anc (u (finRotate k i : ℕ)) (v i)
    rw [val_finRotate]
    split_ifs with hi
    · exact hstep i hi
    · rwa [show (i : ℕ) = k - 1 by omega]

/-- The flip edges, oriented. -/
private abbrev Edge := {p : V × V // H.flips.Adj p.1 p.2}

/-- `T e e'`: the start of `e'` is a proper ancestor of the end of `e`. -/
private def T (e e' : H.Edge) : Prop := H.Anc e'.1.1 e.1.2

/-- A walk along `T` gives the edges of a chain. -/
private theorem exists_path {a b : H.Edge} (h : ReflTransGen H.T a b) :
    ∃ k, 1 ≤ k ∧ ∃ f : ℕ → H.Edge, f 0 = a ∧ f (k - 1) = b ∧
      ∀ i, i + 1 < k → H.T (f i) (f (i + 1)) := by
  classical
  induction h with
  | refl => exact ⟨1, le_rfl, fun _ => a, rfl, rfl, fun i hi => by omega⟩
  | @tail b c _ hbc ih =>
    obtain ⟨k, hk, f, h0, hk', hf⟩ := ih
    refine ⟨k + 1, by omega, fun i => if i < k then f i else c,
      by simp [show 0 < k by omega, h0], by simp, ?_⟩
    intro i hi
    rcases Nat.lt_or_ge (i + 1) k with h | h
    · simpa [h, show i < k by omega] using hf i h
    · have hik : i = k - 1 := by omega
      subst hik
      simpa [show k - 1 < k by omega, show ¬ k - 1 + 1 < k by omega, hk'] using hbc

/-- A cycle of `T` gives a chain of positive length. -/
private theorem exists_isChain_of_transGen {e : H.Edge} (h : TransGen H.T e e) :
    ∃ k, 1 ≤ k ∧ ∃ u v : ℕ → V, H.IsChain k u v := by
  obtain ⟨b, hab, hbe⟩ := TransGen.tail'_iff.1 h
  obtain ⟨k, hk, f, h0, hk', hf⟩ := H.exists_path hab
  refine ⟨k, hk, fun i => (f i).1.1, fun i => (f i).1.2, fun i _ => (f i).2, fun i hi => hf i hi,
    ?_⟩
  change H.T (f (k - 1)) (f 0)
  rw [h0, hk']
  exact hbe

/-- `B y x`: the node `x` must cease to exist before `y` does, as its parent or as the parent of
a flip partner of `y`. -/
private def B (y x : V) : Prop :=
  H.parent y = some x ∨ ∃ w, H.parent w = some x ∧ H.flips.Adj w y

/-- A walk along `B` climbs the forest or follows a walk along `T`. -/
private theorem walk_of_transGen_B {a b : V} (h : TransGen H.B a b) :
    H.Anc b a ∨ ∃ e₀ e₁ : H.Edge, ReflTransGen (fun x y => H.parent y = some x) e₀.1.1 a ∧
      ReflTransGen H.T e₀ e₁ ∧ H.Anc b e₁.1.2 := by
  induction h with
  | @single z hz =>
    rcases hz with hz | ⟨w, hw, hadj⟩
    · exact .inl (.single hz)
    · exact .inr ⟨⟨(a, w), hadj.symm⟩, ⟨(a, w), hadj.symm⟩, .refl, .refl, .single hw⟩
  | @tail y z _ hyz ih =>
    rcases hyz with hz | ⟨w, hw, hadj⟩
    · rcases ih with ih | ⟨e₀, e₁, h₀, h₁, h₂⟩
      · exact .inl (.head hz ih)
      · exact .inr ⟨e₀, e₁, h₀, h₁, .head hz h₂⟩
    · rcases ih with ih | ⟨e₀, e₁, h₀, h₁, h₂⟩
      · exact .inr ⟨⟨(y, w), hadj.symm⟩, ⟨(y, w), hadj.symm⟩, ih.to_reflTransGen, .refl, .single hw⟩
      · exact .inr ⟨e₀, ⟨(y, w), hadj.symm⟩, h₀, h₁.tail h₂, .single hw⟩

/-- Without a cycle of `T`, the relation `B` has no cycle. -/
private theorem not_transGen_B {x : V} (hT : ∀ e, ¬ TransGen H.T e e) : ¬ TransGen H.B x x := by
  intro h
  rcases H.walk_of_transGen_B h with h | ⟨e₀, e₁, h₀, h₁, h₂⟩
  · exact H.anc_irrefl x h
  · exact hT e₀ (TransGen.tail' h₁ (TransGen.trans_right h₀ h₂))

/-- Without a cycle of `B`, ranking each node by the number of nodes below it along `B` gives
valid times. -/
private theorem isValid_of_acyclic (hB : ∀ x, ¬ TransGen H.B x x) : H.IsValid := by
  classical
  have := H.finite
  let r : V → ℕ := fun x => {z | TransGen H.B x z}.ncard
  have hr : ∀ {x y}, H.B y x → r x < r y := fun hxy =>
    Set.ncard_lt_ncard ⟨fun _ hz => .head hxy hz, fun hsub => hB _ (hsub (.single hxy))⟩
      (Set.toFinite _)
  let c : V → ℝ := fun u => (H.parent u).elim (-1) fun p => (r p : ℝ)
  let d : V → WithTop ℝ := fun u => if u ∈ H.present then ⊤ else ((r u : ℝ) : WithTop ℝ)
  -- A node is created before the end of itself and of each of its flip partners.
  have key : ∀ w u, (w = u ∨ H.flips.Adj w u) → (c w : WithTop ℝ) < d u := by
    intro w u hwu
    by_cases hu : u ∈ H.present
    · simp [d, hu]
    · simp only [d, hu, ite_false, WithTop.coe_lt_coe]
      rcases hp : H.parent w with _ | p
      · simp only [c, hp, Option.elim_none]
        have := (r u).cast_nonneg (α := ℝ)
        linarith
      · simp only [c, hp, Option.elim_some, Nat.cast_lt]
        refine hr ?_
        rcases hwu with rfl | hadj
        · exact .inl hp
        · exact .inr ⟨w, hp, hadj⟩
  refine ⟨c, d, fun e => Sym2.lift ⟨fun a b => max (c a) (c b), fun a b => max_comm _ _⟩ e,
    fun u => key u u (.inl rfl), fun u => ?_, fun u v huv => ?_, fun u w huw => ?_⟩
  · by_cases hu : u ∈ H.present <;> simp [d, hu]
  · have hu : u ∉ H.present := fun h => H.present_isLeaf u h v huv
    simp [d, c, hu, huv]
  · simp only [Sym2.lift_mk, WithTop.coe_max]
    exact ⟨⟨le_max_left _ _, max_lt (key u u (.inl rfl)) (key w u (.inr huw.symm))⟩,
      ⟨le_max_right _ _, max_lt (key u w (.inr huw)) (key w w (.inl rfl))⟩⟩

/-- **Validity of network histories** (Patro et al., *Algorithms Mol. Biol.* 7 (2012), 25,
Proposition 1). A network history is valid, that is, its nodes and flip edges admit creation,
duplication and flip times with which every flip happens while both of its endpoints exist, if and
only if it contains no `k`-blocking loop for any `k ≥ 1`: no `k` distinct flip edges `{u i, v i}`
such that `u (i + 1)` is a proper ancestor of `v i` for every `i`, indices modulo `k`. -/
theorem isValid_iff_forall_not_isBlockingLoop :
    H.IsValid ↔ ∀ k, 1 ≤ k → ∀ u v : Fin k → V, ¬ H.IsBlockingLoop k u v := by
  constructor
  · rintro hH k hk u v ⟨hadj, -, hstep⟩
    refine H.not_isChain_of_isValid hH hk (fun i => if h : i < k then u ⟨i, h⟩ else u ⟨0, hk⟩)
      (fun i => if h : i < k then v ⟨i, h⟩ else v ⟨0, hk⟩) ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · simpa [hi] using hadj ⟨i, hi⟩
    · have := hstep ⟨i, by omega⟩
      rw [show finRotate k ⟨i, by omega⟩ = ⟨i + 1, hi⟩ from
        Fin.ext (by rw [val_finRotate]; simp [hi])] at this
      simpa [hi, show i < k by omega] using this
    · have := hstep ⟨k - 1, by omega⟩
      rw [show finRotate k ⟨k - 1, by omega⟩ = ⟨0, hk⟩ from
        Fin.ext (by rw [val_finRotate]; simp; omega)] at this
      simpa [show 0 < k by omega, show k - 1 < k by omega] using this
  · intro h
    refine H.isValid_of_acyclic fun x hx => ?_
    refine H.not_transGen_B (fun e he => ?_) hx
    obtain ⟨k, hk, u, v, hc⟩ := H.exists_isChain_of_transGen he
    obtain ⟨k', hk', u', v', hl⟩ := H.exists_isBlockingLoop_of_isChain hk hc
    exact h k' hk' u' v' hl

end History

end Domains.Biology.ComputationalBiology.NetworkHistory
