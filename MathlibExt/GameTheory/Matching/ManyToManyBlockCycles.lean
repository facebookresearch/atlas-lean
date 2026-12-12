/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.ManyToMany
import Mathlib.Tactic

/-!
# Blocks of many-to-many fixed points contain acceptance–rejection cycles

In a many-to-many matching market, an agent wants to add a partner if it would choose that partner
from its current partners and the new one. An acceptance–rejection cycle alternates workers and
firms, each wanting to add the next while not being wanted back. Echenique and Oviedo show that,
for substitutable preferences, every block of a matching in the fix-point set $\mathcal E(P)$ runs
through such a cycle, in links that the block creates.

## Main definitions

* `Matching.IsAcceptanceRejectionCycle`: an acceptance–rejection cycle for a matching.

## Main results

* `exists_isAcceptanceRejectionCycle_of_isBlock`: a block of a matching in $\mathcal E(P)$, for
  substitutable preferences, contains an acceptance–rejection cycle.

## Implementation notes

* A fixed point $\mu$ is a matching through `Matching.toPreMatching`, and "wants to add" is read
  off `choice`, as in main's `willingWorkers` and `willingFirms`.
* The proof follows Echenique and Oviedo's Section 13.2. One step, stated once for both sides,
  takes a member of the block that strictly prefers its new partners to a new partner that it
  wants to add, that does not want to add it back, and that strictly prefers its new partners.
  Alternating steps from worker to firm and back gives a map on the strictly improving workers of
  the block, a finite set, and a periodic point of that map closes the cycle.
* The page's last sentence, for setwise stable matchings when firms are substitutable and workers
  strongly substitutable, is not stated here.

## References

* F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*,
  Theoretical Economics 1 (2006), 233–273 (the published version, open access, the version read):
  Section 8, Definition 8.1 and Theorem 8.2 (p. 249), and Section 13.2 (pp. 267–268).
-/

@[expose] public section

namespace MathlibExt.GameTheory.ManyToManyMatching

open Finset MathlibExt.Order

namespace Matching

variable {W F : Type*} [DecidableEq W] [DecidableEq F] (m : Market W F)

/-- **Acceptance–rejection cycle.** In a many-to-many matching market with workers $W$, firms $F$
and preferences $P$, an agent $a$ wants to add an agent $b$ at a matching $\mu$ if
$b \in \mathrm{Ch}(\mu(a) \cup \{b\}, P(a))$, the most preferred subset of $\mu(a) \cup \{b\}$. For
$K \ge 1$, an alternating sequence $(w_0, f_0, w_1, f_1, \dots, w_K, f_K)$ of workers and firms with
$(w_0, f_0) = (w_K, f_K)$ is an acceptance–rejection cycle for $\mu$ if for every $k$ with
$0 \le k < K$, $w_k$ wants to add $f_k$, $f_k$ does not want to add $w_k$, $f_k$ wants to add
$w_{k+1}$, and $w_{k+1}$ does not want to add $f_k$.

Source: introduced here, for the acceptance-rejection cycles of F. Echenique and J. Oviedo, *A
theory of stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273,
Definition 8.1 (p. 249; the published version, open access, the version read), which are stated
there for finite sets of workers and firms; here $K \ge 1$. -/
def IsAcceptanceRejectionCycle (μ : Matching W F) (K : ℕ) (w : ℕ → W) (f : ℕ → F) : Prop :=
  0 < K ∧ w K = w 0 ∧ f K = f 0 ∧ ∀ k < K,
    f k ∈ choice (m.prefW (w k)) (insert (f k) (μ.firms (w k))) ∧
    w k ∉ choice (m.prefF (f k)) (insert (w k) (μ.workers (f k))) ∧
    w (k + 1) ∈ choice (m.prefF (f k)) (insert (w (k + 1)) (μ.workers (f k))) ∧
    f k ∉ choice (m.prefW (w (k + 1))) (insert (f k) (μ.firms (w (k + 1))))

end Matching

-- One step of Echenique and Oviedo's proof (Section 13.2), for either side of the market: a member
-- `a` of a block that strictly prefers its new partners has a new partner `b` in the block that it
-- wants to add, that does not want to add `a`, and that strictly prefers its own new partners.
private theorem exists_step {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (PA : A → StrictTotalOrder (Finset B)) (PB : B → StrictTotalOrder (Finset A))
    (μA : A → Finset B) (μB : B → Finset A) (μA' : A → Finset B) (μB' : B → Finset A)
    (hmem : ∀ a b, b ∈ μA a ↔ a ∈ μB b) (hmem' : ∀ a b, b ∈ μA' a ↔ a ∈ μB' b)
    (hsub : ∀ a, IsSubstitutable (PA a)) (hIR : ∀ a, choice (PA a) (μA a) = μA a)
    (hfix : ∀ b, μB b = choice (PB b) (univ.filter fun a => b ∈ choice (PA a) (insert b (μA a))))
    {A' : Finset A} {B' : Finset B} (hA' : ∀ a ∈ A', μA' a ⊆ B')
    (hB' : ∀ b ∈ B', μB' b = μB b ∨ (PB b).lt (μB' b) (μB b))
    {a : A} (haA : a ∈ A') (ha : (PA a).lt (μA' a) (μA a)) :
    ∃ b ∈ B', b ∈ μA' a ∧ b ∉ μA a ∧ b ∈ choice (PA a) (insert b (μA a)) ∧
      a ∉ choice (PB b) (insert a (μB b)) ∧ (PB b).lt (μB' b) (μB b) := by
  set S := μA a ∪ μA' a with hS
  -- The choice from the old and new partners together is not among the old partners.
  have hCnot : ¬choice (PA a) S ⊆ μA a := by
    intro hC
    have h1 : choice (PA a) (μA a) = choice (PA a) S := choice_eq_of_subset _ hC subset_union_left
    rw [hIR] at h1
    have hne : μA' a ≠ choice (PA a) S := by
      rw [← h1]
      intro h
      rw [h] at ha
      exact (PA a).irrefl _ ha
    have h2 := (choice_spec (PA a) S).2 (μA' a) subset_union_right hne
    rw [← h1] at h2
    exact (PA a).irrefl _ ((PA a).trans h2 ha)
  obtain ⟨b, hbC, hbnot⟩ := not_subset.1 hCnot
  have hbS : b ∈ S := choice_subset _ _ hbC
  have hb' : b ∈ μA' a := (mem_union.1 hbS).resolve_left hbnot
  have hwant : b ∈ choice (PA a) (insert b (μA a)) :=
    hsub a (μA a) S subset_union_left b (by rwa [insert_eq_of_mem hbS])
  have haB : a ∉ μB b := fun h => hbnot ((hmem a b).2 h)
  have haU : a ∈ univ.filter fun a' => b ∈ choice (PA a') (insert b (μA a')) :=
    mem_filter.2 ⟨mem_univ a, hwant⟩
  have hμU : μB b ⊆ univ.filter fun a' => b ∈ choice (PA a') (insert b (μA a')) := by
    rw [hfix b]
    exact choice_subset _ _
  have hnot : a ∉ choice (PB b) (insert a (μB b)) := by
    have heq : choice (PB b) (insert a (μB b)) =
        choice (PB b) (univ.filter fun a' => b ∈ choice (PA a') (insert b (μA a'))) :=
      choice_eq_of_subset _ (by rw [← hfix b]; exact subset_insert _ _) (insert_subset haU hμU)
    rw [heq, ← hfix b]
    exact haB
  have hstrict : (PB b).lt (μB' b) (μB b) := by
    rcases hB' b (hA' a haA hb') with h | h
    · exact absurd (h ▸ (hmem' a b).1 hb') haB
    · exact h
  exact ⟨b, hA' a haA hb', hb', hbnot, hwant, hnot, hstrict⟩

/-- **Every block of a many-to-many fixed point contains an acceptance–rejection cycle.** Let $W$ be
a finite set of workers and $F$ a finite set of firms, each agent $a$ with a strict preference
$P(a)$ over the subsets of the other side, $A \mathrel{R(a)} B$ meaning $A = B$ or
$A \mathrel{P(a)} B$, and $\mathrm{Ch}(S, P(a))$ the most preferred subset of $S$. Suppose every
$P(a)$ is substitutable: for all sets $S \subseteq S'$ and every $b$,
$b \in \mathrm{Ch}(S' \cup \{b\}, P(a))$ implies $b \in \mathrm{Ch}(S \cup \{b\}, P(a))$. Let $\mu$
be a matching in the fix-point set $\mathcal E(P)$: $\mu(f) = \mathrm{Ch}(U(f, \mu), P(f))$ and
$\mu(w) = \mathrm{Ch}(V(w, \mu), P(w))$ for every firm $f$ and worker $w$, where $U(f, \mu)$ is the
set of workers $w$ with $f \in \mathrm{Ch}(\mu(w) \cup \{f\}, P(w))$ and $V(w, \mu)$ the set of
firms $f$ with $w \in \mathrm{Ch}(\mu(f) \cup \{w\}, P(f))$. Let $\langle W', F', \mu' \rangle$ be a
block of $\mu$: sets $W' \subseteq W$ and $F' \subseteq F$, not both empty, and a matching $\mu'$
such that every agent $s$ of $W' \cup F'$ has its partners in $\mu'$ within $W' \cup F'$ and
$\mu'(s) \mathrel{R(s)} \mu(s)$, and some agent $s$ of $W' \cup F'$ has
$\mu'(s) \mathrel{P(s)} \mu(s)$.

An agent $a$ wants to add $b$ if $b \in \mathrm{Ch}(\mu(a) \cup \{b\}, P(a))$. Then there are
$K \ge 1$, workers $w_0, \dots, w_K$ in $W'$ and firms $f_0, \dots, f_K$ in $F'$ with
$(w_0, f_0) = (w_K, f_K)$ such that for every $k$ with $0 \le k < K$, $w_k$ wants to add $f_k$,
$f_k$ does not want to add $w_k$, $f_k$ wants to add $w_{k+1}$, $w_{k+1}$ does not want to add
$f_k$, and the pairs $(w_k, f_k)$ and $(w_{k+1}, f_k)$ are matched by $\mu'$ and not by $\mu$: an
acceptance–rejection cycle for $\mu$ in links of $\mu'$ that are not links of $\mu$.

Source: F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*,
Theoretical Economics 1 (2006), 233–273, Theorem 8.2 (p. 249; the published version, open access,
the version read), stated there for finite sets of workers and firms. -/
theorem exists_isAcceptanceRejectionCycle_of_isBlock {W F : Type*} [Fintype W] [Fintype F]
    [DecidableEq W] [DecidableEq F] (m : Market W F) (hW : ∀ w, IsSubstitutable (m.prefW w))
    (hF : ∀ f, IsSubstitutable (m.prefF f)) {μ : Matching W F}
    (hμ : μ.toPreMatching ∈ m.fixPointSet) {W' : Finset W} {F' : Finset F} {μ' : Matching W F}
    (hb : μ.IsBlock m W' F' μ') :
    ∃ (K : ℕ) (w : ℕ → W) (f : ℕ → F), μ.IsAcceptanceRejectionCycle m K w f ∧
      ∀ k < K, w k ∈ W' ∧ f k ∈ F' ∧ f k ∈ μ'.firms (w k) ∧ f k ∉ μ.firms (w k) ∧
        w (k + 1) ∈ μ'.workers (f k) ∧ w (k + 1) ∉ μ.workers (f k) := by
  classical
  obtain ⟨-, hbW, hbF, hstrict⟩ := hb
  have hT : m.operator μ.toPreMatching = μ.toPreMatching := hμ
  have hfixF : ∀ f, μ.workers f = choice (m.prefF f) (m.willingWorkers μ.toPreMatching f) :=
    fun f => by
      change μ.toPreMatching.workers f = _
      conv_lhs => rw [← hT]
      rfl
  have hfixW : ∀ w, μ.firms w = choice (m.prefW w) (m.willingFirms μ.toPreMatching w) :=
    fun w => by
      change μ.toPreMatching.firms w = _
      conv_lhs => rw [← hT]
      rfl
  have hIRW : ∀ w, choice (m.prefW w) (μ.firms w) = μ.firms w := fun w => by
    rw [hfixW w, choice_choice]
  have hIRF : ∀ f, choice (m.prefF f) (μ.workers f) = μ.workers f := fun f => by
    rw [hfixF f, choice_choice]
  -- The strictly improving members of the block, on each side.
  let IW := {w // w ∈ W' ∧ (m.prefW w).lt (μ'.firms w) (μ.firms w)}
  let IF := {f // f ∈ F' ∧ (m.prefF f).lt (μ'.workers f) (μ.workers f)}
  have hstepW : ∀ w : IW, ∃ f : IF, f.1 ∈ μ'.firms w.1 ∧ f.1 ∉ μ.firms w.1 ∧
      f.1 ∈ choice (m.prefW w.1) (insert f.1 (μ.firms w.1)) ∧
      w.1 ∉ choice (m.prefF f.1) (insert w.1 (μ.workers f.1)) := by
    rintro ⟨w, hwW', hw⟩
    obtain ⟨f, hfF', hf', hfnot, hwant, hnot, hfstrict⟩ := exists_step m.prefW m.prefF μ.firms
      μ.workers μ'.firms μ'.workers μ.mem_firms_iff μ'.mem_firms_iff hW hIRW hfixF
      (fun w hw => (hbW w hw).1) (fun f hf => (hbF f hf).2) hwW' hw
    exact ⟨⟨f, hfF', hfstrict⟩, hf', hfnot, hwant, hnot⟩
  have hstepF : ∀ f : IF, ∃ w : IW, w.1 ∈ μ'.workers f.1 ∧ w.1 ∉ μ.workers f.1 ∧
      w.1 ∈ choice (m.prefF f.1) (insert w.1 (μ.workers f.1)) ∧
      f.1 ∉ choice (m.prefW w.1) (insert f.1 (μ.firms w.1)) := by
    rintro ⟨f, hfF', hf⟩
    obtain ⟨w, hwW', hw', hwnot, hwant, hnot, hwstrict⟩ := exists_step m.prefF m.prefW μ.workers
      μ.firms μ'.workers μ'.firms (fun f w => (μ.mem_firms_iff w f).symm)
      (fun f w => (μ'.mem_firms_iff w f).symm) hF hIRF hfixW (fun f hf => (hbF f hf).1)
      (fun w hw => (hbW w hw).2) hfF' hf
    exact ⟨⟨w, hwW', hwstrict⟩, hw', hwnot, hwant, hnot⟩
  choose sW hsW using hstepW
  choose sF hsF using hstepF
  -- A strictly improving worker to start from.
  obtain ⟨w₀⟩ : Nonempty IW := by
    rcases hstrict with ⟨w, hw, h⟩ | ⟨f, hf, h⟩
    · exact ⟨⟨w, hw, h⟩⟩
    · exact ⟨sF ⟨f, hf, h⟩⟩
  -- Alternating steps define a map on the strictly improving workers, with a periodic point.
  let g : IW → IW := fun w => sF (sW w)
  obtain ⟨i, j, hij, hgij⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ => g^[k] w₀
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hgij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have hsucc : ∀ k, g^[i + (k + 1)] w₀ = sF (sW (g^[i + k] w₀)) := fun k => by
    rw [← add_assoc, Function.iterate_succ_apply']
  have hend : g^[i + (j - i)] w₀ = g^[i] w₀ := by
    rw [Nat.add_sub_cancel' hlt.le]
    exact hgij.symm
  refine ⟨j - i, fun k => (g^[i + k] w₀).1, fun k => (sW (g^[i + k] w₀)).1,
    ⟨by omega, ?_, ?_, fun k _ => ?_⟩, fun k _ => ?_⟩
  · change (g^[i + (j - i)] w₀).1 = (g^[i + 0] w₀).1
    rw [hend, add_zero]
  · change (sW (g^[i + (j - i)] w₀)).1 = (sW (g^[i + 0] w₀)).1
    rw [hend, add_zero]
  · obtain ⟨-, -, h1, h2⟩ := hsW (g^[i + k] w₀)
    obtain ⟨-, -, h3, h4⟩ := hsF (sW (g^[i + k] w₀))
    refine ⟨h1, h2, ?_, ?_⟩
    · beta_reduce
      rw [hsucc]
      exact h3
    · beta_reduce
      rw [hsucc]
      exact h4
  · obtain ⟨h1, h2, -, -⟩ := hsW (g^[i + k] w₀)
    obtain ⟨h3, h4, -, -⟩ := hsF (sW (g^[i + k] w₀))
    refine ⟨(g^[i + k] w₀).2.1, (sW (g^[i + k] w₀)).2.1, h1, h2, ?_, ?_⟩
    · beta_reduce
      rw [hsucc]
      exact h3
    · beta_reduce
      rw [hsucc]
      exact h4

end MathlibExt.GameTheory.ManyToManyMatching
