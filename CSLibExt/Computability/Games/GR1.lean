/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# GR(1) games
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.OrderIsoNat
import MathlibExt.Order.FixedPoints.WellFoundedGT

/-!
# GR(1) games

A game structure in the sense of Bloem, Jobstmann, Piterman, Pnueli and Sa'ar has states that pair
an input valuation, chosen by the environment, with an output valuation, chosen by the system. In
each step the environment first chooses an input allowed by its transition constraint `ρe`, and
the system then chooses an output allowed by its transition constraint `ρs`. A finite play is won
by the system exactly when no input is allowed at its last state, and an infinite play when it
satisfies the winning condition, here the generalized reactivity(1) (GR(1)) condition
`⋀ᵢ GF pᵢ → ⋀ⱼ GF qⱼ` given by sets of states `p₁, …, pₘ` and `q₁, …, qₙ`.

## Main definitions

* `Cslib.Games.GameStructure`: game structures with initial and transition constraints.
* `Cslib.Games.GR1Holds`: the GR(1) condition on an infinite sequence of states.
* `GameStructure.cpre`: the controllable predecessor.
* `GameStructure.Strategy`, `Strategy.IsFinitePlay`, `Strategy.IsInfinitePlay`,
  `Strategy.WinsFrom` and `GameStructure.winningRegion`: strategies of the system with memory, the
  maximal plays compliant with them, and the states from which the system wins.
* `GameStructure.gr1Fixpoint`: the nested fixpoint
  `νZ. ⋂ⱼ μY. ⋃ᵢ νX. ((qⱼ ∩ Cpre Z) ∪ Cpre Y ∪ (pᵢᶜ ∩ Cpre X))`.

## Main results

* `GameStructure.winningRegion_eq_gr1Fixpoint`: for a game structure with finitely many input and
  finitely many output valuations, and with `m, n ≥ 1`, the winning region of the system is the
  nested fixpoint.

The proof has two halves. Let `Z` be a set of states contained in `⋂ⱼ μY. …` built from `Z`
(with `m, n ≥ 1` and finitely many states). From every state of `Z` the system wins with a
counter as memory: the counter modulo `n` names the guarantee `j` pursued, the system moves down
the approximations of `μY` and inside the sets `νX`, and the counter goes up at the states of
`qⱼ ∩ Cpre Z`. Along an infinite play, either the counter goes up infinitely often and every
guarantee holds infinitely often, or the play ends up in one set `νX` for an assumption `pᵢ` and
stays out of `pᵢ`. Conversely (with `m ≥ 1` and finitely many states), the winning region is
contained in `⋂ⱼ μY. …` built from itself. At a state outside it, the environment could, against
a winning strategy, visit every `pᵢ` in turn through the approximations of the sets `νX` and never
reach `qⱼ`, as a state of `qⱼ` on the way would lie outside `Cpre` of the winning region; that
play would be lost.

## References

* R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1) designs",
  *Journal of Computer and System Sciences* 78(3):911–938, 2012, numbering of the authors' preprint
  of 25 May 2011 (the version read): Sections 2.3, 3.1 and 3.2.
-/

@[expose] public section

namespace Cslib.Games

open Filter

universe u

/-- **Game structure.** A game structure has input valuations $X$, chosen by the environment, and
output valuations $Y$, chosen by the system; its states are the pairs $(x, y) \in X \times Y$. It
consists of an initial constraint $\theta_e \subseteq X$ on inputs, an initial constraint
$\theta_s \subseteq X \times Y$ on states, a transition constraint $\rho_e$ of the environment,
where $\rho_e(s, x)$ says that the input $x$ is allowed at the state $s$, and a transition
constraint $\rho_s$ of the system, where $\rho_s(s, x, y)$ says that the output $y$ is allowed at
the state $s$ after the input $x$. In each step from a state $s$, the environment chooses an
allowed input $x$, the system then chooses an allowed output $y$, and the next state is $(x, y)$.

The source takes $X$ and $Y$ to be the sets of valuations of finitely many input variables and of
finitely many output variables over finite domains, and includes the winning condition in the
game structure; here $X$ and $Y$ are any sets, and the winning condition is given separately.

Source: R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1)
designs", *Journal of Computer and System Sciences* 78(3):911–938, 2012, numbering of the authors'
preprint of 25 May 2011 (the version read): Section 2.3. -/
structure GameStructure (X Y : Type u) where
  /-- The initial constraint `θe` on inputs. -/
  θe : Set X
  /-- The initial constraint `θs` on states. -/
  θs : Set (X × Y)
  /-- The environment's transition constraint: `ρe s x` when the input `x` is allowed at `s`. -/
  ρe : X × Y → X → Prop
  /-- The system's transition constraint: `ρs s x y` when the output `y` is allowed at `s` after
  the input `x`. -/
  ρs : X × Y → X → Y → Prop

/-- **GR(1) condition on a sequence of states.** Let $p_1, \dots, p_m$ (the assumptions) and
$q_1, \dots, q_n$ (the guarantees) be sets of states. An infinite sequence of states
$s_0, s_1, \dots$ satisfies the GR(1) condition
$\bigwedge_{i} \mathbf{GF}\, p_i \to \bigwedge_{j} \mathbf{GF}\, q_j$ when, if every $p_i$
contains $s_k$ for infinitely many $k$, then every $q_j$ contains $s_k$ for infinitely many $k$.

In the source, the $p_i$ and $q_j$ are Boolean formulas $J^e_i$ and $J^s_j$ over the variables of a
finite game structure, that is, sets of its states; here the states form any set, and the $p_i$
and $q_j$ are any sets of states.

Source: R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1)
designs", *Journal of Computer and System Sciences* 78(3):911–938, 2012, numbering of the authors'
preprint of 25 May 2011 (the version read): Section 3.2. -/
def GR1Holds {σ : Type*} {m n : ℕ} (p : Fin m → Set σ) (q : Fin n → Set σ) (π : ℕ → σ) : Prop :=
  (∀ i, ∃ᶠ k in atTop, π k ∈ p i) → ∀ j, ∃ᶠ k in atTop, π k ∈ q j

/-! ## Finite iteration of fixed points -/

section Iterate

variable {α : Type*}

private theorem iterate_empty_subset_lfp (f : Set α →o Set α) (k : ℕ) : f^[k] ∅ ⊆ f.lfp := by
  induction k with
  | zero => exact Set.empty_subset _
  | succ k ih => rw [Function.iterate_succ_apply']; exact f.map_le_lfp ih

private theorem exists_mem_iterate_of_mem_lfp [Finite α] (f : Set α →o Set α) {a : α}
    (h : a ∈ f.lfp) : ∃ k, a ∈ f^[k] ∅ := by
  obtain ⟨_, k, hk⟩ := OrderHom.lfp_eq_iSup_iterate_of_wellFoundedGT f
  exact ⟨k, by rw [show (∅ : Set α) = ⊥ from rfl, hk]; exact h⟩

private theorem gfp_subset_iterate_univ (f : Set α →o Set α) (k : ℕ) : f.gfp ⊆ f^[k] Set.univ := by
  induction k with
  | zero => exact Set.subset_univ _
  | succ k ih => rw [Function.iterate_succ_apply']; exact f.gfp_le_map ih

private theorem exists_notMem_iterate_of_notMem_gfp [Finite α] (f : Set α →o Set α) {a : α}
    (h : a ∉ f.gfp) : ∃ k, a ∉ f^[k] Set.univ := by
  obtain ⟨_, k, hk⟩ := OrderHom.lfp_eq_iSup_iterate_of_wellFoundedGT f.dual
  exact ⟨k, fun ha => h (by rw [← show f.dual.lfp = f.gfp from rfl, ← hk]; exact ha)⟩

end Iterate

/-! ## Shifting the GR(1) condition -/

private theorem frequently_add_iff {P : ℕ → Prop} (k : ℕ) :
    (∃ᶠ l in atTop, P (l + k)) ↔ ∃ᶠ l in atTop, P l := by
  rw [← Filter.frequently_map (m := fun l => l + k), Filter.map_add_atTop_eq_nat]

theorem GR1Holds.of_add {σ : Type*} {m n : ℕ} {p : Fin m → Set σ} {q : Fin n → Set σ}
    {π : ℕ → σ} (k : ℕ) (h : GR1Holds p q π) : GR1Holds p q fun l => π (l + k) := by
  intro hp j
  exact (frequently_add_iff (P := fun l => π l ∈ q j) k).2
    (h (fun i => (frequently_add_iff (P := fun l => π l ∈ p i) k).1 (hp i)) j)

/-! ## Counters -/

-- A counter that stays or goes up by one and is unbounded leaves each value from its value at
-- time `K` on by an increment at some time `k ≥ K`.
private theorem exists_increment {c : ℕ → ℕ} (hc : ∀ k, c (k + 1) = c k ∨ c (k + 1) = c k + 1)
    (hunb : ∀ N, ∃ k, N < c k) {K v : ℕ} (hv : c K ≤ v) :
    ∃ k, K ≤ k ∧ c k = v ∧ c (k + 1) = v + 1 := by
  have hmono : Monotone c := monotone_nat_of_le_succ fun k => by rcases hc k with h | h <;> omega
  have hex : ∃ d, v < c (K + d) := by
    obtain ⟨k, hk⟩ := hunb v
    refine ⟨k - K, ?_⟩
    rcases le_or_gt K k with hKk | hKk
    · rwa [Nat.add_sub_cancel' hKk]
    · exact absurd (hmono hKk.le) (by omega)
  classical
  have hd0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, Nat.add_zero] at this
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hd0
  have hlt := Nat.find_spec hex
  have hle : c (K + d) ≤ v := not_lt.1 (Nat.find_min hex (by omega))
  rw [hd, Nat.succ_eq_add_one, ← Nat.add_assoc] at hlt
  rcases hc (K + d) with h | h <;> refine ⟨K + d, by omega, by omega, by omega⟩

namespace GameStructure

variable {X Y : Type u} (G : GameStructure X Y)

/-- **Controllable predecessor of a game structure.** For a set $S$ of states, $\mathrm{Cpre}(S)$
is the set of states $s$ such that for every input $x$ allowed by $\rho_e$ at $s$ there is an
output $y$ allowed by $\rho_s$ at $s$ after $x$ with $(x, y) \in S$.

The source defines this operator for finite game structures; here the game structure may be any.

Source: R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1)
designs", *Journal of Computer and System Sciences* 78(3):911–938, 2012, numbering of the authors'
preprint of 25 May 2011 (the version read): Section 3.1 (the operator written there as a diamond
inside a circle). -/
def cpre (S : Set (X × Y)) : Set (X × Y) :=
  {s | ∀ x, G.ρe s x → ∃ y, G.ρs s x y ∧ (x, y) ∈ S}

theorem cpre_mono : Monotone G.cpre := fun _ _ h _ hs x hx =>
  let ⟨y, hy, hyS⟩ := hs x hx
  ⟨y, hy, h hyS⟩

/-- **Strategy of the system.** A strategy of the system with memory domain $M$ consists of an
initial memory value $m_0 \in M$ and a partial function $f$ that, given a memory value $m$, a
state $s$ and an input $x$, may give a new memory value $m'$ and an output $y$, written
$f(m, s, x) = (m', y)$; whenever $x$ is allowed at $s$ and $f(m, s, x) = (m', y)$, the output $y$
is allowed at $s$ after $x$.

The source defines strategies for finite game structures, with any memory domain; here the game
structure may be any.

Source: R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1)
designs", *Journal of Computer and System Sciences* 78(3):911–938, 2012, numbering of the authors'
preprint of 25 May 2011 (the version read): Section 2.3. -/
structure Strategy (M : Type u) where
  /-- The initial memory value. -/
  init : M
  /-- The partial move function `f(m, s, x) = (m', y)`. -/
  move : M → X × Y → X → Option (M × Y)
  /-- Outputs given at allowed inputs are allowed. -/
  legal : ∀ {m s x m' y}, G.ρe s x → move m s x = some (m', y) → G.ρs s x y

variable {G} {M : Type u} (f : G.Strategy M)

namespace Strategy

-- Step `i` of the states `π` with memory values `μ` follows `f`: the input of `π (i + 1)` is
-- allowed at `π i`, and `f` answers it at memory `μ i` with the memory `μ (i + 1)` and the output
-- of `π (i + 1)`.
def Moves (μ : ℕ → M) (π : ℕ → X × Y) (i : ℕ) : Prop :=
  G.ρe (π i) (π (i + 1)).1 ∧ f.move (μ i) (π i) (π (i + 1)).1 = some (μ (i + 1), (π (i + 1)).2)

/-- **Infinite play compliant with a strategy.** Let $f$ be a strategy of the system with initial
memory value $m_0$ in a game structure. An infinite sequence of states $s_0, s_1, \dots$ is an
infinite $f$-compliant play from a state $s$ if $s_0 = s$ and there are memory values
$m_0, m_1, \dots$, starting with the initial one, such that for every $k$ the input of $s_{k+1}$
is allowed at $s_k$ and $f(m_k, s_k, x_{k+1}) = (m_{k+1}, y_{k+1})$, where
$s_{k+1} = (x_{k+1}, y_{k+1})$. Here $s$ may be any state, initial or not: the initial constraints
play no role.

In the source, a play is a maximal sequence of states that starts at an initial state, one
satisfying $\theta_e$ and $\theta_s$, and in which each state is a successor of the one before; its
winning region $W_s$ is defined through the plays from each state $s$.

Source: R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1)
designs", *Journal of Computer and System Sciences* 78(3):911–938, 2012, numbering of the authors'
preprint of 25 May 2011 (the version read): Section 2.3. -/
def IsInfinitePlay (s : X × Y) (π : ℕ → X × Y) : Prop :=
  π 0 = s ∧ ∃ μ : ℕ → M, μ 0 = f.init ∧ ∀ i, f.Moves μ π i

/-- **Finite play compliant with a strategy.** Let $f$ be a strategy of the system with initial
memory value $m_0$ in a game structure, and let $k$ be a natural number. A finite sequence of
states $s_0, \dots, s_k$ is a finite $f$-compliant play from a state $s$ if $s_0 = s$, there are
memory values $m_0, \dots, m_k$, starting with the initial one, such that for every $l < k$ the
input of $s_{l+1}$ is allowed at $s_l$ and $f(m_l, s_l, x_{l+1}) = (m_{l+1}, y_{l+1})$, where
$s_{l+1} = (x_{l+1}, y_{l+1})$, and the play cannot go on at $s_k$: either no input is allowed at
$s_k$, or the environment chooses an input allowed at $s_k$ that $f$ does not answer at
$(m_k, s_k)$. So a finite play ends where no input is allowed, or where the environment chooses an
allowed input that $f$ leaves unanswered, whether or not some output is allowed there. Here $s$ may
be any state, initial or not: the initial constraints play no role.

In the source, a play is a maximal sequence of states that starts at an initial state, one
satisfying $\theta_e$ and $\theta_s$, and in which each state is a successor of the one before,
where $(x', y')$ is a successor of $s$ when $x'$ is allowed at $s$ and $y'$ is allowed at $s$
after $x'$; its winning region $W_s$ is defined through the plays from each state $s$.

Source: R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1)
designs", *Journal of Computer and System Sciences* 78(3):911–938, 2012, numbering of the authors'
preprint of 25 May 2011 (the version read): Section 2.3. -/
def IsFinitePlay (s : X × Y) (k : ℕ) (π : ℕ → X × Y) : Prop :=
  π 0 = s ∧ ∃ μ : ℕ → M, μ 0 = f.init ∧ (∀ i < k, f.Moves μ π i) ∧
    ((∀ x, ¬ G.ρe (π k) x) ∨ ∃ x, G.ρe (π k) x ∧ f.move (μ k) (π k) x = none)

variable {m n : ℕ} (p : Fin m → Set (X × Y)) (q : Fin n → Set (X × Y))

/-- **Winning strategy of the system in a GR(1) game.** Let $p_1, \dots, p_m$ and
$q_1, \dots, q_n$ be sets of states. A strategy $f$ of the system wins from a state $s$ for the
GR(1) condition $\bigwedge_{i} \mathbf{GF}\, p_i \to \bigwedge_{j} \mathbf{GF}\, q_j$ when every
$f$-compliant play from $s$ is won by the system: every finite one ends at a state where no input
is allowed, and every infinite one satisfies the GR(1) condition.

In the source, the game structure is finite and its winning condition is a formula of linear
temporal logic; in its GR(1) games, that formula is the GR(1) formula with Boolean formulas for
the $p_i$ and $q_j$.

Source: R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1)
designs", *Journal of Computer and System Sciences* 78(3):911–938, 2012, numbering of the authors'
preprint of 25 May 2011 (the version read): Sections 2.3 and 3.2. -/
def WinsFrom (s : X × Y) : Prop :=
  (∀ k π, f.IsFinitePlay s k π → ∀ x, ¬ G.ρe (π k) x) ∧
    ∀ π, f.IsInfinitePlay s π → GR1Holds p q π

end Strategy

variable (G) {m n : ℕ} (p : Fin m → Set (X × Y)) (q : Fin n → Set (X × Y))

/-- **Winning region of the system in a GR(1) game.** Let $p_1, \dots, p_m$ and
$q_1, \dots, q_n$ be sets of states of a game structure. The winning region of the system for the
GR(1) condition $\bigwedge_{i} \mathbf{GF}\, p_i \to \bigwedge_{j} \mathbf{GF}\, q_j$ is the set of
states $s$ from which some strategy of the system, with some memory domain, wins. The initial
constraints $\theta_e$ and $\theta_s$ play no role here.

The source defines this set for finite game structures.

Source: R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1)
designs", *Journal of Computer and System Sciences* 78(3):911–938, 2012, numbering of the authors'
preprint of 25 May 2011 (the version read): Section 2.3 (the set written there as $W_s$). -/
def winningRegion : Set (X × Y) :=
  {s | ∃ (M : Type u) (f : G.Strategy M), f.WinsFrom p q s}

/-! ## The nested fixpoint -/

-- The innermost operator `X ↦ B ∪ (Pᶜ ∩ Cpre X)`.
def innerStep (B P : Set (X × Y)) : Set (X × Y) →o Set (X × Y) where
  toFun S := B ∪ (Pᶜ ∩ G.cpre S)
  monotone' _ _ h := Set.union_subset_union_right _
    (Set.inter_subset_inter_right _ (G.cpre_mono h))

-- The middle operator `Y ↦ ⋃ᵢ νX. ((qⱼ ∩ Cpre Z) ∪ Cpre Y ∪ (pᵢᶜ ∩ Cpre X))`.
def middleStep (Z : Set (X × Y)) (j : Fin n) : Set (X × Y) →o Set (X × Y) where
  toFun S := ⋃ i, OrderHom.gfp (G.innerStep (q j ∩ G.cpre Z ∪ G.cpre S) (p i))
  monotone' _ _ h := Set.iUnion_mono fun _ => OrderHom.gfp.monotone fun _ =>
    Set.union_subset_union_left _ (Set.union_subset_union_right _ (G.cpre_mono h))

-- The outer operator `Z ↦ ⋂ⱼ μY. ⋃ᵢ νX. ((qⱼ ∩ Cpre Z) ∪ Cpre Y ∪ (pᵢᶜ ∩ Cpre X))`.
def outerStep : Set (X × Y) →o Set (X × Y) where
  toFun Z := ⋂ j, OrderHom.lfp (G.middleStep p q Z j)
  monotone' _ _ h := Set.iInter_mono fun _ => OrderHom.lfp.monotone fun _ =>
    Set.iUnion_mono fun _ => OrderHom.gfp.monotone fun _ =>
      Set.union_subset_union_left _
        (Set.union_subset_union_left _ (Set.inter_subset_inter_right _ (G.cpre_mono h)))

/-- **GR(1) nested fixpoint.** Let $p_1, \dots, p_m$ and $q_1, \dots, q_n$ be sets of states of a
game structure. The GR(1) nested fixpoint is the set of states

$$\nu Z.\, \bigcap_{j=1}^{n} \mu Y.\, \bigcup_{i=1}^{m} \nu X.\, \bigl((q_j \cap
\mathrm{Cpre}(Z)) \cup \mathrm{Cpre}(Y) \cup (p_i^{c} \cap \mathrm{Cpre}(X))\bigr),$$

where $\mathrm{Cpre}$ is the controllable predecessor, $\mu$ and $\nu$ are the least and greatest
fixed points of monotone maps on sets of states, and $p_i^{c}$ is the complement of $p_i$.

In the source, the game structure is finite, and $\mu$ and $\nu$ are the limits of the iterations
from the empty set and from the set of all states, which there are the least and greatest fixed
points.

Source: R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1)
designs", *Journal of Computer and System Sciences* 78(3):911–938, 2012, numbering of the authors'
preprint of 25 May 2011 (the version read): Section 3.2. Its Equation (3) is the vector form, with
variables $Z_1, \dots, Z_n$ and $q_j \cap \mathrm{Cpre}(Z_{j \oplus 1})$ in place of
$q_j \cap \mathrm{Cpre}(Z)$; the form with a single variable $Z$ is the translation that its
footnote 5 gives, and its Figure 1 iterates a single set variable $Z$. -/
def gr1Fixpoint : Set (X × Y) :=
  OrderHom.gfp (G.outerStep p q)

/-! ## Histories and continuations -/

namespace Strategy

variable {G} {M : Type u} (f : G.Strategy M)

-- A finite history of `k` moves compliant with `f` from `s`, with memory values `μ`.
def Reaches (s : X × Y) (k : ℕ) (π : ℕ → X × Y) (μ : ℕ → M) : Prop :=
  π 0 = s ∧ μ 0 = f.init ∧ ∀ i < k, f.Moves μ π i

-- The strategy `f` started with memory value `m`.
def withInit (m : M) : G.Strategy M where
  init := m
  move := f.move
  legal := f.legal

variable {f}

theorem Reaches.zero (s : X × Y) : f.Reaches s 0 (fun _ => s) (fun _ => f.init) :=
  ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem Reaches.snoc {s : X × Y} {k : ℕ} {π : ℕ → X × Y} {μ : ℕ → M} (h : f.Reaches s k π μ)
    {x : X} {m' : M} {y : Y} (hx : G.ρe (π k) x) (hmove : f.move (μ k) (π k) x = some (m', y)) :
    f.Reaches s (k + 1) (Function.update π (k + 1) (x, y)) (Function.update μ (k + 1) m') := by
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h.1
  · rw [Function.update_of_ne (by omega)]; exact h.2.1
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have h1 : i ≠ k + 1 := by omega
      have h2 : i + 1 ≠ k + 1 := by omega
      simp only [Moves, Function.update_of_ne h1, Function.update_of_ne h2]
      exact h.2.2 i hi
    · simp only [Moves, Function.update_self, Function.update_of_ne (Nat.succ_ne_self i).symm]
      exact ⟨hx, hmove⟩

variable {m n : ℕ} {p : Fin m → Set (X × Y)} {q : Fin n → Set (X × Y)}

-- A winning strategy answers every allowed input along its histories.
theorem WinsFrom.exists_move {s : X × Y} (hf : f.WinsFrom p q s) {k : ℕ} {π : ℕ → X × Y}
    {μ : ℕ → M} (h : f.Reaches s k π μ) {x : X} (hx : G.ρe (π k) x) :
    ∃ m' y, f.move (μ k) (π k) x = some (m', y) := by
  cases hm : f.move (μ k) (π k) x with
  | none => exact absurd hx (hf.1 k π ⟨h.1, μ, h.2.1, h.2.2, Or.inr ⟨x, hx, hm⟩⟩ x)
  | some r => exact ⟨r.1, r.2, rfl⟩

-- Gluing a history of `k` moves with a continuation from its last configuration.
private def glue {β : Type*} (a b : ℕ → β) (k : ℕ) (l : ℕ) : β :=
  if l < k then a l else b (l - k)

private theorem glue_add {β : Type*} (a b : ℕ → β) (k l : ℕ) : glue a b k (k + l) = b l := by
  simp [glue]

private theorem moves_glue {s : X × Y} {k : ℕ} {π : ℕ → X × Y} {μ : ℕ → M}
    (h : f.Reaches s k π μ) {π' : ℕ → X × Y} {μ' : ℕ → M} (h0 : π' 0 = π k) (h0' : μ' 0 = μ k)
    (i : ℕ) (hi : i < k ∨ (f.withInit (μ k)).Moves μ' π' (i - k)) :
    f.Moves (glue μ μ' k) (glue π π' k) i := by
  by_cases hik : i < k
  · rcases Nat.lt_or_ge (i + 1) k with h1 | h1
    · simpa [Moves, glue, hik, h1] using h.2.2 i hik
    · have hk : i + 1 = k := by omega
      have := h.2.2 i hik
      simp only [Moves] at this ⊢
      rw [hk] at this
      simp only [glue, hik, hk, lt_irrefl, ite_true, ite_false, Nat.sub_self, h0, h0']
      exact this
  · have hm := hi.resolve_left hik
    have e1 : ¬ (i < k) := hik
    have e2 : ¬ (i + 1 < k) := by omega
    have e3 : i + 1 - k = i - k + 1 := by omega
    simp only [Moves, glue, e1, e2, ite_false, e3]
    exact hm

-- A strategy that wins from `s` wins, from the last configuration of each of its histories, when
-- started there.
theorem WinsFrom.withInit {s : X × Y} (hf : f.WinsFrom p q s) {k : ℕ} {π : ℕ → X × Y}
    {μ : ℕ → M} (h : f.Reaches s k π μ) : (f.withInit (μ k)).WinsFrom p q (π k) := by
  refine ⟨fun k' π' ⟨h0, μ', h0', hmoves, hstop⟩ => ?_, fun π' ⟨h0, μ', h0', hmoves⟩ => ?_⟩
  · have hplay : f.IsFinitePlay s (k + k') (glue π π' k) := by
      refine ⟨?_, glue μ μ' k, ?_, fun i hi => moves_glue h h0 h0' i ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · simpa [glue, h.1] using h0.trans h.1
        · simpa [glue, hk] using h.1
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · simpa [glue, h.2.1] using h0'.trans h.2.1
        · simpa [glue, hk] using h.2.1
      · by_cases hik : i < k
        · exact Or.inl hik
        · exact Or.inr (hmoves (i - k) (by omega))
      · rw [glue_add, glue_add]
        exact hstop
    have := hf.1 _ _ hplay
    rwa [glue_add] at this
  · have hplay : f.IsInfinitePlay s (glue π π' k) := by
      refine ⟨?_, glue μ μ' k, ?_, fun i => moves_glue h h0 h0' i ?_⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · simpa [glue, h.1] using h0.trans h.1
        · simpa [glue, hk] using h.1
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · simpa [glue, h.2.1] using h0'.trans h.2.1
        · simpa [glue, hk] using h.2.1
      · by_cases hik : i < k
        · exact Or.inl hik
        · exact Or.inr (hmoves (i - k))
    have := (hf.2 _ hplay).of_add k
    simpa [Nat.add_comm, glue_add] using this

-- Each state along a history of a winning strategy lies in the controllable predecessor of the
-- winning region.
theorem WinsFrom.mem_cpre_winningRegion {s : X × Y} (hf : f.WinsFrom p q s) {k : ℕ}
    {π : ℕ → X × Y} {μ : ℕ → M} (h : f.Reaches s k π μ) :
    π k ∈ G.cpre (G.winningRegion p q) := by
  intro x hx
  obtain ⟨m', y, hmove⟩ := hf.exists_move h hx
  have hw := hf.withInit (h.snoc hx hmove)
  simp only [Function.update_self] at hw
  exact ⟨y, f.legal hx hmove, M, _, hw⟩

end Strategy

/-! ## Soundness: the system wins from the nested fixpoint -/

section Soundness

-- The `r`-th approximation `Y_r` of the least fixed point `μY` for the guarantee `j`.
private def ystage (Z : Set (X × Y)) (j : Fin n) (r : ℕ) : Set (X × Y) :=
  (G.middleStep p q Z j)^[r] ∅

-- The greatest fixed points `νX` whose union is `Y_(r+1)`.
private def xset (Z : Set (X × Y)) (j : Fin n) (r : ℕ) (i : Fin m) : Set (X × Y) :=
  OrderHom.gfp (G.innerStep (q j ∩ G.cpre Z ∪ G.cpre (G.ystage p q Z j r)) (p i))

private theorem ystage_succ (Z : Set (X × Y)) (j : Fin n) (r : ℕ) :
    G.ystage p q Z j (r + 1) = ⋃ i, G.xset p q Z j r i := by
  simp only [ystage, Function.iterate_succ_apply']
  rfl

private theorem ystage_subset_lfp (Z : Set (X × Y)) (j : Fin n) (r : ℕ) :
    G.ystage p q Z j r ⊆ OrderHom.lfp (G.middleStep p q Z j) :=
  iterate_empty_subset_lfp _ r

private theorem xset_subset_ystage (Z : Set (X × Y)) (j : Fin n) (r : ℕ) (i : Fin m) :
    G.xset p q Z j r i ⊆ G.ystage p q Z j (r + 1) := by
  rw [ystage_succ]
  exact Set.subset_iUnion (G.xset p q Z j r) i

private theorem xset_eq (Z : Set (X × Y)) (j : Fin n) (r : ℕ) (i : Fin m) :
    G.xset p q Z j r i = (q j ∩ G.cpre Z ∪ G.cpre (G.ystage p q Z j r)) ∪
      ((p i)ᶜ ∩ G.cpre (G.xset p q Z j r i)) :=
  ((G.innerStep _ (p i)).map_gfp).symm

-- `s` lies in the inner set with index `k`, read as the pair `(k / m, k % m)`.
private def HasIdx (hm : 0 < m) (Z : Set (X × Y)) (j : Fin n) (s : X × Y) (k : ℕ) : Prop :=
  s ∈ G.xset p q Z j (k / m) ⟨k % m, Nat.mod_lt k hm⟩

open Classical in
-- The least index of `s`, or `0` if it has none.
private noncomputable def idx (hm : 0 < m) (Z : Set (X × Y)) (j : Fin n) (s : X × Y) : ℕ :=
  if hk : ∃ k, G.HasIdx p q hm Z j s k then Nat.find hk else 0

private theorem hasIdx_of_mem_lfp [Finite X] [Finite Y] (hm : 0 < m) {Z : Set (X × Y)} {j : Fin n}
    {s : X × Y} (hs : s ∈ OrderHom.lfp (G.middleStep p q Z j)) : ∃ k, G.HasIdx p q hm Z j s k := by
  obtain ⟨r, hr⟩ := exists_mem_iterate_of_mem_lfp _ hs
  cases r with
  | zero => exact absurd hr (Set.notMem_empty s)
  | succ r =>
    have hr' : s ∈ G.ystage p q Z j (r + 1) := hr
    rw [ystage_succ, Set.mem_iUnion] at hr'
    obtain ⟨i, hi⟩ := hr'
    refine ⟨r * m + i, ?_⟩
    have h1 : (r * m + i) / m = r := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt i.2, Nat.zero_add]
    have h2 : (⟨(r * m + i) % m, Nat.mod_lt _ hm⟩ : Fin m) = i := by
      ext
      simp [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
    simp only [HasIdx, h1, h2]
    exact hi

private theorem hasIdx_idx [Finite X] [Finite Y] (hm : 0 < m) {Z : Set (X × Y)} {j : Fin n}
    {s : X × Y} (hs : s ∈ OrderHom.lfp (G.middleStep p q Z j)) :
    G.HasIdx p q hm Z j s (G.idx p q hm Z j s) := by
  classical
  have hk := G.hasIdx_of_mem_lfp p q hm hs
  rw [idx, dite_eq_left hk]
  exact Nat.find_spec hk

private theorem idx_le {hm : 0 < m} {Z : Set (X × Y)} {j : Fin n} {s : X × Y} {k : ℕ}
    (h : G.HasIdx p q hm Z j s k) : G.idx p q hm Z j s ≤ k := by
  classical
  have hk : ∃ k, G.HasIdx p q hm Z j s k := ⟨k, h⟩
  rw [idx, dite_eq_left hk]
  exact Nat.find_min' hk h

private theorem idx_lt_of_mem_ystage (hm : 0 < m) {Z : Set (X × Y)} {j : Fin n} {s t : X × Y}
    (ht : t ∈ G.ystage p q Z j (G.idx p q hm Z j s / m)) :
    G.idx p q hm Z j t < G.idx p q hm Z j s := by
  have key : ∀ r, r = G.idx p q hm Z j s / m → t ∈ G.ystage p q Z j r →
      G.idx p q hm Z j t < G.idx p q hm Z j s := by
    intro r hr ht
    cases r with
    | zero => exact absurd ht (Set.notMem_empty t)
    | succ r =>
      rw [ystage_succ, Set.mem_iUnion] at ht
      obtain ⟨i, hi⟩ := ht
      have h1 : (r * m + i) / m = r := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt i.2, Nat.zero_add]
      have h2 : (⟨(r * m + i) % m, Nat.mod_lt _ hm⟩ : Fin m) = i := by
        ext
        simp [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
      have hle : G.idx p q hm Z j t ≤ r * m + i :=
        G.idx_le p q (by simp only [HasIdx, h1, h2]; exact hi)
      have hdiv := Nat.div_mul_le_self (G.idx p q hm Z j s) m
      rw [← hr, Nat.succ_mul] at hdiv
      have := i.2
      omega
  exact key _ rfl ht

-- The current guarantee read off the memory counter.
private def gIdx (hn : 0 < n) (c : ℕ) : Fin n := ⟨c % n, Nat.mod_lt c hn⟩

open Classical in
-- The set the system's move leads into from `s` with counter `c`.
private noncomputable def target (hm : 0 < m) (hn : 0 < n) (Z : Set (X × Y)) (c : ℕ)
    (s : X × Y) : Set (X × Y) :=
  if s ∈ q (gIdx hn c) ∩ G.cpre Z then Z
  else if s ∈ G.cpre (G.ystage p q Z (gIdx hn c) (G.idx p q hm Z (gIdx hn c) s / m)) then
    G.ystage p q Z (gIdx hn c) (G.idx p q hm Z (gIdx hn c) s / m)
  else G.xset p q Z (gIdx hn c) (G.idx p q hm Z (gIdx hn c) s / m)
    ⟨G.idx p q hm Z (gIdx hn c) s % m, Nat.mod_lt _ hm⟩

open Classical in
-- The counter after the move: it goes up exactly when the guarantee is reached.
private noncomputable def newMem (hn : 0 < n) (Z : Set (X × Y)) (c : ℕ) (s : X × Y) : ℕ :=
  if s ∈ q (gIdx hn c) ∩ G.cpre Z then c + 1 else c

open Classical in
-- The system's strategy: a counter whose value modulo `n` is the guarantee pursued.
private noncomputable def gr1Strategy (hm : 0 < m) (hn : 0 < n) (Z : Set (X × Y)) :
    G.Strategy (ULift.{u} ℕ) where
  init := ⟨0⟩
  move c s x :=
    if h : ∃ y, G.ρs s x y ∧ (x, y) ∈ G.target p q hm hn Z c.down s then
      some (⟨G.newMem q hn Z c.down s⟩, h.choose)
    else none
  legal {c s x m' y} _ hmove := by
    split_ifs at hmove with h
    simp only [Option.some.injEq, Prod.mk.injEq] at hmove
    rw [← hmove.2]
    exact h.choose_spec.1

private theorem gr1Strategy_move {hm : 0 < m} {hn : 0 < n} {Z : Set (X × Y)} {c : ULift.{u} ℕ}
    {s : X × Y} {x : X} {c' : ULift.{u} ℕ} {y : Y}
    (h : (G.gr1Strategy p q hm hn Z).move c s x = some (c', y)) :
    (x, y) ∈ G.target p q hm hn Z c.down s ∧ c'.down = G.newMem q hn Z c.down s := by
  simp only [gr1Strategy] at h
  split_ifs at h with h'
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.1, ← h.2]
  exact ⟨h'.choose_spec.2, rfl⟩

private theorem newMem_eq (hn : 0 < n) (Z : Set (X × Y)) (c : ℕ) (s : X × Y) :
    G.newMem q hn Z c s = c ∨ G.newMem q hn Z c s = c + 1 := by
  unfold newMem
  split_ifs <;> simp

private theorem mem_cpre_target [Finite X] [Finite Y] (hm : 0 < m) (hn : 0 < n)
    {Z : Set (X × Y)} (hZ : Z ⊆ G.outerStep p q Z) {c : ℕ} {s : X × Y}
    (hs : s ∈ OrderHom.lfp (G.middleStep p q Z (gIdx hn c))) :
    s ∈ G.cpre (G.target p q hm hn Z c s) ∧ G.target p q hm hn Z c s ⊆
      OrderHom.lfp (G.middleStep p q Z (gIdx hn (G.newMem q hn Z c s))) := by
  classical
  by_cases hA : s ∈ q (gIdx hn c) ∩ G.cpre Z
  · have ht : G.target p q hm hn Z c s = Z := ite_eq_left hA
    have hc : G.newMem q hn Z c s = c + 1 := ite_eq_left hA
    rw [ht, hc]
    exact ⟨hA.2, fun t ht' => Set.mem_iInter.1 (hZ ht') _⟩
  · have hc : G.newMem q hn Z c s = c := ite_eq_right hA
    rw [hc]
    have hmem := G.hasIdx_idx p q hm hs
    simp only [HasIdx] at hmem
    rw [xset_eq] at hmem
    by_cases hB : s ∈ G.cpre (G.ystage p q Z (gIdx hn c) (G.idx p q hm Z (gIdx hn c) s / m))
    · have ht : G.target p q hm hn Z c s =
          G.ystage p q Z (gIdx hn c) (G.idx p q hm Z (gIdx hn c) s / m) := by
        rw [target, ite_eq_right hA, ite_eq_left hB]
      rw [ht]
      exact ⟨hB, G.ystage_subset_lfp p q _ _ _⟩
    · have ht : G.target p q hm hn Z c s = G.xset p q Z (gIdx hn c)
          (G.idx p q hm Z (gIdx hn c) s / m)
          ⟨G.idx p q hm Z (gIdx hn c) s % m, Nat.mod_lt _ hm⟩ := by
        rw [target, ite_eq_right hA, ite_eq_right hB]
      rw [ht]
      refine ⟨?_, (G.xset_subset_ystage p q _ _ _ _).trans (G.ystage_subset_lfp p q _ _ _)⟩
      rcases hmem with (hA' | hB') | hC
      · exact absurd hA' hA
      · exact absurd hB' hB
      · exact hC.2

-- Along a history of the strategy, each state lies in the least fixed point `μY` of the
-- guarantee that its counter pursues.
private theorem gr1Strategy_inv [Finite X] [Finite Y] (hm : 0 < m) (hn : 0 < n)
    {Z : Set (X × Y)} (hZ : Z ⊆ G.outerStep p q Z) {s : X × Y} (hs : s ∈ Z) {k : ℕ}
    {π : ℕ → X × Y} {μ : ℕ → ULift.{u} ℕ} (h : (G.gr1Strategy p q hm hn Z).Reaches s k π μ) :
    ∀ l ≤ k, π l ∈ OrderHom.lfp (G.middleStep p q Z (gIdx hn (μ l).down)) := by
  intro l hl
  induction l with
  | zero =>
    rw [h.1, h.2.1]
    exact Set.mem_iInter.1 (hZ hs) _
  | succ l ih =>
    have hmv := h.2.2 l (by omega)
    obtain ⟨hmem, hc⟩ := G.gr1Strategy_move p q hmv.2
    rw [hc]
    exact (G.mem_cpre_target p q hm hn hZ (ih (by omega))).2 hmem

private theorem gr1Strategy_move_isSome [Finite X] [Finite Y] (hm : 0 < m) (hn : 0 < n)
    {Z : Set (X × Y)} (hZ : Z ⊆ G.outerStep p q Z) {c : ULift.{u} ℕ} {s : X × Y}
    (hs : s ∈ OrderHom.lfp (G.middleStep p q Z (gIdx hn c.down))) {x : X} (hx : G.ρe s x) :
    ∃ r, (G.gr1Strategy p q hm hn Z).move c s x = some r := by
  obtain ⟨y, hy, hyt⟩ := (G.mem_cpre_target p q hm hn hZ hs).1 x hx
  have h : ∃ y, G.ρs s x y ∧ (x, y) ∈ G.target p q hm hn Z c.down s := ⟨y, hy, hyt⟩
  exact ⟨_, dite_eq_left h⟩

private theorem winsFrom_gr1Strategy [Finite X] [Finite Y] (hm : 0 < m) (hn : 0 < n)
    {Z : Set (X × Y)} (hZ : Z ⊆ G.outerStep p q Z) {s : X × Y} (hs : s ∈ Z) :
    (G.gr1Strategy p q hm hn Z).WinsFrom p q s := by
  refine ⟨fun k π ⟨h0, μ, hμ0, hmoves, hstop⟩ x hx => ?_, fun π ⟨h0, μ, hμ0, hmoves⟩ => ?_⟩
  · have hinv := G.gr1Strategy_inv p q hm hn hZ hs ⟨h0, hμ0, hmoves⟩ k le_rfl
    rcases hstop with hno | ⟨x', hx', hnone⟩
    · exact hno x hx
    · obtain ⟨r, hr⟩ := G.gr1Strategy_move_isSome p q hm hn hZ hinv hx'
      rw [hr] at hnone
      cases hnone
  · have hinv : ∀ l, π l ∈ OrderHom.lfp (G.middleStep p q Z (gIdx hn (μ l).down)) := fun l =>
      G.gr1Strategy_inv p q hm hn hZ hs ⟨h0, hμ0, fun i _ => hmoves i⟩ l le_rfl
    have hstep : ∀ l, π (l + 1) ∈ G.target p q hm hn Z (μ l).down (π l) ∧
        (μ (l + 1)).down = G.newMem q hn Z (μ l).down (π l) := fun l =>
      G.gr1Strategy_move p q (hmoves l).2
    set c : ℕ → ℕ := fun l => (μ l).down with hcdef
    have hc : ∀ l, c (l + 1) = c l ∨ c (l + 1) = c l + 1 := fun l => by
      simp only [hcdef]
      rw [(hstep l).2]
      exact G.newMem_eq q hn Z _ _
    by_cases hunb : ∀ N, ∃ l, N < c l
    · intro _ j
      rw [frequently_atTop]
      intro K
      obtain ⟨l, hKl, hcl, hcl1⟩ := exists_increment hc hunb (K := K) (v := n * c K + j)
        ((Nat.le_mul_of_pos_left _ hn).trans (Nat.le_add_right _ _))
      refine ⟨l, hKl, ?_⟩
      have hnew : G.newMem q hn Z (c l) (π l) = c l + 1 := by
        rw [← (hstep l).2]
        exact hcl1.trans (by rw [hcl])
      have hA : π l ∈ q (gIdx hn (c l)) ∩ G.cpre Z := by
        by_contra hA
        have : G.newMem q hn Z (c l) (π l) = c l := ite_eq_right hA
        omega
      have hj : gIdx hn (c l) = j := by
        ext
        simp [gIdx, hcl, Nat.mod_eq_of_lt j.2]
      rw [hj] at hA
      exact hA.1
    · push Not at hunb
      obtain ⟨N, hN⟩ := hunb
      have hanti : Antitone fun l => N - c l :=
        antitone_nat_of_succ_le fun l => by rcases hc l with h | h <;> omega
      obtain ⟨K, hK⟩ := WellFoundedLT.antitone_chain_condition hanti
      have hconst : ∀ l, K ≤ l → c l = c K := fun l hl => by
        have h1 := hK l hl
        have h2 := hN l
        have h3 := hN K
        omega
      set j := gIdx hn (c K) with hjdef
      have hnA : ∀ l, K ≤ l → π l ∉ q j ∩ G.cpre Z := by
        intro l hl hA
        have hA' : π l ∈ q (gIdx hn (c l)) ∩ G.cpre Z := by rw [hconst l hl]; exact hA
        have h1 : G.newMem q hn Z (c l) (π l) = c l + 1 := ite_eq_left hA'
        have h2 := (hstep l).2
        have h3 := hconst (l + 1) (by omega)
        have h4 := hconst l hl
        simp only [hcdef] at h1 h3 h4
        omega
      have hcK : ∀ l, (μ (K + l)).down = c K := fun l => hconst (K + l) (by omega)
      have hinvK : ∀ l, π (K + l) ∈ OrderHom.lfp (G.middleStep p q Z j) := fun l => by
        have := hinv (K + l)
        rwa [hcK l] at this
      set e : ℕ → ℕ := fun l => G.idx p q hm Z j (π (K + l)) with hedef
      have he : ∀ l, e (l + 1) ≤ e l ∧
          (π (K + l) ∈ G.cpre (G.ystage p q Z j (e l / m)) → e (l + 1) < e l) := by
        intro l
        have hA := hnA (K + l) (by omega)
        have hmem := (hstep (K + l)).1
        rw [hcK l] at hmem
        by_cases hB : π (K + l) ∈ G.cpre (G.ystage p q Z j (e l / m))
        · have ht : G.target p q hm hn Z (c K) (π (K + l)) = G.ystage p q Z j (e l / m) := by
            rw [target, ite_eq_right hA, ite_eq_left hB]
          rw [ht] at hmem
          have hlt := G.idx_lt_of_mem_ystage p q hm hmem
          exact ⟨hlt.le, fun _ => hlt⟩
        · have ht : G.target p q hm hn Z (c K) (π (K + l)) =
              G.xset p q Z j (e l / m) ⟨e l % m, Nat.mod_lt _ hm⟩ := by
            rw [target, ite_eq_right hA, ite_eq_right hB]
          rw [ht] at hmem
          exact ⟨G.idx_le p q hmem, fun h => absurd h hB⟩
      have heanti : Antitone e := antitone_nat_of_succ_le fun l => (he l).1
      obtain ⟨L0, hL0⟩ := WellFoundedLT.antitone_chain_condition heanti
      have hnotp : ∀ l, L0 ≤ l → π (K + l) ∉ p ⟨e L0 % m, Nat.mod_lt _ hm⟩ := by
        intro l hl hp
        have heq : e (l + 1) = e l := by
          have h1 := hL0 (l + 1) (by omega)
          have h2 := hL0 l hl
          omega
        have hnB : π (K + l) ∉ G.cpre (G.ystage p q Z j (e l / m)) := fun hB => by
          have := (he l).2 hB
          omega
        have hmem := G.hasIdx_idx p q hm (hinvK l)
        simp only [HasIdx] at hmem
        rw [xset_eq] at hmem
        rcases hmem with (hA' | hB') | hC
        · exact hnA (K + l) (by omega) hA'
        · exact hnB hB'
        · have hel : e l = e L0 := (hL0 l hl).symm
          apply hC.1
          have hfin : (⟨G.idx p q hm Z j (π (K + l)) % m, Nat.mod_lt _ hm⟩ : Fin m) =
              ⟨e L0 % m, Nat.mod_lt _ hm⟩ := by
            ext
            simp only
            rw [← hel]
          rw [hfin]
          exact hp
      intro hp
      exfalso
      have hfreq := hp ⟨e L0 % m, Nat.mod_lt _ hm⟩
      rw [frequently_atTop] at hfreq
      obtain ⟨l, hl, hpl⟩ := hfreq (K + L0)
      refine hnotp (l - K) (by omega) ?_
      rwa [Nat.add_sub_cancel' (by omega)]

end Soundness

/-! ## Completeness: the winning region lies in the nested fixpoint -/

section Completeness

open Classical in
-- The rank of a state outside `νX`: the least `k` with the state outside the `k`-th iterate of
-- the operator from the set of all states.
private noncomputable def erank (h : Set (X × Y) →o Set (X × Y)) (t : X × Y) : ℕ :=
  if hk : ∃ k, t ∉ h^[k] Set.univ then Nat.find hk else 0

-- With finitely many input and output valuations: outside `νX. (B ∪ (Pᶜ ∩ Cpre X))` and outside
-- `P`, the environment has an input after which every allowed output stays outside and lowers
-- the rank.
private theorem erank_step [Finite X] [Finite Y] {B P : Set (X × Y)} {t : X × Y}
    (ht : t ∉ OrderHom.gfp (G.innerStep B P)) (htP : t ∉ P) :
    ∃ x, G.ρe t x ∧ ∀ y, G.ρs t x y → (x, y) ∉ OrderHom.gfp (G.innerStep B P) ∧
      erank (G.innerStep B P) (x, y) < erank (G.innerStep B P) t := by
  classical
  have hk := exists_notMem_iterate_of_notMem_gfp _ ht
  have hk0 : Nat.find hk ≠ 0 := by
    intro h0
    have := Nat.find_spec hk
    rw [h0] at this
    exact this (Set.mem_univ t)
  obtain ⟨k1, hk1⟩ := Nat.exists_eq_add_one_of_ne_zero hk0
  have hnot := Nat.find_spec hk
  rw [hk1, Function.iterate_succ_apply'] at hnot
  have hnc : t ∉ G.cpre ((G.innerStep B P)^[k1] Set.univ) := fun hc => hnot (Or.inr ⟨htP, hc⟩)
  simp only [cpre, Set.mem_ofPred_eq, not_forall, not_exists, not_and] at hnc
  obtain ⟨x, hx, hall⟩ := hnc
  refine ⟨x, hx, fun y hy => ⟨fun hmem => hall y hy (gfp_subset_iterate_univ _ k1 hmem), ?_⟩⟩
  have hk' : ∃ k, (x, y) ∉ (G.innerStep B P)^[k] Set.univ := ⟨k1, hall y hy⟩
  have hle : erank (G.innerStep B P) (x, y) ≤ k1 := by
    rw [erank, dite_eq_left hk']
    exact Nat.find_min' hk' (hall y hy)
  have heq : erank (G.innerStep B P) t = k1 + 1 := by
    rw [erank, dite_eq_left hk, hk1]
  omega

-- For a game structure with finitely many input and output valuations and at least one
-- assumption, the winning region is a post-fixed point of the outer operator: for each guarantee
-- `j`, each state of the winning region lies in the least fixed point `μY` built from it.
theorem winningRegion_subset_outerStep [Finite X] [Finite Y] (hm : 0 < m) :
    G.winningRegion p q ⊆ G.outerStep p q (G.winningRegion p q) := by
  classical
  intro s ⟨M, f, hf⟩
  refine Set.mem_iInter.2 fun j => ?_
  by_contra hs
  set W := G.winningRegion p q
  set L := OrderHom.lfp (G.middleStep p q W j) with hLdef
  set h : Fin m → (Set (X × Y) →o Set (X × Y)) := fun i =>
    G.innerStep (q j ∩ G.cpre W ∪ G.cpre L) (p i) with hhdef
  have hNL : ∀ i, OrderHom.gfp (h i) ⊆ L := fun i t ht => by
    rw [hLdef, ← OrderHom.map_lfp]
    exact Set.mem_iUnion.2 ⟨i, ht⟩
  have hB : ∀ i t, t ∉ OrderHom.gfp (h i) → t ∉ q j ∩ G.cpre W ∧ t ∉ G.cpre L := by
    intro i t ht
    rw [← OrderHom.map_gfp] at ht
    exact ⟨fun h1 => ht (Or.inl (Or.inl h1)), fun h1 => ht (Or.inl (Or.inr h1))⟩
  let ph : ℕ → Fin m := fun c => ⟨c % m, Nat.mod_lt c hm⟩
  let Inv : (X × Y) × M × ℕ → Prop := fun c =>
    (∃ k π μ, f.Reaches s k π μ ∧ π k = c.1 ∧ μ k = c.2.1) ∧ c.1 ∉ OrderHom.gfp (h (ph c.2.2))
  let Rel : (X × Y) × M × ℕ → (X × Y) × M × ℕ → Prop := fun c c' =>
    G.ρe c.1 c'.1.1 ∧ f.move c.2.1 c.1 c'.1.1 = some (c'.2.1, c'.1.2) ∧
      ((c'.2.2 = c.2.2 + 1 ∧ c.1 ∈ p (ph c.2.2)) ∨
        (c'.2.2 = c.2.2 ∧ erank (h (ph c.2.2)) c'.1 < erank (h (ph c.2.2)) c.1))
  have hstep : ∀ c, Inv c → ∃ c', Inv c' ∧ Rel c c' := by
    rintro ⟨t, mem, cnt⟩ ⟨⟨k, π, μ, hr, hπk, hμk⟩, ht⟩
    change π k = t at hπk
    change μ k = mem at hμk
    change t ∉ OrderHom.gfp (h (ph cnt)) at ht
    by_cases htp : t ∈ p (ph cnt)
    · have hnc := (hB _ t ht).2
      simp only [cpre, Set.mem_ofPred_eq, not_forall, not_exists, not_and] at hnc
      obtain ⟨x, hx, hall⟩ := hnc
      have hx' : G.ρe (π k) x := by rw [hπk]; exact hx
      obtain ⟨m', y, hmove⟩ := hf.exists_move hr hx'
      have hmove' : f.move mem t x = some (m', y) := by rw [← hπk, ← hμk]; exact hmove
      have hy := f.legal hx hmove'
      refine ⟨((x, y), m', cnt + 1), ⟨⟨k + 1, _, _, hr.snoc hx' hmove, ?_, ?_⟩, ?_⟩, hx, hmove',
        Or.inl ⟨rfl, htp⟩⟩
      · simp
      · simp
      · exact fun hmem => hall y hy (hNL _ hmem)
    · obtain ⟨x, hx, hall⟩ := G.erank_step ht htp
      have hx' : G.ρe (π k) x := by rw [hπk]; exact hx
      obtain ⟨m', y, hmove⟩ := hf.exists_move hr hx'
      have hmove' : f.move mem t x = some (m', y) := by rw [← hπk, ← hμk]; exact hmove
      have hy := f.legal hx hmove'
      refine ⟨((x, y), m', cnt), ⟨⟨k + 1, _, _, hr.snoc hx' hmove, ?_, ?_⟩, (hall y hy).1⟩, hx,
        hmove', Or.inr ⟨rfl, (hall y hy).2⟩⟩
      · simp
      · simp
  choose! F hF using hstep
  have hInv0 : Inv (s, f.init, 0) :=
    ⟨⟨0, _, _, Strategy.Reaches.zero s, rfl, rfl⟩, fun hmem => hs (hNL _ hmem)⟩
  let seq : ℕ → (X × Y) × M × ℕ := fun k => F^[k] (s, f.init, 0)
  have hseqInv : ∀ k, Inv (seq k) := by
    intro k
    induction k with
    | zero => exact hInv0
    | succ k ih =>
      simp only [seq, Function.iterate_succ_apply']
      exact (hF _ ih).1
  have hseqRel : ∀ k, Rel (seq k) (seq (k + 1)) := fun k => by
    simp only [seq, Function.iterate_succ_apply']
    exact (hF _ (hseqInv k)).2
  have hplay : f.IsInfinitePlay s fun k => (seq k).1 :=
    ⟨rfl, fun k => (seq k).2.1, rfl, fun k => ⟨(hseqRel k).1, (hseqRel k).2.1⟩⟩
  have hgr := hf.2 _ hplay
  have hnq : ∀ k, (seq k).1 ∉ q j := by
    intro k hq
    obtain ⟨⟨k', π, μ, hr, hπ, _⟩, ht⟩ := hseqInv k
    have hc := hf.mem_cpre_winningRegion hr
    rw [hπ] at hc
    exact (hB _ _ ht).1 ⟨hq, hc⟩
  set cnt : ℕ → ℕ := fun k => (seq k).2.2 with hcntdef
  have hcnt : ∀ k, cnt (k + 1) = cnt k ∨ cnt (k + 1) = cnt k + 1 := fun k => by
    rcases (hseqRel k).2.2 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inr h1
    · exact Or.inl h1
  have hunb : ∀ N, ∃ k, N < cnt k := by
    by_contra hb
    push Not at hb
    obtain ⟨N, hN⟩ := hb
    have hanti : Antitone fun l => N - cnt l :=
      antitone_nat_of_succ_le fun l => by rcases hcnt l with h | h <;> omega
    obtain ⟨K, hK⟩ := WellFoundedLT.antitone_chain_condition hanti
    have hconst : ∀ l, K ≤ l → cnt l = cnt K := fun l hl => by
      have h1 := hK l hl
      have h2 := hN l
      have h3 := hN K
      omega
    have hdec : ∀ l, erank (h (ph (cnt K))) (seq (K + (l + 1))).1 <
        erank (h (ph (cnt K))) (seq (K + l)).1 := by
      intro l
      rcases (hseqRel (K + l)).2.2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · have h3 := hconst (K + l + 1) (by omega)
        have h4 := hconst (K + l) (by omega)
        simp only [hcntdef] at h3 h4
        omega
      · have h4 := hconst (K + l) (by omega)
        simp only [hcntdef] at h4
        rw [h4] at h2
        exact h2
    have hbound : ∀ l, erank (h (ph (cnt K))) (seq (K + l)).1 + l ≤
        erank (h (ph (cnt K))) (seq K).1 := by
      intro l
      induction l with
      | zero => simp
      | succ l ih =>
        have := hdec l
        omega
    have := hbound (erank (h (ph (cnt K))) (seq K).1 + 1)
    omega
  have hpinf : ∀ i, ∃ᶠ k in atTop, (seq k).1 ∈ p i := by
    intro i
    rw [frequently_atTop]
    intro K
    obtain ⟨l, hKl, hcl, hcl1⟩ := exists_increment hcnt hunb (K := K) (v := m * cnt K + i)
      ((Nat.le_mul_of_pos_left _ hm).trans (Nat.le_add_right _ _))
    refine ⟨l, hKl, ?_⟩
    rcases (hseqRel l).2.2 with ⟨_, h2⟩ | ⟨h1, _⟩
    · have hph : ph (seq l).2.2 = i := by
        ext
        simp only [hcntdef] at hcl
        simp [ph, hcl, Nat.mod_eq_of_lt i.2]
      rw [hph] at h2
      exact h2
    · exfalso
      simp only [hcntdef] at hcl hcl1
      omega
  have hq := hgr hpinf j
  rw [frequently_atTop] at hq
  obtain ⟨k, _, hk⟩ := hq 0
  exact hnq k hk

end Completeness

/-! ## The winning region -/

/-- **Winning region of a GR(1) game equals its nested fixpoint.** Let $G$ be a game structure
with finitely many input valuations and finitely many output valuations, and let
$p_1, \dots, p_m$ and $q_1, \dots, q_n$ be sets of states with $m, n \ge 1$. The set of states
from which the system has a winning strategy for the GR(1) condition
$\bigwedge_{i=1}^{m} \mathbf{GF}\, p_i \to \bigwedge_{j=1}^{n} \mathbf{GF}\, q_j$ equals

$$\nu Z.\, \bigcap_{j=1}^{n} \mu Y.\, \bigcup_{i=1}^{m} \nu X.\, \bigl((q_j \cap
\mathrm{Cpre}(Z)) \cup \mathrm{Cpre}(Y) \cup (p_i^{c} \cap \mathrm{Cpre}(X))\bigr),$$

where $\mathrm{Cpre}$ is the controllable predecessor. Here, in each step, the environment
chooses an allowed input and the system then an allowed output; a play is won by the system when
it is finite and no input is allowed at its last state, or infinite and satisfies the GR(1)
condition.

Source: R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1)
designs", *Journal of Computer and System Sciences* 78(3):911–938, 2012, numbering of the authors'
preprint of 25 May 2011 (the version read): Section 3.2, Lemma 2, which the source cites from Y.
Kesten, N. Piterman and A. Pnueli, "Bridging the gap between fair simulation and trace inclusion",
*Information and Computation* 200(1):36–61, 2005, and states for the vector form of Equation (3);
the form with a single variable $Z$ is the translation that its footnote 5 gives, and its Figure 1
iterates a single set variable $Z$. -/
theorem winningRegion_eq_gr1Fixpoint [Finite X] [Finite Y] (hm : 0 < m) (hn : 0 < n) :
    G.winningRegion p q = G.gr1Fixpoint p q := by
  refine (OrderHom.le_gfp _ (G.winningRegion_subset_outerStep p q hm)).antisymm ?_
  intro s hs
  have hZ : G.gr1Fixpoint p q ⊆ G.outerStep p q (G.gr1Fixpoint p q) :=
    (OrderHom.map_gfp (G.outerStep p q)).symm.le
  exact ⟨_, _, G.winsFrom_gr1Strategy p q hm hn hZ hs⟩

end GameStructure

end Cslib.Games
