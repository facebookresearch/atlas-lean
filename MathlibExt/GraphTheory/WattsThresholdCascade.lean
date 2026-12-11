/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import MathlibExt.Order.FixedPoints.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.OrderIsoNat
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fractional threshold cascades on a finite graph

The thresholds belong to the vertices, and equality with the threshold suffices. Integer
neighbor quotas describe the same rounds without division. At an isolated vertex the quota
is one rather than zero. The inactive remainder can also be determined without specifying
an activation order: it is the greatest resistant cluster disjoint from the seeds.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **One irreversible round at integer neighbor quotas.** In a finite simple graph keep all
active vertices and add every vertex whose number of active neighbors reaches its quota.

Source: D. J. Watts, *A simple model of global cascades on random networks* (2002),
[Model Specification, pp. 5767–5768](https://pmc.ncbi.nlm.nih.gov/articles/PMC122850/),
for irreversible fractional thresholds. Here the updates are simultaneous, and an arbitrary
nonnegative integer quota, including zero, is allowed. -/
def neighborQuotaRound (q : V → ℕ) (A : Finset V) : Finset V :=
  A ∪ Finset.univ.filter (fun v ↦ q v ≤ (G.neighborFinset v ∩ A).card)

/-- **Integer quota of a Watts vertex.** For a fractional threshold $0<\varphi_v\le1$ on a
finite simple graph, the quota is the ceiling of degree times threshold at positive degree.
An isolated vertex has quota one and so can be active only if seeded.

Source: D. J. Watts, *A simple model of global cascades on random networks* (2002),
[Model Specification, pp. 5767–5768](https://pmc.ncbi.nlm.nih.gov/articles/PMC122850/),
for the fractional rule at positive degree. Here a vertex of degree zero stays in its seed state. -/
noncomputable def wattsQuota (φ : V → Set.Ioc (0 : ℝ) 1) (v : V) : ℕ :=
  if G.degree v = 0 then 1 else ⌈(φ v : ℝ) * G.degree v⌉₊

/-- **Watts threshold cascade.** Start with the seed set in a finite simple graph. At each
synchronous round, retain all active vertices and add every vertex of positive degree whose
active-neighbor fraction is at least its own threshold $\varphi_v\in(0,1]$. The result after
$t$ rounds is the active set at time $t$; an isolate is active exactly when seeded.

Source: D. J. Watts, *A simple model of global cascades on random networks* (2002),
[Model Specification, pp. 5767–5768](https://pmc.ncbi.nlm.nih.gov/articles/PMC122850/),
for the thresholds and irreversibility. Watts uses random asynchronous updates; here the
rounds are simultaneous on a fixed graph. -/
noncomputable def wattsCascade (φ : V → Set.Ioc (0 : ℝ) 1) (seed : Finset V) (t : ℕ) : Finset V :=
  (G.neighborQuotaRound (G.wattsQuota φ))^[t] seed

private theorem mem_round {q : V → ℕ} {A : Finset V} {v : V} : v ∈ G.neighborQuotaRound q A ↔
    v ∈ A ∨ q v ≤ (G.neighborFinset v ∩ A).card := by simp [neighborQuotaRound]

private theorem round_mono (q : V → ℕ) : Monotone (G.neighborQuotaRound q) := by
  intro A B sub v hv; rw [mem_round] at hv ⊢
  exact hv.imp (@sub v) (fun h ↦ h.trans (Finset.card_le_card (Finset.inter_subset_inter_left sub)))

private theorem persists (q : V → ℕ) (A : Finset V) : A ⊆ G.neighborQuotaRound q A :=
  fun _ h ↦ (mem_round G).mpr (.inl h)

private theorem quota_iff (φ : V → Set.Ioc (0 : ℝ) 1) (v : V) (A : Finset V) :
    G.wattsQuota φ v ≤ (G.neighborFinset v ∩ A).card ↔ 0 < G.degree v ∧
      (φ v : ℝ) ≤ ((G.neighborFinset v ∩ A).card : ℝ) / G.degree v := by
  by_cases hz : G.degree v = 0
  · have empty : G.neighborFinset v = ∅ := Finset.card_eq_zero.mp hz
    simp [wattsQuota, hz, empty]
  · have pos : 0 < G.degree v := Nat.pos_of_ne_zero hz
    rw [wattsQuota, ite_eq_right hz, Nat.ceil_le, and_iff_right pos,
      le_div_iff₀ (by exact_mod_cast pos)]

/-- **Fractional update and single-neighbor vulnerability.** In every synchronous Watts round
on a finite simple graph, a vertex is active next exactly if already active or of positive
degree with active-neighbor fraction at least its threshold. Isolates retain their seed state.
For degree $d>0$, a single active neighbor suffices precisely when $d\le\lfloor1/\varphi\rfloor$.

Source: D. J. Watts, *A simple model of global cascades on random networks* (2002),
[Model Specification and Exact Solution on an Arbitrary Random Graph, pp. 5767–5768](https://pmc.ncbi.nlm.nih.gov/articles/PMC122850/),
for the positive-degree rule and the vulnerable-degree cutoff; the seed-only rule for isolates
is the convention here. -/
theorem wattsCascade_update (φ : V → Set.Ioc (0 : ℝ) 1) (seed : Finset V) :
    let A := G.wattsCascade φ seed
    A 0 = seed ∧ (∀ t v, v ∈ A (t + 1) ↔ v ∈ A t ∨ 0 < G.degree v ∧
      (φ v : ℝ) ≤ ((G.neighborFinset v ∩ A t).card : ℝ) / G.degree v) ∧
    (∀ v, G.degree v = 0 → ∀ t, v ∈ A t ↔ v ∈ seed) ∧
    ∀ v, 0 < G.degree v → (G.wattsQuota φ v ≤ 1 ↔ G.degree v ≤ ⌊1 / (φ v : ℝ)⌋₊) := by
  intro A
  have step (t : ℕ) : A (t + 1) = G.neighborQuotaRound (G.wattsQuota φ) (A t) :=
    Function.iterate_succ_apply' ..
  have rule (t : ℕ) (v : V) := (mem_round G (q := G.wattsQuota φ) (A := A t) (v := v)).trans
    (or_congr_right (quota_iff G φ v (A t)))
  refine ⟨rfl, fun t v ↦ step t ▸ rule t v, ?_, ?_⟩
  · intro v hz t; induction t with
    | zero => rfl
    | succ t ih => rw [step, rule]; simp [hz, ih]
  · intro v pos
    have hp := (φ v).property.1
    rw [wattsQuota, ite_eq_right pos.ne', Nat.ceil_le, Nat.le_floor_iff (by positivity),
      le_div_iff₀ hp, mul_comm]; norm_num

private theorem terminal_facts (q : V → ℕ) (seed : Finset V) :
    let f := G.neighborQuotaRound q
    let A := f^[Fintype.card V] seed
    seed ⊆ A ∧ f A = A ∧ ∀ B, seed ⊆ B → f B ⊆ B → A ⊆ B := by
  intro f A
  let g := fun B ↦ f (seed ∪ B)
  have mf := round_mono G q
  have mg : Monotone g := fun _ _ sub ↦ mf (Finset.union_subset_union_right sub)
  let L := Finset.lfpFin g
  have fixed : g L = L := Finset.lfpFin_fixed mg
  have incl (B) : seed ⊆ g B := Finset.subset_union_left.trans (persists G q _)
  have seedL : seed ⊆ L := fixed ▸ incl L
  have comm : Function.Semiconj (seed ∪ ·) g f := fun B ↦ Finset.union_eq_right.mpr (incl B)
  have eq : L = A := by
    have he : seed ∪ L = f^[Fintype.card V] (seed ∪ ∅) := comm.iterate_right _ ∅
    simpa only [Finset.union_eq_right.mpr seedL, Finset.union_empty] using he
  rw [← eq]
  refine ⟨seedL, ?_, fun B sb cl ↦ Finset.lfpFin_le mg ?_⟩
  · simpa only [g, Finset.union_eq_right.mpr seedL] using fixed
  · simpa only [g, Finset.union_eq_right.mpr sb] using cl

/-- **Final active set of the finite Watts process.** The rounds grow by inclusion. By round
$n$, the number of vertices, the active set equals the least fixed point containing the seed,
and every later round gives exactly that set. Here $0<\varphi_v\le1$ may vary by vertex.

Sources:
- D. J. Watts, *A simple model of global cascades on random networks* (2002),
  [Model Specification, pp. 5767–5768](https://pmc.ncbi.nlm.nih.gov/articles/PMC122850/), for the local rule.
- D. Easley and J. Kleinberg, *Networks, Crowds, and Markets* (2010),
  [§19.3, pp. 575–577](https://www.cs.cornell.edu/home/kleinber/networks-book/networks-book-ch19.pdf#page=13),
  for stabilization in the common-threshold cascade. The bound of $n$ simultaneous rounds here
  allows thresholds to vary by vertex. -/
theorem wattsCascade_stabilizes (φ : V → Set.Ioc (0 : ℝ) 1) (seed : Finset V) :
    let f := G.neighborQuotaRound (G.wattsQuota φ)
    let A := G.wattsCascade φ seed
    let n := Fintype.card V
    Monotone A ∧ (∀ t, A (n + t) = A n) ∧
      IsLeast {B : Finset V | seed ⊆ B ∧ f B = B} (A n) := by
  intro f A n
  obtain ⟨contains, fixed, least⟩ := terminal_facts G (G.wattsQuota φ) seed
  refine ⟨(round_mono G _).monotone_iterate_of_le_map (persists G _ seed), ?_,
    ⟨⟨contains, fixed⟩, fun B h ↦ least B h.1 h.2.le⟩⟩
  intro t
  change f^[n + t] seed = f^[n] seed
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed fixed]

/-- **Watts activation in absolute edge weights.** For a finite simple graph give each
adjacent pair weight one and every other pair weight zero. A vertex is eligible exactly
when the sum over active vertices reaches its fractional threshold times its degree, with
absolute threshold one at degree zero.

Source: D. J. Watts, *A simple model of global cascades on random networks* (2002),
[Model Specification, pp. 5767–5768](https://pmc.ncbi.nlm.nih.gov/articles/PMC122850/),
for the fraction-of-neighbors rule; this is its unit-weight formulation. -/
theorem wattsQuota_iff_weight_sum (φ : V → Set.Ioc (0 : ℝ) 1) (A : Finset V) (v : V) :
    G.wattsQuota φ v ≤ (G.neighborFinset v ∩ A).card ↔
      (if G.degree v = 0 then 1 else (φ v : ℝ) * G.degree v) ≤
        ∑ u ∈ A, if G.Adj v u then (1 : ℝ) else 0 := by
  have eq : A.filter (G.Adj v) = G.neighborFinset v ∩ A := by
    ext x; simp [and_comm]
  rw [← Finset.sum_filter, Finset.sum_const, eq, nsmul_eq_mul, mul_one]
  by_cases hz : G.degree v = 0
  · have empty : G.neighborFinset v = ∅ := Finset.card_eq_zero.mp hz
    simp [wattsQuota, hz, empty]
  · simp only [wattsQuota, hz, ↓reduceIte, Nat.ceil_le]

/-- **Resistant vertex cluster.** In a finite simple graph with thresholds $0<\varphi_v\le1$,
every nonisolated member $v$ of a resistant cluster has strictly more than a $1-\varphi_v$
fraction of its neighbors inside the cluster. An isolated member is allowed.

Source: D. Easley and J. Kleinberg, *Networks, Crowds, and Markets* (2010),
[§19.5, “Heterogeneous Thresholds,” p. 581](https://www.cs.cornell.edu/home/kleinber/networks-book/networks-book-ch19.pdf#page=19),
for the strict, vertex-specific condition. Isolated vertices are included here. -/
def IsWattsResistant (φ : V → Set.Ioc (0 : ℝ) 1) (C : Finset V) : Prop :=
  ∀ v ∈ C, G.degree v = 0 ∨
    (1 - (φ v : ℝ)) * G.degree v < ((G.neighborFinset v ∩ C).card : ℝ)

private theorem not_eligible (φ : V → Set.Ioc (0 : ℝ) 1) (C : Finset V) (v : V) :
    ¬ G.wattsQuota φ v ≤ (G.neighborFinset v ∩ Cᶜ).card ↔ G.degree v = 0 ∨
      (1 - (φ v : ℝ)) * G.degree v < ((G.neighborFinset v ∩ C).card : ℝ) := by
  by_cases hz : G.degree v = 0
  · have empty : G.neighborFinset v = ∅ := Finset.card_eq_zero.mp hz
    simp [wattsQuota, hz, empty]
  · have cnt := Finset.card_inter_add_card_sdiff (G.neighborFinset v) C
    rw [Finset.sdiff_eq_inter_compl] at cnt
    have sum : ((G.neighborFinset v ∩ C).card : ℝ) + (G.neighborFinset v ∩ Cᶜ).card =
        G.degree v := by exact_mod_cast cnt
    simp only [wattsQuota, hz, ↓reduceIte, Nat.ceil_le, not_le, false_or]; constructor <;>
      intro small <;> linarith [sum]

private theorem resistant_iff_closed (φ : V → Set.Ioc (0 : ℝ) 1) (C : Finset V) :
    G.IsWattsResistant φ C ↔ G.neighborQuotaRound (G.wattsQuota φ) Cᶜ ⊆ Cᶜ := by
  constructor
  · intro h v activated; rcases (mem_round G).mp activated with hit | elig
    · exact hit
    · exact Finset.mem_compl.mpr fun inside ↦ ((not_eligible G φ C v).mpr (h v inside)) elig
  · intro closed v inside; apply (not_eligible G φ C v).mp
    exact fun elig ↦ Finset.mem_compl.mp (closed ((mem_round G).mpr (.inr elig))) inside

/-- **Largest resistant cluster and exact obstruction to a complete cascade.** In a finite
simple graph with heterogeneous Watts thresholds, the vertices left inactive at stabilization
form the greatest resistant cluster disjoint from the seeds. Thus every vertex activates
exactly when the seeds meet every nonempty resistant cluster, including singleton isolates.
The internal-density inequality for resistance is strict even when thresholds differ.

Source: D. Easley and J. Kleinberg, *Networks, Crowds, and Markets* (2010),
[§19.3, pp. 575–577](https://www.cs.cornell.edu/home/kleinber/networks-book/networks-book-ch19.pdf#page=13)
and [§19.5, pp. 581–583](https://www.cs.cornell.edu/home/kleinber/networks-book/networks-book-ch19.pdf#page=19),
for the common-threshold proof and the vertex-specific obstruction, respectively. The greatest
resistant set is made explicit here, including unseeded isolates. -/
theorem wattsCascade_resistant_obstruction (φ : V → Set.Ioc (0 : ℝ) 1) (seed : Finset V) :
    let L := G.wattsCascade φ seed (Fintype.card V)
    IsGreatest {C : Finset V | Disjoint seed C ∧ G.IsWattsResistant φ C} Lᶜ ∧
      (L = Finset.univ ↔ ∀ C : Finset V, G.IsWattsResistant φ C → C.Nonempty →
        (seed ∩ C).Nonempty) := by
  intro L
  obtain ⟨initial, fixed, least⟩ := terminal_facts G (G.wattsQuota φ) seed
  have dis : Disjoint seed Lᶜ := Finset.disjoint_left.mpr
    (fun _ hs hc ↦ Finset.mem_compl.mp hc (initial hs))
  have res : G.IsWattsResistant φ Lᶜ := (resistant_iff_closed G φ _).mpr (by
    rw [compl_compl]; exact fixed.le)
  have max {C} (d : Disjoint seed C) (h : G.IsWattsResistant φ C) : C ⊆ Lᶜ := by
    have sub := least Cᶜ (Finset.subset_compl_iff_disjoint_right.mpr d)
      ((resistant_iff_closed G φ C).mp h)
    change L ⊆ Cᶜ at sub
    simpa only [compl_compl] using Finset.compl_subset_compl.mpr sub
  refine ⟨⟨⟨dis, res⟩, fun C h ↦ max h.1 h.2⟩, ?_⟩
  constructor
  · intro full C h ne; by_contra! empty
    have bound := max (Finset.disjoint_iff_inter_eq_empty.mpr empty) h
    obtain ⟨x, hx⟩ := ne; have := bound hx; simp [full] at this
  · intro hit; apply Finset.eq_univ_of_forall; intro x; by_contra absent
    obtain ⟨y, hy⟩ := hit Lᶜ res ⟨x, Finset.mem_compl.mpr absent⟩
    exact Finset.disjoint_left.mp dis (Finset.mem_inter.mp hy).1 (Finset.mem_inter.mp hy).2

/-- **Fair partial updates have the same Watts limit.** On a finite simple graph with vertex
thresholds in $(0,1]$, start from the same seed as the synchronous cascade. A schedule may
wait or add any subset of currently eligible vertices, but must not deactivate a vertex. If
each eligible vertex eventually appears, the schedule becomes constant at the synchronous
final set, with no prescribed bound on the number of waiting rounds.

Source: D. J. Watts, *A simple model of global cascades on random networks* (2002),
[Model Specification, pp. 5767–5768](https://pmc.ncbi.nlm.nih.gov/articles/PMC122850/),
for irreversible asynchronous updates. Here fairness is deterministic and allows idle rounds. -/
theorem wattsCascade_fair_limit (φ : V → Set.Ioc (0 : ℝ) 1) (seed : Finset V)
    (B : ℕ → Finset V) (start : B 0 = seed) (grow : ∀ t, B t ⊆ B (t + 1))
    (legal : ∀ t, B (t + 1) ⊆ G.neighborQuotaRound (G.wattsQuota φ) (B t))
    (fair : ∀ t v, v ∈ G.neighborQuotaRound (G.wattsQuota φ) (B t) → ∃ s ≥ t, v ∈ B s) :
    ∃ t, ∀ s ≥ t, B s = G.wattsCascade φ seed (Fintype.card V) := by
  classical
  let L := G.wattsCascade φ seed (Fintype.card V)
  obtain ⟨initial, fixed, least⟩ := terminal_facts G (G.wattsQuota φ) seed
  have bound (n : ℕ) : B n ⊆ L := by
    induction n with
    | zero => exact start ▸ initial
    | succ n ih => exact (legal n).trans ((round_mono G _ ih).trans fixed.le)
  have monoB := monotone_nat_of_le_succ grow
  obtain ⟨t, constant : ∀ s ≥ t, B t = B s⟩ :=
    WellFoundedGT.monotone_chain_condition (⟨B, monoB⟩ : ℕ →o Finset V)
  have closed : G.neighborQuotaRound (G.wattsQuota φ) (B t) ⊆ B t := by
    intro v eligible; obtain ⟨s, hs, hit⟩ := fair t v eligible
    exact (constant s hs).symm ▸ hit
  have seedB : seed ⊆ B t := start ▸ monoB (Nat.zero_le t)
  exact ⟨t, fun s hs ↦ (constant s hs).symm.trans ((bound t).antisymm (least _ seedB closed))⟩

/-- **Activation times when one neighbor suffices.** In a finite simple graph assume each
positive-degree vertex satisfies the vulnerable-degree cutoff for its Watts threshold. The
vertices active at time $t$ are exactly those reached by a walk of length at most $t$ from
some seed. In particular a vertex in a different connected component never activates, and an
isolated seed is present already at time zero.

Source: D. J. Watts, *A simple model of global cascades on random networks* (2002),
[Exact Solution on an Arbitrary Random Graph, p. 5768](https://pmc.ncbi.nlm.nih.gov/articles/PMC122850/),
for the single-neighbor condition and propagation within vulnerable clusters. The time-indexed
statement concerns the synchronous finite-graph process. -/
theorem wattsCascade_vulnerable_walk_iff (φ : V → Set.Ioc (0 : ℝ) 1) (seed : Finset V)
    (vulnerable : ∀ v, 0 < G.degree v → G.degree v ≤ ⌊1 / (φ v : ℝ)⌋₊) (t : ℕ) (v : V) :
    v ∈ G.wattsCascade φ seed t ↔ ∃ s ∈ seed, ∃ p : G.Walk s v, p.length ≤ t := by
  let A := G.wattsCascade φ seed
  have one (w : V) : G.wattsQuota φ w = 1 := by
    by_cases hz : G.degree w = 0
    · simp [wattsQuota, hz]
    · have pos := Nat.pos_of_ne_zero hz
      have le := ((wattsCascade_update G φ seed).2.2.2 w pos).mpr (vulnerable w pos)
      have hp := (φ w).property.1
      have hd : (0 : ℝ) < G.degree w := by exact_mod_cast pos
      exact Nat.le_antisymm le (by simpa [wattsQuota, hz] using
        (Nat.ceil_pos.mpr (mul_pos hp hd) : 0 < ⌈(φ w : ℝ) * G.degree w⌉₊))
  have atNext (n : ℕ) (w : V) : w ∈ A (n + 1) ↔ w ∈ A n ∨ ∃ z ∈ A n, G.Adj z w := by
    change w ∈ (G.neighborQuotaRound (G.wattsQuota φ))^[n + 1] seed ↔ _
    rw [Function.iterate_succ_apply', mem_round, one]
    apply or_congr_right
    change 0 < (G.neighborFinset w ∩ A n).card ↔ _
    rw [Finset.card_pos]; constructor
    · rintro ⟨z, hz⟩; obtain ⟨hn, ha⟩ := Finset.mem_inter.mp hz
      exact ⟨z, ha, ((G.mem_neighborFinset w z).mp hn).symm⟩
    · rintro ⟨z, ha, adj⟩
      exact ⟨z, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w z).mpr adj.symm, ha⟩⟩
  change v ∈ A t ↔ _
  induction t generalizing v with
  | zero =>
    refine ⟨fun h ↦ ⟨v, h, .nil, le_rfl⟩, ?_⟩
    rintro ⟨s, hs, p, len⟩; exact Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero len) ▸ hs
  | succ n ih =>
    rw [atNext]; constructor
    · rintro (old | ⟨w, hw, adj⟩)
      · obtain ⟨s, hs, p, le⟩ := (ih v).mp old; exact ⟨s, hs, p, le.trans n.le_succ⟩
      · obtain ⟨s, hs, p, le⟩ := (ih w).mp hw
        exact ⟨s, hs, p.concat adj, by simpa using Nat.succ_le_succ le⟩
    · rintro ⟨s, hs, p, le⟩; by_cases early : p.length ≤ n
      · exact .inl ((ih v).mpr ⟨s, hs, p, early⟩)
      · have nonnil : ¬ p.Nil := fun h ↦ early (by cases h; simp)
        exact .inr ⟨p.penultimate, (ih _).mpr ⟨s, hs, p.dropLast, by rw [p.length_dropLast]; omega⟩,
          p.adj_penultimate nonnil⟩

/-- **Complementary peeling gives every inactive Watts layer.** In a finite simple graph, let
$q_v$ be the integer quota of $v$ for its Watts threshold. Start with the unseeded vertices.
In each round keep a vertex of the remaining set if its internal degree plus $q_v$ exceeds
its original degree. After $t$ rounds this leaves exactly the vertices still inactive in the
synchronous cascade. The strict inequality retains unseeded isolates and removes ties at the
activation threshold.

Source: D. Easley and J. Kleinberg, *Networks, Crowds, and Markets* (2010),
[§19.3, pp. 575–577](https://www.cs.cornell.edu/home/kleinber/networks-book/networks-book-ch19.pdf#page=13)
and [§19.5, pp. 581–583](https://www.cs.cornell.edu/home/kleinber/networks-book/networks-book-ch19.pdf#page=19),
for the terminal obstruction with common and individual thresholds. The finite-round peeling
identity is proved here. -/
theorem wattsCascade_peeling (φ : V → Set.Ioc (0 : ℝ) 1) (seed : Finset V) (t : ℕ) :
    let peel := fun C : Finset V ↦ C.filter (fun v ↦
      G.degree v < (G.neighborFinset v ∩ C).card + G.wattsQuota φ v)
    (G.wattsCascade φ seed t)ᶜ = peel^[t] seedᶜ := by
  intro peel
  have dual (A : Finset V) : (G.neighborQuotaRound (G.wattsQuota φ) A)ᶜ = peel Aᶜ := by
    ext v; simp only [Finset.mem_compl, mem_round, not_or, peel, Finset.mem_filter]
    apply and_congr_right; intro _
    have sum := Finset.card_inter_add_card_sdiff (G.neighborFinset v) A
    rw [Finset.sdiff_eq_inter_compl, G.card_neighborFinset_eq_degree] at sum; omega
  exact Function.Semiconj.iterate_right dual t seed

end SimpleGraph
