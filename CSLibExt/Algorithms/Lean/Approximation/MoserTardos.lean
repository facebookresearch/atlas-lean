/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# Moser–Tardos resampling in the variable model

For finite types of variables and event labels, the model specifies measurable bad events on the
products of their designated variable sets. The overlap graph is a `SimpleGraph` on the labels,
the graph interface of the finite general Lovász local lemma. The run itself needs no local-lemma
inequality. The designated sets need not be minimal, unlike the convention in the paper.
Lopsidependence is a relation on the labels that only events with overlapping designated sets
can satisfy.

Independent entries with each variable's own probability law are supplied by the product measure
on the space of tables. Fixing a table and a seed makes the run deterministic. The rule may use
past events and inspect the entire table; no measurability of that rule, or independence conditional
on its choices, is asserted. We define every finite prefix and a log that need not end.

## References

* Robin A. Moser and Gábor Tardos, “A Constructive Proof of the General Lovász Local Lemma,”
  *Journal of the ACM* **57**(2), Article 11 (2010), pp. 11:1–11:15,
  §1, Algorithm 1.1 (p. 11:3), and §2, execution logs and the random source (pp. 11:5, 11:7).
  doi:10.1145/1667053.1667060
* [Robin A. Moser and Gábor Tardos, *A constructive proof of the general Lovász Local Lemma*,
  arXiv:0903.0544v3 (§6, lopsidependence)][moser2009constructive]
-/

@[expose] public section

open MeasureTheory

namespace Cslib.Algorithms.Lean.MoserTardos

/-- **Variable model.** For finite types `V` of variables and `E` of event labels, each variable
`v` has values in the measurable space `X v`. An event `e` is a measurable set of assignments to
its designated variables `vbl e`. The set of variables can be empty and need not be minimal:
this generalizes the choice of `vbl` in Moser and Tardos, §1 (p. 11:3). -/
structure VariableModel (V E : Type*) (X : V → Type*) [Finite V] [Finite E]
    [∀ v, MeasurableSpace (X v)] where
  /-- Variables to read and resample for an event. -/
  vbl : E → Finset V
  /-- Bad assignments on the designated variables, with the product measurable structure. -/
  bad (e : E) : Set ((v : vbl e) → X v)
  /-- Each bad event is measurable on its restricted assignment space. -/
  measurableSet_bad (e : E) : MeasurableSet (bad e)

variable {V E : Type*} {X : V → Type*}

/-- **Resampling table.** A table `T` assigns an `X v` value to every coordinate `(v, k)`;
`T (v, 0)` is the initial value and `T (v, k)` is the value after `k` resamplings of `v`. -/
abbrev ResamplingTable (X : V → Type*) := (c : V × ℕ) → X c.1

/-- **Independent resampling table law.** Given a probability measure `μ v` on each measurable
value space `X v`, the table is sampled from the product measure over all `(v, k)`. Its coordinate
projections are mutually independent and each projection `(v, k)` has law `μ v`, including `k = 0`.
This is the random source of Moser and Tardos, §2 (p. 11:7). -/
noncomputable def resamplingTableMeasure [∀ v, MeasurableSpace (X v)]
    (μ : (v : V) → Measure (X v)) [∀ v, IsProbabilityMeasure (μ v)] :
    Measure (ResamplingTable X) :=
  Measure.infinitePi fun c : V × ℕ ↦ μ c.1

variable [Finite V] [Finite E] [∀ v, MeasurableSpace (X v)]

/-- **Occurrence in the variable model.** An event holds at an assignment if the restriction of
that assignment to the event's designated variables belongs to its bad set. -/
def VariableModel.Holds (M : VariableModel V E X) (σ : (v : V) → X v) (e : E) : Prop :=
  (fun v : M.vbl e ↦ σ v) ∈ M.bad e

/-- **Occurrence from an agreeing local assignment.** In a variable model with finite variable and
label types and measurable value spaces, let `a` be an assignment on the variables designated
by `e`. If `a` agrees with a full assignment `σ` at every designated variable, then `e` holds
at `σ` exactly when `a` belongs to the bad set for `e`. -/
theorem VariableModel.holds_iff_mem_bad_of_agrees (M : VariableModel V E X) (e : E)
    {σ : (v : V) → X v} {a : (v : M.vbl e) → X v} (h : ∀ v : M.vbl e, σ v = a v) :
    M.Holds σ e ↔ a ∈ M.bad e := by
  change (fun v : M.vbl e ↦ σ v) ∈ M.bad e ↔ a ∈ M.bad e
  rw [show (fun v : M.vbl e ↦ σ v) = a from funext h]

/-- **Variable-model dependency graph.** Distinct labels are adjacent exactly when their
designated variable sets intersect. An event with no variables has no neighbors. -/
def VariableModel.dependencyGraph (M : VariableModel V E X) : SimpleGraph E where
  Adj e f := e ≠ f ∧ ¬Disjoint (M.vbl e) (M.vbl f)
  symm := ⟨fun _ _ h ↦ ⟨Ne.symm h.1, fun h' ↦ h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- **Lopsidependence.** Events $i$ and $j$ of a variable model $M$ are lopsidependent if there
are assignments $f$ and $g$ of all the variables with $f(v) = g(v)$ for every variable $v$
outside $\mathrm{vbl}(i) \cap \mathrm{vbl}(j)$ (`M.vbl i ∩ M.vbl j`), such that $i$ holds at $f$,
$j$ holds at $g$, and $j$ does not hold at $f$ or $i$ does not hold at $g$. Here
$\mathrm{vbl}(i)$ is the designated variable set of $i$, which need not be minimal.

Moser and Tardos define lopsidependence with the minimal set of variables determining each event
in place of its designated set; the source does not consider non-minimal designated sets.

Sources:
- [Robin A. Moser and Gábor Tardos, *A Constructive Proof of the General Lovász Local Lemma*,
  Journal of the ACM 57(2), 2010][moser2010constructive]
- [Robin A. Moser and Gábor Tardos, *A constructive proof of the general Lovász Local Lemma*,
  arXiv:0903.0544v3 (§6)][moser2009constructive] -/
def VariableModel.Lopsidependent (M : VariableModel V E X) (i j : E) : Prop :=
  ∃ f g : (v : V) → X v, (∀ v ∉ (M.vbl i : Set V) ∩ M.vbl j, f v = g v) ∧
    M.Holds f i ∧ M.Holds g j ∧ (¬M.Holds f j ∨ ¬M.Holds g i)

/-- **Events with disjoint variable sets are never lopsidependent.** In a variable model $M$, if
the designated variable sets $\mathrm{vbl}(i)$ and $\mathrm{vbl}(j)$ of events $i$ and $j$ are
disjoint, then $i$ and $j$ are not lopsidependent.

Moser and Tardos remark this for their minimal variable sets; for designated variable sets,
which need not be minimal, it is derived here.

Sources:
- [Robin A. Moser and Gábor Tardos, *A Constructive Proof of the General Lovász Local Lemma*,
  Journal of the ACM 57(2), 2010][moser2010constructive]
- [Robin A. Moser and Gábor Tardos, *A constructive proof of the general Lovász Local Lemma*,
  arXiv:0903.0544v3 (§6)][moser2009constructive] -/
theorem VariableModel.not_lopsidependent_of_disjoint (M : VariableModel V E X) {i j : E}
    (h : Disjoint (M.vbl i) (M.vbl j)) : ¬M.Lopsidependent i j := by
  rintro ⟨f, g, hfg, hfi, hgj, hn⟩
  obtain rfl : f = g := funext fun v ↦ hfg v fun hv ↦ Finset.disjoint_left.mp h hv.1 hv.2
  exact hn.elim (· hgj) (· hfi)

theorem VariableModel.not_lopsidependent_self (M : VariableModel V E X) (i : E) :
    ¬M.Lopsidependent i i := by
  rintro ⟨f, g, -, hfi, hgi, hn⟩
  exact hn.elim (· hfi) (· hgi)

@[symm]
theorem VariableModel.Lopsidependent.symm {M : VariableModel V E X} {i j : E}
    (h : M.Lopsidependent i j) : M.Lopsidependent j i := by
  obtain ⟨f, g, hfg, hfi, hgj, hn⟩ := h
  exact ⟨g, f, fun v hv ↦ (hfg v fun h' ↦ hv ⟨h'.2, h'.1⟩).symm, hgj, hfi, hn.symm⟩

theorem VariableModel.Lopsidependent.adj {M : VariableModel V E X} {i j : E}
    (h : M.Lopsidependent i j) : M.dependencyGraph.Adj i j := by
  refine show i ≠ j ∧ ¬Disjoint (M.vbl i) (M.vbl j) from
    ⟨?_, fun hd ↦ M.not_lopsidependent_of_disjoint hd h⟩
  rintro rfl
  exact M.not_lopsidependent_self i h

/-- **Valid event selection.** Given a seed, the whole table `T`, the current resampling counts
`k`, and the chronological log so far, `choose` returns `some e` or `none`. For every such input,
`some e` requires `e` to hold at `v ↦ T (v, k v)`, and `none` requires no event to hold; thus
`none` is returned exactly when no event holds. Deterministic rules can use `Unit` as seed;
a randomized rule can use a sampled seed. No law on the seed is imposed here. -/
structure SelectionRule (M : VariableModel V E X) (Seed : Type*) where
  /-- Event selected for resampling, or `none` when all events are avoided. -/
  choose : Seed → ResamplingTable X → (V → ℕ) → List E → Option E
  /-- Only events holding in the current assignment may be picked; stopping is not premature. -/
  valid (seed : Seed) (T : ResamplingTable X) (k : V → ℕ) (log : List E) :
    match choose seed T k log with
    | some e => M.Holds (fun v ↦ T (v, k v)) e
    | none => ∀ e, ¬M.Holds (fun v ↦ T (v, k v)) e

/-- **Finite run prefix.** The run state records the number of resamplings of each variable and
the events resampled so far in chronological order. -/
structure RunPrefix (V E : Type*) where
  /-- Number of times each variable has been resampled. -/
  count : V → ℕ
  /-- Events whose variables have been resampled, earliest first. -/
  log : List E

variable {Seed : Type*}

/-- **Moser–Tardos resampling algorithm in the variable model.** For finite variable and event
index types, decidable variable equality, a model with measurable local events, a fixed table `T`,
a valid (possibly table-aware) rule and a seed, `run n` gives the prefix through at most `n`
resamplings. At `0`, the log is empty and each count is zero, so the assignment reads `T (v, 0)`.
A chosen event holds before the step; the algorithm appends its label and increases the count of
exactly its designated variables, advancing each to its next table entry. An empty designated set
still yields a log entry when chosen. If no event holds, the state is unchanged from then on. No
termination is assumed. The independent-table interpretation uses `resamplingTableMeasure`.
This is Algorithm 1.1 with the random source and log of §2 of Moser and Tardos (pp. 11:3, 11:5,
11:7), allowing designated variable sets that are not minimal. -/
def VariableModel.run [DecidableEq V] (M : VariableModel V E X)
    (rule : SelectionRule M Seed) (seed : Seed) (T : ResamplingTable X) : ℕ → RunPrefix V E
  | 0 => ⟨fun _ ↦ 0, []⟩
  | n + 1 =>
    let p := M.run rule seed T n
    match rule.choose seed T p.count p.log with
    | none => p
    | some e => ⟨fun v ↦ if v ∈ M.vbl e then p.count v + 1 else p.count v, p.log ++ [e]⟩

/-- **Execution log.** For the same inputs as `VariableModel.run`, `executionLog n` is the event
at zero-based resampling index `n`, or `none` if the algorithm stopped before doing that
resampling. It is defined at every index without requiring a finite total number of steps. -/
def VariableModel.executionLog [DecidableEq V] (M : VariableModel V E X)
    (rule : SelectionRule M Seed) (seed : Seed) (T : ResamplingTable X) (n : ℕ) : Option E :=
  (M.run rule seed T (n + 1)).log[n]?

end Cslib.Algorithms.Lean.MoserTardos
