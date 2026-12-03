/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Graph.ArcNetworkDAGDecomposition
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Offset networks for junction-only path fitting

An arc-only fitting instance consists of a finite labeled directed graph, nonnegative real
junction coverages and one real penalty per junction. Forward and backward adjustments are
priced separately; free boundary arcs and saturated demand arcs account for conservation.
For strictly ranked networks and continuous nondecreasing penalties on nonnegative errors,
optimal loads are realized by weighted source-to-sink paths. `TerminalPath.vertices_nodup_of_rank`
gives vertex simplicity in this setting. Off a DAG the route domain is arc-simple terminal
walks (trails), which may revisit vertices. Only junctions contribute cost:
isolated vertices are both sources and sinks but carry no original arc throughput.

Source: A. I. Tomescu, A. Kuosmanen, R. Rizzi and V. Mäkinen, *A novel min-cost flow
method for estimating transcript expression with RNA-Seq* (2013), Problem 2,
Lemma 1 and Theorem 1, <https://doi.org/10.1186/1471-2105-14-S5-S15>.
-/

@[expose] public section

namespace Cslib.Bioinformatics.OffsetFlow

open MathlibExt.Combinatorics.Graph.ArcNetwork

variable {V E : Type*}

/-- Original vertices and four disjoint auxiliary vertices: inlet, outlet, supply and drain. -/
abbrev Vertex (V : Type*) := V ⊕ Fin 4

/-- Tags distinguish both orientations of each labeled junction, two free boundary arcs
and two demand arcs per vertex before filtering, and the single free return arc. -/
abbrev Slot (V E : Type*) := E ⊕ E ⊕ V ⊕ V ⊕ V ⊕ V ⊕ Unit

namespace Slot

@[match_pattern] abbrev forward (e : E) : Slot V E := .inl e
@[match_pattern] abbrev backward (e : E) : Slot V E := .inr (.inl e)
@[match_pattern] abbrev enter (v : V) : Slot V E := .inr (.inr (.inl v))
@[match_pattern] abbrev leave (v : V) : Slot V E := .inr (.inr (.inr (.inl v)))
@[match_pattern] abbrev supply (v : V) : Slot V E := .inr (.inr (.inr (.inr (.inl v))))
@[match_pattern] abbrev drain (v : V) : Slot V E := .inr (.inr (.inr (.inr (.inr (.inl v)))))
@[match_pattern] abbrev back : Slot V E := .inr (.inr (.inr (.inr (.inr (.inr ())))))

end Slot

open Slot

/-- Tail of a tagged candidate arc, before restricting to present boundary and demand arcs. -/
def arcTail (tail head : E → V) : Slot V E → Vertex V
  | forward e => .inl (tail e)
  | backward e => .inl (head e)
  | enter _ => .inr 0
  | leave v | drain v => .inl v
  | supply _ => .inr 2
  | back => .inr 1

/-- Head of a tagged candidate arc, before restricting to present boundary and demand arcs. -/
def arcHead (tail head : E → V) : Slot V E → Vertex V
  | forward e => .inl (head e)
  | backward e => .inl (tail e)
  | enter v | supply v => .inl v
  | leave _ => .inr 1
  | drain _ => .inr 3
  | back => .inr 0

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Incoming minus outgoing amounts at a vertex, using the labeled-arc incidence matrix. -/
abbrev net (tail head : E → V) (x : E → ℝ) := (incidenceMatrix tail head).mulVec x

/-- Exactly the arcs installed for the given real coverage: the two junction orientations,
free arcs at actual sources/sinks, the return, and demands for strictly signed imbalances. -/
def Present (tail head : E → V) (c : E → ℝ) : Slot V E → Prop
  | forward _ | backward _ | back => True
  | enter v => ∀ e, head e ≠ v
  | leave v => ∀ e, tail e ≠ v
  | supply v => 0 < net tail head c v
  | drain v => net tail head c v < 0

/-- The installed offset arcs. Parallel junctions, their reversals and all auxiliary arcs
remain distinct. At an isolated vertex both free boundary arcs are installed. -/
abbrev Arc (tail head : E → V) (c : E → ℝ) := {a // Present tail head c a}

/-- Extend an assignment on the installed arcs by zero to the candidate tags. -/
noncomputable def amount {tail head : E → V} {c : E → ℝ} (z : Arc tail head c → ℝ)
    (a : Slot V E) : ℝ := by classical exact if h : Present tail head c a then z ⟨a, h⟩ else 0

/-- Inflow required at each vertex of the finite network for a real coverage target. Originals
and free terminals are balanced. The supply has nonpositive prescribed net inflow and the
drain has nonnegative prescribed net inflow; both can vanish. -/
noncomputable def required (tail head : E → V) (c : E → ℝ) : Vertex V → ℝ
  | .inl _ => 0
  | .inr i => if i = 2 then -(∑ v, max (net tail head c v) 0) else
      if i = 3 then ∑ v, max (-net tail head c v) 0 else 0

open scoped Classical in
/-- Feasibility of a real assignment on the installed offset arcs: nonnegativity, finite
reverse and demand capacities, and the prescribed incidence balance at *every* vertex.
Forward, boundary and return arcs have no finite upper bound. -/
def Feasible (tail head : E → V) (c : E → ℝ) (z : Arc tail head c → ℝ) : Prop :=
  (∀ a, 0 ≤ z a) ∧ (∀ e, amount z (backward e) ≤ c e) ∧
    (∀ v, amount z (supply v) ≤ max (net tail head c v) 0) ∧
    (∀ v, amount z (drain v) ≤ max (-net tail head c v) 0) ∧
    net (fun a => arcTail tail head a.val) (fun a => arcHead tail head a.val) z =
      required tail head c

variable {tail head : E → V} {c : E → ℝ}

private theorem net_ite (t h : E → V) (x : E → ℝ) (v : V) : net t h x v =
    (∑ e, if h e = v then x e else 0) - ∑ e, if t e = v then x e else 0 := by
  rw [net, incidence_mulVec, Finset.sum_filter, Finset.sum_filter]

open scoped Classical in
/-- For an arbitrary real assignment to the installed arcs, extending by zero to absent
candidate arcs preserves incidence balance at each original or auxiliary vertex. -/
theorem net_extend (z : Arc tail head c → ℝ) (v : Vertex V) :
    net (fun a => arcTail tail head a.val) (fun a => arcHead tail head a.val) z v =
      net (arcTail tail head) (arcHead tail head) (amount z) v := by
  classical
  unfold net Matrix.mulVec dotProduct
  let term (a : Slot V E) := incidenceMatrix (arcTail tail head) (arcHead tail head) v a *
    amount z a
  change _ = ∑ a, term a
  rw [← Fintype.sum_subtype_add_sum_subtype (Present tail head c) term]
  have hz : ∀ a : {a // ¬Present tail head c a}, term a = 0 := fun a => by
    simp [term, amount, a.property]
  simp only [hz, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl (fun a _ => by simp [incidenceMatrix, term, amount, a.property])

open scoped Classical in
private theorem net_original (u : Slot V E → ℝ) (v : V) :
    net (arcTail tail head) (arcHead tail head) u (.inl v) =
      net tail head (u ∘ forward) v - net tail head (u ∘ backward) v +
        u (enter v) - u (leave v) + u (supply v) - u (drain v) := by
  simp [net_ite, Fintype.sum_sum_type, arcHead, arcTail, forward, backward, enter, leave,
    supply, drain, Function.comp_def]
  ring

open scoped Classical in
omit [DecidableEq E] in
private theorem net_aux (u : Slot V E → ℝ) :
    net (arcTail tail head) (arcHead tail head) u (.inr 0) = u back - ∑ v, u (enter v) ∧
    net (arcTail tail head) (arcHead tail head) u (.inr 1) = (∑ v, u (leave v)) - u back ∧
    net (arcTail tail head) (arcHead tail head) u (.inr 2) = -(∑ v, u (supply v)) ∧
    net (arcTail tail head) (arcHead tail head) u (.inr 3) = ∑ v, u (drain v) := by
  norm_num [net_ite, Fintype.sum_sum_type, arcHead, arcTail, forward, backward, enter, leave,
    supply, drain, back]

private theorem split_max (y : ℝ) : max y 0 - max (-y) 0 = y := posPart_sub_negPart y

private theorem sum_parts (x : E → ℝ) :
    (∑ v, max (net tail head x v) 0) = ∑ v, max (-net tail head x v) 0 := by
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simpa only [split_max] using sum_incidenceMatrix_mulVec_eq_zero tail head x

/-- For any real coverage on a finite network the prescribed balances of the installed
offset network sum to zero; this statement alone does not assert feasibility. -/
theorem sum_required (tail head : E → V) (c : E → ℝ) : ∑ v, required tail head c v = 0 := by
  rw [Fintype.sum_sum_type]
  simp [required, Fin.sum_univ_succ, sum_parts (tail := tail) (head := head) c]

/-- In any feasible real offset assignment, all supply and drain arcs attain capacity.
A tag that was not installed has zero amount and zero capacity. -/
theorem demand_saturated {z : Arc tail head c → ℝ} (hz : Feasible tail head c z) (v : V) :
    amount z (supply v) = max (net tail head c v) 0 ∧
      amount z (drain v) = max (-net tail head c v) 0 := by
  classical
  have eqn (i : Fin 4) := (net_extend z (.inr i)).symm.trans (congrFun hz.2.2.2.2 (.inr i))
  have h₂ := (net_aux (tail := tail) (head := head) (amount z)).2.2.1.symm.trans (eqn 2)
  have h₃ := (net_aux (tail := tail) (head := head) (amount z)).2.2.2.symm.trans (eqn 3)
  simp only [required, ite_true, Fin.reduceEq, ite_false, neg_inj] at h₂ h₃
  exact ⟨(Finset.sum_eq_sum_iff_of_le (fun i _ => hz.2.2.1 i)).mp h₂ v (Finset.mem_univ _),
    (Finset.sum_eq_sum_iff_of_le (fun i _ => hz.2.2.2.1 i)).mp h₃ v (Finset.mem_univ _)⟩

/-- The original arc load represented by an assignment to the tagged offset arcs, without
requiring that assignment or the coverage to be feasible. -/
noncomputable def project (c : E → ℝ) (z : Arc tail head c → ℝ) : E → ℝ :=
  c + amount z ∘ forward - amount z ∘ backward

/-- A feasible offset assignment projects to nonnegative real junction loads balanced at
every vertex with incident arcs in both directions. This direction does not need acyclicity. -/
theorem project_feasible {z : Arc tail head c → ℝ} (hz : Feasible tail head c z) :
    IsTerminalFlow tail head (project c z) := by
  classical
  constructor
  · intro e
    have hF : 0 ≤ amount z (forward e) := by simpa [amount, Present] using hz.1 ⟨forward e, ⟨⟩⟩
    have hB := hz.2.1 e
    change 0 ≤ c e + amount z (forward e) - amount z (backward e)
    linarith
  · intro v ⟨a, ha⟩ ⟨b, hb⟩
    have h := (net_original (tail := tail) (head := head) (amount z) v).symm.trans
      ((net_extend z (.inl v)).symm.trans (congrFun hz.2.2.2.2 (.inl v)))
    have noIn : ¬Present tail head c (enter v) := fun h => h a ha
    have noOut : ¬Present tail head c (leave v) := fun h => h b hb
    have hI : amount z (enter v) = 0 := by simp [amount, noIn]
    have hO : amount z (leave v) = 0 := by simp [amount, noOut]
    rw [hI, hO, (demand_saturated hz v).1, (demand_saturated hz v).2] at h
    change _ = (0 : ℝ) at h
    rw [project, Matrix.mulVec_sub, Matrix.mulVec_add]
    change net tail head c v + _ - _ = 0
    linarith [split_max (net tail head c v)]

private theorem no_in (x : E → ℝ) (v : V) (hv : ∀ a, head a ≠ v) :
    net tail head x v = -(∑ e, if tail e = v then x e else 0) := by simp [net_ite, hv]

private theorem no_out (x : E → ℝ) (v : V) (hv : ∀ a, tail a ≠ v) :
    net tail head x v = ∑ e, if head e = v then x e else 0 := by simp [net_ite, hv]

private theorem inflow_sign {x : E → ℝ} (hx : IsTerminalFlow tail head x)
    (v : V) (h : ∃ e, head e = v) : 0 ≤ net tail head x v := by
  by_cases h' : ∃ e, tail e = v
  · exact (hx.2 v h h').ge
  · rw [no_out x v (fun e he => h' ⟨e, he⟩)]
    exact Finset.sum_nonneg fun e _ => by split <;> first | exact hx.1 e | exact le_rfl

private theorem outflow_sign {x : E → ℝ} (hx : IsTerminalFlow tail head x)
    (v : V) (h : ∃ e, tail e = v) : net tail head x v ≤ 0 := by
  by_cases h' : ∃ e, head e = v
  · exact (hx.2 v h' h).le
  · rw [no_in x v (fun e he => h' ⟨e, he⟩), neg_nonpos]
    exact Finset.sum_nonneg fun e _ => by split <;> first | exact hx.1 e | exact le_rfl

open scoped Classical in
/-- In a finite labeled graph, nonnegative real arc loads conserved at internal vertices
have equal total outflow of actual sources and total inflow of actual sinks. A vertex of
both kinds contributes zero on both sides, irrespective of any auxiliary circulation. -/
theorem boundary_totals {x : E → ℝ} (hx : IsTerminalFlow tail head x) :
    (∑ v, if ∀ a, head a ≠ v then ∑ e, if tail e = v then x e else 0 else 0) =
      ∑ v, if ∀ a, tail a ≠ v then ∑ e, if head e = v then x e else 0 else 0 := by
  classical
  have sums (a : E → V) (v : V) : 0 ≤ ∑ e, if a e = v then x e else 0 :=
    Finset.sum_nonneg fun e _ => by split <;> first | exact hx.1 e | exact le_rfl
  calc _ = ∑ v, max (-net tail head x v) 0 := by
          apply Finset.sum_congr rfl
          intro v _
          split_ifs with h
          · simp [no_in x v h, (sums tail v)]
          · push Not at h
            simp [inflow_sign hx v h]
       _ = ∑ v, max (net tail head x v) 0 := (sum_parts x).symm
       _ = _ := by
          apply Finset.sum_congr rfl
          intro v _
          split_ifs with h
          · simp [no_out x v h, (sums head v)]
          · push Not at h
            simp [outflow_sign hx v h]

/-- The canonical adjustment for arbitrary real inputs: positive and negative parts of
load minus coverage, terminal net outflows/inflows, their return, and demand capacities.
For nonnegative coverage and a terminal flow, `lift_feasible` proves that its restriction to
installed arcs is feasible. -/
noncomputable def liftValue (tail head : E → V) (c x : E → ℝ) : Slot V E → ℝ
  | forward e => max (x e - c e) 0
  | backward e => max (c e - x e) 0
  | enter v => max (-net tail head x v) 0
  | leave v => max (net tail head x v) 0
  | supply v => max (net tail head c v) 0
  | drain v => max (-net tail head c v) 0
  | back => ∑ v, max (net tail head x v) 0

/-- The canonical real assignment for given target coverage and loads on a finite labeled
network, restricted to the offset arcs present for that coverage. -/
noncomputable def lift (tail head : E → V) (c x : E → ℝ) (a : Arc tail head c) : ℝ :=
  liftValue tail head c x a.val

private theorem amount_lift {x : E → ℝ} (hx : IsTerminalFlow tail head x) :
    amount (lift tail head c x) = liftValue tail head c x := by
  classical
  funext a
  unfold amount
  split
  · rfl
  · rename_i hn
    rcases a with e | e | v | v | v | v | u
    · exact False.elim (hn ⟨⟩)
    · exact False.elim (hn ⟨⟩)
    · change ¬∀ e, head e ≠ v at hn
      push Not at hn
      exact (max_eq_right (neg_nonpos.mpr (inflow_sign hx v hn))).symm
    · change ¬∀ e, tail e ≠ v at hn
      push Not at hn
      exact (max_eq_right (outflow_sign hx v hn)).symm
    · exact (max_eq_right (le_of_not_gt hn)).symm
    · exact (max_eq_right (neg_nonpos.mpr (le_of_not_gt hn))).symm
    · cases u
      exact False.elim (hn ⟨⟩)

private theorem lift_difference (tail head : E → V) (c x : E → ℝ) :
    liftValue tail head c x ∘ forward - liftValue tail head c x ∘ backward = x - c := by
  funext e
  simpa [liftValue, Function.comp_def, neg_sub] using split_max (x e - c e)

/-- Projecting the canonical offset lift of a nonnegative internally balanced real load
recovers the same load on every labeled junction. -/
theorem project_lift {x : E → ℝ} (hx : IsTerminalFlow tail head x) :
    project c (lift tail head c x) = x := by
  rw [project, amount_lift hx, add_sub_assoc, lift_difference]
  abel

/-- For nonnegative real coverage and any nonnegative internally balanced load, the
canonical lift obeys every installed arc capacity and each augmented-vertex balance.
In particular the zero load can always be lifted. No rank assumption is required. -/
theorem lift_feasible {x : E → ℝ} (hc : ∀ e, 0 ≤ c e) (hx : IsTerminalFlow tail head x) :
    Feasible tail head c (lift tail head c x) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, _⟩
    rcases a with e | e | v | v | v | v | ⟨⟩ <;>
      first | exact le_max_right _ _ | exact Finset.sum_nonneg fun v _ => le_max_right _ _
  · intro e
    rw [amount_lift hx]
    exact max_le (sub_le_self _ (hx.1 e)) (hc e)
  · intro v
    rw [amount_lift hx]
    exact le_rfl
  · intro v
    rw [amount_lift hx]
    exact le_rfl
  · funext v
    rw [net_extend, amount_lift hx]
    rcases v with v | i
    · rw [net_original]
      have h := congrFun (congrArg (net tail head) (lift_difference tail head c x)) v
      simp only [net, Matrix.mulVec_sub, Pi.sub_apply] at h
      change _ + max (-net tail head x v) 0 - max (net tail head x v) 0 +
        max (net tail head c v) 0 - max (-net tail head c v) 0 = 0
      linarith [split_max (net tail head x v), split_max (net tail head c v)]
    · obtain ⟨h₀, h₁, h₂, h₃⟩ := net_aux (tail := tail) (head := head) (liftValue tail head c x)
      fin_cases i
      · refine h₀.trans ?_
        change (∑ v, max (net tail head x v) 0) - (∑ v, max (-net tail head x v) 0) = 0
        exact sub_eq_zero.mpr (sum_parts x)
      · exact h₁.trans (sub_self _)
      · exact h₂
      · exact h₃

/-- The junction-only fit of real loads against measured coverages; the penalty sees the
absolute deviation. Its raw value is defined for arbitrary real inputs. -/
noncomputable def junctionFit (c : E → ℝ) (f : E → ℝ → ℝ) (x : E → ℝ) : ℝ :=
  ∑ e, f e |x e - c e|

/-- The junction-only fit of a finite tuple of arc-simple terminal walks with real weights:
each traversal contributes the walk's weight to its arc. Real weights may be signed here;
the minimization theorems compare nonnegatively weighted families. Off a DAG the walks may
revisit vertices. -/
noncomputable def pathFit {P : Type*} [Fintype P] (c : E → ℝ) (f : E → ℝ → ℝ)
    (p : P → TerminalPath tail head) (w : P → ℝ) : ℝ :=
  junctionFit c f (edgeVolume (fun i => (p i).edges) w)

/-- Cost of an offset assignment: both directions of each junction are charged separately,
even at zero; all auxiliary arcs are free. Feasible assignments have nonnegative amounts. -/
noncomputable def offsetCost (f : E → ℝ → ℝ) (z : Arc tail head c → ℝ) : ℝ :=
  ∑ e, (f e (amount z (forward e)) + f e (amount z (backward e)))

private theorem amount_nonneg {z : Arc tail head c → ℝ} (hz : Feasible tail head c z)
    (a : Slot V E) : 0 ≤ amount z a := by
  classical
  unfold amount
  split <;> first | exact hz.1 _ | exact le_rfl

/-- For any feasible real offset assignment and penalties nondecreasing on nonnegative
arguments, the projected fit plus the sum of the zero penalties is at most the offset cost. -/
theorem projected_fit_le_cost {z : Arc tail head c → ℝ} (hz : Feasible tail head c z)
    {f : E → ℝ → ℝ} (hf : ∀ e, MonotoneOn (f e) (Set.Ici 0)) :
    junctionFit c f (project c z) + ∑ e, f e 0 ≤ offsetCost f z := by
  rw [junctionFit, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  let a := amount z (forward e)
  let b := amount z (backward e)
  have ha : 0 ≤ a := amount_nonneg hz _
  have hb : 0 ≤ b := amount_nonneg hz _
  have dif : project c z e - c e = a - b := by change c e + a - b - c e = _; ring
  rw [dif]
  by_cases hab : b ≤ a
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact add_le_add (hf e (sub_nonneg.mpr hab) ha (sub_le_self _ hb)) (hf e le_rfl hb hb)
  · have hba := le_of_not_ge hab
    rw [abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]
    exact (add_le_add (hf e (sub_nonneg.mpr hba) hb (sub_le_self _ ha)) (hf e le_rfl ha ha)).trans
      (add_comm _ _).le

/-- The canonical lift of any nonnegative internally balanced real load realizes its fit plus
the sum of the zero penalties, without a monotonicity or continuity assumption. -/
theorem cost_lift {x : E → ℝ} (hx : IsTerminalFlow tail head x) (f : E → ℝ → ℝ) :
    offsetCost f (lift tail head c x) = junctionFit c f x + ∑ e, f e 0 := by
  rw [junctionFit, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [amount_lift hx]
  change f e (max (x e - c e) 0) + f e (max (c e - x e) 0) = _
  rcases le_total (c e) (x e) with h | h
  · simp [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h)]
  · simp [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h), add_comm]

omit [Fintype E] in
private theorem trim_distance {P : Type*} [Fintype P] (paths : P → List E) (w : P → ℝ)
    (hw : ∀ i, 0 ≤ w i) {C : ℝ} (hC : 0 ≤ C) (e : E) (ce : ℝ) (hce : ce ≤ C) :
    |edgeVolume paths (fun i => min (w i) C) e - ce| ≤ |edgeVolume paths w e - ce| := by
  let t := fun i => min (w i) C
  have hmono : edgeVolume paths t e ≤ edgeVolume paths w e :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)
  by_cases big : ∃ i, C < w i ∧ e ∈ paths i
  · obtain ⟨i, hi, he⟩ := big
    have hn : (1 : ℝ) ≤ (paths i).count e := by
      exact_mod_cast List.one_le_count_iff.mpr he
    have ht : C ≤ edgeVolume paths t e := calc
      C = t i * 1 := by simp [t, min_eq_right hi.le]
      _ ≤ t i * ((paths i).count e : ℝ) := mul_le_mul_of_nonneg_left hn (le_min (hw i) hC)
      _ ≤ _ := Finset.single_le_sum (f := fun j => t j * ((paths j).count e : ℝ))
        (fun j _ => mul_nonneg (le_min (hw j) hC) (Nat.cast_nonneg _)) (Finset.mem_univ _)
    change |edgeVolume paths t e - ce| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr (hce.trans ht)),
      abs_of_nonneg (sub_nonneg.mpr ((hce.trans ht).trans hmono))]
    exact sub_le_sub_right hmono _
  · have heq : edgeVolume paths t e = edgeVolume paths w e := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : e ∈ paths i
      · rw [show t i = w i from min_eq_left (le_of_not_gt (fun h => big ⟨i, h, hi⟩))]
      · simp [List.count_eq_zero_of_not_mem hi]
    change |edgeVolume paths t e - ce| ≤ _
    rw [heq]

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem collect_routes {P : Type*} [Fintype P] [Fintype (TerminalPath tail head)]
    [DecidableEq (TerminalPath tail head)] (p : P → TerminalPath tail head) (w : P → ℝ) :
    edgeVolume TerminalPath.edges (fun q => ∑ i, if p i = q then w i else 0) =
      edgeVolume (fun i => (p i).edges) w := by
  funext e
  simp only [edgeVolume, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul]

omit [Fintype V] [DecidableEq V] in
/-- For real coverage targets on a finite labeled graph and penalties continuous and
nondecreasing on nonnegative errors, some finite tuple of arc-simple terminal walks with
nonnegative real weights minimizes junction fit among all such tuples. These trails may
revisit vertices; under a strictly increasing rank `TerminalPath.vertices_nodup_of_rank`
shows they are vertex-simple paths. Empty arc and route sets are allowed. -/
theorem exists_path_minimum [Finite V] (tail head : E → V) (c : E → ℝ)
    (f : E → ℝ → ℝ) (hf : ∀ e, MonotoneOn (f e) (Set.Ici 0))
    (hcont : ∀ e, ContinuousOn (f e) (Set.Ici 0)) :
    ∃ (k : ℕ) (p : Fin k → TerminalPath tail head) (w : Fin k → ℝ), (∀ i, 0 ≤ w i) ∧
      ∀ (n : ℕ) (q : Fin n → TerminalPath tail head) (u : Fin n → ℝ), (∀ i, 0 ≤ u i) →
        pathFit c f p w ≤ pathFit c f q u := by
  classical
  let A := TerminalPath tail head
  let _ : Fintype A := Fintype.ofFinite A
  let C := (insert 0 (Finset.univ.image c)).max' (Finset.insert_nonempty ..)
  have hC : 0 ≤ C := Finset.le_max' _ _ (Finset.mem_insert_self ..)
  have hce (e : E) : c e ≤ C := Finset.le_max' _ _
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩))
  let J := fun w : A → ℝ => pathFit c f id w
  let box : Set (A → ℝ) := Set.Icc 0 (fun _ => C)
  have hJ : Continuous J := by
    apply continuous_finsetSum
    intro e _
    apply (hcont e).comp_continuous _ (fun _ => abs_nonneg _)
    apply Continuous.abs
    apply Continuous.sub _ continuous_const
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  obtain ⟨m, hm, hmin⟩ := (isCompact_Icc : IsCompact box).exists_isMinOn
    ⟨0, le_rfl, fun _ => hC⟩ hJ.continuousOn
  let b := (Fintype.equivFin A).symm
  have ren : edgeVolume (fun i => (b i).edges) (fun i => m (b i)) = edgeVolume
      (fun q : A => q.edges) m := by
    funext e
    exact b.sum_comp (fun q => m q * ((q.edges.count e : ℕ) : ℝ))
  refine ⟨_, b, (fun i => m (b i)), (fun i => hm.1 (b i)), ?_⟩
  intro n q u hu
  let a := fun s : A => ∑ i, if q i = s then u i else 0
  have ha (s : A) : 0 ≤ a s := Finset.sum_nonneg fun i _ => by
    split <;> first | exact hu i | exact le_rfl
  let t := fun s => min (a s) C
  have hbox : t ∈ box := ⟨fun s => le_min (ha s) hC, fun s => min_le_right _ _⟩
  have ht : J m ≤ J t := hmin hbox
  simp only [pathFit, ren]
  calc _ ≤ _ := ht
       _ ≤ _ := by
          unfold J pathFit junctionFit
          rw [← collect_routes q u]
          apply Finset.sum_le_sum
          intro e _
          exact hf e (abs_nonneg _) (abs_nonneg _)
            (trim_distance (fun s : A => s.edges) a ha hC e (c e) (hce e))

/-- For finite labeled networks, optimality means minimum actual offset cost against *all*
feasible real assignments on installed arcs, including assignments not in normal form. -/
def IsOptimal (tail head : E → V) (c : E → ℝ) (f : E → ℝ → ℝ) (z : Arc tail head c → ℝ) :
    Prop := Feasible tail head c z ∧ ∀ y, Feasible tail head c y → offsetCost f z ≤ offsetCost f y

/-- For nonnegative real coverage on a finite labeled network, any optimal offset
for penalties nondecreasing on nonnegative arguments projects to a load with minimum fit
among all nonnegative internally balanced loads. Any decomposition of those loads into
nonnegatively weighted arc-simple terminal walks has that minimum fit. Existence of such a
decomposition is not asserted here for graphs with cycles. -/
theorem optimal_projection {f : E → ℝ → ℝ} {z : Arc tail head c → ℝ}
    (hc : ∀ e, 0 ≤ c e) (hf : ∀ e, MonotoneOn (f e) (Set.Ici 0))
    (hz : IsOptimal tail head c f z) :
    ∀ y, IsTerminalFlow tail head y → junctionFit c f (project c z) ≤ junctionFit c f y := by
  intro y hy
  have h := hz.2 _ (lift_feasible hc hy)
  rw [cost_lift hy] at h
  exact le_of_add_le_add_right ((projected_fit_le_cost hz.1 hf).trans h)

/-- With nonnegative real coverage on a finite strictly ranked network and nondecreasing
penalties on nonnegative errors, every optimal offset admits a decomposition of its projected
loads using at most their positive support. Every finite nonnegatively weighted terminal-path
family recovering those loads minimizes path fit against every other feasible family. -/
theorem optimal_decompositions (rank : V → ℕ) (hr : ∀ e, rank (tail e) < rank (head e))
    (hc : ∀ e, 0 ≤ c e) {f : E → ℝ → ℝ} (hf : ∀ e, MonotoneOn (f e) (Set.Ici 0))
    {z : Arc tail head c → ℝ} (hz : IsOptimal tail head c f z) :
    (∃ (k : ℕ) (p : Fin k → TerminalPath tail head) (w : Fin k → ℝ),
      k ≤ (Finset.univ.filter (fun e => 0 < project c z e)).card ∧
      (∀ i, 0 < w i ∧ (p i).edges ≠ []) ∧
        edgeVolume (fun i => (p i).edges) w = project c z) ∧
    ∀ (k : ℕ) (p : Fin k → TerminalPath tail head) (w : Fin k → ℝ),
      edgeVolume (fun i => (p i).edges) w = project c z →
      ∀ (n : ℕ) (q : Fin n → TerminalPath tail head) (u : Fin n → ℝ), (∀ i, 0 ≤ u i) →
        pathFit c f p w ≤ pathFit c f q u := by
  refine ⟨exists_terminalPath_decomposition rank hr (project_feasible hz.1), ?_⟩
  intro k p w hp n q u hu
  simpa only [pathFit, hp] using optimal_projection hc hf hz _ (terminalFlow_edgeVolume q hu)

open scoped Classical in
/-- The junction-only conclusions of Tomescu et al. (2013), Theorem 1. On a finite labeled
network with nonnegative real coverage and penalties nondecreasing on nonnegative errors,
an optimal offset projects to nonnegative loads balanced at every internal vertex. Original
source outflow equals original sink inflow, and every compatible nonnegatively weighted
terminal-trail family minimizes fit among all such families. Under strictly increasing rank,
`optimal_decompositions` supplies a decomposition and `TerminalPath.vertices_nodup_of_rank`
shows its trails are vertex-simple paths. The comparison here is conditional on optimality. -/
theorem junctions_of_optimal_offset {f : E → ℝ → ℝ} {z : Arc tail head c → ℝ}
    (hc : ∀ e, 0 ≤ c e) (hf : ∀ e, MonotoneOn (f e) (Set.Ici 0))
    (hz : IsOptimal tail head c f z) :
    let x := project c z
    IsTerminalFlow tail head x ∧
      ((∑ v, if ∀ a, head a ≠ v then ∑ e, if tail e = v then x e else 0 else 0) =
        ∑ v, if ∀ a, tail a ≠ v then ∑ e, if head e = v then x e else 0 else 0) ∧
      ∀ (k : ℕ) (p : Fin k → TerminalPath tail head) (w : Fin k → ℝ),
        edgeVolume (fun i => (p i).edges) w = x →
        ∀ (n : ℕ) (q : Fin n → TerminalPath tail head) (u : Fin n → ℝ), (∀ i, 0 ≤ u i) →
          pathFit c f p w ≤ pathFit c f q u := by
  have hx := project_feasible hz.1
  refine ⟨hx, boundary_totals hx, ?_⟩
  intro k p w he n q u hu
  simpa only [pathFit, he] using optimal_projection hc hf hz _ (terminalFlow_edgeVolume q hu)

/-- For nonnegative real coverage on a finite strictly ranked network, real penalties
continuous and nondecreasing on the nonnegative ray admit a minimum-cost feasible offset.
One such offset is the canonical lift of a finite nonnegatively weighted terminal-path family
that minimizes junction fit among all finite nonnegatively weighted terminal-path families.
Its cost is that family's fit plus the sum of all zero-argument penalties. -/
theorem exists_optimal_offset (rank : V → ℕ) (hr : ∀ e, rank (tail e) < rank (head e))
    (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) (f : E → ℝ → ℝ)
    (hf : ∀ e, MonotoneOn (f e) (Set.Ici 0)) (hcont : ∀ e, ContinuousOn (f e) (Set.Ici 0)) :
    ∃ (k : ℕ) (p : Fin k → TerminalPath tail head) (w : Fin k → ℝ), (∀ i, 0 ≤ w i) ∧
      let z := lift tail head c (edgeVolume (fun i => (p i).edges) w)
      IsOptimal tail head c f z ∧ offsetCost f z = pathFit c f p w + ∑ e, f e 0 ∧
        ∀ (n : ℕ) (q : Fin n → TerminalPath tail head) (u : Fin n → ℝ), (∀ i, 0 ≤ u i) →
          pathFit c f p w ≤ pathFit c f q u := by
  obtain ⟨k, p, w, hw, hmin⟩ := exists_path_minimum tail head c f hf hcont
  have hx := terminalFlow_edgeVolume p hw
  refine ⟨k, p, w, hw, ⟨lift_feasible hc hx, ?_⟩, cost_lift hx f, hmin⟩
  intro y hy
  obtain ⟨n, q, u, _, hu, he⟩ := exists_terminalPath_decomposition rank hr (project_feasible hy)
  have h := hmin n q u (fun i => (hu i).1.le)
  rw [pathFit, pathFit, he] at h
  rw [cost_lift hx]
  exact (add_le_add h le_rfl).trans (projected_fit_le_cost hy hf)

end Cslib.Bioinformatics.OffsetFlow
