/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.EdmondsKarp

/-!
# Preflows, valid labelings, push and relabel

On `Fin n` with natural capacities, an integral arc matrix is a preflow if it respects
capacity bounds and has nonnegative net inflow off the source. A valid labeling has natural
heights `n` at the source and `0` at the sink and can drop by at most one across a positive
residual arc. The local rules push excess from an active vertex down a one-unit height drop,
or relabel an active vertex with no such arc to one more than its least residual neighbor's
height, if it has a residual neighbor.

The test for a preflow weakens conservation away from the terminals in the real
`MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.IsFeasibleFlow` model and also
requires nonnegative excess at the sink. The residual graph is the Edmonds–Karp residual
graph of the signed difference of the two opposing arc flows. A push realizes the signed
update by canceling reverse flow first and then adding any remainder to the forward entry.
This permits simultaneous flow in both directions, unlike the antisymmetric representation
in Goldberg and Tarjan. Heights are natural numbers, so an empty minimum does not give an
infinite label; the relabel requires an attaining neighbor. No initialization, scheduling,
invariant preservation, or complexity claim is made here.

## References

* Andrew V. Goldberg and Robert E. Tarjan, *A New Approach to the Maximum-Flow Problem*,
  Journal of the ACM 35(4) (1988), 921–940, §2, eq. (4) and Fig. 1 (pp. 924–925).
* Thomas H. Cormen, Charles E. Leiserson, Ronald L. Rivest, and Clifford Stein,
  *Introduction to Algorithms*, 3rd ed., MIT Press, 2009, §26.4.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.PushRelabel

open EdmondsKarp (Flow residualGraph residualGraph_edge_iff)
open scoped BigOperators

variable {n : ℕ}

private def excess (f : Flow n) (u : Fin n) : ℤ :=
  (∑ v, f v u) - ∑ v, f u v

private def residual (c : Fin n → Fin n → ℕ) (f : Flow n) (u v : Fin n) : ℤ :=
  (c u v : ℤ) - f u v + f v u

private theorem edge_iff (c : Fin n → Fin n → ℕ) (f : Flow n) (u v : Fin n) :
    (residualGraph c (fun i j => f i j - f j i)).Edge u v ↔ 0 < residual c f u v := by
  rw [residualGraph_edge_iff]
  unfold residual
  omega

public section

/-- **Preflows, valid labelings, push and relabel.** Let `c` be a natural capacity matrix on
`Fin n`, `s` and `t` the terminals, `f` an integer arc matrix, and `h` a natural height function.
Write `e(u)` for total inflow minus total outflow at `u`, and `r(u,v)` for the integer
`c(u,v) - f(u,v) + f(v,u)`. Residual arcs are exactly the pairs with `r(u,v) > 0`.
The returned tuple contains, in order:

* The preflow condition: every entry of `f` is between zero and capacity, and `e(u) ≥ 0` for
  every `u ≠ s`, including the sink when it is distinct from the source.
* The valid-labeling condition: `h(s) = n`, `h(t) = 0`, and `h(u) ≤ h(v) + 1` on all residual
  arcs. Equal terminals cannot have a valid labeling.
* The set of active vertices `u`, those other than `s,t` with `e(u) > 0`.
* The legal moves from `(f,h)`, requiring both the preflow and valid-labeling conditions.
  A push `.inl (u,v,d,b,g)` from active `u` requires `r(u,v) > 0` and `h(u) = h(v) + 1`.
  It sends `d = min (e(u)) (r(u,v))` and is saturating (`b = true`) exactly when `d = r(u,v)`.
  The new arc matrix `g` subtracts `min d (f(v,u))` from the reverse entry and adds the
  remaining amount to the forward entry, leaving all other entries and all heights unchanged.
  A relabel `.inr (u,k)` requires active `u` and no admissible outgoing residual arc. It
  changes only `h(u)`, setting it to one more than the least height of an outgoing residual
  neighbor. If no neighbor exists, there is no relabel. The flow is unchanged.

See Goldberg and Tarjan, *A New Approach to the Maximum-Flow Problem*, §2, eq. (4) and Fig. 1
(pp. 924–925). This version uses integral arc flows and finite heights. -/
def rules (c : Fin n → Fin n → ℕ) (s t : Fin n) (f : Flow n) (h : Fin n → ℕ) :
    Prop × Prop × Set (Fin n) ×
      Set (Sum (Fin n × Fin n × ℤ × Bool × Flow n) (Fin n × (Fin n → ℕ))) :=
  let preflow := (∀ u v, 0 ≤ f u v ∧ f u v ≤ (c u v : ℤ)) ∧
    ∀ u, u ≠ s → 0 ≤ excess f u
  let edge := (residualGraph c (fun u v => f u v - f v u)).Edge
  let valid := h s = n ∧ h t = 0 ∧ ∀ u v, edge u v → h u ≤ h v + 1
  let active := {u | u ≠ s ∧ u ≠ t ∧ 0 < excess f u}
  ⟨preflow, valid, active, {move | preflow ∧ valid ∧ match move with
    | .inl (u, v, d, saturating, g) =>
      let r := residual c f u v
      let cancel := min d (f v u)
      u ∈ active ∧ edge u v ∧ h u = h v + 1 ∧ d = min (excess f u) r ∧
        (saturating = true ↔ d = r) ∧
        ∀ i j, g i j = if (i, j) = (v, u) then f i j - cancel
          else if (i, j) = (u, v) then f i j + (d - cancel) else f i j
    | .inr (u, k) =>
      u ∈ active ∧ (∀ v, edge u v → h u ≠ h v + 1) ∧
        (∀ v, v ≠ u → k v = h v) ∧
        ∃ v, edge u v ∧ k u = h v + 1 ∧ ∀ w, edge u w → h v ≤ h w}⟩

/-- **Integral preflow criterion.** For natural capacities `c` and integer entries `f` on
`Fin n`, the preflow component holds exactly when all entries are in `[0,c(u,v)]` and the
inflow is at least the outflow at each vertex other than `s`, independently of `t` and `h`. -/
theorem preflow_iff {c : Fin n → Fin n → ℕ} {s t : Fin n} {f : Flow n} {h : Fin n → ℕ} :
    (rules c s t f h).1 ↔ (∀ u v, 0 ≤ f u v ∧ f u v ≤ (c u v : ℤ)) ∧
      ∀ u, u ≠ s → (∑ v, f u v) ≤ ∑ v, f v u := by
  simp only [rules, excess, sub_nonneg]

/-- **Valid-labeling criterion.** For natural capacities `c` and an arbitrary integer arc
matrix `f` on `Fin n`, the labeling component holds exactly when the natural heights are
`n` at `s`, zero at `t`, and satisfy `h(u) ≤ h(v) + 1` whenever unused forward capacity plus
reverse flow is positive. -/
theorem valid_iff {c : Fin n → Fin n → ℕ} {s t : Fin n} {f : Flow n} {h : Fin n → ℕ} :
    (rules c s t f h).2.1 ↔ h s = n ∧ h t = 0 ∧
      ∀ u v, 0 < (c u v : ℤ) - f u v + f v u → h u ≤ h v + 1 := by
  simp only [rules, edge_iff, residual]

/-- **Active-vertex criterion.** For any integer arc matrix on `Fin n`, a vertex is in the
active set exactly when it differs from both terminals and has strictly greater inflow than
outflow. This criterion imposes no condition on the capacity matrix or the heights. -/
theorem active_iff {c : Fin n → Fin n → ℕ} {s t u : Fin n} {f : Flow n} {h : Fin n → ℕ} :
    u ∈ (rules c s t f h).2.2.1 ↔ u ≠ s ∧ u ≠ t ∧ (∑ v, f u v) < ∑ v, f v u := by
  simp only [rules, Set.mem_ofPred_eq, excess, sub_pos]

/-- **Push criterion.** For natural capacities `c`, integer arc entries `f`, and natural
heights `h` on `Fin n`, a push is legal exactly when `f` is a preflow, `h` is valid, its
origin `u` is active, its combined residual capacity `r` to `v` is positive, and the height
drops by one. The amount `d` is the smaller of the net inflow at `u` and `r`, and the
saturation flag is true exactly when `d = r`. The resulting arc matrix cancels `min d (f v u)`
on the reverse entry, adds the remainder on the forward entry, and leaves every other entry
unchanged. The move does not change the heights. -/
theorem push_iff {c : Fin n → Fin n → ℕ} {s t u v : Fin n} {f g : Flow n}
    {h : Fin n → ℕ} {d : ℤ} {saturating : Bool} :
    Sum.inl (u, v, d, saturating, g) ∈ (rules c s t f h).2.2.2 ↔
      let r := (c u v : ℤ) - f u v + f v u
      let cancel := min d (f v u)
      (rules c s t f h).1 ∧ (rules c s t f h).2.1 ∧ u ∈ (rules c s t f h).2.2.1 ∧
        0 < r ∧ h u = h v + 1 ∧ d = min ((∑ w, f w u) - ∑ w, f u w) r ∧
        (saturating = true ↔ d = r) ∧
        ∀ i j, g i j = if (i, j) = (v, u) then f i j - cancel
          else if (i, j) = (u, v) then f i j + (d - cancel) else f i j := by
  simp only [rules, Set.mem_ofPred_eq, edge_iff, residual, excess]

/-- **Relabel criterion.** For natural capacities `c`, integer arc entries `f`, and natural
heights `h` on `Fin n`, a relabel at `u` is legal exactly when `f` is a preflow, `h` is valid,
`u` is active, and there is no residual arc from `u` that drops by one in height. All heights
other than `u` are unchanged, and the new height at `u` is one more than the old height of
an attaining neighbor whose height is no greater than that of any outgoing residual neighbor.
In particular, an empty outgoing residual neighborhood admits no relabel. The move does not
change the flow. -/
theorem relabel_iff {c : Fin n → Fin n → ℕ} {s t u : Fin n} {f : Flow n}
    {h k : Fin n → ℕ} :
    Sum.inr (u, k) ∈ (rules c s t f h).2.2.2 ↔
      let edge := fun i j => 0 < (c i j : ℤ) - f i j + f j i
      (rules c s t f h).1 ∧ (rules c s t f h).2.1 ∧ u ∈ (rules c s t f h).2.2.1 ∧
        (∀ v, edge u v → h u ≠ h v + 1) ∧ (∀ v, v ≠ u → k v = h v) ∧
        ∃ v, edge u v ∧ k u = h v + 1 ∧ ∀ w, edge u w → h v ≤ h w := by
  simp only [rules, Set.mem_ofPred_eq, edge_iff, residual]

end

end Cslib.Algorithms.Lean.PushRelabel
