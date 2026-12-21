/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.CommuteTime
public import MathlibExt.Combinatorics.EndpointMapMultigraph.DartLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Biggs potentials and resistance of distance-regular graphs

The increments of the radial first-step solution are the Biggs potentials. Counting the
edges between consecutive distance shells also gives the last-shell boundary condition.
`resistance_formula` identifies the graph network’s variational resistance with the
intersection-array expression. `evaluate` computes and checks that data on a finite graph.
-/
namespace SimpleGraph.Biggs
open Finset Matrix EndpointMapMultigraph
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Distance-regular intersection numbers.** In the shell of `x` about `z`, exactly
`bᵢ` neighbors of `x` go one step farther and `cᵢ` come one step nearer. Both counts
are uniform over all ordered pairs at that distance. Unattained indices are immaterial.

Source: Greg Markowsky and Jacobus Koolen, [*A conjecture of Biggs concerning the resistance of a distance-regular graph*, §2, p. 2](https://arxiv.org/pdf/1006.2687v1#page=2). -/
@[expose] public def HasArray (b c : ℕ → ℕ) := ∀ z x : V,
  ((G.neighborFinset x).filter fun y => G.dist z y = G.dist z x + 1).card = b (G.dist z x) ∧
  ((G.neighborFinset x).filter fun y => G.dist z y + 1 = G.dist z x).card = c (G.dist z x)

/-- **Distance shell.** The vertices at distance exactly `i` from the specified root.

Source: Markowsky–Koolen, [§2, p. 2 and Lemma 1, p. 5](https://arxiv.org/pdf/1006.2687v1#page=5). -/
public noncomputable def shell (z : V) (i : ℕ) := univ.filter fun x => G.dist z x = i

/-- **Tail beyond a shell.** Count all vertices strictly beyond the given distance.
This is the numerator count in the shell expression for a Biggs potential.

Source: Markowsky–Koolen, [Lemma 1, equation (7), p. 5](https://arxiv.org/pdf/1006.2687v1#page=5). -/
public noncomputable def beyond (z : V) (i : ℕ) := (univ.filter fun x => i < G.dist z x).card

omit [DecidableRel G.Adj] in
private lemma in_shell (z x : V) (i : ℕ) : x ∈ shell G z i ↔ G.dist z x = i := by simp [shell]

/-- **Valency is the first forward intersection number.** All neighbors of a root
belong to shell one, so no separate constant-degree hypothesis is required.

Source: Markowsky–Koolen, [§2, p. 2](https://arxiv.org/pdf/1006.2687v1#page=2). -/
public theorem degree_eq {b c} (reg : HasArray G b c) (x : V) : G.degree x = b 0 := by
  have pos := (reg x x).1; rw [G.dist_self] at pos
  have eq : (G.neighborFinset x).filter (fun y => G.dist x y = 0 + 1) = G.neighborFinset x := by
    apply filter_true_of_mem; intro y m
    exact dist_eq_one_iff_adj.mpr (G.mem_neighborFinset x y |>.mp m)
  simpa only [eq, card_neighborFinset_eq_degree] using pos

omit [DecidableRel G.Adj] in
private lemma shell_zero (con : G.Connected) (z : V) : shell G z 0 = {z} := by
  ext x; simp [in_shell, con.dist_eq_zero_iff, eq_comm]
omit [DecidableRel G.Adj] in
private lemma beyond_zero (con : G.Connected) (z : V) : beyond G z 0 = Fintype.card V - 1 := by
  classical
  have eq : univ.filter (fun x => 0 < G.dist z x) = ({z} : Finset V)ᶜ := by
    ext x; simp [Nat.pos_iff_ne_zero, con.dist_eq_zero_iff, ne_comm]
  simp [beyond, eq, card_compl]
omit [DecidableRel G.Adj] in
private lemma beyond_step (z : V) (i : ℕ) :
    beyond G z i = (shell G z (i + 1)).card + beyond G z (i + 1) := by
  classical
  unfold beyond shell; rw [← card_union_of_disjoint]; · congr 1; ext; simp; omega
  apply Finset.disjoint_left.mpr; intro x hx hy; simp at hx hy; omega

private lemma out_count {b c} (reg : HasArray G b c) (z : V) (i : ℕ) {x} (hx : x ∈ shell G z i) :
    ((shell G z (i + 1)).filter (G.Adj x)).card = b i := by
  have l := (in_shell G z x i).mp hx
  have eq : (shell G z (i + 1)).filter (G.Adj x) =
      (G.neighborFinset x).filter (fun y => G.dist z y = G.dist z x + 1) := by
    ext y; simp [in_shell, l, and_comm]
  rw [eq, ← l]; exact (reg z x).1
private lemma in_count {b c} (reg : HasArray G b c) (z : V) (i : ℕ) {x}
    (hx : x ∈ shell G z (i + 1)) :
    ((shell G z i).filter (G.Adj x)).card = c (i + 1) := by
  have l := (in_shell G z x (i + 1)).mp hx
  have eq : (shell G z i).filter (G.Adj x) =
      (G.neighborFinset x).filter (fun y => G.dist z y + 1 = G.dist z x) := by
    ext y; simp [in_shell, l, and_comm]
  rw [eq, ← l]; exact (reg z x).2

/-- **Shell-edge balance.** Counting the same edges from the two sides gives the
product of the inner shell size and its forward count, or the outer shell size and its
backward count. This includes the boundary at the last nonempty shell.

Source: Markowsky–Koolen, [Lemma 1, equation (7) and proof, p. 5](https://arxiv.org/pdf/1006.2687v1#page=5). -/
public theorem shell_balance {b c} (reg : HasArray G b c) (z : V) (i : ℕ) :
    (shell G z i).card * b i = (shell G z (i + 1)).card * c (i + 1) := by
  calc _ = ∑ x ∈ shell G z i, ((shell G z (i + 1)).filter (G.Adj x)).card := by
             rw [sum_congr rfl (fun x m => out_count G reg z i m)]; simp
       _ = ∑ y ∈ shell G z (i + 1), ((shell G z i).filter (G.Adj y)).card := by
             simp_rw [card_filter]; rw [sum_comm]; simp only [G.adj_comm]
       _ = _ := by rw [sum_congr rfl (fun x m => in_count G reg z i m)]; simp

private lemma tail_empty {b c} (reg : HasArray G b c) (con : G.Connected) (z : V) (i : ℕ)
    (stop : b i = 0) : beyond G z i = 0 := by
  have closed {x y} (hx : G.dist z x ≤ i) (e : G.Adj x y) : G.dist z y ≤ i := by
    have diff := e.diff_dist_adj (u := z); by_contra! no
    have l : G.dist z x = i := by omega
    have up : G.dist z y = i + 1 := by omega
    have bound := (reg z x).1; rw [l, stop, card_eq_zero, filter_eq_empty_iff] at bound
    exact bound ((G.mem_neighborFinset ..).mpr e) up
  have all (x : V) : G.dist z x ≤ i := by
    obtain ⟨p⟩ := con z x
    have keep {a v} (q : G.Walk a v) (m : G.dist z a ≤ i) : G.dist z v ≤ i := by
      induction q with | nil => exact m | cons e q ih => exact ih (closed m e)
    exact keep p (by simp)
  unfold beyond; rw [card_eq_zero, filter_eq_empty_iff]; exact fun x _ => (all x).not_gt

/-- **Biggs potentials from the array alone.** The initial value is `n−1`; each
successive value is `(cᵢ φᵢ₋₁ − k)/bᵢ` with valency `k=b₀`. Only indices below the
distance being evaluated are used. Rational arithmetic makes the computation exact.

Source: Markowsky–Koolen, [equation (5), p. 4](https://arxiv.org/pdf/1006.2687v1#page=4). -/
@[expose] public def potential (n : ℕ) (b c : ℕ → ℕ) : ℕ → ℚ
  | 0 => (n : ℚ) - 1
  | i + 1 => ((c (i + 1) : ℚ) * potential n b c i - b 0) / b (i + 1)

/-- **Shell formula for the potentials, without a quotient.** The number of edges from
shell `i` to shell `i+1`, times `φᵢ`, equals `k` times the number of vertices beyond
shell `i`. In particular no division by the last shell's zero forward count is needed.

Source: Markowsky–Koolen, [Lemma 1, equation (7), p. 5](https://arxiv.org/pdf/1006.2687v1#page=5). -/
public theorem shell_flux {b c} (reg : HasArray G b c) (con : G.Connected) (z : V) (i : ℕ) :
    ((shell G z i).card : ℚ) * b i * potential (Fintype.card V) b c i =
      (b 0 : ℚ) * beyond G z i := by
  classical
  induction i with
  | zero =>
    rw [potential, shell_zero G con, beyond_zero G con]; have n := Fintype.card_pos_iff.mpr ⟨z⟩
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]; simp
  | succ i ih =>
    by_cases zf : b (i + 1) = 0; · rw [zf, tail_empty G reg con z _ zf]; simp
    have bal : ((shell G z i).card : ℚ) * b i = (shell G z (i + 1)).card * c (i + 1) := by
      exact_mod_cast shell_balance G reg z i
    have tail : (beyond G z i : ℚ) = (shell G z (i + 1)).card + beyond G z (i + 1) := by
      exact_mod_cast beyond_step G z i
    rw [bal, tail] at ih; rw [potential]
    field_simp [show (b (i + 1) : ℚ) ≠ 0 by exact_mod_cast zf]; nlinarith

/-- **The attained-shell boundary equation.** At every attained positive distance
`i+1`, the inward voltage term minus the outward term equals the valency. This still
holds at the diameter, where the outward term vanishes. It is not an extra hypothesis
on the last entry of the intersection array.

Source: Markowsky–Koolen, [Lemma 1, p. 5 and the final-shell discussion, p. 7](https://arxiv.org/pdf/1006.2687v1#page=7). -/
public theorem boundary {b c} (reg : HasArray G b c) (con : G.Connected) {z x : V} {i : ℕ}
    (atx : G.dist z x = i + 1) :
    (c (i + 1) : ℚ) * potential (Fintype.card V) b c i -
      b (i + 1) * potential (Fintype.card V) b c (i + 1) = b 0 := by
  let S := shell G z (i + 1)
  have pos : 0 < S.card := card_pos.mpr ⟨x, (in_shell ..).mpr atx⟩
  have bal : ((shell G z i).card : ℚ) * b i = S.card * c (i + 1) := by
    exact_mod_cast shell_balance G reg z i
  have tail : (beyond G z i : ℚ) = S.card + beyond G z (i + 1) := by
    exact_mod_cast beyond_step G z i
  have h := shell_flux G reg con z i; rw [bal, tail] at h
  have hn := shell_flux G reg con z (i + 1); change (S.card : ℚ) * _ * _ = _ at hn
  apply mul_left_cancel₀ (show (S.card : ℚ) ≠ 0 by exact_mod_cast pos.ne'); nlinarith

/-- **Cumulative potential to a shell.** Sum the successive rational increments up to
but not including the distance. The root value is zero.

Source: Markowsky–Koolen, [Proposition 2, p. 8](https://arxiv.org/pdf/1006.2687v1#page=8), cumulative potentials. -/
@[expose] public def cumulative (n : ℕ) (b c : ℕ → ℕ) (j : ℕ) := ∑ i ∈ range j, potential n b c i

private lemma cum_succ (n : ℕ) (b c : ℕ → ℕ) (i : ℕ) :
    cumulative n b c (i + 1) = cumulative n b c i + potential n b c i := sum_range_succ ..

/-- **Radial first-step solution.** Away from the target, the unnormalized graph
Laplacian of the potential sum is the constant valency. Neighbors in the same shell
contribute zero; nearer and farther neighbors contribute the two boundary terms.

Source: Markowsky–Koolen, [equations (5)–(7), pp. 4–5](https://arxiv.org/pdf/1006.2687v1#page=5); the radial Poisson formulation is derived here. -/
public theorem radial_poisson [DecidableEq V] {b c} (reg : HasArray G b c) (con : G.Connected)
    (z x : V) (ne : x ≠ z) :
    (G.lapMatrix ℝ *ᵥ (fun y => (cumulative (Fintype.card V) b c (G.dist z y) : ℝ))) x = b 0 := by
  let n := Fintype.card V; let P := potential n b c; let H := cumulative n b c
  have hp : 0 < G.dist z x := con.pos_dist_of_ne ne.symm
  obtain ⟨i, atx⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [G.lapMatrix_mulVec_apply']
  change ∑ y ∈ G.neighborFinset x, ((H (G.dist z x) : ℝ) - H (G.dist z y)) = _
  have localTerm (y : V) (ym : y ∈ G.neighborFinset x) :
      (H (G.dist z x) : ℝ) - H (G.dist z y) =
        (if G.dist z y + 1 = G.dist z x then (P i : ℝ) else 0) -
        (if G.dist z y = G.dist z x + 1 then (P (i + 1) : ℝ) else 0) := by
    have d := ((G.mem_neighborFinset ..).mp ym).diff_dist_adj (u := z)
    rcases d with eq | eq | eq
    · rw [eq]; simp
    · have bad : G.dist z y + 1 ≠ G.dist z x := by omega
      rw [ite_eq_right bad, ite_eq_left eq, eq, atx]; simp [H, P, cum_succ]
    · rw [atx] at eq ⊢; have e : G.dist z y = i := by omega
      rw [e, ite_eq_right (by omega : i ≠ i.succ + 1)]; simp [H, P, cum_succ]
  rw [sum_congr rfl localTerm, sum_sub_distrib, ← sum_filter, ← sum_filter]
  simp only [sum_const, nsmul_eq_mul]; rw [(reg z x).2, (reg z x).1, atx]
  exact_mod_cast boundary G reg con atx

private abbrev tail (d : G.Dart) := d.fst
private abbrev head (d : G.Dart) := d.snd
private noncomputable def w : G.Dart → ℝ := fun _ => 1 / 2
omit [Fintype V] [DecidableRel G.Adj] in
private lemma weights (d : G.Dart) : 0 < w G d := by dsimp [w]; norm_num
omit [Fintype V] [DecidableRel G.Adj] in
private lemma base_eq : underlyingGraph (tail G) (head G) = G := by
  ext x y; rw [underlyingGraph_adj]; constructor
  · rintro ⟨_, d, ⟨a, b⟩ | ⟨a, b⟩⟩
    · exact a ▸ b ▸ d.adj
    · exact a ▸ b ▸ d.adj.symm
  · intro h; exact ⟨h.ne, ⟨(x, y), h⟩, Or.inl ⟨rfl, rfl⟩⟩
omit [Fintype V] [DecidableRel G.Adj] in
/-- **Connectivity of the electrical dart model.** Forgetting dart directions and
identifying parallel incidences recovers precisely the original adjacency relation.

Source: Markowsky–Koolen, [§2, pp. 2–3](https://arxiv.org/pdf/1006.2687v1#page=3), the connected unit-resistor graph; this is the library network identification. -/
public theorem network_connected (con : G.Connected) :
    (underlyingGraph (fun d : G.Dart => d.fst) (fun d => d.snd)).Connected := by
  change (underlyingGraph (tail G) (head G)).Connected; rw [base_eq]; exact con
variable [DecidableEq V]

private lemma pi_eq (x : V) : weightedDegree (tail G) (head G) (w G) x = G.degree x := by
  have sym : (∑ d : G.Dart, if d.snd = x then (1 : ℝ) else 0) =
      ∑ d : G.Dart, if d.fst = x then (1 : ℝ) else 0 := by
    exact Fintype.sum_equiv (Dart.symm_involutive (G := G)).toPerm _ _ (fun _ => rfl)
  have deg : (∑ d : G.Dart, if d.fst = x then (1 : ℝ) else 0) = G.degree x := by
    rw [Finset.sum_boole]; exact_mod_cast G.dart_fst_fiber_card_eq_degree x
  simp only [weightedDegree, w, tail, head, ← Finset.mul_sum, sum_add_distrib, sym, deg]; ring

/-- **The radial cumulative potential solves the library hitting-time equations.** The
unit-resistor simple graph is represented by its two darts per edge, each with weight
one half. This is a statement about the first-step linear system, not an assumption
about a stochastic-process expectation.

Source: Markowsky–Koolen, [Proposition 2, p. 8](https://arxiv.org/pdf/1006.2687v1#page=8); the identification with the first-step solution follows from the shell calculation. -/
public theorem first_step {b c} (reg : HasArray G b c) (con : G.Connected)
    (valency : 0 < b 0) (z : V) :
    IsHittingTimeSolution (fun d : G.Dart => d.fst) (fun d => d.snd) (fun _ => 1 / 2)
      (fun _ => by norm_num) (network_connected G con) z
      (fun x => (cumulative (Fintype.card V) b c (G.dist z x) : ℝ)) := by
  let f (x : V) : ℝ := cumulative (Fintype.card V) b c (G.dist z x)
  refine ⟨by simp [cumulative], ?_⟩; intro x ne
  have eq := radial_poisson G reg con z x ne
  rw [← laplacian_dart_eq_lapMatrix G, laplacian_mulVec_apply] at eq
  change weightedDegree (tail G) (head G) (w G) x * f x -
    neighbourSum (tail G) (head G) (w G) f x = _ at eq
  rw [pi_eq, degree_eq G reg] at eq
  change f x = 1 + neighbourSum (tail G) (head G) (w G) f x /
    weightedDegree (tail G) (head G) (w G) x
  rw [pi_eq, degree_eq G reg]
  field_simp [show (b 0 : ℝ) ≠ 0 by exact_mod_cast valency.ne']; linarith

/-- **Unit-edge effective resistance.** This is the library's variational effective
resistance, applied to the dart network with weights one half, not a new distance-array
invariant. The total weight of the two darts representing one resistor is one.

Source: Markowsky–Koolen, [§2, pp. 2–3](https://arxiv.org/pdf/1006.2687v1#page=3), unit edge resistors; the dart encoding agrees with Mathlib's graph Laplacian. -/
public noncomputable def resistance (x z : V) :=
  effectiveResistance (fun d : G.Dart => d.fst) (fun d => d.snd) (fun _ => 1 / 2) x z

/-- **Biggs's resistance formula.** In a connected distance-regular graph of positive
valency `k`, resistance at distance `j` is `2/(nk)` times the sum of the first `j`
Biggs potentials. The formula includes coincident vertices with empty sum zero.

Source: Norman Biggs, *Potential theory on distance-regular graphs* (1993; not read; unverified); Markowsky and Koolen, [Proposition 2, p. 8](https://arxiv.org/pdf/1006.2687v1#page=8), following the Biggs potentials in equation (5). -/
public theorem resistance_formula {b c} (reg : HasArray G b c) (con : G.Connected)
    (valency : 0 < b 0) (x z : V) :
    resistance G x z = (2 * (cumulative (Fintype.card V) b c (G.dist x z) : ℝ)) /
      ((Fintype.card V : ℝ) * b 0) := by
  have h := commute_time_identity (tail G) (head G) (weights G) (fun d => d.adj.ne)
    (network_connected G con)
    (first_step G reg con valency x) (first_step G reg con valency z)
  change (cumulative (Fintype.card V) b c (G.dist z x) : ℝ) +
    cumulative (Fintype.card V) b c (G.dist x z) =
    2 * (∑ d, w G d) * resistance G x z at h
  have volume : (∑ v, weightedDegree (tail G) (head G) (w G) v) = (Fintype.card V : ℝ) * b 0 := by
    simp [pi_eq, degree_eq G reg]
  rw [show G.dist z x = G.dist x z from G.dist_comm,
    ← sum_weightedDegree (tail G) (head G) (w G), volume] at h
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (⟨x⟩ : Nonempty V)).ne'
  rw [eq_div_iff (mul_ne_zero hn (by exact_mod_cast valency.ne'))]
  linarith [mul_comm (resistance G x z) ((Fintype.card V : ℝ) * b 0)]

omit [DecidableEq V] in
/-- **Strict positivity before any attained outer shell.** If the graph has a vertex
farther than `i` from `z`, then the `i`-th potential is positive. The terminal boundary
is not needed for this strict inequality.

Source: Markowsky–Koolen, [Lemma 1, p. 5](https://arxiv.org/pdf/1006.2687v1#page=5), the tail-over-cut expression. -/
public theorem potential_pos {b c} (reg : HasArray G b c) (con : G.Connected) (kpos : 0 < b 0)
    {z x : V} {i : ℕ} (far : i < G.dist z x) : 0 < potential (Fintype.card V) b c i := by
  have tailpos : 0 < beyond G z i := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, far⟩⟩
  have eq := shell_flux G reg con z i
  have gt : 0 < ((shell G z i).card : ℚ) * b i * potential (Fintype.card V) b c i := by
    rw [eq]; exact mul_pos (by exact_mod_cast kpos) (by exact_mod_cast tailpos)
  exact pos_of_mul_pos_right gt (by positivity)

/-- **Resistance strictly orders the attained distances.** Any pair at a smaller
distance has smaller effective resistance, even when it does not have the same root.
This includes comparison to the zero resistance on the diagonal.

Source: Markowsky–Koolen, [Lemma 1 and Proposition 2, pp. 5, 8](https://arxiv.org/pdf/1006.2687v1#page=8); strict ordering follows from positivity of the summands. -/
public theorem resistance_lt {b c} (reg : HasArray G b c) (con : G.Connected) (kpos : 0 < b 0)
    {u v x y : V} (lt : G.dist u v < G.dist x y) : resistance G u v < resistance G x y := by
  let H := cumulative (Fintype.card V) b c
  have step {i : ℕ} (hi : i < G.dist x y) : H i < H (i + 1) := by
    dsimp [H]; rw [cum_succ]; exact lt_add_of_pos_right _ (potential_pos G reg con kpos hi)
  have mono (i j : ℕ) (le : i ≤ j) (bound : j ≤ G.dist x y) : H i ≤ H j := by
    induction le with
    | refl => rfl
    | step l ih => exact (ih (by omega)).trans (step (by omega)).le
  have diff := (step lt).trans_le (mono _ _ lt (le_refl _))
  rw [resistance_formula G reg con kpos, resistance_formula G reg con kpos]
  have hn : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos_iff.mpr (⟨x⟩ : Nonempty V)
  apply div_lt_div_of_pos_right _ (mul_pos hn (by exact_mod_cast kpos))
  apply mul_lt_mul_of_pos_left _ (by norm_num); exact_mod_cast diff

/-- **Exact resistance from integer intersection numbers.** This arithmetic routine
uses no real-number Laplacian inverse or optimization; its correctness requires a
realized distance-regular array and an attained distance.

Source: Markowsky–Koolen, [equation (5), p. 4 and Proposition 2, p. 8](https://arxiv.org/pdf/1006.2687v1#page=8). -/
@[expose] public def value (n : ℕ) (b c : ℕ → ℕ) (j : ℕ) : ℚ :=
  2 * cumulative n b c j / ((n : ℚ) * b 0)

/-- **Exact adjacent-pair value.** For a nontrivial connected distance-regular graph,
any adjacent pair has resistance `2(n−1)/(nk)`. No edge-transitivity assumption is used.

Source: Markowsky–Koolen, [equation (15), p. 8](https://arxiv.org/pdf/1006.2687v1#page=8). -/
public theorem adjacent_resistance {b c} (reg : HasArray G b c) (con : G.Connected) (kpos : 0 < b 0)
    {u v : V} (edge : G.Adj u v) :
    resistance G u v = 2 * ((Fintype.card V : ℝ) - 1) / ((Fintype.card V : ℝ) * b 0) := by
  rw [resistance_formula G reg con kpos, dist_eq_one_iff_adj.mpr edge]; simp [cumulative, potential]

section Certificate
/-- **Local certificate for a distance table.** A row is zero only at its root, changes
by at most one across an edge, and has a descending neighbor at every other vertex.
The descent supplies paths; the edge bound rules out shortcuts. No shortest-path oracle
is assumed by the executable test.

Source: Markowsky–Koolen, [§2, p. 2](https://arxiv.org/pdf/1006.2687v1#page=2), shortest-path shells; this local certificate and its verification are derived here. -/
@[expose] public def metricCheck (d : V → V → ℕ) := decide
  ((∀ z x, d z x = 0 ↔ z = x) ∧ (∀ z x y, G.Adj x y → d z x ≤ d z y + 1) ∧
    ∀ z x, z ≠ x → ∃ y, G.Adj x y ∧ d z x = d z y + 1)

/-- **A passing distance certificate is exact.** Every pair is reachable and every
entry is its actual Mathlib graph distance. Thus even the diameter and boundary indices
can be checked without trusting the supplied distances.

Source: Markowsky–Koolen, [§2, p. 2](https://arxiv.org/pdf/1006.2687v1#page=2); correctness of the local distance certificate is derived here. -/
public theorem metric_sound {d : V → V → ℕ} (ok : metricCheck G d = true) :
    G.Preconnected ∧ ∀ z x, d z x = G.dist z x := by
  rw [metricCheck, decide_eq_true_eq] at ok; obtain ⟨diag, lips, desc⟩ := ok
  have witness (z : V) (i : ℕ) : ∀ x, d z x = i → ∃ p : G.Walk x z, p.length = i := by
    induction i with
    | zero => intro x eq; have e := (diag z x).mp eq; subst x; exact ⟨.nil, rfl⟩
    | succ i ih =>
      intro x eq; have ne : z ≠ x := fun h => by have := (diag z x).mpr h; omega
      obtain ⟨y, edge, l⟩ := desc z x ne; obtain ⟨p, len⟩ := ih y (by omega)
      exact ⟨p.cons edge, by rw [Walk.length_cons, len]⟩
  have reach (x z : V) : G.Reachable x z := by obtain ⟨p, _⟩ := witness z _ x rfl; exact p.reachable
  refine ⟨reach, ?_⟩; intro z x; rw [show G.dist z x = G.dist x z from G.dist_comm]
  have lower {x z : V} (q : G.Walk x z) : d z x ≤ q.length := by
    induction q with
    | nil => simp [(diag _ _).mpr rfl]
    | cons edge q ih => exact (lips _ _ _ edge).trans (Nat.succ_le_succ ih)
  obtain ⟨q, len⟩ := (reach x z).exists_walk_length_eq_dist
  obtain ⟨p, l⟩ := witness z _ x rfl; exact le_antisymm (len ▸ lower q) (l ▸ dist_le p)

/-- **Verify the intersection array and metric together.** A regular graph can still
fail the test: both neighbor counts must be uniform over all ordered pairs at the
same distance. Entries beyond the diameter are not inspected.

Source: Markowsky–Koolen, [§2, p. 2](https://arxiv.org/pdf/1006.2687v1#page=2), distance regularity; the boolean check is derived here. -/
@[expose] public def check (d : V → V → ℕ) (b c : ℕ → ℕ) := metricCheck G d && decide
  (∀ z x, ((G.neighborFinset x).filter fun y => d z y = d z x + 1).card = b (d z x) ∧
          ((G.neighborFinset x).filter fun y => d z y + 1 = d z x).card = c (d z x))

/-- **Certified graph evaluation.** A passing certificate and positive valency identify
the rational answer for each labeled pair with the library's real effective resistance.
The supplied table is verified, not treated as a promise about distances.

Source: Markowsky–Koolen, [Proposition 2, p. 8](https://arxiv.org/pdf/1006.2687v1#page=8); the finite decision interface is derived here. -/
public theorem check_value {d : V → V → ℕ} {b c : ℕ → ℕ} (ok : check G d b c = true)
    (pos : 0 < b 0) (x z : V) : resistance G x z = (value (Fintype.card V) b c (d x z) : ℝ) := by
  rw [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨pre, eq⟩ := metric_sound G ok.1; let _ : Nonempty V := ⟨x⟩
  have reg : HasArray G b c := by intro z x; simpa only [eq] using ok.2 z x
  rw [resistance_formula G reg ⟨pre⟩ pos, eq]; simp [value]

end Certificate

/-- **Resistance profile is radial.** Equal graph distances give equal variational
resistances. This is a conclusion of distance regularity, not a transitivity assumption.

Source: Markowsky–Koolen, [Proposition 2, p. 8](https://arxiv.org/pdf/1006.2687v1#page=8). -/
public theorem resistance_eq_of_dist_eq {b c} (reg : HasArray G b c) (con : G.Connected)
    (pos : 0 < b 0) {a z u v : V} (eq : G.dist a z = G.dist u v) :
    resistance G a z = resistance G u v := by
  rw [resistance_formula G reg con pos, resistance_formula G reg con pos, eq]

/-- **Grow a distance ball by one step.** The finite ball starts at the root singleton
and retains known vertices when adding neighbors. Retention matters on bipartite graphs:
the ball describes paths of length *at most* the round, not exactly that length.

Source: Markowsky–Koolen, [§2, p. 2](https://arxiv.org/pdf/1006.2687v1#page=2), distance from a root; this graph-only enumeration is derived here. -/
@[expose] public def growBall (z : V) : ℕ → Finset V
  | 0 => {z}
  | i + 1 => let prev := growBall z i
           prev ∪ prev.biUnion (fun x => G.neighborFinset x)

/-- **Correctness of the finite balls.** A vertex occurs in the `i`-th ball exactly
when some actual walk to the root has at most `i` edges, including when the graph is
disconnected.

Source: Markowsky–Koolen, [§2, p. 2](https://arxiv.org/pdf/1006.2687v1#page=2); correctness of the enumeration is derived here. -/
public theorem mem_growBall (z : V) (i : ℕ) (x : V) :
    x ∈ growBall G z i ↔ ∃ p : G.Walk x z, p.length ≤ i := by
  induction i generalizing x with
  | zero =>
    simp only [growBall, mem_singleton]; constructor
    · rintro rfl; exact ⟨.nil, by simp⟩
    · rintro ⟨p, le⟩; exact (Walk.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero le)).eq
  | succ i ih =>
    simp only [growBall, mem_union, mem_biUnion, G.mem_neighborFinset]; constructor
    · rintro (old | ⟨v, old, e⟩)
      · obtain ⟨p, l⟩ := (ih _).mp old; exact ⟨p, by omega⟩
      · obtain ⟨p, l⟩ := (ih _).mp old
        exact ⟨p.cons e.symm, by simp only [Walk.length_cons]; omega⟩
    · rintro ⟨p, l⟩; cases p with
      | nil => exact Or.inl ((ih _).mpr ⟨.nil, by simp⟩)
      | cons e p => exact Or.inr ⟨_, (ih _).mpr ⟨p, by simpa using l⟩, e.symm⟩

/-- **Compute a bounded shortest distance.** Scan the first `n` balls, where `n` is
the vertex count. A reachable pair has a simple shortest walk with fewer than `n` edges;
unreachable pairs receive zero, matching the convention of `SimpleGraph.dist`.

Source: Markowsky–Koolen, [§2, p. 2](https://arxiv.org/pdf/1006.2687v1#page=2); this distance routine and its convention for disconnected graphs are verified here. -/
@[expose] public def distanceCode (z x : V) : ℕ :=
  let S := (range (Fintype.card V)).filter fun i => x ∈ growBall G z i
  if h : S.Nonempty then S.min' h else 0

/-- **Computed distances agree with the library.** The entry is a shortest-walk
length on reachable pairs and is zero otherwise. The metric certificate also rejects
unreachable distinct pairs when checking distance regularity.

Source: Markowsky–Koolen, [§2, p. 2](https://arxiv.org/pdf/1006.2687v1#page=2); the finite distance implementation is derived here. -/
public theorem distanceCode_eq (z x : V) : distanceCode G z x = G.dist z x := by
  let S := (range (Fintype.card V)).filter fun i => x ∈ growBall G z i
  change (if h : S.Nonempty then S.min' h else 0) = _; split_ifs with non
  · have m := (mem_filter.mp (S.min'_mem non)).2; obtain ⟨p, l⟩ := (mem_growBall ..).mp m
    have reach := p.reachable; obtain ⟨q, path, len⟩ := reach.exists_path_of_dist
    rw [show G.dist z x = G.dist x z from G.dist_comm]; apply le_antisymm _ ((dist_le p).trans l)
    apply S.min'_le; apply mem_filter.mpr; constructor
    · rw [mem_range, ← len]; have := path.support_nodup.length_le_card
      rw [Walk.length_support] at this; omega
    · exact (mem_growBall ..).mpr ⟨q, len.le⟩
  · by_contra ne; have reach : G.Reachable x z := by
      by_contra no; exact ne (dist_eq_zero_of_not_reachable (fun h => no h.symm)).symm
    obtain ⟨q, path, len⟩ := reach.exists_path_of_dist
    apply non
    refine ⟨q.length, mem_filter.mpr ⟨mem_range.mpr ?_, (mem_growBall ..).mpr ⟨q, le_refl _⟩⟩⟩
    have := path.support_nodup.length_le_card; rw [Walk.length_support] at this; omega

/-- **Check an array directly on a graph.** This version requires no supplied distance
table: it computes distances from finite balls before testing the local constraints.
The positive valency test is separate so the shell checker can inspect singleton graphs.

Source: Markowsky–Koolen, [§2, p. 2](https://arxiv.org/pdf/1006.2687v1#page=2); this finite checker is derived here. -/
@[expose] public def checkArray (b c : ℕ → ℕ) := check G (distanceCode G) b c

/-- **Exactness of the graph-only array checker.** On an inhabited graph, acceptance requires
reachability and both intersection counts; conversely,
connected distance-regular graphs supply shortest paths witnessing every descent.

Source: Markowsky–Koolen, [§2, p. 2](https://arxiv.org/pdf/1006.2687v1#page=2); exactness of the finite check is derived here. -/
public theorem checkArray_iff [Nonempty V] (b c : ℕ → ℕ) :
    checkArray G b c = true ↔ G.Connected ∧ HasArray G b c := by
  unfold checkArray check; rw [Bool.and_eq_true, decide_eq_true_eq]; constructor
  · rintro ⟨ok, h⟩; refine ⟨⟨(metric_sound G ok).1⟩, ?_⟩; intro z x
    simpa only [distanceCode_eq] using h z x
  · rintro ⟨con, h⟩; refine ⟨?_, ?_⟩
    · rw [metricCheck, decide_eq_true_eq]; simp only [distanceCode_eq]
      refine ⟨fun _ _ => con.dist_eq_zero_iff, ?_, ?_⟩
      · intro z x y adj; have := adj.symm.diff_dist_adj (u := z); omega
      · intro z x ne; obtain ⟨p, _, len⟩ := (con x z).exists_path_of_dist
        cases p with
        | nil => contradiction
        | @cons _ y _ e p =>
          refine ⟨y, e, ?_⟩
          rw [show G.dist z x = G.dist x z from G.dist_comm, ← len, Walk.length_cons]
          have lo := dist_le p; have hi := e.reachable.dist_triangle_left z
          rw [dist_eq_one_iff_adj.mpr e, ← len, Walk.length_cons] at hi
          rw [show G.dist z y = G.dist y z from G.dist_comm]; omega
    · intro z x; simpa only [distanceCode_eq] using h z x

/-- **Recover candidate intersection numbers from a distance table.** For each distance,
use the largest observed forward and backward neighbor counts. The maxima need not be
valid for a general graph: the separate checker tests equality at every ordered pair.
Unattained distances get zero.

Source: Markowsky–Koolen, [§2, p. 2](https://arxiv.org/pdf/1006.2687v1#page=2), neighbor counts; this extraction routine is derived here. -/
@[expose] public def extract (d : V → V → ℕ) (outward : Bool) (i : ℕ) :=
  ((univ : Finset (V × V)).filter fun q => d q.1 q.2 = i).sup fun q =>
    ((G.neighborFinset q.2).filter fun y =>
      if outward then d q.1 y = i + 1 else d q.1 y + 1 = i).card

private lemma extract_at {b c} (reg : HasArray G b c) (z x : V) (flag : Bool) :
    extract G (distanceCode G) flag (G.dist z x) =
      (if flag then b (G.dist z x) else c (G.dist z x)) := by
  let i := G.dist z x; let S := (univ : Finset (V × V)).filter fun q => distanceCode G q.1 q.2 = i
  have mem : (z, x) ∈ S := mem_filter.mpr ⟨mem_univ _, distanceCode_eq ..⟩
  let count (q : V × V) := ((G.neighborFinset q.2).filter fun y =>
    if flag then distanceCode G q.1 y = i + 1 else distanceCode G q.1 y + 1 = i).card
  have all (q : V × V) (m : q ∈ S) : count q = (if flag then b i else c i) := by
    have eq : G.dist q.1 q.2 = i := (distanceCode_eq G ..).symm.trans (mem_filter.mp m).2
    cases flag <;>
      simp only [count, ← eq, distanceCode_eq, Bool.false_eq_true, ite_false, ite_true] <;>
      first | exact (reg ..).2 | exact (reg ..).1
  change S.sup count = _; apply le_antisymm (Finset.sup_le fun q m => (all q m).le)
  exact (all _ mem).symm.trans_le (Finset.le_sup mem)

/-- **Distance regularity recognized from the graph alone.** No proposed array is
required. A finite connected graph passes with its extracted candidate counts if and
only if some intersection numbers work for all roots and all attained distances.

Source: Markowsky–Koolen, [§2, p. 2](https://arxiv.org/pdf/1006.2687v1#page=2); the equivalence for this finite recognition procedure is derived here. -/
public theorem recognize_iff [Nonempty V] :
    checkArray G (extract G (distanceCode G) true) (extract G (distanceCode G) false) = true ↔
      G.Connected ∧ ∃ b c, HasArray G b c := by
  rw [checkArray_iff]; apply and_congr_right; intro _; constructor
  · intro ok; exact ⟨_, _, ok⟩
  · rintro ⟨b, c, reg⟩ z x; have eq := reg z x
    simpa only [extract_at G reg, Bool.false_eq_true, ite_false, ite_true] using eq

/-- **Graph-only exact resistance evaluator.** Compute distances by finite balls,
extract and validate the intersection numbers, and return the rational answer for the
specified pair. Return `none` when the checks fail or the valency is zero. No matrix
inversion or enumeration of spanning trees is used.

Source: Markowsky–Koolen, [Proposition 2, p. 8](https://arxiv.org/pdf/1006.2687v1#page=8); this checked evaluator is derived here. -/
@[expose] public def evaluate (x z : V) : Option ℚ :=
  let d := distanceCode G; let b := extract G d true; let c := extract G d false
  if checkArray G b c = true ∧ 0 < b 0 then some (value (Fintype.card V) b c (d x z)) else none

/-- **Returned values are the actual effective resistances.** Successful evaluation is
a certificate for the unit-edge electrical network, not only for the arithmetic recurrence.

Source: Markowsky–Koolen, [Proposition 2, p. 8](https://arxiv.org/pdf/1006.2687v1#page=8); evaluator verification is derived here. -/
public theorem evaluate_sound {x z : V} {q : ℚ} (ok : evaluate G x z = some q) :
    resistance G x z = (q : ℝ) := by
  dsimp only [evaluate] at ok; split at ok
  · rename_i yes; cases ok; exact check_value G yes.1 yes.2 x z
  · contradiction

/-- **The graph-only evaluator succeeds throughout its intended domain.** A connected
distance-regular graph of positive valency always produces an answer, regardless of root
or labeling. With zero valency the normalization by total conductance is not used.

Source: Markowsky–Koolen, [§2, p. 2 and Proposition 2, p. 8](https://arxiv.org/pdf/1006.2687v1#page=8); recognition completeness is derived here. -/
public theorem evaluate_complete {b c} (reg : HasArray G b c) (con : G.Connected) (pos : 0 < b 0)
    (x z : V) :
    ∃ q, evaluate G x z = some q ∧ resistance G x z = (q : ℝ) := by
  let _ := con.nonempty
  have ok := (recognize_iff G).mpr ⟨con, b, c, reg⟩
  have h := extract_at G reg x x true; simp only [G.dist_self, ite_true] at h
  have found : ∃ q, evaluate G x z = some q := by simp [evaluate, ok, h, pos]
  obtain ⟨q, eq⟩ := found; exact ⟨q, eq, evaluate_sound G eq⟩

omit [DecidableEq V] in
/-- **Biggs's tail-over-cut expression.** Before the last occupied shell, the potential
is the valency times the number of farther vertices divided by the number of edges
leaving the shell toward them. Both factors of the denominator are proved positive.

Source: Markowsky–Koolen, [Lemma 1, equation (7), p. 5](https://arxiv.org/pdf/1006.2687v1#page=5). -/
public theorem tail_over_cut {b c} (reg : HasArray G b c) (con : G.Connected) (valency : 0 < b 0)
    {z x : V} {i : ℕ} (far : i < G.dist z x) :
    potential (Fintype.card V) b c i = ((b 0 : ℚ) * beyond G z i) /
      ((shell G z i).card * (b i : ℚ)) := by
  have pos : 0 < beyond G z i := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, far⟩⟩
  have h := shell_flux G reg con z i; have nz : ((shell G z i).card : ℚ) * b i ≠ 0 := by
    intro zero; rw [zero, zero_mul] at h
    exact (mul_pos (by exact_mod_cast valency : 0 < (b 0 : ℚ))
      (by exact_mod_cast pos : 0 < (beyond G z i : ℚ))).ne h
  exact (eq_div_iff nz).mpr ((mul_comm ..).trans h)

omit [DecidableEq V] in
/-- **The last potential is determined by the backward count.** At a vertex at the
root's maximum positive distance `i+1` the forward count is zero. The shell equation
determines `φᵢ = k / cᵢ₊₁`, without postulating an additional boundary condition.

Source: Markowsky–Koolen, [§3, final-shell calculation, p. 7](https://arxiv.org/pdf/1006.2687v1#page=7). -/
public theorem terminal {b c} (reg : HasArray G b c) (con : G.Connected) (valency : 0 < b 0)
    {z x : V} {i : ℕ} (eq : G.dist z x = i + 1) (last : ∀ y, G.dist z y ≤ i + 1) :
    b (i + 1) = 0 ∧ potential (Fintype.card V) b c i = (b 0 : ℚ) / c (i + 1) := by
  have empty : (G.neighborFinset x).filter (fun y => G.dist z y = G.dist z x + 1) = ∅ := by
    rw [filter_eq_empty_iff]; intro y _; have := last y; omega
  have stop := (reg z x).1.symm; rw [empty, card_empty, eq] at stop
  have h := boundary G reg con eq; rw [stop, Nat.cast_zero, zero_mul, sub_zero] at h
  have nz : (c (i + 1) : ℚ) ≠ 0 := by
    intro zero; rw [zero, zero_mul] at h
    exact (by exact_mod_cast valency.ne' : (b 0 : ℚ) ≠ 0) h.symm
  exact ⟨stop, (eq_div_iff nz).mpr ((mul_comm ..).trans h)⟩

/-- **Uniqueness of the shell-computed first-step solution.** Every solution of the
library's weighted neighbor equations at target `z` has exactly this cumulative potential
value at each vertex. The equality concerns the linear system, without assuming an
independent formalization of a stopping-time expectation.

Source: Markowsky–Koolen, [§3, Proposition 2, p. 8](https://arxiv.org/pdf/1006.2687v1#page=8); the identification uses the library uniqueness theorem for the commute-time system. -/
public theorem hitting_eq {b c} (reg : HasArray G b c) (con : G.Connected) (pos : 0 < b 0)
    (z : V) {h : V → ℝ} (sol : IsHittingTimeSolution (fun d : G.Dart => d.fst) (fun d => d.snd)
      (fun _ => 1 / 2) (fun _ => by norm_num) (network_connected G con) z h) :
    h = fun x => (cumulative (Fintype.card V) b c (G.dist z x) : ℝ) :=
  isHittingTimeSolution_unique _ _ (weights G) (fun d => d.adj.ne) _ sol
    (first_step G reg con pos z)

end SimpleGraph.Biggs
