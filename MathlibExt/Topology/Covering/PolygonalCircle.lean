/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs

/-!
# Degrees of simplicial maps of polygonal circles

The polygon is the boundary cycle, not the flag complex of its graph. In particular the
three-edged model has no two-dimensional face. Vertices are numbered in positive order.

## References

* Allen Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.C,
  Exercise 1, p. 184; §1.1, Theorem 1.7, pp. 29–30. Page numbers refer to that edition.
-/

public noncomputable section

open scoped BigOperators
open Finset

namespace PolygonalCircle

variable {m n : ℕ}

/-- **The polygonal circle on cyclically numbered vertices.** On the residues modulo $m$,
its faces are the nonempty subsets of consecutive pairs $\{i,i + 1\}$. For $m\ge3$ these
are the vertices and boundary edges of the $m$-gon, with no filled triangle.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, Exercise 1, p. 184, for simplicial complex structures on the circle.
The numbered polygon model is used here. -/
@[expose] def polygon (m : ℕ) : AbstractSimplicialComplex (ZMod m) where
  faces := {s | s.Nonempty ∧ ∃ i : ZMod m, s ⊆ {i, i + 1}}
  isRelLowerSet_faces := fun {_} h => ⟨h.1, fun {_} hts ht =>
    ⟨ht, h.2.imp fun _ hi => hts.trans hi⟩⟩
  singleton_mem i := ⟨singleton_nonempty _, i, by simp⟩

/-- **Simplicial maps of polygonal circles.** A vertex function between two numbered
polygons is simplicial if it sends every face of the source to a face of the target.
In particular a boundary edge is allowed to collapse to a vertex.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, p. 177, for simplicial maps, and Exercise 1, p. 184, for circles. -/
structure Map (m n : ℕ) where
  vertex : ZMod m → ZMod n
  simplicial : ∀ {s}, s ∈ (polygon m).faces → s.image vertex ∈ (polygon n).faces

private lemma pair_iff (a b : ZMod n) :
    (∃ j : ZMod n, {a, b} ⊆ ({j, j + 1} : Finset _)) ↔
      b = a ∨ b = a + 1 ∨ a = b + 1 := by
  constructor
  · rintro ⟨j, hj⟩
    have ha := hj (mem_insert_self a {b})
    have hb := hj (mem_insert_of_mem (mem_singleton_self b))
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> grind
  · rintro (rfl | rfl | hab)
    · exact ⟨b, by simp⟩
    · exact ⟨a, Subset.rfl⟩
    · exact ⟨b, by simp [hab, Finset.pair_comm]⟩

private lemma simplicial_iff (v : ZMod m → ZMod n) :
    (∀ {s}, s ∈ (polygon m).faces → s.image v ∈ (polygon n).faces) ↔
      ∀ i, v (i + 1) = v i ∨ v (i + 1) = v i + 1 ∨ v i = v (i + 1) + 1 := by
  constructor
  · intro h i
    have hp : {i, i + 1} ∈ (polygon m).faces := ⟨by simp, i, Subset.rfl⟩
    have hh := (h hp).2
    rw [image_insert, image_singleton] at hh
    exact (pair_iff _ _).mp hh
  · rintro h s ⟨hne, i, hi⟩
    obtain ⟨j, hj⟩ := (pair_iff _ _).mpr (h i)
    refine ⟨hne.image _, j, (image_subset_image hi).trans ?_⟩
    simpa only [image_insert, image_singleton] using hj

private lemma edge_inj (hn : 3 ≤ n) : Function.Injective
    (fun i : ZMod n => ({i, i + 1} : Finset (ZMod n))) := by
  intro i j e
  change ({i, i + 1} : Finset (ZMod n)) = {j, j + 1} at e
  have hi : i ∈ ({j, j + 1} : Finset _) := e ▸ mem_insert_self i {i + 1}
  have hj : j ∈ ({i, i + 1} : Finset _) := e.symm ▸ mem_insert_self j {j + 1}
  simp only [mem_insert, mem_singleton] at hi hj
  rcases hi with h | h
  · exact h
  rcases hj with h' | h'
  · exact h'.symm
  have hz : (2 : ZMod n) = 0 := by linear_combination -h - h'
  have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using hz)
  exact False.elim (by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega)

/-- **Edge count of a cyclic polygon.** For $n\ge3$ the abstract complex of nonempty subsets
of consecutive pairs of residues modulo $n$ has exactly $n$ two-vertex faces.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, Exercise 1, p. 184, for counting edges in circle triangulations.
The identification for this numbered model is derived here. -/
theorem card_edges (hn : 3 ≤ n) : Nat.card {s : Finset (ZMod n) //
    s ∈ (polygon n).faces ∧ s.card = 2} = n := by
  let : NeZero n := ⟨by omega⟩
  let : Fact (1 < n) := ⟨by omega⟩
  have hn1 (i : ZMod n) : i ≠ i + 1 := by simp
  let e : ZMod n → {s : Finset (ZMod n) // s ∈ (polygon n).faces ∧ s.card = 2} :=
    fun i => ⟨{i, i + 1}, ⟨by simp, i, Subset.rfl⟩, card_pair (hn1 i)⟩
  have he : Function.Bijective e := by
    refine ⟨fun _ _ h => edge_inj hn (congrArg Subtype.val h), ?_⟩
    rintro ⟨s, ⟨_, i, hi⟩, hs⟩
    refine ⟨i, Subtype.ext ?_⟩
    exact (eq_of_subset_of_card_le hi (by rw [hs, card_pair (hn1 i)])).symm
  exact (Nat.card_congr (Equiv.ofBijective e he)).symm.trans (Nat.card_zmod n)

namespace Map

private def signed (a b : ZMod n) : ℤ := if b = a then 0 else if b = a + 1 then 1 else -1

private lemma signed_spec (f : Map m n) (i : ZMod m) :
    (signed (f.vertex i) (f.vertex (i + 1)) : ZMod n) = f.vertex (i + 1) - f.vertex i := by
  have h := (simplicial_iff _).mp f.simplicial i
  unfold signed
  split_ifs with h0 h1
  · simp [h0]
  · simp [h1]
  · rcases h.resolve_left h0 with e | e
    · contradiction
    · rw [e]; simp

-- Signed displacement on the positive edge from vertex i to its successor.
def step (f : Map m n) (i : ℕ) : ℤ := signed (f.vertex i) (f.vertex ((i : ZMod m) + 1))

lemma step_abs_le (f : Map m n) (i : ℕ) : |f.step i| ≤ 1 := by
  unfold step signed; split_ifs <;> decide

private lemma prefix_cast (f : Map m n) (k : ℕ) :
    ((∑ i ∈ range k, f.step i : ℤ) : ZMod n) = f.vertex k - f.vertex 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Int.cast_add, ih, Nat.cast_succ, step, signed_spec]; abel

private lemma period_dvd (f : Map m n) : (n : ℤ) ∣ ∑ i ∈ range m, f.step i := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [prefix_cast, ZMod.natCast_self, sub_self]

/-- **Signed degree of a map of numbered polygons.** With at least three target vertices,
sum the forward steps as $+1$, backward steps as $-1$, and collapsed edges as zero around
the source in positive order. Dividing by the target edge count gives the degree.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, Exercise 1, p. 184, poses the minimal-edge question. The signed-step
formula is derived here. -/
@[expose] def degree (f : Map m n) : ℤ := (∑ i ∈ range m, f.step i) / (n : ℤ)

lemma degree_mul (f : Map m n) : f.degree * n = ∑ i ∈ range m, f.step i :=
  Int.ediv_mul_cancel f.period_dvd

lemma edge_bound (f : Map m n) : n * f.degree.natAbs ≤ m := by
  have h := Finset.abs_sum_le_sum_abs (fun i => f.step i) (range m)
  have h' : ∑ i ∈ range m, |f.step i| ≤ (m : ℤ) := by
    simpa using sum_le_sum (fun (i : ℕ) (_ : i ∈ range m) => f.step_abs_le i)
  rw [← degree_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℤ) ≤ n)] at h
  exact_mod_cast (by simpa [abs_mul, mul_comm, Int.natCast_natAbs] using h.trans h' :
    (n : ℤ) * f.degree.natAbs ≤ m)

private lemma short_unique (hn : 3 ≤ n) {x y : ℤ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (he : (x : ZMod n) = y) : x = y := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y n).mp he
  by_contra h
  have h' := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr (Ne.symm h))
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  omega

private lemma trace_cast (a : ℕ → ℤ) (close : (a m : ZMod n) = a 0)
    {i : ℕ} (hi : i ≤ m) : (a (i : ZMod m).val : ZMod n) = a i := by
  rcases hi.eq_or_lt with rfl | h
  · simpa [ZMod.val_natCast] using close.symm
  · rw [ZMod.val_natCast_of_lt h]

private lemma trace_step {a b : ℤ} (h : |b - a| ≤ 1) :
    (b : ZMod n) = a ∨ (b : ZMod n) = a + 1 ∨ (a : ZMod n) = b + 1 := by
  have h' := abs_le.mp h
  rcases (by omega : b = a ∨ b = a + 1 ∨ a = b + 1) with e | e | e
  · exact Or.inl (congrArg _ e)
  · exact Or.inr (Or.inl (by simp [e]))
  · exact Or.inr (Or.inr (by simp [e]))

/-- **A closed integer walk defines a polygonal simplicial map.** Take integer vertex labels
$a_0,\ldots,a_m$ with successive differences of absolute value at most one. If $m>0$ and
$a_m$ and $a_0$ agree modulo $n$, reducing the labels modulo $n$ gives a simplicial map of
the numbered polygons.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, p. 177, for the vertex criterion for simplicial maps. The integer
walk construction is derived here. -/
def ofTrace (hm : 0 < m) (a : ℕ → ℤ) (close : (a m : ZMod n) = a 0)
    (short : ∀ i < m, |a (i + 1) - a i| ≤ 1) : Map m n where
  vertex v := a v.val
  simplicial := (simplicial_iff _).mpr fun v => by
    let : NeZero m := ⟨hm.ne'⟩
    have hi := v.val_lt
    have hv : v + 1 = (↑(v.val + 1) : ZMod m) := by simp
    rw [hv, trace_cast a close (Nat.succ_le_of_lt hi)]
    exact trace_step (short _ hi)

@[simp] lemma ofTrace_vertex (hm : 0 < m) (a : ℕ → ℤ) (close short) (i : ZMod m) :
    (ofTrace hm a close short : Map m n).vertex i = (a i.val : ZMod n) := by
  unfold ofTrace
  rfl

lemma ofTrace_step (hm : 0 < m) (hn : 3 ≤ n) (a : ℕ → ℤ) (close short) {i : ℕ} (hi : i < m) :
    (ofTrace hm a close short : Map m n).step i = a (i + 1) - a i := by
  let f := (ofTrace hm a close short : Map m n)
  apply short_unique hn (f.step_abs_le _) (short _ hi)
  rw [step, signed_spec, Int.cast_sub]
  change (a ((↑i : ZMod m) + 1).val : ZMod n) - a (i : ZMod m).val = _
  rw [← Nat.cast_succ, trace_cast a close (Nat.succ_le_of_lt hi), ZMod.val_natCast_of_lt hi]

lemma ofTrace_degree_mul (hm : 0 < m) (hn : 3 ≤ n) (a : ℕ → ℤ) (close short) :
    (ofTrace hm a close short : Map m n).degree * n = a m - a 0 := by
  rw [degree_mul]
  calc
    _ = ∑ i ∈ range m, (a (i + 1) - a i) :=
      sum_congr rfl (fun i hi => ofTrace_step hm hn a close short (mem_range.mp hi))
    _ = _ := sum_range_sub _ _

private lemma ramp (d : ℤ) (l : ℕ) (hd : d.natAbs ≤ l) : ∃ a : ℕ → ℤ, a 0 = 0 ∧ a l = d ∧
    ∀ i < l, |a (i + 1) - a i| ≤ 1 := by
  refine ⟨fun i => d.sign * (min i d.natAbs : ℕ), by simp, ?_, ?_⟩
  · simpa only [min_eq_right hd] using Int.sign_mul_natAbs d
  · intro i _
    have z : min (i + 1) d.natAbs = min i d.natAbs ∨
        min (i + 1) d.natAbs = min i d.natAbs + 1 := by omega
    rcases z with h | h
    · simp [h]
    · simp only [h, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_sub_cancel_left]
      rcases lt_trichotomy d 0 with h | rfl | h
      · simp [Int.sign_eq_neg_one_of_neg h]
      · decide
      · simp [Int.sign_eq_one_of_pos h]

/-- **Which degrees occur between two polygonal circles.** For numbered polygons with $m$ and
$n$ edges, both at least three, there exists a simplicial vertex map of signed degree $d$
if and only if $n|d|\le m$. Collapsed edges are allowed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, Exercise 1, p. 184, poses the minimum-edge question. The exact
criterion for prescribed sizes is derived here. -/
theorem exists_degree_iff (hm : 3 ≤ m) (hn : 3 ≤ n) (d : ℤ) :
    (∃ f : Map m n, f.degree = d) ↔ n * d.natAbs ≤ m := by
  constructor
  · rintro ⟨f, rfl⟩; exact f.edge_bound
  · intro h
    obtain ⟨a, h0, hl, hs⟩ := ramp (d * n) m (by simpa [Int.natAbs_mul, mul_comm] using h)
    have close : (a m : ZMod n) = a 0 := by simp [h0, hl]
    let f := ofTrace (by omega : 0 < m) a close hs
    refine ⟨f, ?_⟩
    have e := ofTrace_degree_mul (by omega : 0 < m) hn a close hs
    change f.degree * n = _ at e
    rw [hl, h0, sub_zero] at e
    exact mul_right_cancel₀ (by exact_mod_cast (by omega : n ≠ 0)) e

local notation "𝕋" => AddCircle (1 : ℝ)

private def partialLift (f : Map m n) (x : ℝ) : ℝ :=
  ((f.vertex 0).val + ∑ i ∈ range m, (f.step i : ℝ) * max 0 (min 1 (x - i))) / n

private lemma partialLift_continuous (f : Map m n) : Continuous f.partialLift := by
  unfold partialLift
  fun_prop

private lemma partialLift_edge (f : Map m n) {j : ℕ} (hj : j < m) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : f.partialLift (j + t) =
      ((f.vertex 0).val + (∑ i ∈ range j, f.step i : ℤ) + f.step j * t) / n := by
  have row (i : ℕ) : (f.step i : ℝ) * max 0 (min 1 ((j : ℝ) + t - i)) =
      (if i ∈ range j then (f.step i : ℝ) else 0) + (if i = j then f.step j * t else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · have hi : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      simp [mem_range, h, h.ne, min_eq_left (by linarith : 1 ≤ (j : ℝ) + t - i)]
    · simp [max_eq_right h0, min_eq_right h1]
    · have hi : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      have hle : (j : ℝ) + t - i ≤ 0 := by linarith
      simp [mem_range, h.not_gt, h.ne', min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  unfold partialLift
  simp_rw [row]
  rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr (range_mono hj.le)]
  push_cast
  simp [hj, add_assoc]

private lemma partialLift_zero (f : Map m n) : f.partialLift 0 = (f.vertex 0).val / (n : ℝ) := by
  simp [partialLift]

private lemma partialLift_last (f : Map m n) : f.partialLift m =
    ((f.vertex 0).val + (∑ i ∈ range m, f.step i : ℤ)) / n := by
  unfold partialLift; push_cast
  congr 2
  apply sum_congr rfl; intro i hi
  have hx : (i : ℝ) + 1 ≤ m := by exact_mod_cast (mem_range.mp hi)
  simp [min_eq_left (by linarith : 1 ≤ (m : ℝ) - i)]

private lemma jump (f : Map m n) (hn : 0 < n) : f.partialLift m = f.partialLift 0 + f.degree := by
  rw [partialLift_last, partialLift_zero, ← degree_mul]
  push_cast; field_simp

private lemma ends (f : Map m n) (hn : 0 < n) :
    (f.partialLift 0 : 𝕋) = (f.partialLift m : 𝕋) := by
  rw [jump _ hn, AddCircle.coe_add]
  suffices hc : (((f.degree : ℤ) : ℝ) : 𝕋) = 0 by simp [hc]
  simp

/-- **Linear realization of a simplicial map of polygons.** Place the $m$ source vertices
and the $n$ target vertices uniformly around $\mathbb R/\mathbb Z$, starting at zero, and let
$v_0$ be the least nonnegative integer representing the image of the first source vertex and
$s_i$ the signed steps. The point at fraction $t \in [0,1]$ along the source arc from $j/m$
to $(j+1)/m$ is sent to $(v_0 + s_0 + \cdots + s_{j-1} + t s_j)/n$ modulo one. The definition
only needs $n > 0$. When $m \ge 3$ and $n \ge 3$ this is the edgewise affine realization of
the simplicial map, taking a collapsed edge to a point; for smaller sizes it is only the
signed-walk circle map given by the same formula.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, p. 177, for affine interpolation for simplicial maps. -/
def realization (f : Map m n) (hn : 0 < n) : C(𝕋, 𝕋) where
  toFun := AddCircle.liftIco 1 0 (fun x : ℝ => (f.partialLift (m * x) : 𝕋))
  continuous_toFun := AddCircle.liftIco_zero_continuous (by simpa using f.ends hn)
    (by exact (AddCircle.continuous_mk' _ |>.comp
      (f.partialLift_continuous.comp (continuous_const.mul continuous_id))).continuousOn)

private lemma realization_apply (f : Map m n) (hn : 0 < n) {t : ℝ} (h : t ∈ Set.Icc 0 1) :
    f.realization hn (t : 𝕋) = (f.partialLift (m * t) : 𝕋) := by
  let F : ℝ → 𝕋 := fun x => (f.partialLift (m * x) : 𝕋)
  change AddCircle.liftIco 1 0 F ↑t = F t
  rcases h.2.eq_or_lt with rfl | ht
  · have hF : F 0 = F 1 := by simpa [F] using f.ends hn
    rw [← hF, AddCircle.coe_period, ← AddCircle.coe_zero (p := (1 : ℝ))]
    exact AddCircle.liftIco_zero_coe_apply ⟨le_rfl, zero_lt_one⟩
  · exact AddCircle.liftIco_zero_coe_apply ⟨h.1, ht⟩

private lemma vertex_cast (f : Map m n) (hn : 0 < n) (j : ℕ) :
    ((f.vertex 0).val + (∑ i ∈ range j, f.step i) : ℤ) ≡ (f.vertex j).val [ZMOD n] := by
  let : NeZero n := ⟨hn.ne'⟩
  apply (ZMod.intCast_eq_intCast_iff ..).mp
  rw [Int.cast_add, prefix_cast, Int.cast_natCast, Int.cast_natCast,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; abel

private lemma mod_point {a b : ℤ} (hn : 0 < n) (h : a ≡ b [ZMOD n]) (z : ℝ) :
    (((a + z) / n : ℝ) : 𝕋) = (((b + z) / n : ℝ) : 𝕋) := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
  have he : (b : ℝ) - a = n * k := by exact_mod_cast hk
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have eq : ((b : ℝ) + z) / n = (a + z) / n + k := by field_simp; linarith
  rw [eq, AddCircle.coe_add]; simp

/-- **Values along an edge of a realized polygon map.** At fraction $t$ of source edge $j$,
with $0\le t\le1$, the image angle in turns is $(v_j+t s_j)/n$ modulo one, where $v_j$
is the residue labeling the initial target vertex, represented by its least nonnegative
integer, $s_j$ is the signed edge step, and $n\ge3$ is the target size.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, p. 177, for the affine map on each simplex. The modular formula
is derived here. -/
theorem realization_edge (f : Map m n) (hn : 3 ≤ n) {j : ℕ} (hj : j < m) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : f.realization (by omega : 0 < n) (((j + t) / m : ℝ) : 𝕋) =
      ((((f.vertex j).val + f.step j * t) / n : ℝ) : 𝕋) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  rw [realization_apply _ _ ⟨by positivity, (div_le_one hm).mpr (by linarith)⟩,
    show (m : ℝ) * ((j + t) / m) = j + t by field_simp, partialLift_edge _ hj h0 h1]
  simpa only [Int.cast_add, Int.cast_natCast] using
    mod_point (by omega : 0 < n) (f.vertex_cast (by omega) j) (f.step j * t)

private abbrev turn : FundamentalGroup 𝕋 ((0 : ℝ) : 𝕋) :=
  .fromPath (.mk (AddCircle.zsmulLoop 1 0 1))

private lemma winding_turn (f : Map m n) (hn : 0 < n) : AddCircle.windingNumber
    (FundamentalGroup.map (f.realization hn) _ turn) = f.degree := by
  let p := (AddCircle.zsmulLoop 1 0 1).map (f.realization hn).continuous
  let F : C(unitInterval, ℝ) := ⟨fun t => f.partialLift (m * t),
    f.partialLift_continuous.comp (continuous_const.mul continuous_subtype_val)⟩
  have lift : (↑) ∘ F = p := by
    funext t
    change (f.partialLift (m * t) : 𝕋) = f.realization hn _
    rw [AddCircle.zsmulLoop_apply]
    simpa using (f.realization_apply hn t.property).symm
  have eq := AddCircle.windingNumber_eq_div p F lift
  change ((AddCircle.windingNumber (FundamentalGroup.map (f.realization hn) _ turn) : ℤ) : ℝ) =
    (f.partialLift (m * (1 : ℝ)) - f.partialLift (m * (0 : ℝ))) / 1 at eq
  rw [mul_one, mul_zero, div_one, jump _ hn, add_sub_cancel_left] at eq
  exact_mod_cast eq

/-- **A realized polygon map multiplies winding by its signed degree.** For a vertex map of
numbered polygons with positive target size, the winding of the image under `realization`
of any loop based at the first source vertex equals the original winding times the signed
degree of the vertex map. Its image loop is based at the image of the first vertex. The map
is the geometric realization only when both polygons have at least three vertices; for
smaller sizes the statement is about the signed-walk circle map.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §1.1, Theorem 1.7, pp. 29–30, for the lift computation of the fundamental
group of the circle, and §2.C, Exercise 1, p. 184. The signed-step comparison is derived here. -/
theorem winding_map (f : Map m n) (hn : 0 < n) (γ : FundamentalGroup 𝕋 ((0 : ℝ) : 𝕋)) :
    AddCircle.windingNumber (FundamentalGroup.map (f.realization hn) _ γ) =
      AddCircle.windingNumber γ * f.degree := by
  let k := AddCircle.windingNumber γ
  have ht : AddCircle.windingNumber turn = 1 := AddCircle.windingNumber_zsmulLoop 0 1
  have h : γ = turn ^ k := by
    apply (AddCircle.windingNumberIso _).injective
    apply Multiplicative.toAdd.injective
    rw [map_zpow, toAdd_zpow]
    change k = k • AddCircle.windingNumber turn
    simp [ht]
  change _ = k * _
  conv_lhs => rw [h]
  rw [map_zpow, AddCircle.windingNumber, map_zpow, toAdd_zpow]
  change k • AddCircle.windingNumber _ = _
  rw [winding_turn, zsmul_eq_mul, Int.cast_id]

/-- **Fewest edges for a prescribed winding degree.** Among numbered polygonal circles with
at least three vertices, the least pair of source and target edge counts admitting a
simplicial map of winding degree $d$ is $(\max(3,3|d|),3)$ in the componentwise order.
The degree is measured on the image of the positive once-around loop under the continuous
edgewise affine realization.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.C, Exercise 1, p. 184. The formula for the numbered polygon models is derived here. -/
theorem least_edge_counts (d : ℤ) : IsLeast {p : ℕ × ℕ | 3 ≤ p.1 ∧ ∃ hn : 3 ≤ p.2,
    ∃ f : Map p.1 p.2, AddCircle.windingNumber (FundamentalGroup.map
      (f.realization (by omega : 0 < p.2)) _ (.fromPath (.mk (AddCircle.zsmulLoop 1 0 1)))) = d}
    (max 3 (3 * d.natAbs), 3) := by
  constructor
  · obtain ⟨f, hf⟩ := (exists_degree_iff (le_max_left 3 (3 * d.natAbs)) (le_refl 3) d).mpr
      (le_max_right ..)
    exact ⟨le_max_left .., le_rfl, f, (f.winding_turn (by decide)).trans hf⟩
  · rintro ⟨m, n⟩ ⟨hm, hn, f, hf⟩
    have eq := (f.winding_turn (by omega)).symm.trans hf
    have hb := f.edge_bound
    rw [eq] at hb
    exact ⟨max_le hm ((Nat.mul_le_mul_right d.natAbs hn).trans hb), hn⟩

/-- **Rigidity at the polygonal edge bound.** Let $f$ be a map from the numbered polygon on
$m$ vertices to the one on $n$ vertices, with nonzero degree $d$ and $m = n|d|$. Then every
signed step $s_i$ with $i < m$ equals the sign of $d$: no step is zero or of the opposite
sign. When $m, n \ge 3$, $m$ and $n$ are the edge counts and no edge collapses or reverses.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, Exercise 1, p. 184, for the minimum-edge question. The equality
criterion for signed steps is derived here. -/
theorem steps_of_sharp (f : Map m n) (hd : f.degree ≠ 0) (h : m = n * f.degree.natAbs)
    {i : ℕ} (hi : i < m) : f.step i = f.degree.sign := by
  have h' : (m : ℤ) = n * |f.degree| := by simpa using congrArg Int.ofNat h
  rcases lt_or_gt_of_ne hd with hs | hs
  · rw [Int.sign_eq_neg_one_of_neg hs]
    apply Eq.symm
    apply (sum_eq_sum_iff_of_le (s := range m) (f := fun _ => (-1 : ℤ)) (g := f.step)
      fun j _ => (abs_le.mp (f.step_abs_le j)).1).mp _ _ (mem_range.mpr hi)
    rw [← degree_mul]; simp; rw [abs_of_neg hs] at h'; linarith
  · rw [Int.sign_eq_one_of_pos hs]
    apply (sum_eq_sum_iff_of_le (s := range m) (f := f.step) (g := fun _ => (1 : ℤ))
      fun j _ => (abs_le.mp (f.step_abs_le j)).2).mp _ _ (mem_range.mpr hi)
    rw [← degree_mul]; simp; rw [abs_of_pos hs] at h'; linarith

end Map
end PolygonalCircle
