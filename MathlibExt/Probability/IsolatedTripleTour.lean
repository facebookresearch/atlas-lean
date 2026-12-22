/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.BeardwoodHaltonHammersley
import Mathlib.Tactic.Linarith

/-!
# Cut corrections to the two-nearest-neighbor tour bound

An isolated triple cannot use all three of its internal edges in a longer Hamiltonian cycle.
More generally, each nonempty proper cluster must be left and entered. Charge each such edge
at its endpoint inside the cluster, over and above a two-neighbor lower bound there. Even
when both neighbors of one vertex are outside, or one edge joins two different clusters,
this accounting stays within the two incident edge lengths at every vertex.
-/

namespace MathlibExt.Probability.BeardwoodHaltonHammersleyConstantWanted

open Finset

variable {n : ℕ} {ι : Type*}

private theorem next_eq (hn : 3 ≤ n) (i : Fin n) : cyclicNext i = finRotate n i := by
  have : NeZero n := ⟨by omega⟩
  rw [finRotate_apply]
  apply Fin.ext
  change (i.val + 1) % n = (i.val + (1 : Fin n).val) % n
  change (i.val + 1) % n = (i.val + 1 % n) % n
  rw [Nat.mod_eq_of_lt (show 1 < n by omega)]

private theorem next_ne (hn : 3 ≤ n) (i : Fin n) :
    cyclicNext i ≠ i ∧ cyclicNext (cyclicNext i) ≠ i := by
  have step (j : Fin n) : (cyclicNext j).val = j.val + 1 ∨
      ((cyclicNext j).val = 0 ∧ j.val + 1 = n) := by
    by_cases h : j.val + 1 < n
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · have he : j.val + 1 = n := by omega
      exact Or.inr ⟨by simp [cyclicNext, he], he⟩
  have := step i
  have := step (cyclicNext i)
  constructor <;> intro h <;> have := congrArg Fin.val h <;> omega

-- In a cycle a proper nonempty collection of positions cannot be forward closed.
private theorem leaves (P : Fin n → Prop) (hin : ∃ i, P i) (hout : ∃ i, ¬ P i) :
    ∃ i, P i ∧ ¬ P (cyclicNext i) := by
  by_contra! hc
  have run (i : Fin n) (hi : P i) (k : ℕ) : P ⟨(i.val + k) % n,
      Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
    induction k with
    | zero => simpa [Nat.mod_eq_of_lt i.isLt] using hi
    | succ k ih =>
      have h := hc _ ih
      simpa only [cyclicNext, Nat.mod_add_mod, Nat.add_assoc] using h
  obtain ⟨i, hi⟩ := hin
  obtain ⟨j, hj⟩ := hout
  have h := run i hi (n + j.val - i.val)
  have he : (i.val + (n + j.val - i.val)) % n = j.val := by
    rw [show i.val + (n + j.val - i.val) = j.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt j.isLt]
  exact hj ((Fin.ext he : (⟨_, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin n) = j) ▸ h)

private noncomputable def charge (S : ι → Finset (Fin n)) (δ : ι → ℝ)
    (i j : Fin n) (a : ι) : ℝ := if i ∈ S a ∧ j ∉ S a then δ a else 0

private theorem charge_lower (σ : Equiv.Perm (Fin n)) (S : ι → Finset (Fin n)) (δ : ι → ℝ)
    (a : ι) (hd : 0 ≤ δ a) (hi : (S a).Nonempty) (ho : ∃ i, i ∉ S a) :
    2 * δ a ≤ ∑ i, (charge S δ (σ i) (σ (cyclicNext i)) a +
      charge S δ (σ (cyclicNext i)) (σ i) a) := by
  obtain ⟨v, hv⟩ := hi
  obtain ⟨w, hw⟩ := ho
  have h₁ : ∃ i, σ i ∈ S a := ⟨σ.symm v, by simpa⟩
  have h₂ : ∃ i, σ i ∉ S a := ⟨σ.symm w, by simpa⟩
  obtain ⟨i, hix, hiy⟩ := leaves (fun k => σ k ∈ S a) h₁ h₂
  obtain ⟨j, hjx, hjy⟩ := leaves (fun k => σ k ∉ S a) h₂ (by simpa)
  rw [sum_add_distrib, two_mul]
  apply add_le_add
  · apply le_trans _ (single_le_sum (a := i) _ (mem_univ i))
    · simp [charge, hix, hiy]
    · intro k _; unfold charge; split <;> first | exact hd | exact le_rfl
  · apply le_trans _ (single_le_sum (a := j) _ (mem_univ j))
    · simp [charge, hjx, not_not.mp hjy]
    · intro k _; unfold charge; split <;> first | exact hd | exact le_rfl

private theorem charge_upper [Fintype ι] (S : ι → Finset (Fin n)) (δ : ι → ℝ)
    (hdis : Pairwise (Function.onFun Disjoint S)) (i j : Fin n) (r d : ℝ)
    (h : ∀ a, i ∈ S a → j ∉ S a → r + δ a ≤ d) :
    (∑ a, charge S δ i j a) = 0 ∨ r + ∑ a, charge S δ i j a ≤ d := by
  classical
  by_cases he : ∃ a, i ∈ S a ∧ j ∉ S a
  · obtain ⟨a, hi, hj⟩ := he
    right
    rw [sum_eq_single a]
    · simpa [charge, hi, hj] using h a hi hj
    · intro b _ hba
      have hb : i ∉ S b := fun hib => disjoint_left.mp (hdis hba) hib hi
      simp [charge, hb]
    · simp
  · left
    exact sum_eq_zero fun a _ => ite_eq_right (fun h => he ⟨a, h⟩)

private theorem pair_bound {a b d e u v : ℝ} (hab : a ≤ b) (hd : a ≤ d) (he : a ≤ e)
    (hp : a + b ≤ d + e) (hu : u = 0 ∨ b + u ≤ d) (hv : v = 0 ∨ b + v ≤ e) :
    a + b + (u + v) ≤ d + e := by
  rcases hu with h | h <;> rcases hv with h' | h' <;> linarith

private theorem sum_next (hn : 3 ≤ n) (f : Fin n → ℝ) : ∑ i, f (cyclicNext i) = ∑ i, f i := by
  simp only [next_eq hn]
  exact Equiv.sum_comp (finRotate n) f

/-- **Disjoint cut correction.** At point `i` let `a i` bound every incident length from
below and `a i + b i` bound the sum of the lengths of two incident edges to distinct
other indices, with `a i ≤ b i`. For example, take the two nearest distances, counting indices
rather than distinct locations. For disjoint nonempty proper clusters `S k`, suppose every
edge from `i ∈ S k` to the outside has length at least `b i + δ k`, with `δ k ≥ 0`.
Then the shortest tour costs at least half the sum of the local bounds plus the **sum**
of the cluster surcharges. Derived here by counting the two ends of each tour edge. -/
public theorem shortestTourLength_lower_of_clusters [Fintype ι] (hn : 3 ≤ n)
    (x : Fin n → PlanarPoint) (a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i)
    (ha : ∀ i j, j ≠ i → a i ≤ dist (x i) (x j))
    (hp : ∀ i j k, j ≠ i → k ≠ i → j ≠ k →
      a i + b i ≤ dist (x i) (x j) + dist (x i) (x k))
    (S : ι → Finset (Fin n)) (δ : ι → ℝ) (hd : ∀ k, 0 ≤ δ k)
    (hdis : Pairwise (Function.onFun Disjoint S)) (hi : ∀ k, (S k).Nonempty)
    (ho : ∀ k, ∃ i, i ∉ S k)
    (hsep : ∀ k i j, i ∈ S k → j ∉ S k → b i + δ k ≤ dist (x i) (x j)) :
    (∑ i, (a i + b i)) / 2 + ∑ k, δ k ≤ shortestTourLength x := by
  apply le_inf'
  intro σ _
  let edge (i : Fin n) := dist (x (σ i)) (x (σ (cyclicNext i)))
  let out (i : Fin n) := ∑ k, charge S δ (σ i) (σ (cyclicNext i)) k
  let back (i : Fin n) := ∑ k, charge S δ (σ (cyclicNext i)) (σ i) k
  have hc : 2 * ∑ k, δ k ≤ (∑ i, out i) + ∑ i, back i := by
    rw [mul_sum]
    refine (sum_le_sum fun k _ => charge_lower σ S δ k (hd k) (hi k) (ho k)).trans_eq ?_
    rw [sum_comm]
    simp only [sum_add_distrib, out, back]
  let base (i : Fin n) := a (σ i) + b (σ i)
  have hv (i : Fin n) : base (cyclicNext i) + (back i + out (cyclicNext i)) ≤
      edge i + edge (cyclicNext i) := by
    have hl := σ.injective.ne (next_ne hn i).1.symm
    have hr := σ.injective.ne (next_ne hn (cyclicNext i)).1
    have hdif := σ.injective.ne (next_ne hn i).2.symm
    unfold edge
    rw [dist_comm (x (σ i))]
    exact pair_bound (hab _) (ha _ _ hl) (ha _ _ hr) (hp _ _ _ hl hr hdif)
      (charge_upper S δ hdis _ _ _ _ (fun k => hsep k _ _))
      (charge_upper S δ hdis _ _ _ _ (fun k => hsep k _ _))
  have ht := sum_le_sum (s := univ) fun i _ => hv i
  simp only [sum_add_distrib, sum_next hn] at ht
  have he : ∑ i, base i = ∑ i, (a i + b i) := Equiv.sum_comp σ (fun i => a i + b i)
  rw [he] at ht
  change _ ≤ ∑ i, edge i
  linarith only [ht, hc]

/-- **Isolated triples.** For each of a disjoint family of triples in a sample of at
least four points, every external distance is at least `R k`, while each second-neighbor
bound on the triple is at most `r k`. The improvement over the two-neighbor bound is
at least the sum of the positive parts of `R k - r k`. Derived here; this is a finite
sample estimate, not an assertion about the frequency of isolated triples. -/
public theorem isolatedTripleTour_lower [Fintype ι] (hn : 4 ≤ n) (x : Fin n → PlanarPoint)
    (a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i)
    (ha : ∀ i j, j ≠ i → a i ≤ dist (x i) (x j))
    (hp : ∀ i j k, j ≠ i → k ≠ i → j ≠ k →
      a i + b i ≤ dist (x i) (x j) + dist (x i) (x k))
    (S : ι → Finset (Fin n)) (hdis : Pairwise (Function.onFun Disjoint S))
    (hcard : ∀ k, (S k).card = 3) (r R : ι → ℝ) (hr : ∀ k i, i ∈ S k → b i ≤ r k)
    (hR : ∀ k i j, i ∈ S k → j ∉ S k → R k ≤ dist (x i) (x j)) :
    (∑ i, (a i + b i)) / 2 + ∑ k, max (R k - r k) 0 ≤ shortestTourLength x := by
  classical
  let T (k : ι) := R k - r k
  let K := {k // 0 < T k}
  have he : ∑ k : K, T k.val = ∑ k, max (R k - r k) 0 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun k => 0 < T k) (fun k => max (R k - r k) 0)]
    have hz : ∑ k : {k // ¬ 0 < T k}, max (R k.val - r k.val) 0 = 0 :=
      sum_eq_zero fun k _ => max_eq_right (le_of_not_gt k.property)
    rw [hz, add_zero]
    exact sum_congr rfl fun k _ => (max_eq_left k.property.le).symm
  rw [← he]
  refine shortestTourLength_lower_of_clusters (by omega) x a b hab ha hp (fun k : K => S k.val)
    (fun k => T k.val) (fun k => k.property.le) (fun _ _ h => hdis (mt Subtype.ext h)) ?_ ?_ ?_
  · intro k; exact card_pos.mp (by rw [hcard]; decide)
  · intro k
    by_contra! hevery
    have hu := eq_univ_of_forall hevery
    have hc := hcard k.val
    rw [hu, card_univ, Fintype.card_fin] at hc
    omega
  · intro k i j hi hj
    exact (add_le_add_left (hr k.val i hi) _).trans (by
      dsimp [T]
      linarith only [hR k.val i j hi hj])

end MathlibExt.Probability.BeardwoodHaltonHammersleyConstantWanted
