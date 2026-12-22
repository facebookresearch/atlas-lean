/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound
public import MathlibExt.Analysis.Fourier.BooleanCube
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree parities in independent-edge graphs

Let $O$ consist of the odd-degree vertices of $G(n,p)$. Its size is even by
handshaking. A Walsh character on the cut set $S$ acquires one minus sign for
each sampled crossing edge: edges internal to $S$ count twice and cancel.
Consequently the character has mean $(1-2p)^{|S|(n-|S|)}$. Fourier inversion
gives each pattern probability, and Plancherel gives the chi-squared distance
to the uniform law on the even patterns. At $p=1/2$ only the constant and the
full-set characters survive.

If $4np/\log n$ tends to a constant strictly above one, the total variation
distance to the uniform even law tends to zero. Near the two ends of the cut
spectrum we bound the sum by geometric series. For cuts with both sides of
linear size, their quadratic number of crossing edges absorbs the number of
such cuts. Below the threshold the sum of the vertex signs separates the laws:
its mean shift dominates its fluctuations. The fair comparison is not the
uniform law on *all* patterns; no profile at the critical constant is asserted.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*,
[§1.1, p. 10](https://www.math.cmu.edu/~af1p/Book.pdf#page=20), for the
independent-edge model only. The parity spectrum, chi-squared sum and cutoff
are derived here.
-/

noncomputable section
open Finset Filter Topology SimpleGraph MeasureTheory ProbabilityTheory unitInterval BooleanCube
open MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Probability.Combinatorics.RandomSubset
namespace MathlibExt.Combinatorics.RandomGraphDegreeParity
variable {n : ℕ}

private abbrev R (n : ℕ) := Finset (Fin n)

private abbrev Ω (n : ℕ) := Pair n → Bool

private abbrev μ (n : ℕ) (p : I) := randomSubsetLaw (fun _ : Pair n ↦ p)

private def edge (a b : Fin n) (h : a ≠ b) : Pair n := ⟨{a, b}, card_pair h⟩

private def incident (w : Ω n) (x : Fin n) := univ.filter (fun e : Pair n ↦ x ∈ e.val ∧ w e = true)

/-- **Vertices of odd degree.** Count the sampled edges incident to each vertex.

Source: derived here for Frieze–Karoński's independent-edge model,
[§1.1, p. 10](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
@[expose] public def oddSet (w : Pair n → Bool) : Finset (Fin n) :=
  univ.filter fun x ↦ Odd ((univ.filter (fun e : Pair n ↦ x ∈ e.val ∧ w e = true)).card)

private lemma pair_ext {a b c d : Fin n} (h : ({a, b} : Finset _) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have same (v : Fin n) : (v = a ∨ v = b) ↔ (v = c ∨ v = d) := by
    simpa only [mem_insert, mem_singleton] using
      (show v ∈ ({a, b} : Finset _) ↔ v ∈ ({c, d} : Finset _) by rw [h])
  have A := same a; have B := same b; have C := same c; have D := same d
  grind

private lemma inc_degree (w : Ω n) (x : Fin n) [DecidableRel (pairGraph w).Adj] :
    (incident w x).card = (pairGraph w).degree x := by
  rw [← card_neighborFinset_eq_degree]
  symm
  let G := pairGraph w
  let f (y : Fin n) (hy : y ∈ G.neighborFinset x) := edge x y ((G.mem_neighborFinset x _).mp hy).ne
  apply card_bij f
  · intro y hy
    obtain ⟨ne, bit⟩ := (G.mem_neighborFinset x _).mp hy
    exact mem_filter.mpr ⟨mem_univ _, by simp [f, edge], bit⟩
  · intro y hy z hz eq
    have e := pair_ext (congrArg Subtype.val eq)
    rcases e with h | h
    · exact h.2
    · exact h.2.trans h.1
  · intro e he
    obtain ⟨_, hx, bit⟩ := mem_filter.mp he
    obtain ⟨a, b, ne, eq⟩ := card_eq_two.mp e.2
    rw [eq, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · have key : edge x b ne = e := Subtype.ext eq.symm
      have adj : G.Adj x b := ⟨ne, by change w (edge x b ne) = true; rw [key]; exact bit⟩
      exact ⟨b, (G.mem_neighborFinset x _).mpr adj, key⟩
    · have key : edge x a ne.symm = e := Subtype.ext (by rw [eq]; exact pair_comm ..)
      have adj : G.Adj x a := ⟨ne.symm, by change w (edge x a ne.symm) = true; rw [key]; exact bit⟩
      exact ⟨a, (G.mem_neighborFinset x _).mpr adj, key⟩

/-- **The sampled graph's parity vector.** Membership is odd graph degree, and
the number of such vertices is always even.

Source: handshaking applied to the model of Frieze–Karoński,
[§1.1, p. 10](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
public theorem oddSet_spec (w : Pair n → Bool) [DecidableRel (pairGraph w).Adj] :
    oddSet w = univ.filter (fun x ↦ Odd ((pairGraph w).degree x)) ∧ Even (oddSet w).card := by
  have eq : oddSet w = univ.filter (fun x ↦ Odd ((pairGraph w).degree x)) := by
    ext x
    change x ∈ univ.filter (fun v ↦ Odd (incident w v).card) ↔ _
    simp [inc_degree]
  exact ⟨eq, eq ▸ (pairGraph w).even_card_odd_degree_vertices⟩

private def cut (S : R n) := univ.filter (fun e : Pair n ↦ (S ∩ e.val).card = 1)

private lemma split_pair (S : R n) {a b : Fin n} (ne : a ≠ b) :
    (S ∩ {a, b}).card = 1 ↔ (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S) := by
  rw [inter_comm, ← filter_mem_eq_inter]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp [Finset.filter_insert, Finset.filter_singleton, ha, hb, ne]

private lemma cut_card (S : R n) : (cut S).card = S.card * (n - S.card) := by
  have h (x : Fin n × Fin n) (hx : x ∈ S ×ˢ Sᶜ) : x.1 ≠ x.2 := by
    obtain ⟨a, b⟩ := mem_product.mp hx
    exact fun e ↦ (mem_compl.mp b) (e ▸ a)
  let f (x : Fin n × Fin n) (hx : x ∈ S ×ˢ Sᶜ) := edge _ _ (h x hx)
  have eq : (S ×ˢ Sᶜ).card = (cut S).card := by
    apply card_bij f
    · intro x hx
      obtain ⟨a, b⟩ := mem_product.mp hx
      exact mem_filter.mpr ⟨mem_univ _, (split_pair S (h x hx)).mpr (Or.inl ⟨a, mem_compl.mp b⟩)⟩
    · intro x hx y hy eq
      have e := pair_ext (congrArg Subtype.val eq)
      rcases e with e | e
      · exact Prod.ext e.1 e.2
      · exact ((mem_compl.mp (mem_product.mp hy).2) (e.1 ▸ (mem_product.mp hx).1)).elim
    · intro e he
      obtain ⟨a, b, ne, eq⟩ := card_eq_two.mp e.2
      have sp := (mem_filter.mp he).2
      rw [eq, split_pair _ ne] at sp
      rcases sp with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact ⟨(a, b), mem_product.mpr ⟨ha, mem_compl.mpr hb⟩, Subtype.ext eq.symm⟩
      · exact ⟨(b, a), mem_product.mpr ⟨hb, mem_compl.mpr ha⟩,
            Subtype.ext (by rw [eq]; exact pair_comm ..)⟩
  simpa [card_product, card_compl] using eq.symm

private def bit (b : Bool) : ℝ := if b then -1 else 1

-- Exchange the vertex product and the edge product. Column multiplicities are 0, 1 or 2.
private lemma char_edges (S : R n) (w : Ω n) : fourierChar S (oddSet w) = ∏ e :
    Pair n, if e ∈ cut S then bit (w e) else 1 := by
  let f (v : Fin n) (e : Pair n) := if v ∈ e.val ∧ w e = true then (-1 : ℝ) else 1
  have vert (v : Fin n) : (if v ∈ oddSet w then (-1 : ℝ) else 1) = ∏ e, f v e := by
    rw [show (∏ e, f v e) = (-1 : ℝ) ^ (incident w v).card by unfold f incident; rw [← prod_const,
      prod_filter]]
    change (if v ∈ univ.filter (fun v ↦ Odd (incident w v).card) then _ else _) = _
    simp only [mem_filter, mem_univ, true_and]
    split_ifs with h
    · exact h.neg_one_pow.symm
    · exact (Nat.not_odd_iff_even.mp h).neg_one_pow.symm
  have col (e : Pair n) : (∏ v ∈ S, f v e) = if e ∈ cut S then bit (w e) else 1 := by
    cases hv : w e with
    | false =>
      simp [f, hv, bit]
    | true =>
      simp only [f, hv, and_true]
      rw [prod_ite_mem, prod_const]
      have le := (card_le_card (inter_subset_right : S ∩ e.val ⊆ e.val)).trans e.2.le
      have cases : (S ∩ e.val).card = 0 ∨ (S ∩ e.val).card = 1 ∨ (S ∩ e.val).card = 2 := by
        omega
      rcases cases with h | h | h <;> simp [cut, h, bit]
  calc
    fourierChar S (oddSet w) = ∏ v ∈ S, if v ∈ oddSet w then (-1 : ℝ) else 1 := by
      rw [prod_ite_mem, prod_const]
      rfl
    _ = ∏ e : Pair n, ∏ v ∈ S, f v e := by
      simp_rw [vert]
      exact Finset.prod_comm
    _ = _ := prod_congr rfl (fun e _ ↦ col e)

/-- **Cut spectrum of the odd-degree set.** For $G(n,p)$ let $O$ be its odd-degree
vertices and $S$ a fixed set of $k$ vertices. The mean of $(-1)^{|S\cap O|}$ is
$(1-2p)^{k(n-k)}$: only the $k(n-k)$ potential crossing edges contribute. A sampled
edge with both endpoints in $S$ contributes two signs that cancel.

Source: derived here using the Boolean-cube character and the independent-edge model
of Frieze–Karoński, [§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
public theorem cut_spectrum (p : I) (S : Finset (Fin n)) :
    (∫ w, fourierChar S (oddSet w) ∂randomSubsetLaw (fun _ : Pair n ↦ p)) =
      (1 - 2 * (p : ℝ)) ^ (S.card * (n - S.card)) := by
  simp_rw [char_edges]
  unfold randomSubsetLaw
  rw [integral_fintype_prod_eq_prod (fun e b ↦ if e ∈ cut S then bit b else 1)]
  simp_rw [integral_bernoulliMeasure]
  have h (e : Pair n) : (p : ℝ) • (if e ∈ cut S then bit true else 1) +
      (1 - (p : ℝ)) • (if e ∈ cut S then bit false else 1) =
      if e ∈ cut S then 1 - 2 * (p : ℝ) else 1 := by
    split_ifs <;> simp [bit]
    ring
  simp_rw [h]
  rw [prod_ite_mem, univ_inter, prod_const, cut_card]

/-- **Probability of a parity pattern.** The event specifies the entire odd-degree
set, not merely its size.

Source: derived here for Frieze–Karoński,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
@[expose] public def mass (p : I) (T : Finset (Fin n)) :=
  (randomSubsetLaw (fun _ : Pair n ↦ p)).real {w | oddSet w = T}

private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

private def rho (p : I) := 1 - 2 * (p : ℝ)

private def coeff (n : ℕ) (p : I) (k : ℕ) := rho p ^ (k * (n - k))

private lemma moment (p : I) (f : R n → ℝ) : (∑ T, mass p T * f T)=∫ w, f (oddSet w) ∂μ n p := by
  classical
  let mark (T : R n) := ({w : Ω n | oddSet w = T} : Set _).indicator (1 : Ω n → ℝ)
  have eq (w : Ω n) : (∑ T, mark T w * f T) = f (oddSet w) := by
    simp [mark, Set.indicator_apply, ite_mul]
  have it (T : R n) : (∫ w, mark T w * f T ∂μ n p) = mass p T * f T := by
    rw [integral_mul_const]
    dsimp only [mark]
    rw [integral_indicator_one (Set.toFinite _).measurableSet]
    rfl
  simp_rw [← eq]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  simp_rw [it]

private lemma mass_sum (n : ℕ) (p : I) : (∑ T : R n, mass p T) = 1 := by
  simpa using moment (n := n) p (fun _ ↦ 1)

private lemma mass_nn (p : I) (T : R n) : 0 ≤ mass p T := measureReal_nonneg

private lemma odds_zero (p : I) {T : R n} (h : ¬ Even T.card) : mass p T = 0 := by
  classical
  have eq : {w : Ω n | oddSet w = T} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w e
    change oddSet w = T at e
    exact h (e ▸ (oddSet_spec w).2)
  simp [mass, eq]

private lemma ft (p : I) (S : R n) : fourierCoeff univ (mass p) S = coeff n p S.card / 2 ^ n := by
  rw [fourierCoeff, powerset_univ, card_univ, Fintype.card_fin, moment, cut_spectrum]
  rfl

/-- **Probability of every parity pattern by cut inversion.** In $G(n,p)$ the probability
that the odd-degree set equals a specified $T$ is $2^{-n}$ times the sum over all
vertex sets $S$ of $(1-2p)^{|S|(n-|S|)}(-1)^{|S\cap T|}$. This gives the mass of a
single labelled pattern, not the probability of its size.

Source: derived here by applying Boolean-cube Fourier inversion to the model in
Frieze–Karoński, [§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
public theorem parity_law (p : I) (T : Finset (Fin n)) :
    mass p T = (∑ S : Finset (Fin n),
      (1 - 2 * (p : ℝ)) ^ (S.card * (n - S.card)) * fourierChar S T) / 2 ^ n := by
  have h := fourier_inversion univ (mass p) T (mem_powerset.mpr (subset_univ _))
  rw [powerset_univ] at h
  simp_rw [ft] at h
  rw [h, sum_div]
  apply sum_congr rfl
  intro S _
  unfold coeff rho
  ring

private lemma half_coeff (k : ℕ) (hk : k ≤ n) :
    coeff n half k = if k = 0 ∨ k = n then 1 else 0 := by
  have z : rho half = 0 := by
    norm_num [rho, half]
  unfold coeff
  rw [z]
  split_ifs with h
  · rcases h with rfl | rfl <;> simp
  · exact zero_pow (Nat.mul_ne_zero (fun e ↦ h (Or.inl e)) (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hk
        (fun e ↦ h (Or.inr e)))))

private lemma leN (S : R n) : S.card ≤ n := by
  simpa using card_le_card (subset_univ S)

private lemma whole (S : R n) : S.card = n ↔ S = univ := by
  simpa only [Fintype.card_fin] using (card_eq_iff_eq_univ (s := S))

/-- **At edge probability one half the odd-degree set is uniform on even patterns.**
For $n\ge1$, each even pattern has mass $2^{1-n}$ and each odd one has mass zero. When
$n=1$ the only vertex always has even degree. For $n\ge2$ the individual parities
are fair but not jointly independent: their sum is even.

Source: derived here from the two surviving characters, using Frieze–Karoński
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20) for the graph model. -/
public theorem fair_parity (hn : 0 < n) (p : I) (hp : (p : ℝ) = 1 / 2) (T : Finset (Fin n)) :
    mass p T = if Even T.card then 2 / (2 : ℝ) ^ n else 0 := by
  have ep : p = half := Subtype.ext hp
  subst p
  have eq (S : R n) : coeff n half S.card * fourierChar S T = (if S = ∅ then 1 else 0) + (if S =
      univ then (-1 : ℝ) ^ T.card else 0) := by
    simp only [half_coeff _ (leN S), card_eq_zero, whole]
    have ne : (∅ : R n) ≠ univ := by
      intro h
      have c := congrArg Finset.card h
      simp at c
      omega
    by_cases a : S = ∅ <;> by_cases b : S = univ <;> simp_all [fourierChar]
  rw [parity_law]
  change (∑ S : R n, coeff n half S.card * fourierChar S T) / _ = _
  simp_rw [eq]
  rw [sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, ite_true]
  split_ifs with h
  · rw [h.neg_one_pow]
    ring
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]
    ring

/-- **Total variation from uniform even parities.** Half the sum of the absolute
differences of pattern masses, including the impossible odd patterns with zero mass.

Source: derived here comparing the independent-edge model of Frieze–Karoński,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20), with its fair case. -/
@[expose] public def variation (n : ℕ) (p : I) :=
  (∑ T : Finset (Fin n), |mass p T - mass (⟨1 / 2, by norm_num, by norm_num⟩ : I) T|) / 2

/-- **Pearson chi-squared distance from the uniform even law.** The zero masses
off the support contribute zero, using real division by zero in those terms.

Source: derived here for Frieze–Karoński,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
@[expose] public def chiSquared (n : ℕ) (p : I) :=
  ∑ T : Finset (Fin n),
    let u := mass (⟨1 / 2, by norm_num, by norm_num⟩ : I) T
    (mass p T - u) ^ 2 / u

private def delta (p : I) (T : R n) := mass p T - mass half T

private lemma chi_norm (hn : 0 < n) (p : I) :
    chiSquared n p = ((2 : ℝ) ^ n / 2) * ∑ T : R n, (delta p T) ^ 2 := by
  unfold chiSquared
  rw [mul_sum]
  apply sum_congr rfl
  intro T _
  change (delta p T) ^ 2 / mass half T = _
  rw [fair_parity hn half rfl]
  split_ifs with h
  · field_simp
  · simp [delta, odds_zero _ h]

private lemma parseval (hn : 0 < n) (p : I) :
    2 * chiSquared n p = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (if k = 0 ∨ k =
    n then 0 else (coeff n p k) ^ 2) := by
  let z : ℝ := 2 ^ n
  have zp : z ≠ 0 := by
    dsimp [z]
    positivity
  have cs := chi_norm hn p
  have fd (S : R n) : fourierCoeff univ (delta p) S = (coeff n p S.card - coeff n half S.card) /
      z := by
    have e : fourierCoeff univ (delta p) S = fourierCoeff univ (mass p) S - fourierCoeff univ
        (mass half) S := by
      simp [fourierCoeff, delta, sub_mul, sum_sub_distrib, sub_div]
    rw [e, ft, ft, sub_div]
  have sq (S : R n) : (coeff n p S.card - coeff n half S.card) ^ 2 = (if S.card = 0 ∨ S.card =
      n then 0 else (coeff n p S.card) ^ 2) := by
    rw [half_coeff _ (leN S)]
    split_ifs with h
    · rcases h with e | e <;> simp [e, coeff]
    · simp
  have a := fourier_plancherel (univ : R n) (delta p)
  rw [powerset_univ, card_univ, Fintype.card_fin] at a
  simp_rw [fd, div_pow, ← sum_div, sq] at a
  change (∑ T : R n, (delta p T) ^ 2) / z = _ at a
  have group := sum_powerset_apply_card (x := (univ : R n)) (fun k ↦ if k = 0 ∨ k =
      n then 0 else (coeff n p k) ^ 2)
  rw [powerset_univ, card_univ, Fintype.card_fin] at group
  simp only [nsmul_eq_mul] at group
  rw [cs, ← group]
  change 2 * (z / 2 * _) = _
  field_simp at a
  linear_combination a

/-- **Exact chi-squared divergence from uniform even parities.** For $n\ge1$, sum
$\binom nk(1-2p)^{2k(n-k)}$ over $1\le k<n$ and divide by two. The constant and
full-set characters cancel when comparing the two laws. The division by two accounts
for complementary cuts.

Source: derived here by Plancherel for the model of Frieze–Karoński,
[§1.1, p. 10](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
public theorem chiSquared_eq (hn : 0 < n) (p : I) :
    chiSquared n p = (∑ k ∈ Ioo 0 n,
      (n.choose k : ℝ) * (1 - 2 * (p : ℝ)) ^ (2 * (k * (n - k)))) / 2 := by
  have h := parseval hn p
  unfold coeff rho at h
  simp_rw [← pow_mul, mul_comm _ 2] at h
  have interior : Ioo 0 n = (range (n + 1)).filter (fun k ↦ 0 < k ∧ k < n) := by
    ext k; simp only [mem_Ioo, mem_filter, mem_range]; omega
  rw [interior, sum_filter]
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  rw [mul_comm, h]
  apply sum_congr rfl
  intro k hk
  have le : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  by_cases h : 0 < k ∧ k < n
  · simp [h, show ¬ (k = 0 ∨ k = n) by omega]
  · simp [h, show k = 0 ∨ k = n by omega]

private def E (p : I) (F : R n → ℝ) := ∑ T, mass p T * F T

private lemma Echi (p : I) (S : R n) : E p (fourierChar S) = coeff n p S.card :=
  (moment p _).trans (cut_spectrum p S)

private lemma Esum {α : Type*} (p : I) (s : Finset α) (f : α → R n → ℝ) :
    E p (fun T ↦ ∑ a ∈ s, f a T) = ∑ a ∈ s, E p (f a) := by
  unfold E
  simp_rw [mul_sum]
  exact Finset.sum_comm

private lemma Econst (p : I) (a : ℝ) : E (n := n) p (fun _ ↦ a) = a := by
  unfold E
  rw [← sum_mul, mass_sum, one_mul]

/-- **Degree sign statistic.** Give every even-degree vertex sign $+1$ and every
odd-degree vertex sign $-1$, and sum these signs.

Source: derived here as a test of degree-parity mixing in Frieze–Karoński's
[§1.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
@[expose] public def signSum (T : Finset (Fin n)) : ℝ := ∑ v : Fin n, fourierChar {v} T

private lemma single (T : R n) (v : Fin n) : fourierChar {v} T = if v ∈ T then -1 else 1 := by
  rw [fourierChar, ← filter_mem_eq_inter]
  by_cases h : v ∈ T <;> simp [filter_singleton, h]

private lemma signs (T : R n) (u v : Fin n) :
    fourierChar {u} T * fourierChar {v} T = if v = u then 1 else fourierChar {u, v} T := by
  rw [single, single]
  by_cases e : v = u
  · subst v
    simp only [ite_true]
    split_ifs <;> norm_num
  · simp only [e, ite_false, fourierChar, ← filter_mem_eq_inter]
    by_cases a : u ∈ T <;> by_cases b :
        v ∈ T <;> simp [filter_insert, filter_singleton, a, b, Ne.symm e]

private lemma mean1 (n : ℕ) (p : I) : E (n := n) p signSum = n * rho p ^ (n - 1) := by
  unfold signSum
  rw [Esum]
  simp [Echi, coeff]

private lemma mean2 (n : ℕ) (p : I) :
    E (n := n) p (fun T ↦ signSum T ^ 2) = n + n * (n - 1 : ℝ) * rho p ^ (2 * (n - 2)) := by
  let g (a b : Fin n) (T : R n) := fourierChar {a} T * fourierChar {b} T
  have eq (T : R n) : signSum T ^ 2 = ∑ a, ∑ b, g a b T := by
    simp only [signSum, g, pow_two, sum_mul, mul_sum]
    exact Finset.sum_comm
  have z (a b : Fin n) : E p (g a b) = if b = a then 1 else rho p ^ (2 * (n - 2)) := by
    unfold g
    simp_rw [signs]
    by_cases e : b = a
    · simp [e, Econst]
    · simp [e, Echi, coeff, card_pair (Ne.symm e)]
  have row (a : Fin n) : (∑ b, E p (g a b)) = 1 + (n - 1 : ℝ) * rho p ^ (2 * (n - 2)) := by
    have hn : 1 ≤ n := by
      have := a.isLt
      omega
    rw [← sum_erase_add _ _ (mem_univ a)]
    simp_rw [z]
    rw [sum_congr rfl (g := fun _ ↦ rho p ^ (2 * (n - 2))) (fun b hb ↦
      ite_eq_right (mem_erase.mp hb).1)]
    simp [Nat.cast_sub hn]
    ring
  simp_rw [eq]
  rw [Esum]
  simp_rw [Esum]
  rw [sum_congr rfl (fun a _ ↦ row a)]
  simp
  ring

/-- **First two moments of the degree sign statistic.** Pair terms in the second
moment have the bias of a two-vertex cut, not the square of a one-vertex bias.

Source: derived here using the cut spectrum of the independent-edge model in
Frieze–Karoński, [§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
public theorem sign_moments (n : ℕ) (p : I) :
    (∫ w, signSum (oddSet w) ∂randomSubsetLaw (fun _ : Pair n ↦ p)) =
        n * (1 - 2 * (p : ℝ)) ^ (n - 1) ∧
    (∫ w, signSum (oddSet w) ^ 2 ∂randomSubsetLaw (fun _ : Pair n ↦ p)) =
        n + n * (n - 1 : ℝ) * (1 - 2 * (p : ℝ)) ^ (2 * (n - 2)) :=
  ⟨(moment p _).symm.trans (mean1 n p), (moment p (fun T ↦ signSum T ^ 2)).symm.trans (mean2 n p)⟩

private lemma var_bound (n : ℕ) (p : I) : 0 ≤ variation n p ∧ variation n p ≤ 1 := by
  change 0 ≤ (∑ T : R n, |mass p T - mass half T|) / 2 ∧ _
  constructor
  · positivity
  · change (∑ T : R n, |mass p T - mass half T|) / 2 ≤ 1
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ ∑ T : R n, (mass p T + mass half T) :=
        sum_le_sum (fun T _ ↦ by
          simpa only [abs_of_nonneg (mass_nn _ _)] using abs_sub (mass p T) (mass half T))
      _ = _ := by
        rw [sum_add_distrib, mass_sum, mass_sum]
        norm_num

private lemma upper (hn : 0 < n) (p : I) : (variation n p) ^ 2 ≤ chiSquared n p / 2 := by
  have c := sum_mul_sq_le_sq_mul_sq (univ : Finset (R n)) (fun _ ↦ (1 : ℝ)) (fun T ↦ |delta p T|)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_finset,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, sq_abs] at c
  rw [chi_norm hn p]
  change ((∑ T : R n, |delta p T|) / 2) ^ 2 ≤ _
  nlinarith only [c]

-- A sign sum at most half its shifted mean pays a squared deviation under the
-- biased law. Above this separator it pays a squared deviation under the fair law.
private lemma lower (hn : 3 ≤ n) (p : I) (hr : 0 < rho p) :
    1 - variation n p ≤ 8 / ((n : ℝ) * rho p ^ (2 * (n - 1))) + 4 * (1 / (rho p) ^ 2 - 1) := by
  let M : ℝ := n * rho p ^ (n - 1)
  have pos : 0 < M := mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos hr _)
  have hm : E (n := n) p signSum = M := mean1 n p
  have centered : E p (fun T : R n ↦ (signSum T - M) ^ 2) = E p (fun T : R n ↦
      signSum T ^ 2) - M ^ 2 := by
    have a (T : R n) : mass p T * (signSum T - M) ^ 2 = mass p T * signSum T ^ 2 - 2 * M *
        (mass p T * signSum T) + mass p T * M ^ 2 := by
      ring
    unfold E
    simp_rw [a]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, mass_sum]
    change _ - 2 * M * E p signSum + 1 * M ^ 2 = _
    rw [hm]
    ring
  have fair : E (n := n) half (fun T ↦ signSum T ^ 2) = n := by
    rw [mean2]
    have z : rho half = 0 := by
      norm_num [rho, half]
    rw [z, zero_pow (by omega : 2 * (n - 2) ≠ 0)]
    ring
  have tiny (T : R n) : M ^ 2 * min (mass p T) (mass half T) ≤ 4 * (mass p T * (signSum T - M) ^ 2 +
      mass half T * signSum T ^ 2) := by
    have a := mass_nn p T
    have b := mass_nn half T
    by_cases h : signSum T ≤ M / 2
    · calc
        _ ≤ M ^ 2 * mass p T := mul_le_mul_of_nonneg_left (min_le_left ..) (sq_nonneg _)
        _ ≤ _ := by
          have d : M ^ 2 ≤ 4 * (signSum T - M) ^ 2 := by
            nlinarith [sq_nonneg (M - 2 * signSum T), mul_nonneg pos.le (sub_nonneg.mpr (show 2 *
                signSum T ≤ M by linarith))]
          nlinarith only [mul_le_mul_of_nonneg_right d a, mul_nonneg b (sq_nonneg (signSum T))]
    · calc
        _ ≤ M ^ 2 * mass half T := mul_le_mul_of_nonneg_left (min_le_right ..) (sq_nonneg _)
        _ ≤ _ := by
          have d : M ^ 2 ≤ 4 * signSum T ^ 2 := by
            nlinarith [sq_nonneg (2 * signSum T - M), mul_nonneg pos.le (sub_nonneg.mpr (show M ≤
                2 * signSum T by linarith))]
          nlinarith only [mul_le_mul_of_nonneg_right d b, mul_nonneg a (sq_nonneg (signSum T - M))]
  have total := sum_le_sum (s := univ) (fun T _ ↦ tiny T)
  rw [← mul_sum, ← mul_sum, sum_add_distrib] at total
  change M ^ 2 * (∑ T : R n, min (mass p T) (mass half T)) ≤ 4 * (E p (fun T : R n ↦
      (signSum T - M) ^ 2) + E half (fun T : R n ↦ signSum T ^ 2)) at total
  have mins : (∑ T : R n, min (mass p T) (mass half T)) = 1 - variation n p := by
    have e (T : R n) : min (mass p T) (mass half T) = (mass p T +
        mass half T-|mass p T - mass half T|) / 2 := by
      rcases le_total (mass p T) (mass half T) with h | h <;> simp [h, abs_of_nonpos, abs_of_nonneg,
          sub_nonneg]
      ring
    simp_rw [e]
    rw [← sum_div, sum_sub_distrib, sum_add_distrib, mass_sum, mass_sum]
    change (1 + 1 - (∑ T : R n, |mass p T - mass half T|)) / 2 = 1 - (∑ T : R n,
        |mass p T - mass half T|) / 2
    ring
  rw [mins, centered, fair, mean2] at total
  have exp : rho p ^ (2 * (n - 1)) = rho p ^ (2 * (n - 2)) * rho p ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  have n0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have mm : M ^ 2 = (n : ℝ) ^ 2 * rho p ^ (2 * (n - 1)) := by
    dsimp [M]
    rw [mul_pow, ← pow_mul, mul_comm (n - 1) 2]
  calc
    _ ≤ 4 * (n + n * (n - 1 : ℝ) * rho p ^ (2 * (n - 2)) - M ^ 2 + n) / M ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos pos)).mpr (by linarith only [total])
    _ ≤ _ := by
      rw [mm, exp]
      have np := pow_pos hr (2 * (n - 2))
      field_simp
      nlinarith [mul_pos n0 np]

private lemma harmonic_tail (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (∑ k ∈ range (n + 1), if k = 0 then (0 : ℝ) else r ^ k) ≤ r / (1 - r) := by
  rw [sum_range_succ']
  simp only [Nat.succ_ne_zero, ite_false, ite_true, add_zero]
  simp_rw [pow_succ]
  rw [← sum_mul]
  apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
  have geom := geom_sum_mul_neg r n
  calc
    _ = r * ((∑ i ∈ range n, r ^ i) * (1 - r)) := by
      ring
    _ ≤ r := by
      rw [geom]
      nlinarith [mul_nonneg hr (pow_nonneg hr n)]

private lemma damping (p : I) (hr : 0 ≤ rho p) (k l : ℕ) :
    rho p ^ (2 * (k * l)) ≤ Real.exp (-4 * (p : ℝ) * k * l) := by
  have a : rho p ≤ Real.exp (-2 * (p : ℝ)) := by
    simpa [rho, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-2 * (p : ℝ))
  apply (pow_le_pow_left₀ hr a _).trans_eq
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma near_bound (p : I) (hr : 0 ≤ rho p) (k l n : ℕ) (d r : ℝ) (ld : (1 - d) * n ≤
    l) (h : (n : ℝ) * Real.exp (-4 * (p : ℝ) * (1 - d) * n) ≤ r) :
    (n.choose k : ℝ) * rho p ^ (2 * (k * l)) ≤ r ^ k := by
  have c : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast Nat.choose_le_pow n k
  have pn := p.2.1
  have exp : Real.exp (-4 * (p : ℝ) * k * l) ≤ Real.exp (-4 * (p : ℝ) * (1 - d) * n) ^ k := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have m := mul_le_mul_of_nonneg_left ld (show 0 ≤ 4 * (p : ℝ) * k by positivity)
    linarith only [m]
  calc
    _ ≤ (n : ℝ) ^ k * Real.exp (-4 * (p : ℝ) * (1 - d) * n) ^ k :=
        mul_le_mul c ((damping _ hr k l).trans exp) (pow_nonneg hr _) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h _

-- Sum the two small-cut tails and the central binomial mass separately.
private lemma split_bound (n : ℕ) (hn : 0 < n) (p : I) (hr : 0 ≤ rho p) (d r : ℝ) (dp : 0 ≤
    d) (r0 : 0 ≤ r) (r1 : r < 1) (small :
    (n : ℝ) * Real.exp (-4 * (p : ℝ) * (1 - d) * n) ≤ r) (large :
    Real.log 4 ≤ 4 * (p : ℝ) * n * d ^ 2) :
    2 * chiSquared n p ≤ 2 * (r / (1 - r)) + (1 / 2 : ℝ) ^ n := by
  have pn := p.2.1
  let A (k : ℕ) := if k = 0 then (0 : ℝ) else r ^ k
  have ap (k) : 0 ≤ A k := by
    dsimp [A]
    split_ifs <;> positivity
  have term (k : ℕ) (hk : k ∈ range (n + 1)) :
      (n.choose k : ℝ) * (if k = 0 ∨ k = n then 0 else (coeff n p k) ^ 2) ≤ A k + A (n - k) +
      (n.choose k : ℝ) * (1 / 4 : ℝ) ^ n := by
    have kn : k ≤ n := by
      have := mem_range.mp hk
      omega
    let l := n - k
    have kl : k + l = n := Nat.add_sub_of_le kn
    have klR : (k : ℝ) + l = n := by
      exact_mod_cast kl
    have tail : 0 ≤ (n.choose k : ℝ) * (1 / 4 : ℝ) ^ n := by
      positivity
    split_ifs with e
    · simp only [mul_zero]
      linarith only [ap k, ap (n - k), tail]
    · have k0 : k ≠ 0 := fun h ↦ e (Or.inl h)
      have l0 : l ≠ 0 := fun h ↦ e (Or.inr (by omega))
      have a : A k = r ^ k := ite_eq_right k0
      have b : A (n - k) = r ^ l := ite_eq_right l0
      have eq : (coeff n p k) ^ 2 = rho p ^ (2 * (k * l)) := by
        rw [coeff, ← pow_mul, mul_comm _ 2]
      rw [eq]
      by_cases sk : (k : ℝ) ≤ d * n
      · have u := near_bound p hr k l n d r (by linarith) small
        linarith only [u, a, ap (n - k), tail]
      · by_cases sl : (l : ℝ) ≤ d * n
        · have u := near_bound p hr l k n d r (by linarith) small
          rw [show n.choose l = n.choose k from Nat.choose_symm kn, mul_comm l k] at u
          linarith only [u, b, ap k, tail]
        · have prod : (d * n) * (d * n) ≤ (k : ℝ) * l :=
              mul_le_mul (le_of_not_ge sk) (le_of_not_ge sl) (by positivity) (by positivity)
          have v : Real.exp (-4 * (p : ℝ) * k * l) ≤ (1 / 4 : ℝ) ^ n := by
            have quarter : (1 / 4 : ℝ) = Real.exp (-Real.log 4) := by
              rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
            rw [quarter, ← Real.exp_nat_mul]
            apply Real.exp_le_exp.mpr
            have e1 := mul_le_mul_of_nonneg_left prod (show 0 ≤ 4 * (p : ℝ) by positivity)
            have e2 := mul_le_mul_of_nonneg_right large (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
            linarith only [e1, e2]
          have u := mul_le_mul_of_nonneg_left ((damping p hr k l).trans v)
              (Nat.cast_nonneg (n.choose k) : (0 : ℝ) ≤ n.choose k)
          linarith only [u, ap k, ap (n - k)]
  have u := sum_le_sum term
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul] at u
  have rev : (∑ k ∈ range (n + 1), A (n - k)) = ∑ k ∈ range (n + 1), A k := by
    simpa using sum_range_reflect A (n + 1)
  have cn : (∑ k ∈ range (n + 1), (n.choose k : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [rev, cn, ← mul_pow, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at u
  rw [parseval hn]
  have bound : (∑ k ∈ range (n + 1), A k) ≤ r / (1 - r) := harmonic_tail r r0 r1 n
  linarith only [u, bound]

-- The asymptotic argument only uses the sparse branch p → 0.
private def ratio (p : ℕ → I) (n : ℕ) : ℝ := 4 * n * (p n : ℝ) / Real.log n

private lemma log_top : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma p_zero {p : ℕ → I} {a : ℝ} (h : Tendsto (ratio p) atTop (𝓝 a)) :
    Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) := by
  have sml : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have z := (h.mul sml).div_const 4
  simp only [mul_zero, zero_div] at z
  apply z.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have pos : (1 : ℝ) < n := by
    exact_mod_cast (show 1 < n by omega)
  unfold ratio
  field_simp [ne_of_gt (Real.log_pos pos), ne_of_gt (zero_lt_one.trans pos)]

private lemma rho_one {p : ℕ → I} {a : ℝ} (h : Tendsto (ratio p) atTop (𝓝 a)) :
    Tendsto (fun n ↦ rho (p n)) atTop (𝓝 1) := by
  simpa [rho] using (tendsto_const_nhds (x := (1 : ℝ))).sub ((p_zero h).const_mul 2)

private lemma exp_small {c : ℝ} (hc : c < 0) :
    Tendsto (fun n : ℕ ↦ Real.exp (c * Real.log n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hc log_top)

/-- **Mixing above the sparse degree-parity threshold.** If $4np_n/\log n$ tends to
a finite real $a>1$, the total variation distance between the odd-degree set in
$G(n,p_n)$ and the uniform even-set law tends to zero. The two small-cut tails are
bounded by geometric sums; exponential decay controls all middle cuts. This is
not a statement for every sequence above threshold, for example $p_n=1$.

Source: derived here for the independent-edge model of Frieze–Karoński,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
public theorem above_cutoff (p : ℕ → I) (a : ℝ) (ha : 1 < a)
    (h : Tendsto (fun n : ℕ ↦ 4 * n * (p n : ℝ) / Real.log n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ variation n (p n)) atTop (𝓝 0) := by
  obtain ⟨B, b1, ba⟩ := exists_between ha
  let d := (B - 1) / (2 * B)
  have bp : 0 < B := by
    linarith
  have dp : 0 < d := div_pos (by linarith) (by positivity)
  have dd : B * (1 - d) = (B + 1) / 2 := by
    dsimp [d]
    field_simp
    ring
  have d1 : 0 < 1 - d := by
    apply pos_of_mul_pos_right (a := B) _ bp.le
    rw [dd]
    positivity
  let r (n : ℕ) := Real.exp ((1 - B * (1 - d)) * Real.log n)
  have rlim : Tendsto r atTop (𝓝 0) := exp_small (by rw [dd]; linarith)
  have gl : Tendsto (fun n : ℕ ↦ B * d ^ 2 * Real.log n) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) log_top
  have bound : ∀ᶠ n in atTop, 2 * chiSquared n (p n) ≤ 2 * (r n / (1 - r n)) + (1 / 2 : ℝ) ^ n := by
    filter_upwards [h.eventually_const_lt ba, (rho_one h).eventually_const_lt zero_lt_one,
        rlim.eventually_lt_const zero_lt_one, gl.eventually_ge_atTop (Real.log 4),
        eventually_ge_atTop 2] with n hb hr r1 lg hn
    have pos : (1 : ℝ) < n := by
      exact_mod_cast (show 1 < n by omega)
    have ratioB := (lt_div_iff₀ (Real.log_pos pos)).mp hb
    apply split_bound n (by omega) (p n) hr.le d (r n) dp.le (Real.exp_pos _).le r1
    · dsimp [r]
      conv_lhs => lhs; rw [← Real.exp_log (zero_lt_one.trans pos)]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have g := mul_le_mul_of_nonneg_right ratioB.le d1.le
      linarith only [g]
    · have g := mul_le_mul_of_nonneg_right ratioB.le (sq_nonneg d)
      linarith only [g, lg]
  have z := ((rlim.div (tendsto_const_nhds.sub rlim)
      (by norm_num : (1 : ℝ) - 0 ≠ 0)).const_mul 2).add (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
  norm_num at z
  have sq : Tendsto (fun n ↦ variation n (p n) ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ ↦ sq_nonneg _)) _ z
    filter_upwards [bound, eventually_ge_atTop 1] with n bd hn
    have u := upper (by omega : 0 < n) (p n)
    nlinarith [sq_nonneg (variation n (p n))]
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (var_bound _ _).1] using
      (Real.continuous_sqrt.tendsto 0).comp sq

-- A lower bound on log(1-2p) keeps the squared mean large relative to n.

private lemma survives {p : ℕ → I} {a : ℝ} (ha : a < 1) (h : Tendsto (ratio p) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * rho (p n) ^ (2 * (n - 1))) atTop atTop := by
  obtain ⟨B, aB, B1⟩ := exists_between ha
  have quot := h.div (rho_one h) (by norm_num : (1 : ℝ) ≠ 0)
  rw [div_one] at quot
  have grow := Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (sub_pos.mpr B1) log_top)
  apply tendsto_atTop_mono' _ _ grow
  filter_upwards [quot.eventually_lt_const aB, (rho_one h).eventually_const_lt zero_lt_one,
      eventually_ge_atTop 2] with n key hr hn
  have pos : (1 : ℝ) < n := by
    exact_mod_cast (show 1 < n by omega)
  let q := rho (p n)
  change 0 < q at hr
  have q1 : q ≤ 1 := by
    dsimp [q, rho]
    linarith [(p n).2.1]
  have z := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at z
  have lq : -2 * (p n : ℝ) ≤ q * Real.log q := by
    have e := mul_le_mul_of_nonneg_right z hr.le
    rw [sub_mul, inv_mul_cancel₀ hr.ne', one_mul] at e
    change _ ≤ (1 - 2 * (p n : ℝ)) * Real.log q
    change - Real.log q * (1 - 2 * (p n : ℝ)) ≤ 1 - (1 - 2 * (p n : ℝ)) at e
    linarith only [e]
  change ratio p n / q < B at key
  have b := (div_lt_iff₀ (Real.log_pos pos)).mp (show B * q > 4 * n * (p n : ℝ) / Real.log n from
      (div_lt_iff₀ hr).mp key)
  have lg : (1 - B) * Real.log n ≤ Real.log n + 2 * (n : ℝ) * Real.log q := by
    apply (le_of_mul_le_mul_right (a := q) _ hr)
    have c := mul_le_mul_of_nonneg_left lq (show 0 ≤ 2 * (n : ℝ) by positivity)
    linarith only [b, c]
  change Real.exp ((1 - B) * Real.log n) ≤ (n : ℝ) * q ^ (2 * (n - 1))
  rw [← Real.exp_log (mul_pos (zero_lt_one.trans pos) (pow_pos hr _)),
    Real.log_mul (zero_lt_one.trans pos).ne' (pow_ne_zero _ hr.ne'), Real.log_pow]
  apply Real.exp_le_exp.mpr
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
  linarith only [lg, Real.log_nonpos hr.le q1]

/-- **Separation below the degree-parity threshold.** If the ratio of $4np$ to
$\log n$ tends to a number below one, total variation tends to one. The sum of
vertex signs has mean well above its fair fluctuation scale. This conclusion is
about the whole odd-degree vector, not the probability of connectivity.

Source: derived here from the first two sign moments in the independent-edge
model of Frieze–Karoński, [§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
public theorem below_cutoff (p : ℕ → I) (a : ℝ) (ha : a < 1)
    (h : Tendsto (fun n : ℕ ↦ 4 * n * (p n : ℝ) / Real.log n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ variation n (p n)) atTop (𝓝 1) := by
  have inv := (survives ha h).inv_tendsto_atTop
  have e := ((tendsto_const_nhds (x := (1 : ℝ))).div ((rho_one h).pow 2)
      (by norm_num : (1 : ℝ) ^ 2 ≠ 0)).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have z := (inv.const_mul 8).add (e.const_mul 4)
  norm_num at z
  have dif : Tendsto (fun n ↦ 1 - variation n (p n)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun n ↦ sub_nonneg.mpr (var_bound n (p n)).2)) _ z
    filter_upwards [eventually_ge_atTop 3, (rho_one h).eventually_const_lt zero_lt_one] with n hn hr
    simpa [div_eq_mul_inv] using lower hn (p n) hr
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub dif

end MathlibExt.Combinatorics.RandomGraphDegreeParity
