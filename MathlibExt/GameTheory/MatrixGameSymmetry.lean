/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumLP
public import Mathlib.Algebra.Order.BigOperators.Expect
public import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-! # Paired action symmetries of matrix games -/

@[expose] public section

open Matrix Convexity Finset
open scoped BigOperators
open MathlibExt.GameTheory.ZeroSumLP MathlibExt.GameTheory.ZeroSumOptimal

namespace MathlibExt.GameTheory.MatrixGameSymmetry

variable {I J G : Type*} [Fintype I] [Fintype J] [Group G] [Fintype G]

omit [Fintype J] in
private theorem pull_row (A : Matrix I J ℝ) (π : Equiv.Perm I) (σ : Equiv.Perm J)
    (h : ∀ i j, A (π i) (σ j) = A i j) (x : I → ℝ) (j : J) :
    ((x ∘ π) ᵥ* A) j = (x ᵥ* A) (σ j) :=
  Fintype.sum_equiv π _ _ fun i => by simp only [Function.comp_apply, h]

/-- **Simultaneous pullback preserves expected matrix payoff.**
Let $A$ be a real matrix on finite row and column sets. Permutations $\pi,\sigma$ of the two
sets preserve the payoff if $A_{\pi(i),\sigma(j)}=A_{ij}$ for each pair. For any independent
mixed row $x$ and column $y$, pull back both weight functions: the new weights at $i,j$ are
$x_{\pi(i)}$ and $y_{\sigma(j)}$. Their expected row payoff is unchanged. This does not say
that relabelling just one player's weights preserves the payoff against a fixed opponent.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.21, pp. 53–54; Appendix D, pp. 350–351. The supplied sketch uses these simultaneous
pullbacks and their bilinear payoff identity. Finite index types replace numbered actions here. -/
theorem payoff_pullback (A : Matrix I J ℝ) (π : Equiv.Perm I) (σ : Equiv.Perm J)
    (h : ∀ i j, A (π i) (σ j) = A i j) (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) :
    (x.weights ∘ π) ⬝ᵥ (A *ᵥ (y.weights ∘ σ)) = x.weights ⬝ᵥ (A *ᵥ y.weights) := by
  rw [dotProduct_mulVec, dotProduct_mulVec]
  exact Fintype.sum_equiv σ _ _ fun j => by rw [pull_row A π σ h]; rfl

/-- **Average of the pullbacks of a mixed strategy.**
A finite group $G$ acts by permutations $R_g$ of a finite action set. Given a probability
vector $x$, assign action $i$ the average of $x_{R_g(i)}$ over all group elements. Repeated
images of $i$ are included with their group multiplicity. The result is a probability vector;
no transitivity or faithful action is required.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.21 and Appendix D, pp. 53–54, 350–351. The sketch averages powers of a single
permutation over a period. The arbitrary finite group version is defined here. -/
noncomputable def orbitAverage (R : G →* Equiv.Perm I) (x : StdSimplex ℝ I) : StdSimplex ℝ I :=
  StdSimplex.ofWeights (fun i => 𝔼 g : G, x.weights (R g i))
    (fun i => expect_nonneg fun g _ => x.weights_nonneg _) (by
      rw [← expect_sum_comm]
      simp only [fun g : G => Equiv.sum_comp (R g) x.weights, x.total_of_fintype,
        Fintype.expect_const])

private theorem average_apply (R : G →* Equiv.Perm I) (x : StdSimplex ℝ I) (i : I) :
    (orbitAverage R x).weights i = 𝔼 g : G, x.weights (R g i) := StdSimplex.ofWeights_weights ..

private theorem mean_invariant {K : Type*} (R : G →* Equiv.Perm K) (f : K → ℝ) (h : G) (i : K) :
    (𝔼 g : G, f (R g (R h i))) = 𝔼 g : G, f (R g i) := by
  apply Fintype.expect_equiv (Equiv.mulRight h)
  intro g; change f (R g (R h i)) = f (R (g * h) i); rw [map_mul]; rfl

private theorem invariant (R : G →* Equiv.Perm I) (x : StdSimplex ℝ I) (h : G) (i : I) :
    (orbitAverage R x).weights (R h i) = (orbitAverage R x).weights i := by
  simpa only [average_apply] using mean_invariant R x.weights h i

omit [Fintype J] in
private theorem average_row (A : Matrix I J ℝ) (R : G →* Equiv.Perm I) (C : G →* Equiv.Perm J)
    (h : ∀ g i j, A (R g i) (C g j) = A i j) (x : StdSimplex ℝ I) (j : J) :
    ((orbitAverage R x).weights ᵥ* A) j = 𝔼 g : G, (x.weights ᵥ* A) (C g j) := by
  change (∑ i, (orbitAverage R x).weights i * A i j) = _
  simp only [average_apply, expect_mul, ← expect_sum_comm]
  exact expect_congr rfl (fun g _ => pull_row A (R g) (C g) (h g) x.weights j)

omit [Fintype I] in
private theorem average_col (A : Matrix I J ℝ) (R : G →* Equiv.Perm I) (C : G →* Equiv.Perm J)
    (h : ∀ g i j, A (R g i) (C g j) = A i j) (y : StdSimplex ℝ J) (i : I) :
    (A *ᵥ (orbitAverage C y).weights) i = 𝔼 g : G, (A *ᵥ y.weights) (R g i) := by
  simpa only [vecMul_transpose] using average_row Aᵀ C R (fun g j i => h g i j) y i

/-- **Group averaging preserves one-sided security bounds.**
In a finite real matrix game suppose a finite group permutes rows and columns simultaneously
without changing the entries. A mixed row guaranteeing at least $L$ against every pure column
retains that lower bound after averaging its pullbacks. A mixed column conceding at most $U$
against every pure row retains that upper bound after averaging its pullbacks. The bounds are
in the maximizing row player's payoff units. The original laws need not be optimal, and $L$
and $U$ need not be the game value.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Appendix D, p. 351, for Exercise 2.21, pp. 53–54, bounds the payoff of the cyclic average
below by the row's original security level. The two-sided certificate for arbitrary finite
group actions and supplied one-sided bounds is proved here. -/
theorem average_guarantees (A : Matrix I J ℝ) (R : G →* Equiv.Perm I) (C : G →* Equiv.Perm J)
    (h : ∀ g i j, A (R g i) (C g j) = A i j) (x : StdSimplex ℝ I) (y : StdSimplex ℝ J)
    {L U : ℝ} (lower : ∀ j, L ≤ (x.weights ᵥ* A) j) (upper : ∀ i, (A *ᵥ y.weights) i ≤ U) :
    (∀ j, L ≤ ((orbitAverage R x).weights ᵥ* A) j) ∧
    ∀ i, (A *ᵥ (orbitAverage C y).weights) i ≤ U :=
  ⟨fun j => (le_expect univ_nonempty (fun g _ => lower (C g j))).trans_eq
    (average_row A R C h x j).symm, fun i => (average_col A R C h y i).le.trans
    (expect_le univ_nonempty fun g _ => upper (R g i))⟩

variable {m n : ℕ}

/-- **Averaging any optimal pair over a finite symmetry group preserves optimality.**
In a finite nonempty rectangular real zero-sum game, the row maximizes and the column
minimizes the bilinear expected row payoff. Let a finite group act on both action sets by
permutations preserving every entry under simultaneous action. Average the pullbacks of any
maximin row and any minimax column separately over the whole group. Both resulting laws are
optimal and each has constant weights on its action orbits. This is not a uniqueness claim.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.21, pp. 53–54, asks for optimal strategies fixed by one paired permutation. The
Appendix D sketch, pp. 350–351, uses cyclic averaging of an optimum. Preservation for both
players under any finite group of paired permutations is proved here. -/
theorem optimal_averages (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ)
    (R : G →* Equiv.Perm (Fin (m + 1))) (C : G →* Equiv.Perm (Fin (n + 1)))
    (h : ∀ g i j, A (R g i) (C g j) = A i j)
    (x : StdSimplex ℝ (Fin (m + 1))) (y : StdSimplex ℝ (Fin (n + 1)))
    (hx : IsMaximinStrategy A x) (hy : IsMinimaxStrategy A y) :
    IsMaximinStrategy A (orbitAverage R x) ∧ IsMinimaxStrategy A (orbitAverage C y) ∧
    (∀ g i, (orbitAverage R x).weights (R g i) = (orbitAverage R x).weights i) ∧
    ∀ g j, (orbitAverage C y).weights (C g j) = (orbitAverage C y).weights j := by
  have hm := Nat.zero_lt_succ m
  have hn := Nat.zero_lt_succ n
  rw [isMaximinStrategy_iff hm hn] at hx ⊢
  rw [isMinimaxStrategy_iff hm hn] at hy ⊢
  obtain ⟨lower, upper⟩ := average_guarantees A R C h x y hx hy
  exact ⟨lower, upper, invariant R x, invariant C y⟩

private def symmetries (A : Matrix I J ℝ) : Subgroup (Equiv.Perm I × Equiv.Perm J) where
  carrier := {u | ∀ i j, A (u.1 i) (u.2 j) = A i j}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {u v} hu hv i j => (hu (v.1 i) (v.2 j)).trans (hv i j)
  inv_mem' := fun {u} hu i j => by simpa using (hu (u.1.symm i) (u.2.symm j)).symm

/-- **Optimal strategies fixed by a paired permutation.**
In a real zero-sum matrix game with nonempty finite row and column action sets, suppose one
row permutation $\pi$ and one column permutation $\sigma$ satisfy $A_{\pi(i),\sigma(j)}=A_{ij}$
everywhere. The row maximizes and the column minimizes the expected payoff under independent
mixing. There is a maximin row $x$ and a minimax column $y$ satisfying $x_{\pi(i)}=x_i$ and
$y_{\sigma(j)}=y_j$ at every action. The theorem does not claim that every optimal pair has these
symmetries.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.21, pp. 53–54, asks for this fixed optimal pair. Appendix D, pp. 350–351, gives
the payoff-preserving pullback and the cyclic averaging argument. The proof here specializes
the finite-group result to the subgroup of payoff-preserving pairs. -/
theorem exists_fixed_optimal (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ)
    (π : Equiv.Perm (Fin (m + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (h : ∀ i j, A (π i) (σ j) = A i j) :
    ∃ x y, IsMaximinStrategy A x ∧ IsMinimaxStrategy A y ∧
      (∀ i, x.weights (π i) = x.weights i) ∧ ∀ j, y.weights (σ j) = y.weights j := by
  classical
  let H := symmetries A
  let R := (MonoidHom.fst _ _).comp H.subtype
  let C := (MonoidHom.snd _ _).comp H.subtype
  obtain ⟨a, b, ha, hb, _, _⟩ :=
    exists_isRowLPOptimal_isColLPOptimal (Nat.zero_lt_succ m) (Nat.zero_lt_succ n) A
  obtain ⟨x, _, hx⟩ := ha.exists_isMaximinStrategy
  obtain ⟨y, _, hy⟩ := hb.exists_isMinimaxStrategy
  obtain ⟨rx, cy, fixR, fixC⟩ := optimal_averages A R C (fun g => g.property) x y hx hy
  let u : H := ⟨(π, σ), h⟩
  exact ⟨_, _, rx, cy, fixR u, fixC u⟩

private theorem map_sum {K L : Type*} [Fintype K] [Fintype L] (f : K → L)
    (x : StdSimplex ℝ K) (v : L → ℝ) :
    (∑ l, (x.map f).weights l * v l) = ∑ k, x.weights k * v (f k) := by
  rw [StdSimplex.weights_map, ← Finsupp.sum_fintype _ (fun l w => w * v l) (by simp),
    Finsupp.sum_mapDomain_index (by simp) (by intros; apply add_mul)]
  exact Finsupp.sum_fintype _ _ (by simp)

/-- **Payoffs between action orbits.**
Let $A$ be a real payoff matrix on two action sets. Choose representative rows $r_a$ and
columns $s_b$. For a finite group with column permutations $C_g$, entry $(a,b)$ is the
uniform group average of $A(r_a,C_g s_b)$, not the entry $A(r_a,s_b)$ itself.
The definition requires no invariance; interpreting it as a reduced game further requires
paired payoff-preserving actions and representative lists meeting all orbits.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.21, pp. 53–54, and Appendix D, pp. 350–351, treat strategies fixed by a pair of
permutations. The reduced payoff matrix for finite group orbits is defined here. -/
noncomputable def orbitMatrix {I' J' K L : Type*} (A : Matrix I' J' ℝ)
    (C : G →* Equiv.Perm J') (r : K → I') (s : L → J') : Matrix K L ℝ :=
  Matrix.of fun a b => 𝔼 g : G, A (r a) (C g (s b))

omit [Fintype J] in
private theorem row_lift {K L : Type*} [Fintype K] (A : Matrix I J ℝ)
    (R : G →* Equiv.Perm I) (C : G →* Equiv.Perm J) (h : ∀ g i j, A (R g i) (C g j) = A i j)
    (r : K → I) (s : L → J) (x : StdSimplex ℝ K) (u : G) (b : L) :
    ((orbitAverage R (x.map r)).weights ᵥ* A) (C u (s b)) =
      (x.weights ᵥ* orbitMatrix A C r s) b := by
  rw [average_row A R C h, mean_invariant]
  change (𝔼 g : G, ∑ i, (x.map r).weights i * A i (C g (s b))) = _
  simp_rw [map_sum r x]; rw [expect_sum_comm]; simp_rw [← mul_expect]; rfl

omit [Fintype I] in
private theorem col_lift {K L : Type*} [Fintype L] (A : Matrix I J ℝ)
    (R : G →* Equiv.Perm I) (C : G →* Equiv.Perm J) (h : ∀ g i j, A (R g i) (C g j) = A i j)
    (r : K → I) (s : L → J) (y : StdSimplex ℝ L) (u : G) (a : K) :
    (A *ᵥ (orbitAverage C (y.map s)).weights) (R u (r a)) =
      (orbitMatrix A C r s *ᵥ y.weights) a := by
  have eq (b : L) : orbitMatrix Aᵀ R s r b a = orbitMatrix A C r s a b := by
    apply Fintype.expect_equiv (Equiv.inv G)
    intro g
    change A (R g (r a)) (s b) = A (r a) (C g⁻¹ (s b))
    simpa using h g (r a) (C g⁻¹ (s b))
  rw [← vecMul_transpose, row_lift Aᵀ C R (fun g j i => h g i j) s r y u a]
  change (∑ b, y.weights b * orbitMatrix Aᵀ R s r b a) = ∑ b, _
  exact sum_congr rfl (fun b _ => by rw [eq]; exact mul_comm ..)

/-- **Orbit reduction preserves the game value and lifts optimal strategies.**
Consider a nonempty finite rectangular real zero-sum matrix game $A$, with maximizing row
player and minimizing column player. A finite group acts by paired row and column permutations
preserving all entries. Take finite nonempty lists of representative rows $r_a$ and columns
$s_b$ that meet every corresponding orbit; redundant representatives are allowed. Form the
reduced game with entries equal to the group average of $A(r_a,C_g s_b)$. It has the value
of $A$. For any optimal mixed pair of the reduced game, put its weights on the indicated
representatives, adding masses for repeated actions, then average the two laws separately
over the group. Both lifted strategies are optimal against all strategies of the original game.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.21, pp. 53–54, asks for fixed optimal laws for one paired permutation; Appendix D,
pp. 350–351, uses cyclic averaging. The finite-group reduced matrix, equality of values and
lifting of every reduced optimal pair are derived here. -/
theorem orbit_reduction {k l : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ)
    (R : G →* Equiv.Perm (Fin (m + 1))) (C : G →* Equiv.Perm (Fin (n + 1)))
    (h : ∀ g i j, A (R g i) (C g j) = A i j)
    (r : Fin (k + 1) → Fin (m + 1)) (s : Fin (l + 1) → Fin (n + 1))
    (hr : ∀ i, ∃ g a, R g (r a) = i) (hs : ∀ j, ∃ g b, C g (s b) = j) :
    let B := orbitMatrix A C r s
    matrixGameValue A = matrixGameValue B ∧ ∀ x y,
      IsMaximinStrategy B x → IsMinimaxStrategy B y →
      IsMaximinStrategy A (orbitAverage R (x.map r)) ∧
        IsMinimaxStrategy A (orbitAverage C (y.map s)) := by
  intro B
  have cert x y (hx : IsMaximinStrategy B x) (hy : IsMinimaxStrategy B y) := by
    apply matrixGameValue_eq_of_certificate (orbitAverage R (x.map r)) (orbitAverage C (y.map s))
      (t := matrixGameValue B) (A := A)
    · intro j; obtain ⟨g, b, rfl⟩ := hs j
      rw [row_lift A R C h r s]
      exact (isMaximinStrategy_iff (Nat.zero_lt_succ k) (Nat.zero_lt_succ l) B x).1 hx b
    · intro i; obtain ⟨g, a, rfl⟩ := hr i
      rw [col_lift A R C h r s]
      exact (isMinimaxStrategy_iff (Nat.zero_lt_succ k) (Nat.zero_lt_succ l) B y).1 hy a
  obtain ⟨a, b, ha, hb, _, _⟩ :=
    exists_isRowLPOptimal_isColLPOptimal (Nat.zero_lt_succ k) (Nat.zero_lt_succ l) B
  obtain ⟨x, _, hx⟩ := ha.exists_isMaximinStrategy
  obtain ⟨y, _, hy⟩ := hb.exists_isMinimaxStrategy
  exact ⟨(cert x y hx hy).1, fun u v hu hv => (cert u v hu hv).2⟩

end MathlibExt.GameTheory.MatrixGameSymmetry
