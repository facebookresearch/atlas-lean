/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence.Polymatrix
public import Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence.Collapse
public import Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence.Cycles
public import Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence.Example
import Domains.Biology.Dynamics.ReplicatorVolumeConservation

/-!
# Poincaré recurrence versus boundary collapse in zero-sum replicator dynamics

Replicator dynamics of zero-sum games: Poincaré recurrence of zero-sum polymatrix games with an
interior Nash equilibrium, collapse to the boundary of one-population zero-sum games without one,
the dichotomy for one-population games whose dynamics preserve volume in cumulative-payoff space,
periodicity with three strategies, and rock–paper–scissors with a dominated fourth strategy.

## Main results

* `Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence.zeroSum_replicator_recurrence_or_collapse`:
  the five results above.

## Implementation notes

The source states Lemma 3 for every Nash equilibrium of maximal support. That can fail when
$(A x^\ast)_k = 0$ for a strategy $k$ outside the support, so the collapse item uses a Nash
equilibrium $z$ with $z_k > 0$ or $(Az)_k < 0$ for every $k$, which exists by Tucker's strict
complementarity theorem.

## References

* [V. Boone and G. Piliouras, *From Darwin to Poincaré and von Neumann: recurrence and cycles in
  evolutionary and algorithmic game theory* (§§5–6)][boone2019darwin]
-/

@[expose] public section

open Set Filter Matrix MeasureTheory Topology
open MathlibExt.Biology.Dynamics.Replicator
open Domains.Biology.Dynamics.ReplicatorVolumeConservation

namespace Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence

/-! ### One-population games as polymatrix games with one player -/

section OnePopulation

variable {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

private theorem actionPayoff_onePop (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (z : Unit → Fin (n + 1) → ℝ) (i : Unit) (a : Fin (n + 1)) :
    actionPayoff (⟨fun _ _ => A⟩ : PolymatrixGame Unit fun _ => n) z i a = (A *ᵥ z ()) a := by
  simp [actionPayoff, mulVec, dotProduct]

private theorem isPolymatrixSolution_iff (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (x : ℝ → Unit → Fin (n + 1) → ℝ) :
    IsPolymatrixSolution (⟨fun _ _ => A⟩ : PolymatrixGame Unit fun _ => n) x ↔
      IsSolution (fun y => A *ᵥ y) fun t => x t () := by
  constructor
  · intro hx
    refine ⟨fun a t ht => ?_⟩
    have h := hx.hasDerivAt () a t ht
    simp only [actionPayoff_onePop] at h
    exact h
  · intro hx
    refine ⟨fun i a t ht => ?_⟩
    have h := hx.hasDerivAt a t ht
    simp only [actionPayoff_onePop]
    exact h

private theorem isPolymatrixNash_iff (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (p : Unit → Fin (n + 1) → ℝ) :
    IsPolymatrixNash (⟨fun _ _ => A⟩ : PolymatrixGame Unit fun _ => n) p ↔ IsNash A (p ()) := by
  simp only [IsPolymatrixNash, IsNash, actionPayoff_onePop, dotProduct]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨h0 (), h1 ()⟩, fun q hq => h2 () q hq.1 hq.2⟩
  · rintro ⟨⟨h0, h1⟩, h2⟩
    exact ⟨fun _ => h0, fun _ => h1, fun _ q hq0 hq1 => h2 q ⟨hq0, hq1⟩⟩

-- The game with the diagonal subtracted from each column.
private def subDiag (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun a b => A a b - A b b

private theorem mulVec_eq_add (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (y : Fin (n + 1) → ℝ) :
    A *ᵥ y = subDiag A *ᵥ y + fun _ => ∑ b, A b b * y b := by
  ext a
  simp only [mulVec, dotProduct, Pi.add_apply, ← Finset.sum_add_distrib, subDiag, of_apply]
  exact Finset.sum_congr rfl fun b _ => by ring

private theorem dotProduct_mulVec_eq_add (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    {q : Fin (n + 1) → ℝ} (hq : ∑ a, q a = 1) (y : Fin (n + 1) → ℝ) :
    q ⬝ᵥ A *ᵥ y = q ⬝ᵥ subDiag A *ᵥ y + ∑ b, A b b * y b := by
  rw [mulVec_eq_add A y, dotProduct_add]
  simp only [dotProduct, ← Finset.sum_mul, hq, one_mul]

private theorem isNash_iff_sub (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1) → ℝ) :
    IsNash A p ↔ IsNash (subDiag A) p := by
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun q hq => ?_⟩
    have := h q hq
    rwa [dotProduct_mulVec_eq_add A hq.2, dotProduct_mulVec_eq_add A hp.2, add_le_add_iff_right]
      at this
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun q hq => ?_⟩
    rw [dotProduct_mulVec_eq_add A hq.2, dotProduct_mulVec_eq_add A hp.2, add_le_add_iff_right]
    exact h q hq

-- On the simplex both games have the same replicator dynamics.
private theorem isSolution_sub {x : ℝ → Fin (n + 1) → ℝ} (hx : IsSolution (fun y => A *ᵥ y) x)
    (hx1 : ∑ i, x 0 i = 1) :
    IsSolution (fun y => subDiag A *ᵥ y) x := by
  refine ⟨fun a t ht => ?_⟩
  have hs := hx.sum_eq_one (continuous_mulVec_fitness A) hx1 ht
  refine (hx.hasDerivAt a t ht).congr_deriv ?_
  rw [meanFitness_mulVec, meanFitness_mulVec, dotProduct_mulVec_eq_add A hs, mulVec_eq_add A]
  simp only [Pi.add_apply]
  ring

private theorem isSolution_of_sub {x : ℝ → Fin (n + 1) → ℝ}
    (hx : IsSolution (fun y => subDiag A *ᵥ y) x) (hx1 : ∑ i, x 0 i = 1) :
    IsSolution (fun y => A *ᵥ y) x := by
  refine ⟨fun a t ht => ?_⟩
  have hs := hx.sum_eq_one (continuous_mulVec_fitness _) hx1 ht
  refine (hx.hasDerivAt a t ht).congr_deriv ?_
  rw [meanFitness_mulVec, meanFitness_mulVec, dotProduct_mulVec_eq_add A hs, mulVec_eq_add A]
  simp only [Pi.add_apply]
  ring

-- Volume conservation for one population.
private theorem isVolumeConservative_iff (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsVolumeConservative (⟨fun _ _ => A⟩ : PolymatrixGame Unit fun _ => n) ↔
      ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        (∀ a b, B a b = -B b a) ∧ ∀ a b, A a b = B a b + A b b := by
  rw [(isVolumeConservative_iff_diagonal_equivZeroSum _).1]
  constructor
  · intro h
    obtain ⟨B, c, hB, hA⟩ := h ()
    have hA : ∀ a b, A a b = B a b + c b := hA
    refine ⟨B, hB, fun a b => ?_⟩
    have hbb : B b b = 0 := by linarith [hB b b]
    have := hA b b
    rw [hbb, zero_add] at this
    rw [hA a b, this]
  · rintro ⟨B, hB, hA⟩ _
    exact ⟨B, fun b => A b b, hB, hA⟩

private theorem antisymm_sub (hB : ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
    (∀ a b, B a b = -B b a) ∧ ∀ a b, A a b = B a b + A b b) (a b : Fin (n + 1)) :
    subDiag A a b = -subDiag A b a := by
  obtain ⟨B, hB, hA⟩ := hB
  simp only [subDiag, of_apply]
  rw [hA a b, hA b a, hB b a]
  ring

private theorem continuous_fromCumulative' :
    Continuous (fromCumulative : CumulativePayoff Unit (fun _ => n) → Unit → Fin (n + 1) → ℝ) :=
  continuous_pi fun i => continuous_pi fun a =>
    (differentiable_fromCumulative (m := fun _ : Unit => n) i a).continuous

-- Theorem 7, collapse: without an interior Nash equilibrium, interior solutions collapse onto
-- the face of a Nash equilibrium of maximal support.
theorem tendsto_zero_of_isVolumeConservative
    (hV : IsVolumeConservative (⟨fun _ _ => A⟩ : PolymatrixGame Unit fun _ => n))
    (hno : ¬ ∃ p, IsNash A p ∧ ∀ i, 0 < p i) {p : Fin (n + 1) → ℝ}
    (hmax : ∀ q, IsNash A q → ∀ k, 0 < q k → 0 < p k) {x : ℝ → Fin (n + 1) → ℝ}
    (hx : IsSolution (fun y => A *ᵥ y) x) (hx0 : ∀ i, 0 < x 0 i) (hx1 : ∑ i, x 0 i = 1)
    {k : Fin (n + 1)} (hk : p k = 0) : Tendsto (fun t => x t k) atTop (𝓝 0) := by
  have hB := antisymm_sub ((isVolumeConservative_iff A).1 hV)
  refine tendsto_zero_of_isNash_maximal hB (fun ⟨q, hq, hqpos⟩ => hno ⟨q, ?_, hqpos⟩)
    (fun q hq => hmax q ((isNash_iff_sub A q).2 hq)) (isSolution_sub hx hx1)
    hx0 hx1 hk
  exact (isNash_iff_sub A q).2 hq

-- Theorem 7, recurrence: when volume is preserved, the dynamics are Poincaré recurrent exactly
-- when there is an interior Nash equilibrium.
theorem isPoincareRecurrent_iff_of_isVolumeConservative
    (hV : IsVolumeConservative (⟨fun _ _ => A⟩ : PolymatrixGame Unit fun _ => n)) :
    IsPoincareRecurrent (⟨fun _ _ => A⟩ : PolymatrixGame Unit fun _ => n) ↔
      ∃ p, IsNash A p ∧ ∀ i, 0 < p i := by
  have hB := antisymm_sub ((isVolumeConservative_iff A).1 hV)
  set G : PolymatrixGame Unit (fun _ => n) := ⟨fun _ _ => A⟩
  set GB : PolymatrixGame Unit (fun _ => n) := ⟨fun _ _ => fun a b => A a b - A b b⟩
  have htransfer : ∀ (y : CumulativePayoff Unit fun _ => n) (x : ℝ → Unit → Fin (n + 1) → ℝ),
      IsPolymatrixSolution G x → x 0 = fromCumulative y → IsPolymatrixSolution GB x := by
    intro y x hx hx0
    have hs := (isPolymatrixSolution_iff A x).1 hx
    have h1 : ∑ i, x 0 () i = 1 := by rw [hx0]; exact sum_fromCumulative y ()
    exact (isPolymatrixSolution_iff _ x).2 (isSolution_sub hs h1)
  constructor
  · intro hrec
    by_contra hno
    have hnoB : ¬ ∃ p, IsNash (subDiag A) p ∧ ∀ i, 0 < p i :=
      fun ⟨q, hq, hqpos⟩ => hno ⟨q, (isNash_iff_sub A q).2 hq, hqpos⟩
    obtain ⟨z, hz, -, hzc⟩ := exists_isNash_strictComplementarity hB
    obtain ⟨k₀, hk₀⟩ : ∃ k, z k = 0 := by
      by_contra hall
      push Not at hall
      exact hnoB ⟨z, hz, fun k => lt_of_le_of_ne (hz.1.1 k) (hall k).symm⟩
    set ε : ℝ := 1 / (2 * (n + 1))
    set U : Set (Unit → Fin (n + 1) → ℝ) := ⋂ a, {w | ε < w () a}
    have hU : IsOpen U := isOpen_iInter_of_finite fun a =>
      isOpen_lt continuous_const ((continuous_apply a).comp (continuous_apply ()))
    set W := (fromCumulative : CumulativePayoff Unit (fun _ => n) → _) ⁻¹' U
    have hW : IsOpen W := hU.preimage continuous_fromCumulative'
    have h0W : (0 : CumulativePayoff Unit fun _ => n) ∈ W := by
      have hnf : normFactor (0 : CumulativePayoff Unit fun _ => n) () = n + 1 := by
        simp [normFactor, add_comm]
      have hval : ∀ a, fromCumulative (0 : CumulativePayoff Unit fun _ => n) () a = 1 / (n + 1) :=
        fun a => by
          refine Fin.cases ?_ (fun k => ?_) a
          · rw [fromCumulative_zero, hnf]
          · rw [fromCumulative_succ, hnf]
            simp
      simp only [W, U, mem_preimage, mem_iInter, Set.mem_ofPred_eq, hval, ε]
      intro a
      rw [div_lt_div_iff_of_pos_left one_pos (by positivity) (by positivity)]
      linarith
    have hWpos : 0 < volume W := hW.measure_pos volume ⟨0, h0W⟩
    have hae := hrec U hU
    obtain ⟨y, hyW, hy⟩ : ∃ y ∈ W, ∀ x, IsPolymatrixSolution G x → x 0 = fromCumulative y →
        ∃ᶠ t : ℝ in atTop, x t ∈ U := by
      by_contra hcon
      refine hWpos.ne' (measure_mono_null (fun y hyW => ?_) (ae_iff.1 hae))
      exact fun hP => hcon ⟨y, hyW, hP hyW⟩
    obtain ⟨x, hx, hx0⟩ := exists_isPolymatrixSolution G y
    have hfreq := hy x hx hx0
    have hs := (isPolymatrixSolution_iff A x).1 hx
    have h0 : ∀ i, 0 < x 0 () i := fun i => by rw [hx0]; exact fromCumulative_pos y () i
    have h1 : ∑ i, x 0 () i = 1 := by rw [hx0]; exact sum_fromCumulative y ()
    have hmaxB : ∀ q, IsNash (subDiag A) q → ∀ k, 0 < q k → 0 < z k :=
      fun q hq k hk => pos_of_isNash_of_strictComplementarity hB hz hzc hq hk
    have hlim := tendsto_zero_of_isNash_maximal hB hnoB hmaxB
      (isSolution_sub hs h1) h0 h1 hk₀
    have hev : ∀ᶠ t : ℝ in atTop, x t () k₀ < ε :=
      hlim.eventually (gt_mem_nhds (by positivity))
    obtain ⟨m, hm1, hm2⟩ := (hfreq.and_eventually hev).exists
    have := mem_iInter.1 hm1 k₀
    simp only [Set.mem_ofPred_eq] at this
    linarith
  · rintro ⟨p, hp, hpos⟩
    have hrecB : IsPoincareRecurrent GB :=
      isPoincareRecurrent_of_isZeroSum (p := fun _ => p) (fun _ _ a b => hB a b)
        ((isPolymatrixNash_iff _ _).2 ((isNash_iff_sub A p).1 hp)) fun _ a => hpos a
    intro U hU
    filter_upwards [hrecB U hU] with y hy hyU x hx hx0
    exact hy hyU x (htransfer y x hx hx0) hx0

end OnePopulation

/-! ### The main theorem -/

/-- The payoff matrix of rock–paper–scissors with a dominated fourth strategy. -/
local notation "𝔸" => (!![0, -1, 1, 10; 1, 0, -1, 10; -1, 1, 0, 10; -10, -10, -10, 0] :
  Matrix (Fin 4) (Fin 4) ℝ)

/-- Its unique Nash equilibrium. -/
local notation "𝕩" => (![1 / 3, 1 / 3, 1 / 3, 0] : Fin 4 → ℝ)

/-- **Poincaré recurrence versus boundary collapse in zero-sum replicator dynamics (Theorems 5,
6, 7 and 9, Lemmas 1–3).** Write $\mathrm{KL}(p \,\|\, q) = \sum_a p_a \ln(p_a / q_a)$.

1. *Recurrence (Theorem 5, Lemmas 1 and 2).* Let $G$ be a polymatrix game with self-loops, with
   finitely many players (possibly none), player $i$ with the $m_i + 1$ actions
   $0, 1, \dots, m_i$, whose payoff block matrix is antisymmetric, and with a Nash equilibrium
   $p$ whose coordinates are all positive. Along every solution $x$ of the replicator equation
   from a profile of mixed strategies with positive coordinates,
   $\sum_i \mathrm{KL}(p_i \,\|\, x_i(t))$ is constant and every coordinate stays above some
   $\delta > 0$. The dynamics are Poincaré recurrent. Here cumulative-payoff space consists of
   the real vectors $y = (y_{i,k})$ with $k < m_i$, and $f^{-1}(y)$ is the profile with
   $f^{-1}(y)_{i,0} = 1/S_i(y)$ and $f^{-1}(y)_{i,k+1} = e^{y_{i,k}}/S_i(y)$, where
   $S_i(y) = 1 + \sum_k e^{y_{i,k}}$. Poincaré recurrence means that for every open set $U$ of
   profiles and Lebesgue-almost every $y$ with $f^{-1}(y) \in U$, every solution from
   $f^{-1}(y)$ returns to $U$ at arbitrarily large times.
2. *Collapse (Theorem 6, and Lemma 3 in a corrected form derived here).* Let $A$ be an
   antisymmetric $n \times n$ matrix ($n \ge 1$) with no Nash equilibrium whose coordinates are
   all positive. Some Nash equilibrium $z$ has $z_k > 0$ or $(Az)_k < 0$ for every $k$. For such
   a $z$ and every solution $x$ from a point with positive coordinates,
   $\frac{d}{dt} \mathrm{KL}(z \,\|\, x(t)) = x(t) \cdot Az < 0$. If a real vector $p$ has
   $p_k > 0$ whenever some Nash equilibrium $q$ has $q_k > 0$, then along every solution from an
   interior point of the simplex each coordinate $k$ with $p_k = 0$ tends to $0$.
3. *Dichotomy (Theorem 7).* Let one population play an $(n+1) \times (n+1)$ matrix $A$. The
   replicator dynamics conserve volume in cumulative-payoff space, that is, the cumulative-payoff
   vector field of the one-player game has divergence $0$ everywhere, if and only if
   $A_{ab} = B_{ab} + A_{bb}$ for an antisymmetric matrix $B$. In that case the flow in
   cumulative-payoff space preserves Lebesgue measure, and the dynamics are Poincaré recurrent
   if and only if $A$ has a Nash equilibrium whose coordinates are all positive. Without one, if
   a real vector $p$ has $p_k > 0$ whenever some Nash equilibrium $q$ has $q_k > 0$, then along
   every solution from an interior point of the simplex each coordinate $k$ with $p_k = 0$ tends
   to $0$.
4. *Periodicity (Theorem 9).* If $A$ is an antisymmetric $3 \times 3$ matrix with a Nash
   equilibrium whose coordinates are all positive, every solution from an interior point of the
   simplex is periodic.
5. *Example.* Let
   $A = \begin{pmatrix} 0 & -1 & 1 & 10 \\ 1 & 0 & -1 & 10 \\ -1 & 1 & 0 & 10 \\
   -10 & -10 & -10 & 0 \end{pmatrix}$. Its unique Nash equilibrium is
   $x^\ast = (\frac13, \frac13, \frac13, 0)$, and the solution from
   $(\frac14, \frac14, \frac14, \frac14)$ converges to it. The solution from
   $(\frac{3}{16}, \frac{5}{16}, \frac14, \frac14)$ does not: $x_4(t) \to 0$ and
   $\mathrm{KL}(x^\ast \,\|\, x(t)) \to \frac13 \ln \frac{16}{15} > 0$. Its cluster points exist
   and lie on the face $x_4 = 0$ at that level, and every solution from one of them is periodic
   and not constant.

Source: [V. Boone and G. Piliouras, *From Darwin to Poincaré and von Neumann: recurrence and
cycles in evolutionary and algorithmic game theory* (§5, Theorems 5–7, Lemmas 1–3 and the
example between Theorems 6 and 7, §5.2, p. 13; §6, Theorem 9; Appendices B–D)][boone2019darwin],
which attributes Theorem 6 and Lemma 3 to Akin and Losert (1984); Lemma 3 is stated there for
every Nash equilibrium of maximal support. -/
theorem zeroSum_replicator_recurrence_or_collapse :
    (∀ {V : Type} [Fintype V] {m : V → ℕ} (G : PolymatrixGame V m)
        (p : ∀ i, Fin (m i + 1) → ℝ), IsZeroSum G → IsPolymatrixNash G p →
        (∀ i a, 0 < p i a) →
      (∀ x : ℝ → ∀ i, Fin (m i + 1) → ℝ, IsPolymatrixSolution G x → (∀ i a, 0 < x 0 i a) →
        (∀ i, ∑ a, x 0 i a = 1) →
          (∀ t, 0 ≤ t → ∑ i, ∑ a, p i a * (Real.log (p i a) - Real.log (x t i a)) =
            ∑ i, ∑ a, p i a * (Real.log (p i a) - Real.log (x 0 i a))) ∧
          ∃ δ, 0 < δ ∧ ∀ t, 0 ≤ t → ∀ i a, δ ≤ x t i a) ∧
      IsPoincareRecurrent G) ∧
    (∀ {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ), (∀ i j, A i j = -A j i) →
        (¬ ∃ p, IsNash A p ∧ ∀ i, 0 < p i) →
      (∃ z, IsNash A z ∧ ∀ k, 0 < z k ∨ (A *ᵥ z) k < 0) ∧
      (∀ z, IsNash A z → (∀ k, 0 < z k ∨ (A *ᵥ z) k < 0) → ∀ x : ℝ → Fin n → ℝ,
        IsSolution (fun y => A *ᵥ y) x → (∀ i, 0 < x 0 i) → ∀ t, 0 ≤ t →
          HasDerivAt (fun s => relEntropy z (x s)) (x t ⬝ᵥ A *ᵥ z) t ∧ x t ⬝ᵥ A *ᵥ z < 0) ∧
      ∀ p : Fin n → ℝ, (∀ q, IsNash A q → ∀ k, 0 < q k → 0 < p k) → ∀ x : ℝ → Fin n → ℝ,
        IsSolution (fun y => A *ᵥ y) x → (∀ i, 0 < x 0 i) → ∑ i, x 0 i = 1 → ∀ k, p k = 0 →
          Tendsto (fun t => x t k) atTop (𝓝 0)) ∧
    (∀ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      (IsVolumeConservative (⟨fun _ _ => A⟩ : PolymatrixGame Unit fun _ => n) ↔
        ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
          (∀ a b, B a b = -B b a) ∧ ∀ a b, A a b = B a b + A b b) ∧
      (IsVolumeConservative (⟨fun _ _ => A⟩ : PolymatrixGame Unit fun _ => n) →
        (∃ φ : ℝ → CumulativePayoff Unit (fun _ => n) → CumulativePayoff Unit (fun _ => n),
          (∀ y, φ 0 y = y) ∧
          (∀ y t, HasDerivAt (fun s => φ s y)
            (cumulativeVectorField (⟨fun _ _ => A⟩ : PolymatrixGame Unit fun _ => n) (φ t y))
              t) ∧
          ∀ t, MeasurePreserving (φ t) volume volume) ∧
        (IsPoincareRecurrent (⟨fun _ _ => A⟩ : PolymatrixGame Unit fun _ => n) ↔
          ∃ p, IsNash A p ∧ ∀ i, 0 < p i) ∧
        ((¬ ∃ p, IsNash A p ∧ ∀ i, 0 < p i) → ∀ p : Fin (n + 1) → ℝ,
          (∀ q, IsNash A q → ∀ k, 0 < q k → 0 < p k) → ∀ x : ℝ → Fin (n + 1) → ℝ,
            IsSolution (fun y => A *ᵥ y) x → (∀ i, 0 < x 0 i) → ∑ i, x 0 i = 1 →
              ∀ k, p k = 0 → Tendsto (fun t => x t k) atTop (𝓝 0)))) ∧
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, (∀ i j, A i j = -A j i) →
      (∃ p, IsNash A p ∧ ∀ i, 0 < p i) → ∀ x : ℝ → Fin 3 → ℝ,
        IsSolution (fun y => A *ᵥ y) x → (∀ i, 0 < x 0 i) → ∑ i, x 0 i = 1 →
          ∃ T, 0 < T ∧ ∀ t, 0 ≤ t → x (t + T) = x t) ∧
    ((∀ p, IsNash 𝔸 p ↔ p = 𝕩) ∧
      (∀ x : ℝ → Fin 4 → ℝ, IsSolution (fun y => 𝔸 *ᵥ y) x →
        x 0 = ![1 / 4, 1 / 4, 1 / 4, 1 / 4] → Tendsto x atTop (𝓝 𝕩)) ∧
      ∀ x : ℝ → Fin 4 → ℝ, IsSolution (fun y => 𝔸 *ᵥ y) x →
        x 0 = ![3 / 16, 5 / 16, 1 / 4, 1 / 4] →
          (Tendsto (fun t => x t 3) atTop (𝓝 0) ∧
            Tendsto (fun t => relEntropy 𝕩 (x t)) atTop (𝓝 (Real.log (16 / 15) / 3)) ∧
            0 < Real.log (16 / 15) / 3 ∧ ¬ Tendsto x atTop (𝓝 𝕩)) ∧
          (∃ c, MapClusterPt c atTop x) ∧ ∀ c, MapClusterPt c atTop x →
            c 3 = 0 ∧ relEntropy 𝕩 c = Real.log (16 / 15) / 3 ∧
            ∀ y : ℝ → Fin 4 → ℝ, IsSolution (fun z => 𝔸 *ᵥ z) y → y 0 = c →
              (∃ T, 0 < T ∧ ∀ t, 0 ≤ t → y (t + T) = y t) ∧ ∃ t, 0 ≤ t ∧ y t ≠ c) :=
  ⟨fun _ _ hG hp hpos => ⟨fun _ hx hx0 hx1 =>
      ⟨fun _ ht => klSum_eq_of_isPolymatrixSolution hG hp hpos hx hx0 hx1 ht,
        exists_pos_le_of_isPolymatrixSolution hG hp hpos hx hx0 hx1⟩,
      isPoincareRecurrent_of_isZeroSum hG hp hpos⟩,
    fun _ hA hno =>
      ⟨let ⟨z, hz, _, hzc⟩ := exists_isNash_strictComplementarity hA; ⟨z, hz, hzc⟩,
        fun _ hz hzc _ hx hx0 _ ht =>
          hasDerivAt_relEntropy_of_strictComplementarity hA hno hz hzc hx hx0 ht,
        fun _ hmax _ hx hx0 hx1 _ hk => tendsto_zero_of_isNash_maximal hA hno hmax hx hx0 hx1 hk⟩,
    fun A => ⟨isVolumeConservative_iff A, fun hV =>
      ⟨exists_measurePreserving_flow_of_isVolumeConservative hV,
        isPoincareRecurrent_iff_of_isVolumeConservative hV,
        fun hno _ hmax _ hx hx0 hx1 _ hk =>
          tendsto_zero_of_isVolumeConservative hV hno hmax hx hx0 hx1 hk⟩⟩,
    fun _ hA hnash _ hx hx0 hx1 => periodic_of_antisymm_three hA hnash hx hx0 hx1,
    ⟨Example.isNash_iff, fun _ hx h0 => Example.tendsto_of_barycenter hx h0,
      fun _ hx h0 => ⟨Example.tendsto_of_second hx h0, Example.mapClusterPt_of_second hx h0⟩⟩⟩

end Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence
