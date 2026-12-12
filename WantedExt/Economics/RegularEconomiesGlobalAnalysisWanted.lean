/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Regular economies and global analysis

Statements of Debreu's finiteness theorem for regular economies, Dierker's index theorem,
Balasko's equilibrium manifold theorem, the Gale–Nikaido global univalence theorem, and
Negishi's welfare-weight characterization of competitive equilibrium.

A smooth exchange economy has $\ell = n + 2 \ge 2$ commodities, commodity $\ell$ being the
numeraire, and $m$ consumers; a demand function is given by its extension
$f(p, w)$ to $\mathbb{R}^\ell_{++} \times (0, \infty)$ by homogeneity of degree zero.
-/

@[expose] public section

namespace WantedExt.Economics.RegularEconomiesGlobalAnalysisWanted

open MeasureTheory Topology Filter

noncomputable section

/-- The value $p \cdot z = \sum_h p_h z_h$ of the bundle $z$ at the price vector $p$. -/
def value {ℓ : ℕ} (p z : Fin ℓ → ℝ) : ℝ := ∑ h, p h * z h

/-- The nonnegative orthant $\mathbb{R}^\ell_+$. -/
def nonnegOrthant (ℓ : ℕ) : Set (Fin ℓ → ℝ) := {z | ∀ h, 0 ≤ z h}

/-- The open price simplex $S = \{p \in \mathbb{R}^\ell_{++} \mid \sum_h p^h = 1\}$. -/
def openSimplex (ℓ : ℕ) : Set (Fin ℓ → ℝ) := {p | (∀ h, 0 < p h) ∧ ∑ h, p h = 1}

/-- The domain $\mathbb{R}^\ell_{++} \times (0, \infty)$ of prices and incomes. -/
def demandDomain (ℓ : ℕ) : Set ((Fin ℓ → ℝ) × ℝ) := {q | (∀ h, 0 < q.1 h) ∧ 0 < q.2}

/-- A smooth demand function of class $C^r$, given by its extension $f$ to
$\mathbb{R}^\ell_{++} \times (0, \infty)$: $f$ is $C^r$ there, takes values in
$\mathbb{R}^\ell_+$, satisfies Walras's law $p \cdot f(p, w) = w$, is homogeneous of degree zero,
and satisfies the boundary condition: if $p_k \in S$ converges to a point of the relative
boundary of the closed simplex and $w_k \to w > 0$, then $\lVert f(p_k, w_k) \rVert \to \infty$.
-/
def IsSmoothDemand {ℓ : ℕ} (r : ℕ) (f : (Fin ℓ → ℝ) × ℝ → Fin ℓ → ℝ) : Prop :=
  ContDiffOn ℝ (r : WithTop ℕ∞) f (demandDomain ℓ) ∧
    (∀ q ∈ demandDomain ℓ, f q ∈ nonnegOrthant ℓ) ∧
    (∀ q ∈ demandDomain ℓ, value q.1 (f q) = q.2) ∧
    (∀ q ∈ demandDomain ℓ, ∀ c : ℝ, 0 < c → f (c • q.1, c * q.2) = f q) ∧
    ∀ (p : ℕ → Fin ℓ → ℝ) (w : ℕ → ℝ) (pbar : Fin ℓ → ℝ) (wbar : ℝ),
      (∀ k, p k ∈ openSimplex ℓ) → pbar ∈ nonnegOrthant ℓ → ∑ h, pbar h = 1 →
      (∃ h, pbar h = 0) → 0 < wbar → Tendsto p atTop (𝓝 pbar) →
      Tendsto w atTop (𝓝 wbar) → Tendsto (fun k => ‖f (p k, w k)‖) atTop atTop

/-- The space of economies $\Omega = (\mathbb{R}^\ell_{++})^m$ of endowment profiles. -/
def endowmentSpace (ℓ m : ℕ) : Set (Fin m → Fin ℓ → ℝ) := {ω | ∀ i h, 0 < ω i h}

/-- Aggregate excess demand $Z_\omega(p) = \sum_i (f_i(p, p \cdot \omega_i) - \omega_i)$. -/
def excessDemand {ℓ m : ℕ} (f : Fin m → (Fin ℓ → ℝ) × ℝ → Fin ℓ → ℝ)
    (ω : Fin m → Fin ℓ → ℝ) (p : Fin ℓ → ℝ) : Fin ℓ → ℝ :=
  ∑ i, (f i (p, value p (ω i)) - ω i)

/-- The set $E(\omega) = \{p \in S \mid Z_\omega(p) = 0\}$ of equilibrium prices. -/
def equilibriumPrices {ℓ m : ℕ} (f : Fin m → (Fin ℓ → ℝ) × ℝ → Fin ℓ → ℝ)
    (ω : Fin m → Fin ℓ → ℝ) : Set (Fin ℓ → ℝ) :=
  {p | p ∈ openSimplex ℓ ∧ excessDemand f ω p = 0}

/-- The Jacobian $J_\omega(p) = (\partial Z^h_\omega / \partial p^k)_{h, k \le \ell - 1}$, the
derivative of the first $\ell - 1$ excess demands in the first $\ell - 1$ prices. -/
def jacobian {n m : ℕ} (f : Fin m → (Fin (n + 2) → ℝ) × ℝ → Fin (n + 2) → ℝ)
    (ω : Fin m → Fin (n + 2) → ℝ) (p : Fin (n + 2) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun h k => fderiv ℝ (excessDemand f ω) p (Pi.single k.castSucc 1) h.castSucc

/-- The economy $\omega$ is regular: $J_\omega(p)$ is nonsingular at every $p \in E(\omega)$. -/
def IsRegularEconomy {n m : ℕ} (f : Fin m → (Fin (n + 2) → ℝ) × ℝ → Fin (n + 2) → ℝ)
    (ω : Fin m → Fin (n + 2) → ℝ) : Prop :=
  ∀ p ∈ equilibriumPrices f ω, (jacobian f ω p).det ≠ 0

/-- The set $C \subseteq \Omega$ of critical (non-regular) endowment profiles. -/
def criticalSet {n m : ℕ} (f : Fin m → (Fin (n + 2) → ℝ) × ℝ → Fin (n + 2) → ℝ) :
    Set (Fin m → Fin (n + 2) → ℝ) :=
  {ω | ω ∈ endowmentSpace (n + 2) m ∧ ¬ IsRegularEconomy f ω}

/-- **Debreu's Generic Finiteness Theorem for Regular Economies.** For smooth demand functions,
the critical set $C$ is closed in $\Omega$ (so $\Omega \setminus C$ is open) and has Lebesgue
measure zero; every regular $\omega$ has finitely many equilibrium prices; and every regular
$\omega_0$ has an open neighborhood $U \subseteq \Omega \setminus C$ with $C^1$ maps
$g_1, \dots, g_k$ with pairwise distinct values and $E(\omega) = \{g_1(\omega), \dots,
g_k(\omega)\}$ on $U$.

Source: G. Debreu, "Economies with a Finite Set of Equilibria", Econometrica 38 (1970)
387–392, https://doi.org/10.2307/1909545. The economy has $m \ge 1$ consumers. -/
theorem_wanted debreu_regular_economies_finite {n m : ℕ}
    (f : Fin m → (Fin (n + 2) → ℝ) × ℝ → Fin (n + 2) → ℝ) (hf : ∀ i, IsSmoothDemand 1 (f i))
    (hm : 0 < m) :
    IsOpen (endowmentSpace (n + 2) m \ criticalSet f) ∧ volume (criticalSet f) = 0 ∧
    (∀ ω ∈ endowmentSpace (n + 2) m \ criticalSet f, (equilibriumPrices f ω).Finite) ∧
    ∀ ω₀ ∈ endowmentSpace (n + 2) m \ criticalSet f, ∃ U : Set (Fin m → Fin (n + 2) → ℝ),
      IsOpen U ∧ ω₀ ∈ U ∧ U ⊆ endowmentSpace (n + 2) m \ criticalSet f ∧
      ∃ (k : ℕ) (g : Fin k → (Fin m → Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ),
        (∀ j, ContDiffOn ℝ 1 (g j) U) ∧ (∀ ω ∈ U, ∀ j j', j ≠ j' → g j ω ≠ g j' ω) ∧
        ∀ ω ∈ U, equilibriumPrices f ω = Set.range fun j => g j ω

/-- The index $\operatorname{sign} \det(-J_\omega(p))$ of an equilibrium with nonsingular
Jacobian: $1$ if $\det(-J_\omega(p)) > 0$ and $-1$ otherwise. -/
def equilibriumIndex {n m : ℕ} (f : Fin m → (Fin (n + 2) → ℝ) × ℝ → Fin (n + 2) → ℝ)
    (ω : Fin m → Fin (n + 2) → ℝ) (p : Fin (n + 2) → ℝ) : ℤ :=
  if 0 < (-jacobian f ω p).det then 1 else -1

/-- **Dierker's Index Theorem for Regular Economies.** For a regular economy $\omega$,
$\sum_{p \in E(\omega)} \operatorname{sign} \det(-J_\omega(p)) = 1$. Hence $E(\omega)$ is finite
and nonempty with an odd number of elements, and it is a singleton when
$\det(-J_\omega(p)) > 0$ for every $p \in E(\omega)$.

Source: E. Dierker, "Two Remarks on the Number of Equilibria of an Economy", Econometrica 40
(1972) 951–953, https://doi.org/10.2307/1912091. The economy has $m \ge 1$ consumers. -/
theorem_wanted dierker_index_sum_eq_one {n m : ℕ}
    (f : Fin m → (Fin (n + 2) → ℝ) × ℝ → Fin (n + 2) → ℝ) (hf : ∀ i, IsSmoothDemand 1 (f i))
    (ω : Fin m → Fin (n + 2) → ℝ) (hω : ω ∈ endowmentSpace (n + 2) m)
    (hreg : IsRegularEconomy f ω) (hm : 0 < m) :
    ∃ s : Finset (Fin (n + 2) → ℝ), (s : Set (Fin (n + 2) → ℝ)) = equilibriumPrices f ω ∧
      ∑ p ∈ s, equilibriumIndex f ω p = 1 ∧ Odd s.card ∧ s.Nonempty ∧
      ((∀ p ∈ s, 0 < (-jacobian f ω p).det) → s.card = 1)

/-- The map $\varphi$ is a $C^r$ diffeomorphism from $A$ onto $B$: it maps $A$ into $B$, is $C^r$
on $A$, and has a $C^r$ inverse $\psi$ on $B$ mapping $B$ into $A$. -/
def IsDiffeoOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (r : ℕ) (φ : E → F) (A : Set E) (B : Set F) : Prop :=
  Set.MapsTo φ A B ∧ ContDiffOn ℝ (r : WithTop ℕ∞) φ A ∧ ∃ ψ : F → E, Set.MapsTo ψ B A ∧
    ContDiffOn ℝ (r : WithTop ℕ∞) ψ B ∧ (∀ x ∈ A, ψ (φ x) = x) ∧ ∀ y ∈ B, φ (ψ y) = y

/-- $\Omega^{+} = \{(p, \omega) \in S \times (\mathbb{R}^\ell)^m \mid p \cdot \omega_i > 0\}$, for
$\ell = n + 2$ commodities and $m = k + 1$ consumers. -/
def omegaPlus (n k : ℕ) : Set ((Fin (n + 2) → ℝ) × (Fin (k + 1) → Fin (n + 2) → ℝ)) :=
  {q | q.1 ∈ openSimplex (n + 2) ∧ ∀ i, 0 < value q.1 (q.2 i)}

/-- The equilibrium set
$\mathcal{E}^{+} = \{(p, \omega) \in \Omega^{+} \mid \sum_i f_i(p, p \cdot \omega_i) =
\sum_i \omega_i\}$. -/
def equilibriumSetPlus {n k : ℕ} (f : Fin (k + 1) → (Fin (n + 2) → ℝ) × ℝ → Fin (n + 2) → ℝ) :
    Set ((Fin (n + 2) → ℝ) × (Fin (k + 1) → Fin (n + 2) → ℝ)) :=
  {q | q ∈ omegaPlus n k ∧ ∑ i, f i (q.1, value q.1 (q.2 i)) = ∑ i, q.2 i}

/-- Balasko's chart $(p, \omega) \mapsto (p, p \cdot \omega_m, \omega_1, \dots, \omega_{m-1})$. -/
def balaskoChart {n k : ℕ} (q : (Fin (n + 2) → ℝ) × (Fin (k + 1) → Fin (n + 2) → ℝ)) :
    (Fin (n + 2) → ℝ) × ℝ × (Fin k → Fin (n + 2) → ℝ) :=
  (q.1, value q.1 (q.2 (Fin.last k)), fun i => q.2 i.castSucc)

/-- The target $\{(p, w, \omega_1, \dots, \omega_{m-1}) \in S \times (0, \infty) \times
(\mathbb{R}^\ell)^{m-1} \mid p \cdot \omega_i > 0\}$ of Balasko's chart. -/
def balaskoTarget (n k : ℕ) : Set ((Fin (n + 2) → ℝ) × ℝ × (Fin k → Fin (n + 2) → ℝ)) :=
  {y | y.1 ∈ openSimplex (n + 2) ∧ 0 < y.2.1 ∧ ∀ i, 0 < value y.1 (y.2.2 i)}

/-- The last endowment reconstructed from a point $(p, w, \omega_1, \dots, \omega_{m-1})$ of the
target: $\omega_m = \sum_i f_i(p, w_i) - \sum_{i < m} \omega_i$, where $w_i = p \cdot \omega_i$
for $i < m$ and $w_m = w$. -/
def balaskoLastEndowment {n k : ℕ}
    (f : Fin (k + 1) → (Fin (n + 2) → ℝ) × ℝ → Fin (n + 2) → ℝ)
    (y : (Fin (n + 2) → ℝ) × ℝ × (Fin k → Fin (n + 2) → ℝ)) : Fin (n + 2) → ℝ :=
  ∑ i : Fin (k + 1), f i (y.1, if h : (i : ℕ) < k then value y.1 (y.2.2 ⟨i, h⟩) else y.2.1) -
    ∑ j, y.2.2 j

/-- **Balasko's Equilibrium Manifold Diffeomorphism Theorem.** For $C^r$ demand functions
($r \ge 1$), $\mathcal{E}^{+}$ is closed in $\Omega^{+}$; Balasko's chart is a $C^r$
diffeomorphism from $\mathcal{E}^{+}$ onto its target; the target and $\mathcal{E}^{+}$ are
$C^r$-diffeomorphic to $\mathbb{R}^{\ell m}$ (so $\mathcal{E}^{+}$ is a closed $C^r$
submanifold of dimension $\ell m$, namely the graph over the target of the $C^r$ map that
gives $\omega_m$); the set of equilibria with strictly positive endowments, which is relatively
open in $\mathcal{E}^{+}$, is $\mathcal{E}^{+} \cap (S \times (\mathbb{R}^\ell_{++})^m)$.

Sources: Y. Balasko, "Some results on uniqueness and on stability of equilibrium in general
equilibrium theory", J. Math. Econom. 2 (1975) 95–118,
https://doi.org/10.1016/0304-4068(75)90017-8; Y. Balasko, "The Graph of the Walras
Correspondence", Econometrica 43 (1975) 907–912, https://doi.org/10.2307/1911333. -/
theorem_wanted balasko_equilibriumManifold_diffeomorphic {n k r : ℕ} (hr : 1 ≤ r)
    (f : Fin (k + 1) → (Fin (n + 2) → ℝ) × ℝ → Fin (n + 2) → ℝ)
    (hf : ∀ i, IsSmoothDemand r (f i)) :
    (∃ F, IsClosed F ∧ equilibriumSetPlus f = F ∩ omegaPlus n k) ∧
    IsDiffeoOn r balaskoChart (equilibriumSetPlus f) (balaskoTarget n k) ∧
    (∃ χ : (Fin (n + 2) → ℝ) × ℝ × (Fin k → Fin (n + 2) → ℝ) → Fin ((n + 2) * (k + 1)) → ℝ,
      IsDiffeoOn r χ (balaskoTarget n k) Set.univ) ∧
    (∃ χ : (Fin (n + 2) → ℝ) × (Fin (k + 1) → Fin (n + 2) → ℝ) → Fin ((n + 2) * (k + 1)) → ℝ,
      IsDiffeoOn r χ (equilibriumSetPlus f) Set.univ) ∧
    ContDiffOn ℝ (r : WithTop ℕ∞) (balaskoLastEndowment f) (balaskoTarget n k) ∧
    equilibriumSetPlus f = {q | balaskoChart q ∈ balaskoTarget n k ∧
      q.2 (Fin.last k) = balaskoLastEndowment f (balaskoChart q)} ∧
    (∃ U, IsOpen U ∧ equilibriumSetPlus f ∩ {q | q.2 ∈ endowmentSpace (n + 2) (k + 1)} =
      equilibriumSetPlus f ∩ U) ∧
    equilibriumSetPlus f ∩ {q | q.2 ∈ endowmentSpace (n + 2) (k + 1)} =
      {q | q.1 ∈ openSimplex (n + 2) ∧ q.2 ∈ endowmentSpace (n + 2) (k + 1) ∧
        excessDemand f q.2 q.1 = 0}

/-- A real square matrix is a $P$-matrix when all its principal minors are positive. -/
def IsPMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ s : Finset (Fin n), 0 < (A.submatrix (fun i : s => (i : Fin n)) fun i : s => (i : Fin n)).det

/-- The Jacobian matrix $DF(x) = (\partial F_i / \partial x_j)$. -/
def jacobianMatrix {n : ℕ} (F : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => fderiv ℝ F x (Pi.single j 1) i

/-- The price vector $(\hat{p}, 1)$ with the numeraire price set to $1$. -/
def numerairePrice {n : ℕ} (q : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ :=
  fun h => if hh : (h : ℕ) < n + 1 then q ⟨h, hh⟩ else 1

/-- **Gale–Nikaido Global Univalence Theorem for P-Matrices.** Let
$\Omega = \prod_i I_i \subseteq \mathbb{R}^n$ be a closed rectangular region (each $I_i$ a closed
interval with nonempty interior, possibly unbounded) and let $F$ be differentiable at every
point of $\Omega$ with $DF(x)$ a $P$-matrix for every $x \in \Omega$. Then $F$ is injective on
$\Omega$. Corollary: if $-J_\omega(\hat{p}, 1)$ is a $P$-matrix for every
$\hat{p} \in \mathbb{R}^{\ell - 1}_{++}$, the economy $\omega$ has at most one equilibrium price.

Source: D. Gale and H. Nikaido, "The Jacobian matrix and global univalence of mappings", Math.
Ann. 159 (1965) 81–93, https://doi.org/10.1007/bf01360282. The corollary is stated for economies
with $m \ge 1$ consumers. -/
theorem_wanted gale_nikaido_global_univalence :
    (∀ (n : ℕ) (I : Fin n → Set ℝ) (F : (Fin n → ℝ) → Fin n → ℝ),
      (∀ i, IsClosed (I i) ∧ Convex ℝ (I i) ∧ (interior (I i)).Nonempty) →
      (∀ x ∈ Set.univ.pi I, DifferentiableAt ℝ F x) →
      (∀ x ∈ Set.univ.pi I, IsPMatrix (jacobianMatrix F x)) → Set.InjOn F (Set.univ.pi I)) ∧
    ∀ (n m : ℕ) (f : Fin m → (Fin (n + 2) → ℝ) × ℝ → Fin (n + 2) → ℝ)
      (ω : Fin m → Fin (n + 2) → ℝ), (∀ i, IsSmoothDemand 1 (f i)) →
      ω ∈ endowmentSpace (n + 2) m → 0 < m →
      (∀ q : Fin (n + 1) → ℝ, (∀ h, 0 < q h) → IsPMatrix (-jacobian f ω (numerairePrice q))) →
      (equilibriumPrices f ω).Subsingleton

/-- An allocation $x$ is feasible: $x_i \in \mathbb{R}^\ell_+$ and
$\sum_i x_i \le \omega = \sum_i \omega_i$. -/
def IsFeasible {ℓ m : ℕ} (ω x : Fin m → Fin ℓ → ℝ) : Prop :=
  (∀ i, x i ∈ nonnegOrthant ℓ) ∧ ∀ h, ∑ i, x i h ≤ ∑ i, ω i h

/-- The simplex $\Delta$ of welfare weights. -/
def weightSimplex (m : ℕ) : Set (Fin m → ℝ) := {α | (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1}

/-- $x$ solves the welfare problem $W(\alpha)$: it maximizes $\sum_i \alpha_i u_i(x_i)$ over
feasible allocations. -/
def IsWelfareMaximum {ℓ m : ℕ} (u : Fin m → (Fin ℓ → ℝ) → ℝ) (ω : Fin m → Fin ℓ → ℝ)
    (α : Fin m → ℝ) (x : Fin m → Fin ℓ → ℝ) : Prop :=
  IsFeasible ω x ∧ ∀ x', IsFeasible ω x' → ∑ i, α i * u i (x' i) ≤ ∑ i, α i * u i (x i)

/-- A competitive equilibrium $(p, x)$ of the exchange economy: $p \ne 0$,
$x_i \in \mathbb{R}^\ell_+$, $\sum_i x_i = \sum_i \omega_i$, and each $x_i$ maximizes $u_i$ on
the budget set
$\{z \in \mathbb{R}^\ell_+ \mid p \cdot z \le p \cdot \omega_i\}$. -/
def IsCompetitiveEquilibrium {ℓ m : ℕ} (u : Fin m → (Fin ℓ → ℝ) → ℝ) (ω : Fin m → Fin ℓ → ℝ)
    (p : Fin ℓ → ℝ) (x : Fin m → Fin ℓ → ℝ) : Prop :=
  p ≠ 0 ∧ (∀ i, x i ∈ nonnegOrthant ℓ) ∧ ∑ i, x i = ∑ i, ω i ∧
    ∀ i, value p (x i) ≤ value p (ω i) ∧
      ∀ z ∈ nonnegOrthant ℓ, value p z ≤ value p (ω i) → u i z ≤ u i (x i)

/-- **Negishi's Welfare-Weight Characterization of Competitive Equilibrium.** With continuous,
concave, strictly increasing utilities on $\mathbb{R}^\ell_+$, endowments in $\mathbb{R}^\ell_+$
and $\omega = \sum_i \omega_i \gg 0$, for $\ell \ge 1$ commodities and $m \ge 1$ consumers:

1. every competitive equilibrium allocation solves $W(\alpha)$ for some $\alpha \in \Delta$;
2. if $\alpha \in \Delta$, $\alpha \gg 0$, and $x$ solves $W(\alpha)$, then
   $\sum_i x_i = \omega$ and there is $p \in \mathbb{R}^\ell_+ \setminus \{0\}$ such that each
   $x_i$ maximizes $\alpha_i u_i(z) - p \cdot z$ on $\mathbb{R}^\ell_+$; if moreover
   $p \cdot x_i = p \cdot \omega_i$ for every $i$, then $(p, x)$ is a competitive equilibrium;
3. if every $\omega_i \gg 0$, there are $\alpha \gg 0$, a solution $x$ and such a $p$ with
   $p \cdot x_i = p \cdot \omega_i$ for all $i$, so a competitive equilibrium exists;
4. if $(p, x)$ is a competitive equilibrium with every $x_i \gg 0$ and each $u_i$ differentiable
   at $x_i$, then $Du_i(x_i) = \lambda_i p$ for marginal utilities of income $\lambda_i > 0$, and
   $x$ solves $W(\alpha)$ for the weights $\alpha_i = \lambda_i^{-1} / \sum_j \lambda_j^{-1}$,
   proportional to $1 / \lambda_i$.

Source: T. Negishi, "Welfare Economics and Existence of an Equilibrium for a Competitive
Economy", Metroeconomica 12 (1960) 92–97,
https://doi.org/10.1111/j.1467-999x.1960.tb00275.x. -/
theorem_wanted negishi_welfareWeight_equilibrium {ℓ m : ℕ} (u : Fin m → (Fin ℓ → ℝ) → ℝ)
    (ω : Fin m → Fin ℓ → ℝ) (hcont : ∀ i, ContinuousOn (u i) (nonnegOrthant ℓ))
    (hconc : ∀ i, ConcaveOn ℝ (nonnegOrthant ℓ) (u i))
    (hmono : ∀ i, ∀ z ∈ nonnegOrthant ℓ, ∀ z' ∈ nonnegOrthant ℓ, (∀ h, z' h ≤ z h) → z ≠ z' →
      u i z' < u i z)
    (hω : ∀ i, ω i ∈ nonnegOrthant ℓ) (hpos : ∀ h, 0 < ∑ i, ω i h) (hℓ : 0 < ℓ) (hm : 0 < m) :
    (∀ p x, IsCompetitiveEquilibrium u ω p x →
      ∃ α ∈ weightSimplex m, IsWelfareMaximum u ω α x) ∧
    (∀ α ∈ weightSimplex m, (∀ i, 0 < α i) → ∀ x, IsWelfareMaximum u ω α x →
      ∑ i, x i = ∑ i, ω i ∧ ∃ p : Fin ℓ → ℝ, p ∈ nonnegOrthant ℓ ∧ p ≠ 0 ∧
        (∀ i, ∀ z ∈ nonnegOrthant ℓ, α i * u i z - value p z ≤ α i * u i (x i) - value p (x i)) ∧
        ((∀ i, value p (x i) = value p (ω i)) → IsCompetitiveEquilibrium u ω p x)) ∧
    ((∀ i h, 0 < ω i h) → ∃ α ∈ weightSimplex m, (∀ i, 0 < α i) ∧ ∃ x,
      IsWelfareMaximum u ω α x ∧ ∃ p : Fin ℓ → ℝ, p ∈ nonnegOrthant ℓ ∧ p ≠ 0 ∧
        (∀ i, ∀ z ∈ nonnegOrthant ℓ, α i * u i z - value p z ≤ α i * u i (x i) - value p (x i)) ∧
        (∀ i, value p (x i) = value p (ω i)) ∧ IsCompetitiveEquilibrium u ω p x) ∧
    ∀ p x, IsCompetitiveEquilibrium u ω p x → (∀ i h, 0 < x i h) →
      (∀ i, DifferentiableAt ℝ (u i) (x i)) → ∃ lam : Fin m → ℝ, (∀ i, 0 < lam i) ∧
        (∀ i (v : Fin ℓ → ℝ), fderiv ℝ (u i) (x i) v = lam i * value p v) ∧
        IsWelfareMaximum u ω (fun i => (lam i)⁻¹ / ∑ j, (lam j)⁻¹) x

end

end WantedExt.Economics.RegularEconomiesGlobalAnalysisWanted
