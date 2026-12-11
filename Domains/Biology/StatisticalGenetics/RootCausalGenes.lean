/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.GraphicalModels.StructuralCausalModel
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Root causal genes in structural causal models

Strobl and Gamazon model gene expression levels and a disease outcome by a structural equation model
with mutually independent error terms, and call the error term $E_i$ of a variable $X_i$ a root
cause of a variable when $E_i$ is its ancestor in the causal graph augmented by the edges
$E_k \to X_k$. This module states their identification results for the Markovian structural causal
models of `Cslib.MachineLearning.GraphicalModels.SCM`, whose error terms have laws on a finite set:
a dependence between $E_i$ and a variable, marginally or given the parents of $X_i$, certifies a
root cause, and conditioning on $E_i$ beside the parents of $X_i$ is conditioning on $X_i$, so the
conditional root causal effect and the root causal strength are computed from the variables alone.

## Main results

- `isRootCause_of_dependent`: a dependence between $E_i$ and $X_j$, marginally or given the parents
  of $X_i$, makes $E_i$ a root cause of $X_j$.
- `condProb_errorTerm_eq`:
  $P(X_j = y \mid E_i, X_{\mathrm{pa}(i)}) = P(X_j = y \mid X_i, X_{\mathrm{pa}(i)})$.
- `condRootCausalEffect_eq`: the conditional root causal effect is computed from the variables, and
  a nonzero effect certifies a root cause.
- `condRootCausalStrength_eq`: the same for the expectation version and the root causal strength of
  real-valued variables.

## Notes

The probabilities are those of the product law of the error terms (`prob`), with conditional
probabilities and expectations as quotients (`condProb`, `condExp`); a conditioning event of
probability $0$ gives the value $0$, so the results assume that the conditioning events have
positive probability. The variable $X_j$ may be any variable, not only a terminal one. Not stated
here: the use of the root causal strength to rank root causal genes for each patient, and its
estimation from data.

## References

- E. V. Strobl and E. Gamazon, "Discovering root causal genes with high-throughput perturbations",
  eLife 13 (2025), RP100949, https://doi.org/10.7554/eLife.100949, read as the Europe PMC full text
  (PMCID PMC11882141): section "Results", subsection "Definitions" (Equation (1)), and section
  "Materials and methods", subsections "Background on causal discovery" (Equation (3)) and
  "Identifying root causal genes" (Propositions 1 and 2).
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.RootCausalGenes

open Finset Cslib.MachineLearning.GraphicalModels

variable {α β : Type*} {n : ℕ}

-- The node `p` is a parent of the node `k`.
@[nolint docBlame]
def IsParent (s : SCM α β n) (p k : Fin n) : Prop := ∃ q ∈ s.pa k, Fin.castLE k.2.le q = p

/-- **Root causes in a structural causal model.** Let $\beta$ be a finite set, and consider a
Markovian structural causal model whose variables $X_0, \dots, X_{n-1}$, listed in a topological
order, take values in a set $\alpha$: each $X_k$ has a set
$\mathrm{pa}(k) \subseteq \{0, \dots, k - 1\}$ of parents and an error term $E_k$ with a law $\pi_k$
on $\beta$, the error terms are mutually independent, and $X_k = f_k(X_{\mathrm{pa}(k)}, E_k)$ for a
function $f_k$, where $X_{\mathrm{pa}(k)}$ is the family of the values of the parents of $X_k$. The
error term $E_i$ is a root cause of $X_j$ when it is an ancestor of $X_j$ in the causal graph, with
an edge from each parent to its child, augmented by an edge $E_k \to X_k$ for every $k$: that is,
when $i = j$ or $X_i$ is an ancestor of $X_j$.

Source: introduced here, for the root causes of E. V. Strobl and E. Gamazon, "Discovering root
causal genes with high-throughput perturbations", eLife 13 (2025), RP100949, section "Materials and
methods", subsection "Identifying root causal genes", which are defined there for the error terms of
structural equation models with mutually independent error terms over gene expression levels and an
outcome $Y$. -/
def IsRootCause (s : SCM α β n) (i j : Fin n) : Prop := Relation.ReflTransGen (IsParent s) i j

-- The expectation of `g` under the product law of the disturbances.
@[nolint docBlame]
noncomputable def ex [Fintype β] (s : SCM α β n) (g : (Fin n → β) → ℝ) : ℝ :=
  ∑ u : Fin n → β, (∏ k, (s.noise k).weights (u k)) * g u

open Classical in
-- The expectation of `g` on the event `B`.
@[nolint docBlame]
noncomputable def exOn [Fintype β] (s : SCM α β n) (g : (Fin n → β) → ℝ)
    (B : (Fin n → β) → Prop) : ℝ :=
  ex s fun u => if B u then g u else 0

-- The probability of the event `A` of the disturbances.
@[nolint docBlame]
noncomputable def prob [Fintype β] (s : SCM α β n) (A : (Fin n → β) → Prop) : ℝ :=
  exOn s (fun _ => 1) A

-- The conditional probability of `A` given `B`.
@[nolint docBlame]
noncomputable def condProb [Fintype β] (s : SCM α β n) (A B : (Fin n → β) → Prop) : ℝ :=
  prob s (fun u => A u ∧ B u) / prob s B

-- The conditional expectation of `g` given `B`.
@[nolint docBlame]
noncomputable def condExp [Fintype β] (s : SCM α β n) (g : (Fin n → β) → ℝ)
    (B : (Fin n → β) → Prop) : ℝ :=
  exOn s g B / prob s B

/-! ### Disturbances that a quantity ignores -/

private theorem sum_weights [Fintype β] (s : SCM α β n) (i : Fin n) :
    ∑ e, (s.noise i).weights e = 1 := by
  have := (s.noise i).total
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

-- If `g` ignores the disturbance of node `i`, the disturbance of `i` factors out.
private theorem ex_factor [Fintype β] (s : SCM α β n) (i : Fin n) (φ : β → ℝ)
    (g : (Fin n → β) → ℝ) (hg : ∀ u v : Fin n → β, (∀ k, k ≠ i → u k = v k) → g u = g v) :
    ex s (fun u => φ (u i) * g u) = (∑ e, (s.noise i).weights e * φ e) * ex s g := by
  classical
  obtain ⟨e0, -⟩ := (s.noise i).support_weights_nonempty
  set E := Equiv.funSplitAt i β
  have key : ∀ F : (Fin n → β) → ℝ, ∑ u, F u = ∑ e, ∑ r, F (E.symm (e, r)) := by
    intro F
    rw [← E.symm.sum_comp, Fintype.sum_prod_type]
  have hv : ∀ e r, E.symm (e, r) i = e := by intro e r; simp [E, Equiv.funSplitAt]
  have hw : ∀ e r, ∏ k, (s.noise k).weights (E.symm (e, r) k) =
      (s.noise i).weights e * ∏ k : {k // k ≠ i}, (s.noise k).weights (r k) := by
    intro e r
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, hv]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [E, Equiv.funSplitAt, k.2]
  have hgr : ∀ e r, g (E.symm (e, r)) = g (E.symm (e0, r)) := by
    intro e r
    apply hg
    intro k hk
    simp [E, Equiv.funSplitAt, hk]
  unfold ex
  rw [key, key]
  simp only [hw, hgr, hv]
  set W : ({k // k ≠ i} → β) → ℝ := fun r => ∏ k : {k // k ≠ i}, (s.noise k).weights (r k)
  set G : ({k // k ≠ i} → β) → ℝ := fun r => g (E.symm (e0, r))
  have h1 : ∀ e, ∑ r, (s.noise i).weights e * W r * (φ e * G r) =
      (s.noise i).weights e * φ e * ∑ r, W r * G r := by
    intro e; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  have h2 : ∀ e, ∑ r, (s.noise i).weights e * W r * G r =
      (s.noise i).weights e * ∑ r, W r * G r := by
    intro e; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_congr rfl fun e _ => h2 e,
    ← Finset.sum_mul, ← Finset.sum_mul, sum_weights, one_mul]

-- If the nodes in `P` are closed under parents and their equations do not tell `u` from `v`, the
-- solutions at `u` and at `v` agree on `P`.
private theorem solve_congr (s : SCM α β n) (P : Fin n → Prop)
    (hP : ∀ k, P k → ∀ q ∈ s.pa k, P (Fin.castLE k.2.le q)) {u v : Fin n → β}
    (huv : ∀ k, P k → ∀ z, s.mech k z (u k) = s.mech k z (v k)) :
    ∀ k, P k → s.solve u k = s.solve v k := by
  have key : ∀ m (k : Fin n), k.val = m → P k → s.solve u k = s.solve v k := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hk hPk
      rw [s.solve_eq u k, s.solve_eq v k]
      have hpa : s.paVal k (s.solve u) = s.paVal k (s.solve v) := by
        funext q
        exact ih _ (by have := q.1.2; simp only [Fin.val_castLE]; omega) _ rfl
          (hP k hPk q.1 q.2)
      rw [hpa]
      exact huv k hPk _
  exact fun k => key _ k rfl

private theorem isParent_lt {s : SCM α β n} {p k : Fin n} (h : IsParent s p k) : p < k := by
  obtain ⟨q, -, rfl⟩ := h
  exact Fin.mk_lt_mk.2 q.2

theorem IsRootCause.le {s : SCM α β n} {i j : Fin n} (h : IsRootCause s i j) : i ≤ j := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_trans ih (isParent_lt hbc).le

-- The parents of node `i` ignore the disturbance of `i`.
private theorem paVal_congr (s : SCM α β n) (i : Fin n) {u v : Fin n → β}
    (huv : ∀ k, k ≠ i → u k = v k) : s.paVal i (s.solve u) = s.paVal i (s.solve v) := by
  have h := solve_congr s (fun k => k < i)
    (fun k hk q _ => lt_trans (Fin.mk_lt_mk.2 q.2) hk)
    (fun k hk z => by rw [huv k hk.ne]) (u := u) (v := v)
  funext q
  exact h _ (Fin.mk_lt_mk.2 q.1.2)

-- A node of which `E_i` is not a root cause ignores the disturbance of `i`.
private theorem solve_congr_of_not_isRootCause (s : SCM α β n) {i j : Fin n}
    (hij : ¬IsRootCause s i j) {u v : Fin n → β} (huv : ∀ k, k ≠ i → u k = v k) :
    s.solve u j = s.solve v j := by
  refine solve_congr s (fun k => ¬IsRootCause s i k) (fun k hk q hq hiq => hk ?_) ?_ j hij
  · exact Relation.ReflTransGen.tail hiq ⟨q, hq, rfl⟩
  · intro k hk z
    have hki : k ≠ i := fun h => hk (h ▸ Relation.ReflTransGen.refl)
    rw [huv k hki]

-- In the submodel `do(X_i = a)`, every node ignores the disturbance of `i`.
private theorem solve_doSet_congr (s : SCM α β n) (i : Fin n) (a : α) {u v : Fin n → β}
    (huv : ∀ k, k ≠ i → u k = v k) (j : Fin n) :
    (s.doSet {i} fun _ => a).solve u j = (s.doSet {i} fun _ => a).solve v j := by
  refine solve_congr _ (fun _ => True) (fun _ _ _ _ => trivial) (fun k _ z => ?_) j trivial
  by_cases hk : k = i
  · subst hk
    simp [SCM.doSet]
  · rw [huv k hk]

/-! ### Factorization of the disturbance of one node -/

section Factor

variable [Fintype β] (s : SCM α β n)

private theorem ex_congr {g h : (Fin n → β) → ℝ} (hgh : ∀ u, g u = h u) : ex s g = ex s h := by
  unfold ex; exact Finset.sum_congr rfl fun u _ => by rw [hgh u]

private theorem ex_one : ex s (fun _ => 1) = 1 := by
  unfold ex; simp only [mul_one]; exact s.sum_prod_noise

private theorem ex_nonneg {g : (Fin n → β) → ℝ} (hg : ∀ u, 0 ≤ g u) : 0 ≤ ex s g :=
  Finset.sum_nonneg fun u _ =>
    mul_nonneg (Finset.prod_nonneg fun k _ => (s.noise k).weights_nonneg _) (hg u)

private theorem ex_mono {g h : (Fin n → β) → ℝ} (hgh : ∀ u, g u ≤ h u) : ex s g ≤ ex s h :=
  Finset.sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left (hgh u) (Finset.prod_nonneg fun k _ => (s.noise k).weights_nonneg _)

private theorem prob_mono {A B : (Fin n → β) → Prop} (hAB : ∀ u, A u → B u) :
    prob s A ≤ prob s B := by
  unfold prob exOn
  refine ex_mono s fun u => ?_
  by_cases hA : A u
  · simp [hA, hAB u hA]
  · simp only [hA, ↓reduceIte]; split_ifs <;> norm_num

private theorem prob_congr {A B : (Fin n → β) → Prop} (hAB : ∀ u, A u ↔ B u) :
    prob s A = prob s B := by
  classical
  unfold prob exOn; exact ex_congr s fun u => by simp only [hAB u]

-- On an event `B` that ignores the disturbance of node `i`, the expectation of a quantity `g` that
-- ignores it too factors out the weight of `E_i = b`.
private theorem exOn_err_and (i : Fin n) (b : β) {g : (Fin n → β) → ℝ} {B : (Fin n → β) → Prop}
    (hg : ∀ u v : Fin n → β, (∀ k, k ≠ i → u k = v k) → g u = g v)
    (hB : ∀ u v : Fin n → β, (∀ k, k ≠ i → u k = v k) → (B u ↔ B v)) :
    exOn s g (fun u => u i = b ∧ B u) = (s.noise i).weights b * exOn s g B := by
  classical
  unfold exOn
  have := ex_factor s i (fun e => if e = b then 1 else 0) (fun u => if B u then g u else 0)
    (fun u v huv => by simp only [hB u v huv, hg u v huv])
  have hsum : (∑ e, (s.noise i).weights e * if e = b then (1 : ℝ) else 0) =
      (s.noise i).weights b := by simp
  rw [hsum] at this
  rw [← this]
  refine ex_congr s fun u => ?_
  by_cases h1 : u i = b <;> by_cases h2 : B u <;> simp [h1, h2]

-- An event `A` that ignores the disturbance of node `i` is independent of `E_i = b`.
private theorem prob_err_and (i : Fin n) (b : β) {A : (Fin n → β) → Prop}
    (hA : ∀ u v : Fin n → β, (∀ k, k ≠ i → u k = v k) → (A u ↔ A v)) :
    prob s (fun u => u i = b ∧ A u) = (s.noise i).weights b * prob s A :=
  exOn_err_and s i b (fun _ _ _ => rfl) hA

private theorem prob_err (i : Fin n) (b : β) :
    prob s (fun u => u i = b) = (s.noise i).weights b := by
  classical
  have := prob_err_and s i b (A := fun _ => True) (fun _ _ _ => Iff.rfl)
  have h1 : prob s (fun _ => True) = 1 := by
    unfold prob exOn; simp only [↓reduceIte]; exact ex_one s
  rw [h1, mul_one] at this
  rw [← this]
  unfold prob exOn
  exact ex_congr s fun u => by simp

-- The cross-multiplied form of `P(· | E_i = b, Pa = z) = P(· | X_i = f_i(z, b), Pa = z)`, for the
-- expectation of any real function `F` of the value of node `j`.
private theorem cross (i j : Fin n) (b : β) (z : s.pa i → α) (F : α → ℝ) :
    exOn s (fun u => F (s.solve u j)) (fun u => u i = b ∧ s.paVal i (s.solve u) = z) *
        prob s (fun u => s.solve u i = s.mech i z b ∧ s.paVal i (s.solve u) = z) =
      exOn s (fun u => F (s.solve u j))
          (fun u => s.solve u i = s.mech i z b ∧ s.paVal i (s.solve u) = z) *
        prob s (fun u => u i = b ∧ s.paVal i (s.solve u) = z) := by
  classical
  set a := s.mech i z b
  set h : (Fin n → β) → α := fun u => (s.doSet {i} fun _ => a).solve u j
  set c : (Fin n → β) → ℝ := fun u => if s.paVal i (s.solve u) = z then F (h u) else 0
  have hc : ∀ u v : Fin n → β, (∀ k, k ≠ i → u k = v k) → c u = c v := by
    intro u v huv
    simp only [c, h, paVal_congr s i huv, solve_doSet_congr s i a huv j]
  have hz1 : ∀ u v : Fin n → β, (∀ k, k ≠ i → u k = v k) →
      (fun u => if s.paVal i (s.solve u) = z then (1 : ℝ) else 0) u =
        (fun u => if s.paVal i (s.solve u) = z then (1 : ℝ) else 0) v := by
    intro u v huv
    simp only [paVal_congr s i huv]
  have hcons : ∀ u, s.solve u i = a → s.solve u j = h u := by
    intro u hu
    have := s.counterfactual_eq_solve (W := {i}) (w := fun _ => a) (u := u)
      (fun k hk => by rw [Finset.mem_singleton.1 hk]; exact hu)
    exact (congrFun this j).symm
  have hXi : ∀ u, s.paVal i (s.solve u) = z → s.solve u i = s.mech i z (u i) := by
    intro u hz
    rw [s.solve_eq u i, hz]
  have h1 : exOn s (fun u => F (s.solve u j)) (fun u => u i = b ∧ s.paVal i (s.solve u) = z) =
      ex s (fun u => (if u i = b then 1 else 0) * c u) := by
    unfold exOn
    refine ex_congr s fun u => ?_
    by_cases hb : u i = b <;> by_cases hz : s.paVal i (s.solve u) = z
    · have : s.solve u i = a := by rw [hXi u hz, hb]
      simp [hb, hz, c, hcons u this]
    · simp [hb, hz, c]
    · simp [hb, hz]
    · simp [hb, hz]
  have h2 : exOn s (fun u => F (s.solve u j))
      (fun u => s.solve u i = a ∧ s.paVal i (s.solve u) = z) =
      ex s (fun u => (if s.mech i z (u i) = a then 1 else 0) * c u) := by
    unfold exOn
    refine ex_congr s fun u => ?_
    by_cases hz : s.paVal i (s.solve u) = z
    · by_cases ha : s.mech i z (u i) = a
      · simp [hz, ha, hXi u hz, c, hcons u ((hXi u hz).trans ha)]
      · simp [hz, ha, hXi u hz, c]
    · simp [hz, c]
  have h3 : prob s (fun u => s.solve u i = a ∧ s.paVal i (s.solve u) = z) =
      ex s (fun u => (if s.mech i z (u i) = a then 1 else 0) *
        (if s.paVal i (s.solve u) = z then (1 : ℝ) else 0)) := by
    unfold prob exOn
    refine ex_congr s fun u => ?_
    by_cases hz : s.paVal i (s.solve u) = z
    · by_cases ha : s.mech i z (u i) = a <;> simp [hz, ha, hXi u hz]
    · simp [hz]
  have h4 : prob s (fun u => u i = b ∧ s.paVal i (s.solve u) = z) =
      ex s (fun u => (if u i = b then 1 else 0) *
        (if s.paVal i (s.solve u) = z then (1 : ℝ) else 0)) := by
    unfold prob exOn
    refine ex_congr s fun u => ?_
    by_cases hb : u i = b <;> by_cases hz : s.paVal i (s.solve u) = z <;> simp [hb, hz]
  rw [h1, h2, h3, h4, ex_factor s i (fun e => if e = b then 1 else 0) c hc,
    ex_factor s i (fun e => if s.mech i z e = a then 1 else 0) c hc,
    ex_factor s i (fun e => if e = b then 1 else 0) _ hz1,
    ex_factor s i (fun e => if s.mech i z e = a then 1 else 0) _ hz1]
  ring

end Factor

/-! ### Root causes -/

section RootCauses

variable [Fintype β] (s : SCM α β n)

/-- **A dependence certifies a root cause.** Let $\beta$ be a finite set, and consider a Markovian
structural causal model whose variables $X_0, \dots, X_{n-1}$, listed in a topological order, take
values in a set $\alpha$: each $X_k$ has a set $\mathrm{pa}(k) \subseteq \{0, \dots, k - 1\}$ of
parents and an error term $E_k$ with a law $\pi_k$ on $\beta$, the error terms are mutually
independent, and $X_k = f_k(X_{\mathrm{pa}(k)}, E_k)$ for a function $f_k$, where
$X_{\mathrm{pa}(k)}$ is the family of the values of the parents of $X_k$. The error terms determine
all the variables. For events $A$ and $B$ of the error terms, $P(A)$ is the probability of $A$ under
the product of the laws $\pi_k$, and $P(A \mid B) = P(A \cap B)/P(B)$. The error term $E_i$ is a
root cause of $X_j$ when it is an ancestor of $X_j$ in the causal graph, with an edge from each
parent to its child, augmented by an edge $E_k \to X_k$ for every $k$: that is, when $i = j$ or
$X_i$ is an ancestor of $X_j$. Call $E_i$ and $X_j$ independent when
$P(E_i = b, X_j = y) = P(E_i = b)\,P(X_j = y)$ for all $b \in \beta$ and $y \in \alpha$, and
conditionally independent given $X_{\mathrm{pa}(i)}$ when

$$P(E_i = b, X_j = y, X_{\mathrm{pa}(i)} = z)\,P(X_{\mathrm{pa}(i)} = z) =
P(E_i = b, X_{\mathrm{pa}(i)} = z)\,P(X_j = y, X_{\mathrm{pa}(i)} = z)$$

for all $b$, $y$ and every family $z$ of values of the parents of $X_i$. If $E_i$ and $X_j$ are not
independent, or not conditionally independent given $X_{\mathrm{pa}(i)}$, then $E_i$ is a root cause
of $X_j$.

Source: E. V. Strobl and E. Gamazon, "Discovering root causal genes with high-throughput
perturbations", eLife 13 (2025), RP100949, section "Materials and methods", subsection "Identifying
root causal genes", Proposition 1, which is stated there for a structural equation model with
mutually independent error terms over gene expression levels and an outcome $Y$; the statement for
every variable $X_j$ and the proof are derived here. -/
theorem isRootCause_of_dependent (i j : Fin n)
    (h : (¬∀ (b : β) (y : α), prob s (fun u => u i = b ∧ s.solve u j = y) =
        prob s (fun u => u i = b) * prob s (fun u => s.solve u j = y)) ∨
      ¬∀ (b : β) (y : α) (z : s.pa i → α),
        prob s (fun u => u i = b ∧ s.solve u j = y ∧ s.paVal i (s.solve u) = z) *
            prob s (fun u => s.paVal i (s.solve u) = z) =
          prob s (fun u => u i = b ∧ s.paVal i (s.solve u) = z) *
            prob s (fun u => s.solve u j = y ∧ s.paVal i (s.solve u) = z)) :
    IsRootCause s i j := by
  by_contra hij
  rcases h with h | h
  · refine h fun b y => ?_
    rw [prob_err_and s i b (A := fun u => s.solve u j = y)
      (fun u v huv => by rw [solve_congr_of_not_isRootCause s hij huv]), prob_err]
  · refine h fun b y z => ?_
    rw [prob_err_and s i b (A := fun u => s.solve u j = y ∧ s.paVal i (s.solve u) = z)
      (fun u v huv => by rw [solve_congr_of_not_isRootCause s hij huv, paVal_congr s i huv]),
      prob_err_and s i b (A := fun u => s.paVal i (s.solve u) = z)
      (fun u v huv => by rw [paVal_congr s i huv])]
    ring

/-- **Conditioning on the error term is conditioning on its variable.** Let $\beta$ be a finite set,
and consider a Markovian structural causal model whose variables $X_0, \dots, X_{n-1}$, listed in a
topological order, take values in a set $\alpha$: each $X_k$ has a set
$\mathrm{pa}(k) \subseteq \{0, \dots, k - 1\}$ of parents and an error term $E_k$ with a law $\pi_k$
on $\beta$, the error terms are mutually independent, and $X_k = f_k(X_{\mathrm{pa}(k)}, E_k)$ for a
function $f_k$, where $X_{\mathrm{pa}(k)}$ is the family of the values of the parents of $X_k$. The
error terms determine all the variables. For events $A$ and $B$ of the error terms, $P(A)$ is the
probability of $A$ under the product of the laws $\pi_k$, and $P(A \mid B) = P(A \cap B)/P(B)$. Let
$i$ and $j$ be nodes, $b \in \beta$ and $z$ a family of values of the parents of $X_i$ with
$P(E_i = b, X_{\mathrm{pa}(i)} = z) > 0$, and let $a = f_i(z, b)$, the value of $X_i$ when $E_i = b$
and $X_{\mathrm{pa}(i)} = z$. Then $P(X_i = a, X_{\mathrm{pa}(i)} = z) > 0$, and

$$P(X_j = y \mid E_i = b, X_{\mathrm{pa}(i)} = z) =
P(X_j = y \mid X_i = a, X_{\mathrm{pa}(i)} = z)$$

for every $y \in \alpha$.

Source: E. V. Strobl and E. Gamazon, "Discovering root causal genes with high-throughput
perturbations", eLife 13 (2025), RP100949, section "Materials and methods", subsection "Identifying
root causal genes", Proposition 2, which is stated there for the structural equation model (3) over
gene expression levels and an outcome $Y$ that is a terminal vertex; the statement for every
variable $X_j$ and the proof are derived here. -/
theorem condProb_errorTerm_eq (i j : Fin n) (y : α) (b : β) (z : s.pa i → α)
    (hpos : 0 < prob s (fun u => u i = b ∧ s.paVal i (s.solve u) = z)) :
    0 < prob s (fun u => s.solve u i = s.mech i z b ∧ s.paVal i (s.solve u) = z) ∧
      condProb s (fun u => s.solve u j = y) (fun u => u i = b ∧ s.paVal i (s.solve u) = z) =
        condProb s (fun u => s.solve u j = y)
          (fun u => s.solve u i = s.mech i z b ∧ s.paVal i (s.solve u) = z) := by
  classical
  have hle : prob s (fun u => u i = b ∧ s.paVal i (s.solve u) = z) ≤
      prob s (fun u => s.solve u i = s.mech i z b ∧ s.paVal i (s.solve u) = z) :=
    prob_mono s fun u ⟨hb, hz⟩ => ⟨by rw [s.solve_eq u i, hz, hb], hz⟩
  have hpos' := lt_of_lt_of_le hpos hle
  refine ⟨hpos', ?_⟩
  have hc := cross s i j b z (fun x => if x = y then 1 else 0)
  have e1 : ∀ B : (Fin n → β) → Prop, prob s (fun u => s.solve u j = y ∧ B u) =
      exOn s (fun u => if s.solve u j = y then 1 else 0) B := by
    intro B
    unfold prob exOn
    refine ex_congr s fun u => ?_
    by_cases h1 : s.solve u j = y <;> by_cases h2 : B u <;> simp [h1, h2]
  unfold condProb
  rw [e1, e1, div_eq_div_iff hpos.ne' hpos'.ne']
  exact hc

-- If `E_i` is not a root cause of node `j`, conditioning on `E_i = b` beside the parents of `i`
-- does not change the conditional expectation of a function of `X_j`.
private theorem condExp_err_of_not_isRootCause {i j : Fin n} (hij : ¬IsRootCause s i j) (b : β)
    (z : s.pa i → α) (F : α → ℝ)
    (hpos : 0 < prob s (fun u => u i = b ∧ s.paVal i (s.solve u) = z)) :
    condExp s (fun u => F (s.solve u j)) (fun u => u i = b ∧ s.paVal i (s.solve u) = z) =
      condExp s (fun u => F (s.solve u j)) (fun u => s.paVal i (s.solve u) = z) := by
  have hB : ∀ u v : Fin n → β, (∀ k, k ≠ i → u k = v k) →
      (s.paVal i (s.solve u) = z ↔ s.paVal i (s.solve v) = z) := fun u v huv => by
    rw [paVal_congr s i huv]
  have hg : ∀ u v : Fin n → β, (∀ k, k ≠ i → u k = v k) →
      F (s.solve u j) = F (s.solve v j) := fun u v huv => by
    rw [solve_congr_of_not_isRootCause s hij huv]
  have hp := prob_err_and s i b hB
  rw [hp] at hpos
  have hw : (s.noise i).weights b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hpos; exact lt_irrefl _ hpos
  unfold condExp
  rw [exOn_err_and s i b hg hB, hp, mul_div_mul_left _ _ hw]

open Classical in
private theorem condProb_eq_condExp (j : Fin n) (y : α) (B : (Fin n → β) → Prop) :
    condProb s (fun u => s.solve u j = y) B =
      condExp s (fun u => (fun x => if x = y then (1 : ℝ) else 0) (s.solve u j)) B := by
  classical
  unfold condProb condExp
  congr 1
  unfold prob exOn
  refine ex_congr s fun u => ?_
  by_cases h1 : s.solve u j = y <;> by_cases h2 : B u <;> simp [h1, h2]

/-- **The conditional root causal effect from observed variables.** Let $\beta$ be a finite set, and
consider a Markovian structural causal model whose variables $X_0, \dots, X_{n-1}$, listed in a
topological order, take values in a set $\alpha$: each $X_k$ has a set
$\mathrm{pa}(k) \subseteq \{0, \dots, k - 1\}$ of parents and an error term $E_k$ with a law $\pi_k$
on $\beta$, the error terms are mutually independent, and $X_k = f_k(X_{\mathrm{pa}(k)}, E_k)$ for a
function $f_k$, where $X_{\mathrm{pa}(k)}$ is the family of the values of the parents of $X_k$. The
error terms determine all the variables. For events $A$ and $B$ of the error terms, $P(A)$ is the
probability of $A$ under the product of the laws $\pi_k$, and $P(A \mid B) = P(A \cap B)/P(B)$. The
error term $E_i$ is a root cause of $X_j$ when it is an ancestor of $X_j$ in the causal graph, with
an edge from each parent to its child, augmented by an edge $E_k \to X_k$ for every $k$: that is,
when $i = j$ or $X_i$ is an ancestor of $X_j$. Let $i$ and $j$ be nodes, $y \in \alpha$,
$b \in \beta$ and $z$ a family of values of the parents of $X_i$ with
$P(E_i = b, X_{\mathrm{pa}(i)} = z) > 0$, and let

$$\Delta = P(X_j = y \mid X_{\mathrm{pa}(i)} = z, E_i = b) -
P(X_j = y \mid X_{\mathrm{pa}(i)} = z)$$

be the conditional root causal effect of $E_i$ on $X_j$. Then

$$\Delta = P(X_j = y \mid X_{\mathrm{pa}(i)} = z, X_i = f_i(z, b)) -
P(X_j = y \mid X_{\mathrm{pa}(i)} = z),$$

and if $\Delta \ne 0$, then $E_i$ is a root cause of $X_j$.

Source: E. V. Strobl and E. Gamazon, "Discovering root causal genes with high-throughput
perturbations", eLife 13 (2025), RP100949, section "Materials and methods", subsection "Identifying
root causal genes", Propositions 1 and 2 and the conditional root causal effect $\Delta_i$, which
are stated there for the structural equation model (3) over gene expression levels and an outcome
$Y$; the statements for every variable $X_j$ and the proofs are derived here. -/
theorem condRootCausalEffect_eq (i j : Fin n) (y : α) (b : β) (z : s.pa i → α)
    (hpos : 0 < prob s (fun u => u i = b ∧ s.paVal i (s.solve u) = z)) :
    condProb s (fun u => s.solve u j = y) (fun u => u i = b ∧ s.paVal i (s.solve u) = z) -
        condProb s (fun u => s.solve u j = y) (fun u => s.paVal i (s.solve u) = z) =
      condProb s (fun u => s.solve u j = y)
          (fun u => s.solve u i = s.mech i z b ∧ s.paVal i (s.solve u) = z) -
        condProb s (fun u => s.solve u j = y) (fun u => s.paVal i (s.solve u) = z) ∧
    (condProb s (fun u => s.solve u j = y) (fun u => u i = b ∧ s.paVal i (s.solve u) = z) -
        condProb s (fun u => s.solve u j = y) (fun u => s.paVal i (s.solve u) = z) ≠ 0 →
      IsRootCause s i j) := by
  classical
  refine ⟨by rw [(condProb_errorTerm_eq s i j y b z hpos).2], fun hne => ?_⟩
  by_contra hij
  apply hne
  rw [condProb_eq_condExp, condProb_eq_condExp,
    condExp_err_of_not_isRootCause s hij b z (fun x => if x = y then (1 : ℝ) else 0) hpos, sub_self]

end RootCauses

/-! ### Real-valued variables -/

section RealValued

variable [Fintype β] (s : SCM ℝ β n)

/-- **The root causal strength from observed variables.** Let $\beta$ be a finite set, and consider
a Markovian structural causal model whose variables $X_0, \dots, X_{n-1}$, listed in a topological
order, take real values: each $X_k$ has a set $\mathrm{pa}(k) \subseteq \{0, \dots, k - 1\}$ of
parents and an error term $E_k$ with a law $\pi_k$ on $\beta$, the error terms are mutually
independent, and $X_k = f_k(X_{\mathrm{pa}(k)}, E_k)$ for a function $f_k$, where
$X_{\mathrm{pa}(k)}$ is the family of the values of the parents of $X_k$. The error terms determine
all the variables. For events $A$ and $B$ of the error terms, $P(A)$ is the probability of $A$ under
the product of the laws $\pi_k$, and, for an event $B$ with $P(B) > 0$, $\mathbb E(X_j \mid B)$ is
the expectation of $X_j$ on $B$ divided by $P(B)$. The error term $E_i$ is a root cause of $X_j$
when it is an ancestor of $X_j$ in the causal graph, with an edge from each parent to its child,
augmented by an edge $E_k \to X_k$ for every $k$: that is, when $i = j$ or $X_i$ is an ancestor of
$X_j$. Let $i$ and $j$ be nodes, $b \in \beta$ and $z$ a family of values of the parents of $X_i$
with $P(E_i = b, X_{\mathrm{pa}(i)} = z) > 0$, and let

$$\Gamma = \mathbb E(X_j \mid X_{\mathrm{pa}(i)} = z, E_i = b) -
\mathbb E(X_j \mid X_{\mathrm{pa}(i)} = z).$$

Then

$$\Gamma = \mathbb E(X_j \mid X_{\mathrm{pa}(i)} = z, X_i = f_i(z, b)) -
\mathbb E(X_j \mid X_{\mathrm{pa}(i)} = z),$$

the root causal strength $\Phi = |\Gamma|$ is the absolute value of the right-hand side, and if
$\Gamma \ne 0$, then $E_i$ is a root cause of $X_j$.

Source: E. V. Strobl and E. Gamazon, "Discovering root causal genes with high-throughput
perturbations", eLife 13 (2025), RP100949, section "Results", subsection "Definitions", Equation (1)
and the statement that $\Phi_i = 0$ when $E_i$ is not a cause of $Y$, and section "Materials and
methods", subsection "Identifying root causal genes", Proposition 2, which are stated there for the
structural equation model (3) over gene expression levels and an outcome $Y$; the statements for
every variable $X_j$ and the proofs are derived here. -/
theorem condRootCausalStrength_eq (i j : Fin n) (b : β) (z : s.pa i → ℝ)
    (hpos : 0 < prob s (fun u => u i = b ∧ s.paVal i (s.solve u) = z)) :
    condExp s (fun u => s.solve u j) (fun u => u i = b ∧ s.paVal i (s.solve u) = z) -
        condExp s (fun u => s.solve u j) (fun u => s.paVal i (s.solve u) = z) =
      condExp s (fun u => s.solve u j)
          (fun u => s.solve u i = s.mech i z b ∧ s.paVal i (s.solve u) = z) -
        condExp s (fun u => s.solve u j) (fun u => s.paVal i (s.solve u) = z) ∧
    |condExp s (fun u => s.solve u j) (fun u => u i = b ∧ s.paVal i (s.solve u) = z) -
        condExp s (fun u => s.solve u j) (fun u => s.paVal i (s.solve u) = z)| =
      |condExp s (fun u => s.solve u j)
          (fun u => s.solve u i = s.mech i z b ∧ s.paVal i (s.solve u) = z) -
        condExp s (fun u => s.solve u j) (fun u => s.paVal i (s.solve u) = z)| ∧
    (condExp s (fun u => s.solve u j) (fun u => u i = b ∧ s.paVal i (s.solve u) = z) -
        condExp s (fun u => s.solve u j) (fun u => s.paVal i (s.solve u) = z) ≠ 0 →
      IsRootCause s i j) := by
  have hpos' := (condProb_errorTerm_eq s i j 0 b z hpos).1
  have heq : condExp s (fun u => s.solve u j) (fun u => u i = b ∧ s.paVal i (s.solve u) = z) =
      condExp s (fun u => s.solve u j)
        (fun u => s.solve u i = s.mech i z b ∧ s.paVal i (s.solve u) = z) := by
    unfold condExp
    rw [div_eq_div_iff hpos.ne' hpos'.ne']
    exact cross s i j b z id
  refine ⟨by rw [heq], by rw [heq], fun hne => ?_⟩
  by_contra hij
  apply hne
  have := condExp_err_of_not_isRootCause s hij b z id hpos
  simp only [id] at this
  rw [this, sub_self]

end RealValued

end Domains.Biology.StatisticalGenetics.RootCausalGenes
