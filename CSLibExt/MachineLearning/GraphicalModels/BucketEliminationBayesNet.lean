/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.BucketElimination
public import CSLibExt.MachineLearning.GraphicalModels.MarkovFactorization
public import CSLibExt.MachineLearning.GraphicalModels.VariableElimination
public import CSLibExt.MachineLearning.Sampling.LikelihoodWeighting

/-!
# Bucket elimination on Bayesian networks with evidence

A Bayesian network `b : BayesNet α n` gives each node `k` the factor on `k` and its parents whose
value is the table entry `p_k (x_k | x_{pa k})` (`BayesNet.tableFactor`), with values in the
commutative semiring `(ℝ, +, ×)`. An observation `X_k = e_k` is the indicator factor `1[X_k = e_k]`
on `{k}` (`BucketElimination.Factor.indicator`, `BucketElimination.evidenceFactors`). Bucket
elimination on the tables and the indicators of the observed nodes computes the probability of the
observations; with the query values among them, this is the joint probability `P(x_Q, e)` of the
query values and the evidence.

## Main results

* `BayesNet.bucketElim_eq_evidenceProb`: for every ordering, bucket elimination on the tables and
  the indicators of `X_E = e` gives `P(X_E = e)`. Taking for `E` the query nodes `Q` together with
  the evidence nodes, and for `e` the query values on `Q`, gives `P(x_Q, e)`.
* `BayesNet.prod_pendingAt_eq_evidenceProb`: along an ordering that ranks an unobserved node `v`
  first, the factors left just before `v` is eliminated multiply, at an assignment `x`, to
  `P(X_v = x_v, X_E = e)`, the belief in `x_v` before normalization.
* `BayesNet.prod_pendingAt_eq_rootMessage`: when every node but the first has exactly one parent
  and an ordering ranks the first node first, the factors pending just before the first node agree
  with variable elimination on the tree model whose unary factors are the first node's
  table and the indicators and whose edge factors are the tables (`BayesNet.toTreeModel`,
  `TreeModel.rootMessage`, `TreeModel.rootMarginal_eq`).

## References

* R. Dechter, *Bucket elimination: a unifying framework for reasoning*, Artificial Intelligence
  113 (1999), 41-85: Section 4.1 and Fig. 17 (algorithm elim-bel; an observed variable is summed
  over its observed value only), Theorem 3 (p. 58), Section 4.3 (handling observations) and
  Section 9.1 (polytrees).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.GraphicalModels

open Finset

namespace BucketElimination

variable {V : Type*} {D : V → Type*} {R : Type*}

/-- **Indicator factor.** For a variable $v$ and a value $a$ of $v$, the factor on $\{v\}$ whose
value at an assignment $x$ is $1$ when $x_v = a$ and $0$ otherwise. -/
def Factor.indicator [Zero R] [One R] (v : V) (a : D v) [DecidableEq (D v)] : Factor D R where
  scope := {v}
  fn x := if x v = a then 1 else 0

/-- **Indicator factors are well scoped.** For a variable $v$ and a value $a$ of $v$, the
indicator factor of $x_v = a$ is well scoped. -/
theorem Factor.wellScoped_indicator [Zero R] [One R] (v : V) (a : D v) [DecidableEq (D v)] :
    (Factor.indicator v a : Factor D R).WellScoped := by
  intro x y h
  have hxy : x v = y v := h v (Finset.mem_coe.2 (Finset.mem_singleton_self v))
  simp only [Factor.indicator]
  rw [hxy]

/-- **Evidence factors.** For a set $E$ of nodes among $0, \dots, n - 1$ and values $e$, the
indicator factors of $x_k = e_k$ for the nodes $k \in E$, in increasing order of $k$. The values
of $e$ outside $E$ are not used. -/
def evidenceFactors [Zero R] [One R] {n : ℕ} {α : Type*} [DecidableEq α] (E : Finset (Fin n))
    (e : Fin n → α) : List (Factor (fun _ : Fin n => α) R) :=
  ((List.finRange n).filter (· ∈ E)).map fun k => Factor.indicator k (e k)

end BucketElimination

open BucketElimination

variable {α : Type*}

namespace BayesNet

section

variable {n : ℕ} (b : BayesNet α n)

/-- **Table factor of a node.** For a Bayesian network $b$ on the nodes $0, \dots, n - 1$ and a
node $k$, the factor whose scope is $k$ and its parents and whose value at an assignment $x$ is
the table entry $p_k(x_k \mid x_{\mathrm{pa}(k)})$. -/
def tableFactor (k : Fin n) : Factor (fun _ : Fin n => α) ℝ where
  scope := insert k (parentSet b.pa k)
  fn x := (b.cpt k (b.paVal k x)).weights (x k)

/-- **Table factors of a network.** The table factors of the nodes $0, \dots, n - 1$, in order. -/
def tableFactors : List (Factor (fun _ : Fin n => α) ℝ) :=
  List.ofFn b.tableFactor

/-- **Table factors are well scoped.** The table factor of every node of a Bayesian network is
well scoped. -/
theorem wellScoped_tableFactor (k : Fin n) : (b.tableFactor k).WellScoped := by
  intro x y h
  change (b.cpt k (b.paVal k x)).weights (x k) = (b.cpt k (b.paVal k y)).weights (y k)
  have hk : x k = y k := h k (Finset.mem_coe.2 (Finset.mem_insert_self k _))
  have hpa : b.paVal k x = b.paVal k y := by
    funext j
    apply h
    apply Finset.mem_coe.2
    apply Finset.mem_insert_of_mem
    unfold parentSet
    exact Finset.mem_map_of_mem _ j.2
  rw [hpa, hk]

private theorem ebn_a_ind_evidence [DecidableEq α] (E : Finset (Fin n)) (e x : Fin n → α) :
    ∀ l : List (Fin n),
      ((((l.filter (· ∈ E)).map fun k =>
        (Factor.indicator k (e k) : Factor (fun _ : Fin n => α) ℝ).fn x)).prod) =
        if ∀ k ∈ l, k ∈ E → x k = e k then (1 : ℝ) else 0 := by
  intro l
  induction l with
  | nil => simp
  | cons hd tl ih =>
    by_cases hE : hd ∈ E
    · have hfilter : ((hd :: tl).filter (· ∈ E)) = hd :: (tl.filter (· ∈ E)) := by
        simp [hE]
      rw [hfilter]
      simp only [List.map_cons, List.prod_cons, List.forall_mem_cons]
      rw [ih]
      simp only [Factor.indicator]
      split_ifs <;> simp_all
    · have hfilter : ((hd :: tl).filter (· ∈ E)) = tl.filter (· ∈ E) := by
        simp [hE]
      rw [hfilter]
      simp only [ih, List.forall_mem_cons]
      split_ifs <;> simp_all

private theorem ebn_a_prod_append [DecidableEq α] [Nonempty α] (E : Finset (Fin n))
    (e x : Fin n → α) :
    (((b.tableFactors ++ evidenceFactors E e).map
      fun f : Factor (fun _ : Fin n => α) ℝ => f.fn x).prod =
      b.joint x * (if ∀ k ∈ E, x k = e k then (1 : ℝ) else 0)) := by
  rw [List.map_append, List.prod_append]
  have htable : ((b.tableFactors.map fun f => f.fn x).prod) = b.joint x := by
    simp only [tableFactors, List.map_ofFn, List.prod_ofFn, Function.comp_def]
    rw [b.joint_eq_prod x]
    apply Finset.prod_congr rfl
    intro k _
    rfl
  have hev : (((evidenceFactors E e).map fun f => f.fn x).prod) =
      (if ∀ k ∈ E, x k = e k then (1 : ℝ) else 0) := by
    have h := ebn_a_ind_evidence E e x (List.finRange n)
    unfold evidenceFactors
    rw [List.map_map]
    simp only [Function.comp_def]
    rw [h]
    simp
  rw [htable, hev]

/-- **Sum-product of the tables and the evidence indicators.** Let $b$ be a Bayesian network with
values in a finite nonempty type, $E$ a set of nodes and $e$ values. The full marginal of the
table factors of $b$ together with the indicator factors of $x_k = e_k$ for $k \in E$ is the
probability $P(X_E = e_E)$. -/
theorem fullMarginal_eq_evidenceProb [Fintype α] [DecidableEq α] [Nonempty α]
    (E : Finset (Fin n)) (e : Fin n → α) :
    fullMarginal (b.tableFactors ++ evidenceFactors E e) = b.evidenceProb E e := by
  unfold fullMarginal evidenceProb
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  have h := ebn_a_prod_append b E e x
  rw [h]
  simp

private theorem ebn_a_mem_wellScoped [DecidableEq α] (E : Finset (Fin n)) (e : Fin n → α) :
    ∀ f ∈ b.tableFactors ++ evidenceFactors E e, f.WellScoped := by
  intro f hf
  simp only [List.mem_append] at hf
  rcases hf with hf | hf
  · simp only [tableFactors, List.mem_ofFn] at hf
    obtain ⟨i, hi⟩ := hf
    rw [← hi]
    exact wellScoped_tableFactor b i
  · simp only [evidenceFactors, List.mem_map] at hf
    obtain ⟨k, _, hk⟩ := hf
    rw [← hk]
    exact Factor.wellScoped_indicator _ _

/-- **Bucket elimination computes the probability of the observations, for every ordering.** Let
$b$ be a Bayesian network with values in a finite nonempty type, $E$ a set of nodes and $e$
values. For every ordering of the nodes and every assignment $x$, bucket elimination over
$(\mathbb{R}, +, \times)$ on the table factors of $b$ and the indicator factors of $x_k = e_k$ for
$k \in E$ gives $P(X_E = e_E)$. With $E$ the query nodes $Q$ together with the evidence nodes and
$e$ the query values on $Q$, this is $P(x_Q, e)$. Source: R. Dechter, *Bucket elimination: a
unifying framework for reasoning* (1999), Section 4.1 and Theorem 3 (p. 58). -/
theorem bucketElim_eq_evidenceProb [Fintype α] [DecidableEq α] [Nonempty α]
    (order : Fin n ≃ Fin n) (E : Finset (Fin n)) (e x : Fin n → α) :
    bucketElim order (b.tableFactors ++ evidenceFactors E e) x = b.evidenceProb E e := by
  have hF := ebn_a_mem_wellScoped b E e
  rw [bucketElim_eq_fullMarginal order hF x, fullMarginal_eq_evidenceProb]

/-- **Elimination from the query computes the probability of the query value and the evidence.**
Let $b$ be a Bayesian network with values in a finite nonempty type, $E$ a set of observed nodes
with values $e$, and $v \notin E$ a node ranked first by an ordering. For every assignment $x$,
the product at $x$ of the factors pending just before $v$ is eliminated, starting from the table
factors and the indicator factors of $x_k = e_k$ for $k \in E$, is $P(X_v = x_v, X_E = e_E)$: the
belief in $x_v$ given $e$ before normalization. Source: R. Dechter, *Bucket elimination: a
unifying framework for reasoning* (1999), Section 4.1, Fig. 17 and Theorem 3 (p. 58). -/
theorem prod_pendingAt_eq_evidenceProb [Fintype α] [DecidableEq α] [Nonempty α]
    (order : Fin n ≃ Fin n) {v : Fin n} (hv : ∀ u, order v ≤ order u) {E : Finset (Fin n)}
    (hvE : v ∉ E) (e x : Fin n → α) :
    ((pendingAt order (b.tableFactors ++ evidenceFactors E e) v).map fun f => f.fn x).prod =
      b.evidenceProb (insert v E) (Function.update e v (x v)) := by
  have hF := ebn_a_mem_wellScoped b E e
  rw [prod_pendingAt_eq_marginal order hF hv x]
  unfold evidenceProb
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  have hcond : (∀ k ∈ insert v E, y k = Function.update e v (x v) k) ↔
      (y v = x v ∧ ∀ k ∈ E, y k = e k) := by
    rw [Finset.forall_mem_insert]
    constructor
    · rintro ⟨hvv, hE⟩
      refine ⟨?_, ?_⟩
      · rwa [Function.update_self] at hvv
      · intro k hk
        have hkv : k ≠ v := ne_of_mem_of_not_mem hk hvE
        have hk2 := hE k hk
        rwa [Function.update_of_ne hkv] at hk2
    · rintro ⟨hvv, hE⟩
      refine ⟨?_, ?_⟩
      · rw [Function.update_self]
        exact hvv
      · intro k hk
        have hkv : k ≠ v := ne_of_mem_of_not_mem hk hvE
        rw [Function.update_of_ne hkv]
        exact hE k hk
  have hB := ebn_a_prod_append b E e y
  rw [hB, mul_ite, mul_one, mul_zero]
  simp only [hcond]
  by_cases h1 : y v = x v
  · simp only [h1]
    simp
  · simp only [h1]
    simp

end

section Tree

variable {n : ℕ} (b : BayesNet α (n + 1))

/-- **Tree model of a network with evidence.** For a Bayesian network $b$ on the nodes
$0, \dots, n$, a choice $p(k + 1) \in \{0, \dots, k\}$ of one parent of each node $k + 1$, and
observed nodes $E$ with values $e$: the pairwise tree model on the vertices $0, \dots, n$ in
which vertex $k + 1$ has parent $p(k + 1)$; the unary factor of vertex $i$ at value $a$ is the
table entry of node $0$ at $a$ when $i = 0$ (and $1$ otherwise), times $1[a = e_i]$ when
$i \in E$; and the factor of the edge between $k + 1$ and its parent at values $a$, $c$ is the
table entry of node $k + 1$ at $a$ when its parents take the value $c$. -/
noncomputable def toTreeModel [DecidableEq α] (par : (k : Fin n) → Fin (k + 1))
    (E : Finset (Fin (n + 1))) (e : Fin (n + 1) → α) : TreeModel α n where
  par := par
  unary i a := (if i = 0 then (b.cpt 0 (b.paVal 0 fun _ => a)).weights a else 1) *
    (if i ∈ E then (if a = e i then 1 else 0) else 1)
  pair k a c := (b.cpt k.succ fun _ => c).weights a

/-- **Weights of the tree model of a tree network.** Let $b$ be a Bayesian network on the nodes
$0, \dots, n$ in which every node $k + 1$ has exactly one parent $p(k + 1)$. For observed nodes
$E$ with values $e$ and every assignment $y$, the weight of $y$ in the tree model of $b$ is
$P(y)$ when $y$ agrees with $e$ on $E$ and $0$ otherwise. -/
theorem weight_toTreeModel [DecidableEq α] [Nonempty α] {par : (k : Fin n) → Fin (k + 1)}
    (hpa : ∀ k : Fin n, b.pa k.succ = {par k}) (E : Finset (Fin (n + 1)))
    (e y : Fin (n + 1) → α) :
    (b.toTreeModel par E e).weight y = if ∀ k ∈ E, y k = e k then b.joint y else 0 := by
    have h0eq : (fun j : b.pa 0 => y (Fin.castLE (0 : Fin (n + 1)).2.le j)) =
        b.paVal 0 fun _ => y 0 := by
      funext j
      exact Fin.elim0 j.val
    have hsucc : ∀ k : Fin n, (fun j : b.pa k.succ => y (Fin.castLE k.succ.2.le j)) =
        fun _ => y ((b.toTreeModel par E e).parent k) := by
      intro k
      funext j
      have heq : j.val = par k :=
        Finset.mem_singleton.mp (hpa k ▸ j.property)
      have h1 : (Fin.castLE k.succ.2.le j.val).val = j.val.val := rfl
      have h2 : ((b.toTreeModel par E e).parent k).val = (par k).val := rfl
      have h3 : j.val.val = (par k).val := congrArg Fin.val heq
      have hval : (Fin.castLE k.succ.2.le j.val).val =
          ((b.toTreeModel par E e).parent k).val := by
        rw [h1, h3, h2]
      have hfin : Fin.castLE k.succ.2.le j.val =
          (b.toTreeModel par E e).parent k :=
        Fin.ext hval
      exact congrArg y hfin
    rw [b.joint_eq_prod y, Fin.prod_univ_succ]
    unfold TreeModel.weight toTreeModel
    rw [h0eq]
    simp only [hsucc]
    rw [Finset.prod_mul_distrib]
    rw [Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ 0)]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_boole]
    rw [mul_assoc, mul_left_comm, mul_comm, mul_ite, mul_one, mul_zero]
    split_ifs with h <;> rfl

/-- **On a tree network, elimination from the root agrees with variable elimination on the
tree.** Let $b$ be a Bayesian network with values in a finite nonempty type on the nodes
$0, \dots, n$, in which every node $k + 1$ has exactly one parent $p(k + 1)$, and let an ordering
rank node $0$ first. For observed nodes $E$ with values $e$ and every assignment $x$, the product
at $x$ of the factors pending just before node $0$ is eliminated, starting from the table factors
and the indicator factors of $x_k = e_k$ for $k \in E$, is the root message at $x_0$ of the tree
model of $b$ with parents $p$, which by `TreeModel.rootMarginal_eq` is its unnormalized root
marginal. Source: R. Dechter, *Bucket elimination: a unifying framework for reasoning* (1999),
Section 9.1 (polytrees). -/
theorem prod_pendingAt_eq_rootMessage [Fintype α] [DecidableEq α] [Nonempty α]
    {par : (k : Fin n) → Fin (k + 1)} (hpa : ∀ k : Fin n, b.pa k.succ = {par k})
    (order : Fin (n + 1) ≃ Fin (n + 1)) (h0 : ∀ u, order 0 ≤ order u)
    (E : Finset (Fin (n + 1))) (e x : Fin (n + 1) → α) :
    ((pendingAt order (b.tableFactors ++ evidenceFactors E e) 0).map fun f => f.fn x).prod =
      (b.toTreeModel par E e).rootMessage (x 0) := by
  rw [prod_pendingAt_eq_marginal order (ebn_a_mem_wellScoped b E e) h0 x,
    ← TreeModel.rootMarginal_eq]
  refine Finset.sum_congr ?_ ?_
  · ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · intro y _
    rw [ebn_a_prod_append b E e y, weight_toTreeModel b hpa E e y, mul_ite, mul_one,
      mul_zero]

end Tree

end BayesNet

end Cslib.MachineLearning.GraphicalModels
