/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.HiddenMarkovForwardCounts
public import MathlibExt.Probability.MarkovChain.InhomogeneousForwardBackward
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Ring

/-!
# Forward-only and forward–backward counts with silent boundaries

Miklós and Meyer, *A linear memory algorithm for Baum-Welch training*, BMC Bioinformatics
6:231 (2005), Eqs. (1)–(7) and Theorems 1–2. We use the existing `StartEndHMM` paths,
forward sweeps and Baum–Welch updates. The backward boundary is the weight of entering End,
not one. Counts are **unnormalized**: neither the path identities nor their streaming
implementations divide by the sequence weight. The algebraic model allows arbitrary emission
weights. Setting both boundary states' emission weights to zero makes them silent at every
observed position; entry into End after the last observation is always silent.
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.ComputationalBiology.ForwardOnlyExpectedCounts

open MathlibExt.Probability.HiddenMarkovForwardCounts
open MathlibExt.Probability.InhomogeneousPathSums (backwardVec)

section Counts

variable {S O R : Type*} [CommSemiring R] [Fintype S] (h : StartEndHMM S O R) (x : ℕ → O)

/-- For a finite-state start/end HMM with transition weights $T$ and emission weights $E$ in a
commutative semiring and letters $x_1, x_2, \dots$, the backward weight $b_L(k, n)$ of a state $n$
at position $k$ for the length $L$ is $T_{n,\mathrm{End}}$ when $k \ge L$, and

$$b_L(k, n) = \sum_{m} T_{n,m}\, E_m(x_{k+1})\, b_L(k+1, m)$$

when $k < L$: it reads $x_{k+1}, \dots, x_L$ and then enters End without reading a letter. -/
def backwardWeight (L k : ℕ) : S → R :=
  backwardVec (fun t n m => h.trans n m * h.emit m (x (t + 1)))
    (fun n => h.trans n h.stop) (L - k) k

private theorem backward_step {L k : ℕ} (hk : k < L) (n : S) :
    backwardWeight h x L k n = ∑ m, h.trans n m * h.emit m (x (k + 1)) *
      backwardWeight h x L (k + 1) m := by
  simp only [backwardWeight, show L - k = (L - (k + 1)) + 1 by omega, backwardVec]

-- Pair a propagated count with the remaining suffix. After exchanging the two state sums,
-- the old counts are paired with the previous backward slice; only the new counts remain.
private theorem accumulate [DecidableEq S] (q : ℕ → S → R) (j : S) (a : ℕ → R)
    (initial : ∀ m, q 0 m = 0)
    (step : ∀ k m, q (k + 1) m = (∑ n, q k n * h.trans n m * h.emit m (x (k + 1))) +
      if m = j then a k else 0) (L : ℕ) :
    ∑ m, q L m * h.trans m h.stop =
      ∑ k ∈ Finset.range L, a k * backwardWeight h x L (k + 1) j := by
  have inv (r : ℕ) (hr : r ≤ L) : ∑ m, q r m * backwardWeight h x L r m =
      ∑ k ∈ Finset.range r, a k * backwardWeight h x L (k + 1) j := by
    induction r with
    | zero => simp [initial]
    | succ r ih =>
      have hlt : r < L := hr
      rw [Finset.sum_range_succ, ← ih hlt.le]
      simp only [step r, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      congr 1
      simp only [Finset.sum_mul, backward_step h x hlt, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by simp [mul_assoc]
  simpa [backwardWeight, backwardVec] using inv L le_rfl

variable [DecidableEq S]

/-- For a finite state type with decidable equality, a start/end HMM with transition weights $T$
and emission weights $E$ in a commutative semiring, letters $x_1, x_2, \dots$, states $i, j$ and a
length $L$, the count column of the transition sweep at every prefix length $k$ and state $l$ is
the sum of $p_k(z)\, n_{i,j}(z)$ over the state paths $z = (z_0, \dots, z_k)$ with
$z_0 = \mathrm{Start}$ and $z_k = l$, where $p_k(z)$ is the weight of $z$ and $n_{i,j}(z)$ its
number of $i \to j$ transitions, and the count of the finished sweep at $L$ is

$$\sum_{k=0}^{L-1} f(X_k, i)\, T_{i,j}\, E_j(x_{k+1})\, b_L(k+1, j)
  + [j = \mathrm{End}]\, f(X_L, i)\, T_{i,\mathrm{End}},$$

where $f(X_k, i)$ is the forward value (`forwardProb`) and $b_L$ the backward weight
(`backwardWeight`), which includes the silent last transition into End. No positivity or
normalization is required.

Source: I. Miklós and I. M. Meyer, BMC Bioinformatics 6 (2005) 231, Eq. (1) and Theorem 1
(Eqs. (3)–(4)). Their Eq. (1) sums over $k = 1, \dots, L$ with backward values started at End;
the form here, which also counts the transitions out of Start and writes the last transition
into End separately, is derived here. -/
theorem transitionSweep_spec (i j : S) (L : ℕ) :
    (∀ k l, (h.transSweep x i j k).2 l =
      ∑ z : Fin (k + 1) → S, if z 0 = h.start ∧ z (Fin.last k) = l then
        h.pathProb x k z * StartEndHMM.transCount i j k z else 0) ∧
    (h.transFinish i j (h.transSweep x i j L)).2 =
      (∑ k ∈ Finset.range L, h.forwardProb x k i * h.trans i j * h.emit j (x (k + 1)) *
        backwardWeight h x L (k + 1) j) +
      if j = h.stop then h.forwardProb x L i * h.trans i h.stop else 0 := by
  constructor
  · intro k l
    rw [h.transSweep_eq]
    rfl
  · rw [h.transFinish_transSweep]
    change h.seqTransPathSum x L i j = _
    rw [h.seqTransPathSum_eq, accumulate h x (h.transPathSum x i j) j _
      (h.transPathSum_zero x i j) (h.transPathSum_succ x i j) L]

/-- For a finite state type and an alphabet both with decidable equality, a start/end HMM with
commutative-semiring weights, letters $x_1, x_2, \dots$, a state $i$, a letter $y$ and a length
$L$, the count column of the emission sweep at every prefix length $k$ and state $l$ is the sum
of $p_k(z)\, c_{i,y}(z)$ over the state paths $z = (z_0, \dots, z_k)$ with $z_0 = \mathrm{Start}$
and $z_k = l$, where $p_k(z)$ is the weight of $z$ and $c_{i,y}(z)$ the number of positions
$r \in \{1, \dots, k\}$ with $z_r = i$ and $x_r = y$, and the count of the finished sweep at $L$ is

$$\sum_{t=1}^{L} [x_t = y]\, f(X_t, i)\, b_L(t, i),$$

where $f(X_t, i)$ is the forward value (`forwardProb`) and $b_L$ the backward weight
(`backwardWeight`); the silent last transition into End contributes weight but no emission. No
positivity or normalization is required.

Source: I. Miklós and I. M. Meyer, BMC Bioinformatics 6 (2005) 231, Eq. (2) and Theorem 2. -/
theorem emissionSweep_spec [DecidableEq O] (i : S) (y : O) (L : ℕ) :
    (∀ k l, (h.emitSweep x i y k).2 l =
      ∑ z : Fin (k + 1) → S, if z 0 = h.start ∧ z (Fin.last k) = l then
        h.pathProb x k z * StartEndHMM.emitCount x i y k z else 0) ∧
    (h.emitFinish (h.emitSweep x i y L)).2 = ∑ k ∈ Finset.range L,
      if x (k + 1) = y then h.forwardProb x (k + 1) i * backwardWeight h x L (k + 1) i
      else 0 := by
  constructor
  · intro k l
    rw [h.emitSweep_eq]
    rfl
  · rw [h.emitFinish_emitSweep]
    change h.seqEmitPathSum x L i y = _
    rw [h.seqEmitPathSum_eq, accumulate h x (h.emitPathSum x i y) i
      (fun k => if x (k + 1) = y then h.forwardProb x (k + 1) i else 0)
      (h.emitPathSum_zero x i y) (fun k m => by
        rw [h.emitPathSum_succ]
        by_cases hm : m = i <;> simp [hm]) L]
    simp only [ite_mul, zero_mul]

/-- For a finite-state start/end HMM with decidable state equality, transition weights $T$ and
emission weights $E$ in a commutative semiring and letters $x_1, x_2, \dots$, if
$E_{\mathrm{End}}(a) = 0$ for every letter $a$, then for every state $i$ and length $L$ the count
of the finished $i \to \mathrm{End}$ transition sweep is $f(X_L, i)\, T_{i,\mathrm{End}}$, where
$f(X_L, i)$ is the forward value. Derived here from I. Miklós and I. M. Meyer, BMC
Bioinformatics 6 (2005) 231, Eq. (4), whose term $\sum_n t_{i,\mathrm{End}}(X_L, n)\,
T_{n,\mathrm{End}}$ vanishes when End emits nothing. -/
theorem silentEnd_count (silent : ∀ a, h.emit h.stop a = 0) (i : S) (L : ℕ) :
    (h.transFinish i h.stop (h.transSweep x i h.stop L)).2 =
      h.forwardProb x L i * h.trans i h.stop := by
  simp [(transitionSweep_spec h x i h.stop L).2, silent]

/-- For a finite-state start/end HMM with decidable state equality, transition weights $T$ and
emission weights $E$ in a commutative semiring and letters $x_1, x_2, \dots$, if
$E_{\mathrm{Start}}(a) = 0$ for every letter $a$, then for every state $j$ and every
$L \in \mathbb{N}$ the count of the finished $\mathrm{Start} \to j$ transition sweep on
$x_1 \cdots x_{L+1}$ is $T_{\mathrm{Start},j}\, E_j(x_1)\, b_{L+1}(1, j)$, where $b_{L+1}$ is the
backward weight. Derived here from I. Miklós and I. M. Meyer, BMC Bioinformatics 6 (2005) 231,
Theorem 1 (Eqs. (3)–(4)); the sum in their Eq. (1), which starts at $k = 1$, has no such
term. -/
theorem silentStart_count (silent : ∀ a, h.emit h.start a = 0) (j : S) (L : ℕ) :
    (h.transFinish h.start j (h.transSweep x h.start j (L + 1))).2 =
      h.trans h.start j * h.emit j (x 1) * backwardWeight h x (L + 1) 1 j := by
  have hz (k : ℕ) : h.forwardProb x (k + 1) h.start = 0 := by
    simp [h.forwardProb_succ, silent]
  rw [(transitionSweep_spec h x h.start j (L + 1)).2, Finset.sum_range_succ']
  simp [hz, h.forwardProb_zero]

end Counts

section Training

variable {S O R I : Type*} [Fintype S] [DecidableEq S] [Semifield R] [Fintype I]
  (h : StartEndHMM S O R) (len : I → ℕ) (seq : I → ℕ → O)

/-- For a finite state type with decidable equality, a start/end HMM with transition weights $T$
and emission weights $E$ in a semifield, a finite indexed family of letter sequences $X_u$
(letters $x_{u,t}$ = `seq u t`, length $L_u$ = `len u`, total weight $P(X_u)$, forward values
$f_u(k, i)$ and backward weights $b_u = b_{L_u}$) and states $i, j$, the Baum–Welch transition
update is

$$T^{\mathrm{new}}_{i,j} = \frac{\sum_u m_u(j)/P(X_u)}{\sum_v \sum_u m_u(v)/P(X_u)},$$

where

$$m_u(v) = \sum_{k=0}^{L_u-1} f_u(k, i)\, T_{i,v}\, E_v(x_{u,k+1})\, b_u(k+1, v)
  + [v = \mathrm{End}]\, f_u(L_u, i)\, T_{i,\mathrm{End}}.$$

Division by zero gives $0$, the semifield's totalized division.

Source: I. Miklós and I. M. Meyer, BMC Bioinformatics 6 (2005) 231, Eq. (1). There the sum runs
over $k = 1, \dots, L$; the boundary terms here (the transitions out of Start and the last
transition into End) are derived here from their Theorem 1. -/
theorem baumWelchTrans_eq_forwardBackward (i j : S) :
    let mass := fun (u : I) (v : S) =>
      (∑ k ∈ Finset.range (len u), h.forwardProb (seq u) k i * h.trans i v *
        h.emit v (seq u (k + 1)) * backwardWeight h (seq u) (len u) (k + 1) v) +
        if v = h.stop then h.forwardProb (seq u) (len u) i * h.trans i h.stop else 0
    h.baumWelchTrans len seq i j = (∑ u, mass u j / h.seqProb (seq u) (len u)) /
      ∑ v, ∑ u, mass u v / h.seqProb (seq u) (len u) := by
  have eqn (u : I) (v : S) := (transitionSweep_spec h (seq u) i v (len u)).2
  simp only [StartEndHMM.transFinish_transSweep] at eqn
  simp only [StartEndHMM.baumWelchTrans, eqn]

/-- For finite state and letter types with decidable equality, a start/end HMM over a semifield, a
finite indexed family of letter sequences $X_u$ (letters $x_{u,t}$ = `seq u t`, length
$L_u$ = `len u`, total weight $P(X_u)$, forward values $f_u(t, i)$ and backward weights
$b_u = b_{L_u}$), a state $i$ and a letter $y$, the Baum–Welch emission update is

$$E^{\mathrm{new}}_i(y) = \frac{\sum_u m_u(y)/P(X_u)}{\sum_a \sum_u m_u(a)/P(X_u)}, \qquad
  m_u(a) = \sum_{t=1}^{L_u} [x_{u,t} = a]\, f_u(t, i)\, b_u(t, i).$$

Division by zero gives $0$, the semifield's totalized division.

Source: I. Miklós and I. M. Meyer, BMC Bioinformatics 6 (2005) 231, Eq. (2). -/
theorem baumWelchEmit_eq_forwardBackward [Fintype O] [DecidableEq O] (i : S) (y : O) :
    let mass := fun (u : I) (a : O) => ∑ k ∈ Finset.range (len u),
      if seq u (k + 1) = a then h.forwardProb (seq u) (k + 1) i *
        backwardWeight h (seq u) (len u) (k + 1) i else 0
    h.baumWelchEmit len seq i y = (∑ u, mass u y / h.seqProb (seq u) (len u)) /
      ∑ a, ∑ u, mass u a / h.seqProb (seq u) (len u) := by
  have eqn (u : I) (a : O) := (emissionSweep_spec h (seq u) i a (len u)).2
  simp only [StartEndHMM.emitFinish_emitSweep] at eqn
  simp only [StartEndHMM.baumWelchEmit, eqn]

end Training

/-! ## A materialized sparse sweep -/

/-- A count parameter on a state type $S$ and an alphabet $O$ selects either an ordered edge
$i \to j$ or a state $i$ and a letter $y$ read there (Miklós and Meyer, Theorems 1–2). -/
inductive CountParameter (S O : Type*) where
  /-- Count uses of the edge $i \to j$. -/
  | transition (i j : S)
  /-- Count readings of $y$ in state $i$. -/
  | emission (i : S) (y : O)

section Rolling

variable {M : ℕ} {O R : Type*} [CommSemiring R] [DecidableEq O]
  (h : StartEndHMM (Fin M) O R) (pred : Fin M → Finset (Fin M))
  (q : CountParameter (Fin M) O)

private def columns (p : Vector (R × R) M) : (Fin M → R) × (Fin M → R) :=
  (fun m => p[m].1, fun m => p[m].2)

/-- For a commutative-semiring start/end model on `Fin M` with transition weights $T$ and emission
weights $E$, an alphabet with decidable equality, predecessor sets $\mathrm{pred}(m)$, a count
parameter $q$, a letter $a$ and a vector $p$ of pairs $(p^f_n, p^t_n)$, the next vector has at
each state $m$ the pair $(f'_m, t'_m)$ with

$$f'_m = \Bigl(\sum_{n \in \mathrm{pred}(m)} p^f_n\, T_{n,m}\Bigr) E_m(a), \qquad
  t'_m = \Bigl(\sum_{n \in \mathrm{pred}(m)} p^t_n\, T_{n,m}\Bigr) E_m(a) + c_m,$$

where $c_m = [m = j]\, p^f_i\, T_{i,j}\, E_j(a)$ when $q$ counts the edge $i \to j$, and
$c_m = [m = i \wedge a = y]\, f'_m$ when $q$ counts readings of $y$ in $i$. Source: Miklós and
Meyer (2005), Eqs. (3), (6) and Theorem 2. -/
def sparseStep (a : O) (p : Vector (R × R) M) : Vector (R × R) M :=
  Vector.ofFn fun m =>
    let f := (∑ n ∈ pred m, p[n].1 * h.trans n m) * h.emit m a
    let t := (∑ n ∈ pred m, p[n].2 * h.trans n m) * h.emit m a
    let extra := match q with
      | .transition i j => if m = j then p[i].1 * h.trans i j * h.emit j a else 0
      | .emission i y => if m = i ∧ a = y then f else 0
    (f, t + extra)

/-- For a commutative-semiring start/end model on `Fin M`, letters with decidable equality,
predecessor sets `pred`, a count parameter $q$, letters $x_1, x_2, \dots$, a remaining length $r$,
an offset $k$ and an initial vector $p$, apply `sparseStep` with the letters
$x_{k+1}, \dots, x_{k+r}$ in order, starting from $p$; for $r = 0$ the result is $p$. Source:
Miklós and Meyer (2005), Theorems 1–2. -/
def scan (x : ℕ → O) : ℕ → ℕ → Vector (R × R) M → Vector (R × R) M
  | 0, _, p => p
  | r + 1, k, p => scan x r (k + 1) (sparseStep h pred q (x (k + 1)) p)

/-- For a commutative-semiring start/end model on `Fin M`, letters with decidable equality,
predecessor sets `pred`, a transition or emission parameter $q$, letters $x_1, x_2, \dots$ and a
length $L$, the forward and count columns that `scan` gives after $x_1, \dots, x_L$, starting from
the vector with forward value $[m = \mathrm{Start}]$ and count $0$ at each state $m$. Each new
vector is computed from the preceding vector and the current letter. Source: Miklós and Meyer
(2005), Theorems 1–2. -/
def rollingCounts (x : ℕ → O) (L : ℕ) : (Fin M → R) × (Fin M → R) :=
  let p := scan h pred q x L 0 (Vector.ofFn fun m => (if m = h.start then 1 else 0, 0))
  (fun m => p[m].1, fun m => p[m].2)

variable (support : ∀ n m, h.trans n m ≠ 0 → n ∈ pred m)

include support

omit [DecidableEq O] in
private theorem sum_pred (v : Fin M → R) (m : Fin M) (e : R) :
    (∑ n ∈ pred m, v n * h.trans n m) * e = ∑ n, v n * h.trans n m * e := by
  rw [Finset.sum_mul]
  refine Finset.sum_subset (Finset.subset_univ _) fun n _ hn => ?_
  have hz : h.trans n m = 0 := by
    by_contra hne
    exact hn (support n m hne)
  simp [hz]

private theorem columns_step (a : O) (p : Vector (R × R) M) :
    columns (sparseStep h pred q a p) = match q with
      | .transition i j => h.transStep i j a (columns p)
      | .emission i y => h.emitStep i y a (columns p) := by
  cases q with
  | transition i j =>
    apply Prod.ext <;> funext m <;>
      simp [columns, sparseStep, StartEndHMM.transStep, sum_pred h pred support]
  | emission i y =>
    apply Prod.ext <;> funext m <;> by_cases hm : m = i <;>
      simp [columns, sparseStep, StartEndHMM.emitStep, sum_pred h pred support, hm]

private def dense (x : ℕ → O) (k : ℕ) : (Fin M → R) × (Fin M → R) :=
  match q with
  | .transition i j => h.transSweep x i j k
  | .emission i y => h.emitSweep x i y k

private theorem scan_eq (x : ℕ → O) (r k : ℕ) (p : Vector (R × R) M)
    (hp : columns p = dense h q x k) : columns (scan h pred q x r k p) = dense h q x (k + r) := by
  induction r generalizing k p with
  | zero => exact hp
  | succ r ih =>
    rw [scan, show k + (r + 1) = k + 1 + r by omega]
    apply ih
    rw [columns_step h pred q support, hp]
    cases q <;> rfl

/-- For a commutative-semiring start/end model on `Fin M` with transition weights $T$, an alphabet
with decidable equality, predecessor sets with $n \in \mathrm{pred}(m)$ whenever $T_{n,m} \ne 0$,
letters $x_1, x_2, \dots$, a transition or emission parameter $q$ and a length $L$, the two
columns of `rollingCounts` equal the dense transition or emission sweep for $q$ at $L$. Source:
Miklós and Meyer (2005), Theorems 1–2. -/
theorem rollingCounts_eq (x : ℕ → O) (L : ℕ) :
    rollingCounts h pred q x L = match q with
      | .transition i j => h.transSweep x i j L
      | .emission i y => h.emitSweep x i y L := by
  have hi : columns (Vector.ofFn fun m => (if m = h.start then 1 else 0, (0 : R))) =
      dense h q x 0 := by
    cases q <;> apply Prod.ext <;> funext m <;>
      simp [columns, dense, StartEndHMM.transSweep, StartEndHMM.emitSweep]
  have result := scan_eq h pred q support x L 0 _ hi
  cases q <;> simpa only [rollingCounts, columns, Nat.zero_add, dense] using result

end Rolling

/-! ## Resource counts for the rolling-slice schedule

Count state updates and predecessor visits, assuming constant-time indexed access, semiring
operations and an already stored topology. At each site `sparseStep` makes two passes over
each state's predecessor list. Old and new slices each hold one forward and one count value.
In a `(d+1)`-dimensional grid, one slice indexes the other `d` coordinates. The parallel span
counts one pass per batch, not the sum of work across workers. Inputs and outputs are excluded.
-/

/-- One site's visits for predecessor sets $\mathrm{pred}(m)$ on `Fin M`: one update for each
state $m$, and two visits (forward and count) for each listed predecessor
$n \in \mathrm{pred}(m)$. -/
abbrev SiteVisit {M : ℕ} (pred : Fin M → Finset (Fin M)) :=
  Fin M ⊕ ((Σ m : Fin M, {n // n ∈ pred m}) × Bool)

private theorem visits_le {M D : ℕ} (pred : Fin M → Finset (Fin M))
    (fanout : ∀ n, (Finset.univ.filter fun m => n ∈ pred m).card ≤ D) :
    Fintype.card (SiteVisit pred) ≤ M * (1 + 2 * D) := by
  have edges := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := Finset.univ) (t := Finset.univ) (r := fun n m => n ∈ pred m)
  have below (m : Fin M) : Finset.univ.bipartiteBelow (fun n m => n ∈ pred m) m = pred m := by
    ext n
    simp [Finset.bipartiteBelow]
  simp only [below, Finset.bipartiteAbove] at edges
  have he : ∑ m, (pred m).card ≤ M * D := by
    rw [← edges]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun n _ => fanout n)
  simp only [SiteVisit, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_sigma,
    Fintype.card_coe, Fintype.card_bool]
  calc M + (∑ m, (pred m).card) * 2 ≤ M + (M * D) * 2 := by gcongr
    _ = M * (1 + 2 * D) := by ring

/-- Let $L, d, T, E \in \mathbb{N}$ and $c > 0$, let $\mathrm{pred}$ be predecessor sets on
`Fin M` in which every state lies in at most $D$ of the sets (outgoing degree at most $D$), write
$[n] = \{0, \dots, n - 1\}$, and let $b = \lceil (T + E)/c \rceil$, computed as
$\lfloor (T + E + c - 1)/c \rfloor$. Then:

* $b \le r$ if and only if $T + E \le r c$, for every $r$, so $b$ is the least number of batches
  of $c$ parameters that covers $T + E$ parameters;
* the index type $\{0, 1\}^2 \times [L]^d \times [M] \times [c]$ (two double-column buffers) has
  $4 L^d M c$ elements;
* the index type $[\lfloor \log_2 L \rfloor + 1] \times [L]^d \times [M]$ (one state column per
  binary checkpoint level, with $\lfloor \log_2 0 \rfloor$ read as $0$) has
  $(\lfloor \log_2 L \rfloor + 1)\, L^d M$ elements;
* the index type of visits, by batch in $[b]$, site of the $(d+1)$-dimensional grid $[L]^{d+1}$
  and `SiteVisit`, has at most $b\, L^{d+1} M (1 + 2D)$ elements.

The theorem counts these index types only: it does not prove that a multidimensional HMM sweep
realizes this traversal, and the algorithmic complexity corollary remains open here. The counts
are derived here; I. Miklós and I. M. Meyer, BMC Bioinformatics 6 (2005) 231 (Methods and
results, after Theorem 2, and Discussion) give only asymptotic memory and time requirements, in
another form, which this theorem does not prove. -/
theorem rollingSchedule_bounds {M D : ℕ} (pred : Fin M → Finset (Fin M))
    (fanout : ∀ n, (Finset.univ.filter fun m => n ∈ pred m).card ≤ D)
    (L d T E c : ℕ) (hc : 0 < c) :
    let b := (T + E + c - 1) / c
    (∀ r, b ≤ r ↔ T + E ≤ r * c) ∧
    Fintype.card (Bool × Bool × (Fin d → Fin L) × Fin M × Fin c) = 4 * L ^ d * M * c ∧
    Fintype.card (Fin (L.log2 + 1) × (Fin d → Fin L) × Fin M) = (L.log2 + 1) * L ^ d * M ∧
    Fintype.card (Fin b × (Fin (d + 1) → Fin L) × SiteVisit pred) ≤
      b * L ^ (d + 1) * M * (1 + 2 * D) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hc, Nat.succ_mul]
    omega
  · simp
    ring
  · simp [mul_assoc]
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    calc _ ≤ (T + E + c - 1) / c * (L ^ (d + 1) * (M * (1 + 2 * D))) := by
            gcongr
            exact visits_le pred fanout
      _ = _ := by ring

end Domains.Biology.ComputationalBiology.ForwardOnlyExpectedCounts
