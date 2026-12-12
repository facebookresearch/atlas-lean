/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Card
public import MathlibExt.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Associated Stirling–Eulerian numbers

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated Stirling Eulerian
  Numbers and Their $q$-Analogues*, Journal of Integer Sequences 28 (2025), Article 25.5.7,
  Section 1 for the excedance statistic.
-/

namespace MetaMathlibExt

@[expose]
public section

/-- **Number of excedances.** For a permutation $\sigma$ of $\{0, 1, \dots, n-1\}$, an excedance
of $\sigma$ is a point $i$ with $\sigma(i) > i$, and the excedance count $e(\sigma)$ is the number
of excedances of $\sigma$.

Source: Concept `jis_term_6573e30b9007548081ca6e28`; source JIS VOL28/Rakotoson/rakoto12.tex
Lines 130-132; URL https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.tex. -/
def excedanceCount (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => i < σ i)).card

/-- The excedance count is the sum of the indicators of the excedance positions. -/
theorem excedanceCount_eq_sum (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    excedanceCount n σ = ∑ i : Fin n, if i < σ i then 1 else 0 := by
  simp [excedanceCount, Finset.sum_boole]

/-- **Permutations with all cycles of length at most $r$.** A permutation $\sigma$ of
$\{0, 1, \dots, n-1\}$ is an $r$-minus-associated cycle permutation when every cycle of $\sigma$,
fixed points counted as cycles of length one, has length at most $r$: every fixed point of
$\sigma$ forces $1 \le r$, and every cycle of $\sigma$ of length at least $2$ has length at most
$r$. For $n = 0$ the empty permutation qualifies for every $r$.

Source: Concept `jis_term_6573e30b9007548081ca6e28`; source JIS VOL28/Rakotoson/rakoto12.tex
Lines 106-108 and Lines 257-259;
URL https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.tex. -/
def IsRMinusAssociatedCyclePerm (r n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ i, σ i = i → 1 ≤ r) ∧ ∀ m ∈ σ.cycleType.toFinset, m ≤ r

/-- **Permutations with all cycles longer than $r$.** A permutation $\sigma$ of
$\{0, 1, \dots, n-1\}$ is an $r$-associated cycle permutation when every cycle of $\sigma$, fixed
points counted as cycles of length one, has length greater than $r$: every fixed point of $\sigma$
forces $r < 1$, and every cycle of $\sigma$ of length at least $2$ has length greater than $r$.
For $n = 0$ the empty permutation qualifies for every $r$.

Source: Concept `jis_term_6573e30b9007548081ca6e28`; source JIS VOL28/Rakotoson/rakoto12.tex
Lines 106-108 and Lines 653-657;
URL https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.tex. -/
def IsRAssociatedCyclePerm (r n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ i, σ i = i → r < 1) ∧ ∀ m ∈ σ.cycleType.toFinset, r < m

instance (r n : ℕ) : DecidablePred (IsRMinusAssociatedCyclePerm r n) :=
  fun σ => by unfold IsRMinusAssociatedCyclePerm; infer_instance

instance (r n : ℕ) : DecidablePred (IsRAssociatedCyclePerm r n) :=
  fun σ => by unfold IsRAssociatedCyclePerm; infer_instance

/-- **$r$-minus-associated Stirling Eulerian numbers.** For natural numbers $r$, $n$ and
$m$, the $r$-minus-associated Stirling Eulerian number is the number of permutations $\sigma$ of
$\{0, \dots, n-1\}$ all of whose cycles, fixed points counted as cycles of length $1$, have
length at most $r$, and that have exactly $m$ excedances, that is, exactly $m$ indices $i$ with
$\sigma(i) > i$.

Source: Concept `jis_term_6573e30b9007548081ca6e28`; source JIS VOL28/Rakotoson/rakoto12.tex
Lines 257-259; URL https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.tex. -/
def rMinusAssociatedStirlingEulerian (r n m : ℕ) : ℕ :=
  ((Finset.univ.filter (IsRMinusAssociatedCyclePerm r n)).filter
    (fun σ => excedanceCount n σ = m)).card

/-- **$r$-associated Stirling Eulerian numbers.** For natural numbers $r$, $n$ and $m$, the
$r$-associated Stirling Eulerian number $A^{r}_{n,m}$ is the number of permutations $\sigma$ of
$\{0, \dots, n-1\}$ all of whose cycles, fixed points counted as cycles of length $1$, have
length greater than $r$, and that have exactly $m$ excedances, that is, exactly $m$ indices $i$
with $\sigma(i) > i$.

Source: Concept `jis_term_6573e30b9007548081ca6e28`; source JIS VOL28/Rakotoson/rakoto12.tex
Lines 653-657; URL https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.tex. -/
def rAssociatedStirlingEulerian (r n m : ℕ) : ℕ :=
  ((Finset.univ.filter (IsRAssociatedCyclePerm r n)).filter
    (fun σ => excedanceCount n σ = m)).card

/-- **Circular Eulerian numbers.** For natural numbers $n$ and $m$, the circular Eulerian number
$C_{n,m}$ is the number of permutations $\sigma$ of $\{0, 1, \dots, n-1\}$ such that $n \ge 1$,
all points lie in a single cycle of $\sigma$ (for any two points $i$ and $j$ there is an integer
$k$ with $\sigma^k(i) = j$), and $\sigma$ has exactly $m$ excedances, that is, exactly $m$ points
$i$ with $\sigma(i) > i$. In particular $C_{0,m} = 0$ for every $m$, and the identity permutation
of a single point counts as circular.

For $n \ge 2$ the permutations with a single cycle through all points are exactly the $n$-cycles.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorems 5 and 6 (excedance distribution `C_n(x)` over
circular permutations, `C_{1,0} = 1`). -/
def circularEulerian (n m : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
    (0 < n ∧ ∀ i j : Fin n, σ.SameCycle i j) ∧
      excedanceCount n σ = m)).card

/-- **Small circular Eulerian numbers.** Writing $C_{n,m}$ for the circular Eulerian number, we have
$C_{0,0} = 0$, $C_{1,0} = 1$, $C_{3,1} = 1$ and $C_{3,2} = 1$.

Of the two cyclic permutations of $\{1, 2, 3\}$, $1 \mapsto 3 \mapsto 2 \mapsto 1$ has one
excedance and $1 \mapsto 2 \mapsto 3 \mapsto 1$ has two.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 5. -/
theorem circularEulerian_small :
    circularEulerian 0 0 = 0 ∧ circularEulerian 1 0 = 1 ∧ circularEulerian 3 1 = 1 ∧
      circularEulerian 3 2 = 1 := by
  decide

/-- **Circular permutations are the full cycles.** Let $n \ge 2$ and let $\sigma$ be a
permutation of $\{0, \dots, n-1\}$. Any two points $i$ and $j$ lie in the same cycle of
$\sigma$ (that is, $j = \sigma^k(i)$ for some integer $k$) if and only if $\sigma$ is a cycle,
meaning that it moves some point and any two points it moves lie in the same cycle, and
$\sigma$ moves every point.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorems 5 and 6 (circular permutations). -/
theorem sameCycle_all_iff_isCycle_support_eq_univ {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    (∀ i j : Fin n, σ.SameCycle i j) ↔ σ.IsCycle ∧ σ.support = Finset.univ := by
  constructor
  · intro hall
    obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
      by_contra h
      push Not at h
      have h1 : σ = 1 := Equiv.ext h
      have h01 := hall ⟨0, by omega⟩ ⟨1, by omega⟩
      rw [h1, Equiv.Perm.sameCycle_one] at h01
      exact absurd (congrArg Fin.val h01) (by simp)
    refine ⟨⟨x, hx, fun y _ => hall x y⟩, ?_⟩
    ext y
    simp only [Finset.mem_univ, iff_true, Equiv.Perm.mem_support]
    exact fun hy => hx (((hall x y).apply_eq_self_iff).mpr hy)
  · rintro ⟨hc, hs⟩ i j
    have hmov : ∀ z, σ z ≠ z := fun z => Equiv.Perm.mem_support.mp (hs ▸ Finset.mem_univ z)
    exact hc.sameCycle (hmov i) (hmov j)

/-- **Permutations with all cycles of length $r$.** A permutation $\sigma$ of
$\{0, 1, \dots, n-1\}$ is an $r$-cycle permutation when every cycle of $\sigma$, fixed points
counted as cycles of length one, has exactly $r$ elements: for every point $i$, exactly $r$
points $j$ satisfy $\sigma^k(i) = j$ for some integer $k$. For $n = 0$ the condition holds for
every $r$.

These are the paper's $(r)$-cycle permutations, the set $S_n^r$ of Corollary 25.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorems 20-23 and Corollaries 24-26. -/
def IsRCyclePerm (r n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, (Finset.univ.filter (σ.SameCycle i)).card = r

instance (r n : ℕ) : DecidablePred (IsRCyclePerm r n) :=
  fun σ => by unfold IsRCyclePerm; infer_instance

section

open Equiv Equiv.Perm

-- Working with the orbit rather than the support also accounts for fixed points.
private noncomputable def orbitFinset {α : Type*} [Fintype α] (p : Perm α) (x : α) :
    Finset α := by
  classical
  exact Finset.univ.filter (p.SameCycle x)

private theorem mem_orbitFinset {α : Type*} [Fintype α] {p : Perm α} {x y : α} :
    y ∈ orbitFinset p x ↔ p.SameCycle x y := by
  classical
  simp [orbitFinset]

private theorem orbitFinset_eq_singleton {α : Type*} [Fintype α]
    {p : Perm α} {x : α} (hx : p x = x) : orbitFinset p x = {x} := by
  ext y
  rw [mem_orbitFinset, Finset.mem_singleton]
  exact ⟨fun h => (h.eq_of_left hx).symm, fun h => h.symm.sameCycle p⟩

private theorem orbitFinset_eq_support {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {x : α} (hx : p x ≠ x) : orbitFinset p x = (p.cycleOf x).support := by
  ext y
  rw [mem_orbitFinset, mem_support_cycleOf_iff]
  exact ⟨fun h => ⟨h, mem_support.mpr hx⟩, And.left⟩

/-- For a permutation `σ` of a finite type with decidable equality and any predicate `P` on natural
numbers, `P` holds for every cycle length in `σ.cycleType` if and only if it holds for the orbit
size of every point that `σ` moves. -/
private theorem forall_cycleType_iff_forall_orbit_card {α : Type*} [Fintype α] [DecidableEq α]
    (P : ℕ → Prop) (σ : Perm α) :
    (∀ k ∈ σ.cycleType, P k) ↔ ∀ x, σ x ≠ x → P (orbitFinset σ x).card := by
  constructor
  · intro h x hx
    rw [orbitFinset_eq_support hx]
    apply h
    rw [cycleType_def, Multiset.mem_map]
    exact ⟨σ.cycleOf x, Finset.mem_val.mpr
      (cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hx)), rfl⟩
  · intro h k hk
    rw [cycleType_def, Multiset.mem_map] at hk
    obtain ⟨c, hc, rfl⟩ := hk
    have hc' : c ∈ σ.cycleFactorsFinset := Finset.mem_val.mp hc
    obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hc').1.nonempty_support
    have hσ : σ x ≠ x := mem_support.mp (mem_cycleFactorsFinset_support_le hc' hx)
    simpa only [Function.comp_apply, cycle_is_cycleOf hx hc', ← orbitFinset_eq_support hσ]
      using h x hσ

end

/-- **Cycle-type characterization of $r$-cycle permutations.** A permutation $\sigma$ of
$\{0, 1, \dots, n-1\}$ has all its cycles, fixed points counted as cycles of length one, of length
exactly $r$ if and only if every fixed point of $\sigma$ forces $r = 1$ and every cycle of $\sigma$
of length at least $2$ has length exactly $r$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorems 20-23 (cycle lengths of `(r)`-cycle permutations). -/
theorem isRCyclePerm_iff {r n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsRCyclePerm r n σ ↔ (∀ i, σ i = i → r = 1) ∧ ∀ k ∈ σ.cycleType, k = r := by
  have h : IsRCyclePerm r n σ ↔ ∀ i, (orbitFinset σ i).card = r := by
    unfold IsRCyclePerm orbitFinset
    congr!
  rw [h, forall_cycleType_iff_forall_orbit_card (· = r), ← forall_and]
  refine forall_congr' fun i => ?_
  by_cases hi : σ i = i
  · simp [hi, orbitFinset_eq_singleton hi, eq_comm]
  · simp [hi]

/-- **$r$-cycle Stirling Eulerian numbers.** For natural numbers $r$, $n$ and $m$, the number
$A^{(r)}_{n,m}$ is the number of permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose
cycles, fixed points counted as cycles of length $1$, have length exactly $r$, and that have
exactly $m$ excedances, that is, exactly $m$ indices $i$ with $\sigma(i) > i$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorems 20 and 21. -/
def rCycleStirlingEulerian (r n m : ℕ) : ℕ :=
  ((Finset.univ.filter (IsRCyclePerm r n)).filter (fun σ => excedanceCount n σ = m)).card

/-- **Small $r$-cycle Stirling Eulerian numbers.** Write $A^{(r)}_{n,m}$ for the number of
permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles, fixed points counted as
cycles of length $1$, have length exactly $r$, and that have exactly $m$ excedances (indices $i$
with $\sigma(i) > i$). Then $A^{(2)}_{0,0} = 1$ (the empty permutation), $A^{(2)}_{2,1} = 1$
(the transposition), $A^{(2)}_{3,1} = 0$, and $A^{(3)}_{3,1} = A^{(3)}_{3,2} = 1$ (the two
$3$-cycles).

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 20 and Corollary 25. -/
theorem rCycleStirlingEulerian_small :
    rCycleStirlingEulerian 2 0 0 = 1 ∧ rCycleStirlingEulerian 2 2 1 = 1 ∧
      rCycleStirlingEulerian 2 3 1 = 0 ∧ rCycleStirlingEulerian 3 3 1 = 1 ∧
      rCycleStirlingEulerian 3 3 2 = 1 := by
  decide

/-- **Excedance and cycle generating function of a permutation family.** Let $R$ be a
commutative $\mathbb{Q}$-algebra, let $x, q \in R$, and for each $n$ let $P_n$ be a set of
permutations of $\{0, 1, \dots, n-1\}$. The excedance and cycle exponential generating function
of the family $(P_n)$ is the formal power series in $u$ over $R$

$$\sum_{n \ge 0} \frac{1}{n!} \Big(\sum_{\sigma \in P_n} x^{e(\sigma)} q^{c(\sigma)}\Big) u^n,$$

where $e(\sigma)$ is the number of excedances of $\sigma$ (points $i$ with $\sigma(i) > i$) and
$c(\sigma)$ its number of cycles, fixed points counted as cycles of length one.

With $q = 1$ this is the paper's $P(x, u)$, and for general $q$ its $q$-analogue $P(q, x, u)$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 6 and Corollary 43 (the series `C(x,u)` and
`A_k(x,u)`), Corollary 24 (the weight `x^{e(π)} q^{c(π)}`). -/
noncomputable def permExcedanceCycleEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (P : ∀ n, Equiv.Perm (Fin n) → Prop) [∀ n, DecidablePred (P n)] (x q : R) :
    PowerSeries R :=
  PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) •
    ∑ σ ∈ Finset.univ.filter (P n), x ^ excedanceCount n σ * q ^ cycleQuotientCount σ

/-- **Coefficients of the excedance and cycle generating function.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, let $x, q \in R$, and for each $n$ let $P_n$ be a set of permutations of
$\{0, 1, \dots, n-1\}$. For every $n \ge 0$, the coefficient of $u^n$ in the excedance and cycle
exponential generating function of the family $(P_n)$ is
$\frac{1}{n!} \sum_{\sigma \in P_n} x^{e(\sigma)} q^{c(\sigma)}$, where $e(\sigma)$ is the number
of excedances of $\sigma$ and $c(\sigma)$ its number of cycles, fixed points counted as cycles of
length one.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 6. -/
theorem coeff_permExcedanceCycleEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (P : ∀ n, Equiv.Perm (Fin n) → Prop) [∀ n, DecidablePred (P n)] (x q : R) (n : ℕ) :
    PowerSeries.coeff n (permExcedanceCycleEGF P x q) = ((n.factorial : ℚ)⁻¹) •
      ∑ σ ∈ Finset.univ.filter (P n), x ^ excedanceCount n σ * q ^ cycleQuotientCount σ := by
  simp [permExcedanceCycleEGF]

/-- **Constant coefficient of the generating function of all permutations.** Let $R$ be a
commutative $\mathbb{Q}$-algebra and let $x, q \in R$. In the excedance and cycle exponential
generating function of the family of all permutations, the coefficient of $u^0$ is $1$.

The only permutation of the empty set has no excedance and no cycle.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 6. -/
theorem coeff_zero_permExcedanceCycleEGF_true {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) :
    PowerSeries.coeff 0 (permExcedanceCycleEGF (fun _ _ => True) x q) = 1 := by
  rw [coeff_permExcedanceCycleEGF]
  have he : excedanceCount 0 (1 : Equiv.Perm (Fin 0)) = 0 := by decide
  have hc : cycleQuotientCount (1 : Equiv.Perm (Fin 0)) = 0 := by
    rw [cycleQuotientCount_eq]; simp
  simp [Finset.univ_unique, he, hc]

section

open Equiv Equiv.Perm

private theorem orbitFinset_map {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (p : Perm α) (q : Perm β) (he : ∀ x, e (p x) = q (e x)) (x : α) :
    (orbitFinset p x).map e = orbitFinset q (e x) := by
  have hpow (k : ℕ) (y : α) : e ((p ^ k) y) = (q ^ k) (e y) := by
    induction k with
    | zero => simp
    | succ k ih => simp only [pow_succ', mul_apply, he, ih]
  ext y
  simp only [Finset.mem_map, mem_orbitFinset]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨k, hk⟩ := hz.exists_nat_pow_eq
    exact ⟨(k : ℤ), by rw [zpow_natCast, ← hpow, hk]⟩
  · intro hy
    obtain ⟨k, hk⟩ := hy.exists_nat_pow_eq
    exact ⟨(p ^ k) x, ⟨(k : ℤ), by rw [zpow_natCast]⟩, (hpow k x).trans hk⟩

private theorem associated_iff_orbitFinset (r n : ℕ) (p : Perm (Fin n)) :
    IsRAssociatedCyclePerm r n p ↔ ∀ x, r < (orbitFinset p x).card := by
  rw [IsRAssociatedCyclePerm]
  simp only [Multiset.mem_toFinset]
  rw [forall_cycleType_iff_forall_orbit_card (r < ·), ← forall_and]
  refine forall_congr' fun x => ?_
  by_cases hx : p x = x
  · simp [hx, orbitFinset_eq_singleton hx]
  · simp [hx]

private theorem circular_excedance_pos {n : ℕ} (hn : 2 ≤ n) (p : Perm (Fin n))
    (hp : ∀ x y, p.SameCycle x y) : 0 < excedanceCount n p := by
  let x : Fin n := ⟨0, by omega⟩
  have hs := (sameCycle_all_iff_isCycle_support_eq_univ hn p).mp hp
  have hx : p x ≠ x := mem_support.mp (hs.2 ▸ Finset.mem_univ x)
  apply Finset.card_pos.mpr
  refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩⟩
  change x.val < (p x).val
  by_contra! h
  apply hx
  apply Fin.ext
  exact Nat.le_antisymm h (Nat.zero_le _)

-- The chosen labels specify the block containing the largest point.
private def markedBlock {n : ℕ} (t : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert (Fin.last n) (t.map Fin.castSuccEmb)

private theorem last_notMem_map_castSucc {n : ℕ} (t : Finset (Fin n)) :
    Fin.last n ∉ t.map Fin.castSuccEmb := by
  simp [Finset.mem_map, Fin.castSucc_ne_last]

private theorem markedBlock_card {n : ℕ} (t : Finset (Fin n)) :
    (markedBlock t).card = t.card + 1 := by
  rw [markedBlock, Finset.card_insert_of_notMem (last_notMem_map_castSucc t), Finset.card_map]

private theorem markedBlock_compl_card {n : ℕ} (t : Finset (Fin n)) :
    (markedBlock t)ᶜ.card = n - t.card := by
  rw [Finset.card_compl, Fintype.card_fin, markedBlock_card]
  omega

private theorem castSucc_mem_markedBlock {n : ℕ} (t : Finset (Fin n)) (x : Fin n) :
    x.castSucc ∈ markedBlock t ↔ x ∈ t := by
  simp [markedBlock, Fin.castSucc_ne_last]

private theorem last_mem_markedBlock {n : ℕ} (t : Finset (Fin n)) :
    Fin.last n ∈ markedBlock t := Finset.mem_insert_self _ _

private noncomputable def blockLabel {n : ℕ} (p : Perm (Fin (n + 1))) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => p.SameCycle (Fin.last n) x.castSucc

private theorem markedBlock_label {n : ℕ} (p : Perm (Fin (n + 1))) :
    markedBlock (blockLabel p) = orbitFinset p (Fin.last n) := by
  ext x
  refine Fin.lastCases ?_ (fun y => ?_) x
  · exact iff_of_true (last_mem_markedBlock _) (mem_orbitFinset.mpr (SameCycle.refl _ _))
  · classical
    simp [castSucc_mem_markedBlock, blockLabel, mem_orbitFinset]

private theorem markedBlock_injective {n : ℕ} :
    Function.Injective (markedBlock : Finset (Fin n) → Finset (Fin (n + 1))) := by
  intro s t h
  ext i
  rw [← castSucc_mem_markedBlock, h, castSucc_mem_markedBlock]

-- Increasing relabeling preserves comparisons, and each block acts trivially on the other.
private noncomputable def spliceBlocks {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Perm (Fin a)) (q : Perm (Fin b)) : Perm (Fin N) :=
  p.viaEmbedding (s.orderEmbOfFin ha).toEmbedding *
    q.viaEmbedding (sᶜ.orderEmbOfFin hb).toEmbedding

private theorem spliceBlocks_left {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Perm (Fin a)) (q : Perm (Fin b)) (x : Fin a) :
    spliceBlocks s ha hb p q (s.orderEmbOfFin ha x) = s.orderEmbOfFin ha (p x) := by
  have hx : s.orderEmbOfFin ha x ∉ Set.range (sᶜ.orderEmbOfFin hb).toEmbedding := by
    change s.orderEmbOfFin ha x ∉ Set.range (sᶜ.orderEmbOfFin hb)
    simp [Finset.orderEmbOfFin_mem]
  rw [spliceBlocks, mul_apply, viaEmbedding_apply_of_notMem _ _ _ hx]
  exact viaEmbedding_apply _ _ _

private theorem spliceBlocks_right {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Perm (Fin a)) (q : Perm (Fin b)) (x : Fin b) :
    spliceBlocks s ha hb p q (sᶜ.orderEmbOfFin hb x) = sᶜ.orderEmbOfFin hb (q x) := by
  have hx : sᶜ.orderEmbOfFin hb (q x) ∉ Set.range (s.orderEmbOfFin ha).toEmbedding := by
    change sᶜ.orderEmbOfFin hb (q x) ∉ Set.range (s.orderEmbOfFin ha)
    simpa using (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem sᶜ hb (q x)))
  rw [spliceBlocks, mul_apply]
  have he := viaEmbedding_apply q (sᶜ.orderEmbOfFin hb).toEmbedding x
  rw [show q.viaEmbedding (sᶜ.orderEmbOfFin hb).toEmbedding (sᶜ.orderEmbOfFin hb x) =
    sᶜ.orderEmbOfFin hb (q x) from he]
  exact viaEmbedding_apply_of_notMem _ _ _ hx

private theorem spliceBlocks_excedances {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Perm (Fin a)) (q : Perm (Fin b)) :
    excedanceCount N (spliceBlocks s ha hb p q) = excedanceCount a p + excedanceCount b q := by
  classical
  let e := s.orderEmbOfFin ha
  let f := sᶜ.orderEmbOfFin hb
  let ep := (Finset.univ.filter fun x : Fin a => x < p x).map e.toEmbedding
  let eq := (Finset.univ.filter fun x : Fin b => x < q x).map f.toEmbedding
  have he (y : Fin a) : e y ∈ ep ↔ y < p y := by simp [ep]
  have hf (y : Fin b) : f y ∈ eq ↔ y < q y := by simp [eq]
  have hp {x : Fin N} : x ∈ ep → x ∈ s := by
    intro hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact s.orderEmbOfFin_mem ha y
  have hq {x : Fin N} : x ∈ eq → x ∉ s := by
    intro hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem sᶜ hb y)
  have hex : (Finset.univ.filter fun x => x < spliceBlocks s ha hb p q x) = ep ∪ eq := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hx : x ∈ s
    · obtain ⟨y, rfl⟩ : x ∈ Set.range e := by simpa [e] using hx
      rw [or_iff_left (fun h => hq h hx), he]
      change e y < spliceBlocks s ha hb p q (s.orderEmbOfFin ha y) ↔ _
      rw [spliceBlocks_left]
      exact e.lt_iff_lt
    · obtain ⟨y, rfl⟩ : x ∈ Set.range f := by simpa [f] using hx
      rw [or_iff_right (fun h => hx (hp h)), hf]
      change f y < spliceBlocks s ha hb p q (sᶜ.orderEmbOfFin hb y) ↔ _
      rw [spliceBlocks_right]
      exact f.lt_iff_lt
  symm
  simp only [excedanceCount, hex]
  have hd : Disjoint ep eq := Finset.disjoint_left.2 (fun _ hp' hq' => hq hq' (hp hp'))
  rw [Finset.card_union_of_disjoint hd]
  simp [ep, eq]

private theorem spliceBlocks_orbit_left {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Perm (Fin a)) (q : Perm (Fin b)) (x : Fin a) :
    (orbitFinset p x).map (s.orderEmbOfFin ha).toEmbedding =
      orbitFinset (spliceBlocks s ha hb p q) (s.orderEmbOfFin ha x) :=
  orbitFinset_map _ p _ (fun y => (spliceBlocks_left s ha hb p q y).symm) x

private theorem spliceBlocks_orbit_right {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Perm (Fin a)) (q : Perm (Fin b)) (x : Fin b) :
    (orbitFinset q x).map (sᶜ.orderEmbOfFin hb).toEmbedding =
      orbitFinset (spliceBlocks s ha hb p q) (sᶜ.orderEmbOfFin hb x) :=
  orbitFinset_map _ q _ (fun y => (spliceBlocks_right s ha hb p q y).symm) x

private theorem spliceBlocks_orbit_eq_iff {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Perm (Fin a)) (q : Perm (Fin b))
    {x : Fin N} (hx : x ∈ s) :
    orbitFinset (spliceBlocks s ha hb p q) x = s ↔ ∀ y z, p.SameCycle y z := by
  obtain ⟨u, rfl⟩ : x ∈ Set.range (s.orderEmbOfFin ha) := by simpa using hx
  rw [← spliceBlocks_orbit_left s ha hb p q u]
  constructor
  · intro h y z
    have hall (w : Fin a) : p.SameCycle u w := by
      have hw : s.orderEmbOfFin ha w ∈ (orbitFinset p u).map (s.orderEmbOfFin ha).toEmbedding := by
        rw [h]
        exact s.orderEmbOfFin_mem ha w
      obtain ⟨v, hv, hvw⟩ := Finset.mem_map.mp hw
      have hvw' : v = w := (s.orderEmbOfFin ha).injective hvw
      simpa [hvw', mem_orbitFinset] using hv
    exact (hall y).symm.trans (hall z)
  · intro h
    have huniv : orbitFinset p u = Finset.univ :=
      Finset.eq_univ_of_forall fun y => mem_orbitFinset.mpr (h u y)
    rw [huniv, Finset.map_orderEmbOfFin_univ]

private theorem spliceBlocks_associated_iff {N a b r : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Perm (Fin a)) (q : Perm (Fin b)) :
    IsRAssociatedCyclePerm r N (spliceBlocks s ha hb p q) ↔
      IsRAssociatedCyclePerm r a p ∧ IsRAssociatedCyclePerm r b q := by
  simp only [associated_iff_orbitFinset]
  have hleft (x : Fin a) := congrArg Finset.card (spliceBlocks_orbit_left s ha hb p q x)
  have hright (x : Fin b) := congrArg Finset.card (spliceBlocks_orbit_right s ha hb p q x)
  simp only [Finset.card_map] at hleft hright
  constructor
  · exact fun h => ⟨fun x => hleft x ▸ h (s.orderEmbOfFin ha x),
      fun x => hright x ▸ h (sᶜ.orderEmbOfFin hb x)⟩
  · rintro ⟨hp, hq⟩ x
    by_cases hx : x ∈ s
    · obtain ⟨y, rfl⟩ : x ∈ Set.range (s.orderEmbOfFin ha) := by simpa using hx
      rw [← hleft]
      exact hp y
    · obtain ⟨y, rfl⟩ : x ∈ Set.range (sᶜ.orderEmbOfFin hb) := by simpa using hx
      rw [← hright]
      exact hq y

private theorem circular_associated {a r : ℕ} (ha : r < a) (p : Perm (Fin a))
    (hp : ∀ x y, p.SameCycle x y) : IsRAssociatedCyclePerm r a p := by
  apply (associated_iff_orbitFinset r a p).mpr
  intro x
  have h : orbitFinset p x = Finset.univ :=
    Finset.eq_univ_of_forall fun y => mem_orbitFinset.mpr (hp x y)
  simpa [h] using ha

private noncomputable def restrictBlock {N a : ℕ} (s : Finset (Fin N)) (ha : s.card = a)
    (σ : Perm (Fin N)) (hσ : ∀ x, σ x ∈ s ↔ x ∈ s) : Perm (Fin a) :=
  (s.orderIsoOfFin ha).symm.toEquiv.permCongr (σ.subtypePerm hσ)

private theorem restrictBlock_apply {N a : ℕ} (s : Finset (Fin N)) (ha : s.card = a)
    (σ : Perm (Fin N)) (hσ : ∀ x, σ x ∈ s ↔ x ∈ s) (x : Fin a) :
    s.orderEmbOfFin ha (restrictBlock s ha σ hσ x) = σ (s.orderEmbOfFin ha x) := by
  change (↑((s.orderIsoOfFin ha) ((s.orderIsoOfFin ha).symm
    ((σ.subtypePerm hσ) ((s.orderIsoOfFin ha) x)))) : Fin N) = _
  simp

private theorem spliceBlocks_injective {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) :
    Function.Injective fun pq : Perm (Fin a) × Perm (Fin b) => spliceBlocks s ha hb pq.1 pq.2 := by
  rintro ⟨p, q⟩ ⟨p', q'⟩ h
  change spliceBlocks s ha hb p q = spliceBlocks s ha hb p' q' at h
  apply Prod.ext
  · apply Equiv.ext
    intro x
    apply (s.orderEmbOfFin ha).injective
    rw [← spliceBlocks_left s ha hb p q, ← spliceBlocks_left s ha hb p' q', h]
  · apply Equiv.ext
    intro x
    apply (sᶜ.orderEmbOfFin hb).injective
    rw [← spliceBlocks_right s ha hb p q, ← spliceBlocks_right s ha hb p' q', h]

private theorem spliceBlocks_restrictBlock {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (σ : Perm (Fin N))
    (hσ : ∀ x, σ x ∈ s ↔ x ∈ s) :
    spliceBlocks s ha hb (restrictBlock s ha σ hσ)
      (restrictBlock sᶜ hb σ (fun x => by simpa only [Finset.mem_compl] using not_congr (hσ x))) =
      σ := by
  ext x
  by_cases hx : x ∈ s
  · obtain ⟨y, rfl⟩ : x ∈ Set.range (s.orderEmbOfFin ha) := by simpa using hx
    rw [spliceBlocks_left, restrictBlock_apply]
  · obtain ⟨y, rfl⟩ : x ∈ Set.range (sᶜ.orderEmbOfFin hb) := by simpa using hx
    rw [spliceBlocks_right, restrictBlock_apply]

-- Separate the choices of the block size, labels, and number of excedances.
private abbrev AssociatedWithExcedances (r n m : ℕ) :=
  {p : Perm (Fin n) // IsRAssociatedCyclePerm r n p ∧ excedanceCount n p = m}

private abbrev CircularWithExcedances (n m : ℕ) :=
  {p : Perm (Fin n) // (0 < n ∧ ∀ x y, p.SameCycle x y) ∧ excedanceCount n p = m}

private abbrev BlockChoice (n j : ℕ) :=
  ↥((Finset.univ : Finset (Fin n)).powersetCard j)

private abbrev ConvolutionCase (r n m : ℕ) :=
  Σ j : ↥(Finset.Icc r n), BlockChoice n j ×
    (Σ i : ↥(Finset.Icc 1 m),
      CircularWithExcedances (j.val + 1) i × AssociatedWithExcedances r (n - j.val) (m - i.val))

private theorem card_blockChoice {n j : ℕ} (t : BlockChoice n j) : t.val.card = j :=
  (Finset.mem_powersetCard.mp t.property).2

private theorem blockChoice_left_card {n j : ℕ} (t : BlockChoice n j) :
    (markedBlock t.val).card = j + 1 := by rw [markedBlock_card, card_blockChoice t]

private theorem blockChoice_right_card {n j : ℕ} (t : BlockChoice n j) :
    (markedBlock t.val)ᶜ.card = n - j := by rw [markedBlock_compl_card, card_blockChoice t]

private noncomputable def joinChoice {n j : ℕ} (t : BlockChoice n j)
    (p : Perm (Fin (j + 1))) (q : Perm (Fin (n - j))) : Perm (Fin (n + 1)) :=
  spliceBlocks (markedBlock t.val) (blockChoice_left_card t) (blockChoice_right_card t) p q

private theorem joinChoice_orbit {n j : ℕ} (t : BlockChoice n j)
    (p : Perm (Fin (j + 1))) (q : Perm (Fin (n - j))) (hp : ∀ x y, p.SameCycle x y) :
    orbitFinset (joinChoice t p q) (Fin.last n) = markedBlock t.val :=
  (spliceBlocks_orbit_eq_iff (markedBlock t.val) (blockChoice_left_card t)
    (blockChoice_right_card t) p q (last_mem_markedBlock t.val)).mpr hp

private theorem joinChoice_associated {r n j : ℕ} (t : BlockChoice n j) (hj : r ≤ j)
    (p : Perm (Fin (j + 1))) (q : Perm (Fin (n - j))) (hp : ∀ x y, p.SameCycle x y)
    (hq : IsRAssociatedCyclePerm r (n - j) q) :
    IsRAssociatedCyclePerm r (n + 1) (joinChoice t p q) :=
  (spliceBlocks_associated_iff (r := r) (markedBlock t.val) (blockChoice_left_card t)
    (blockChoice_right_card t) p q).mpr ⟨circular_associated (Nat.lt_succ_of_le hj) p hp, hq⟩

private theorem joinChoice_excedances {n j : ℕ} (t : BlockChoice n j)
    (p : Perm (Fin (j + 1))) (q : Perm (Fin (n - j))) :
    excedanceCount (n + 1) (joinChoice t p q) =
      excedanceCount (j + 1) p + excedanceCount (n - j) q :=
  spliceBlocks_excedances (markedBlock t.val) (blockChoice_left_card t)
    (blockChoice_right_card t) p q

private noncomputable def joinCase {r n m : ℕ} (c : ConvolutionCase r n m) :
    AssociatedWithExcedances r (n + 1) m := by
  rcases c with ⟨j, t, i, p, q⟩
  have hj : r ≤ j.val := (Finset.mem_Icc.mp j.property).1
  have hi : i.val ≤ m := (Finset.mem_Icc.mp i.property).2
  refine ⟨joinChoice t p.val q.val,
    joinChoice_associated t hj p.val q.val p.property.1.2 q.property.1, ?_⟩
  rw [joinChoice_excedances t p.val q.val, p.property.2, q.property.2]
  omega

private theorem joinCase_val {r n m : ℕ} (j : ↥(Finset.Icc r n)) (t : BlockChoice n j)
    (i : ↥(Finset.Icc 1 m)) (p : CircularWithExcedances (j.val + 1) i)
    (q : AssociatedWithExcedances r (n - j.val) (m - i.val)) :
    (joinCase (r := r) (n := n) (m := m) ⟨j, t, i, p, q⟩).val = joinChoice t p.val q.val :=
  rfl

private theorem joinChoice_label_injective {n j k : ℕ} (t : BlockChoice n j) (u : BlockChoice n k)
    (p : Perm (Fin (j + 1))) (q : Perm (Fin (n - j))) (p' : Perm (Fin (k + 1)))
    (q' : Perm (Fin (n - k))) (hp : ∀ x y, p.SameCycle x y) (hp' : ∀ x y, p'.SameCycle x y)
    (h : joinChoice t p q = joinChoice u p' q') : t.val = u.val :=
  markedBlock_injective <| calc
    markedBlock t.val = orbitFinset (joinChoice t p q) (Fin.last n) :=
      (joinChoice_orbit t p q hp).symm
    _ = orbitFinset (joinChoice u p' q') (Fin.last n) := by rw [h]
    _ = markedBlock u.val := joinChoice_orbit u p' q' hp'

private theorem joinChoice_injective {n j : ℕ} (t : BlockChoice n j)
    (p p' : Perm (Fin (j + 1))) (q q' : Perm (Fin (n - j)))
    (h : joinChoice t p q = joinChoice t p' q') : (p, q) = (p', q') :=
  spliceBlocks_injective (markedBlock t.val) (blockChoice_left_card t) (blockChoice_right_card t) h

private theorem joinCase_injective (r n m : ℕ) :
    Function.Injective (joinCase (r := r) (n := n) (m := m)) := by
  rintro ⟨j, t, i, p, q⟩ ⟨j', t', i', p', q'⟩ h
  have hval := congrArg (fun σ : AssociatedWithExcedances r (n + 1) m => σ.val) h
  rw [joinCase_val, joinCase_val] at hval
  clear h
  have ht : t.val = t'.val :=
    joinChoice_label_injective t t' p.val q.val p'.val q'.val p.property.1.2 p'.property.1.2 hval
  have hj : j = j' := Subtype.ext ((card_blockChoice t).symm.trans
    ((congrArg Finset.card ht).trans (card_blockChoice t')))
  subst j'
  have ht' : t = t' := Subtype.ext ht
  subst t'
  have hprod := joinChoice_injective t p.val p'.val q.val q'.val hval
  clear hval
  have hp : p.val = p'.val := congrArg Prod.fst hprod
  have hq : q.val = q'.val := congrArg Prod.snd hprod
  have hi : i = i' := Subtype.ext <|
    p.property.2.symm.trans ((congrArg (excedanceCount (j.val + 1)) hp).trans p'.property.2)
  subst i'
  have hp' : p = p' := Subtype.ext hp
  have hq' : q = q' := Subtype.ext hq
  subst p' q'
  rfl

private theorem joinCase_surjective {r n m : ℕ} (hr : 1 ≤ r) :
    Function.Surjective (joinCase (r := r) (n := n) (m := m)) := by
  rintro ⟨σ, hσ, hm⟩
  let t₀ := blockLabel σ
  let s := markedBlock t₀
  have hs : s = orbitFinset σ (Fin.last n) := markedBlock_label σ
  have hrj : r ≤ t₀.card := by
    have hl := (associated_iff_orbitFinset r (n + 1) σ).mp hσ (Fin.last n)
    rw [← hs, markedBlock_card] at hl
    omega
  have hjn : t₀.card ≤ n := by simpa using Finset.card_le_univ t₀
  let j : ↥(Finset.Icc r n) := ⟨t₀.card, Finset.mem_Icc.mpr ⟨hrj, hjn⟩⟩
  let t : BlockChoice n j := ⟨t₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  have ha : s.card = j.val + 1 := markedBlock_card t₀
  have hb : sᶜ.card = n - j.val := markedBlock_compl_card t₀
  have hpres (x : Fin (n + 1)) : σ x ∈ s ↔ x ∈ s := by
    rw [hs, mem_orbitFinset, mem_orbitFinset, sameCycle_apply_right]
  let p := restrictBlock s ha σ hpres
  let q := restrictBlock sᶜ hb σ (fun x =>
    by simpa only [Finset.mem_compl] using not_congr (hpres x))
  have hjoin : joinChoice t p q = σ := spliceBlocks_restrictBlock s ha hb σ hpres
  have hp : ∀ x y, p.SameCycle x y := by
    apply (spliceBlocks_orbit_eq_iff s ha hb p q (last_mem_markedBlock t₀)).mp
    change orbitFinset (joinChoice t p q) (Fin.last n) = s
    exact hjoin.symm ▸ hs.symm
  have hq : IsRAssociatedCyclePerm r (n - j.val) q := by
    apply ((spliceBlocks_associated_iff s ha hb p q).mp ?_).2
    change IsRAssociatedCyclePerm r (n + 1) (joinChoice t p q)
    exact hjoin.symm ▸ hσ
  have he : excedanceCount (j.val + 1) p + excedanceCount (n - j.val) q = m := by
    rw [← spliceBlocks_excedances s ha hb p q]
    change excedanceCount (n + 1) (joinChoice t p q) = m
    rwa [hjoin]
  have htwo : 2 ≤ j.val + 1 := by change 2 ≤ t₀.card + 1; omega
  have hpos := circular_excedance_pos htwo p hp
  let i : ↥(Finset.Icc 1 m) :=
    ⟨excedanceCount (j.val + 1) p, Finset.mem_Icc.mpr ⟨hpos, by omega⟩⟩
  have hqe : excedanceCount (n - j.val) q = m - i.val := by
    change _ = m - excedanceCount (j.val + 1) p
    omega
  refine ⟨⟨j, t, i, ⟨p, ⟨Nat.succ_pos _, hp⟩, rfl⟩, ⟨q, hq, hqe⟩⟩, ?_⟩
  exact Subtype.ext hjoin

open scoped Classical in
private theorem card_associatedWithExcedances (r n m : ℕ) :
    Fintype.card (AssociatedWithExcedances r n m) = rAssociatedStirlingEulerian r n m := by
  unfold rAssociatedStirlingEulerian
  apply Fintype.card_of_subtype
  simp

open scoped Classical in
private theorem card_circularWithExcedances (n m : ℕ) :
    Fintype.card (CircularWithExcedances n m) = circularEulerian n m := by
  unfold circularEulerian
  apply Fintype.card_of_subtype
  simp

-- With the size of the block of the largest point fixed, the circular part may have no excedance.
private abbrev FixedBlockCase (r n j m : ℕ) :=
  BlockChoice n j × (Σ i : ↥(Finset.range (m + 1)),
    CircularWithExcedances (j + 1) i × AssociatedWithExcedances r (n - j) (m - i.val))

private abbrev LastBlockOfSize (r n j m : ℕ) :=
  {σ : AssociatedWithExcedances r (n + 1) m // (orbitFinset σ.val (Fin.last n)).card = j + 1}

private noncomputable def fixedJoin {r n j m : ℕ} (hj : r ≤ j) (c : FixedBlockCase r n j m) :
    LastBlockOfSize r n j m := by
  rcases c with ⟨t, i, p, q⟩
  have hi : i.val ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp i.property)
  refine ⟨⟨joinChoice t p.val q.val,
    joinChoice_associated t hj p.val q.val p.property.1.2 q.property.1, ?_⟩, ?_⟩
  · rw [joinChoice_excedances t p.val q.val, p.property.2, q.property.2]
    omega
  · change (orbitFinset (joinChoice t p.val q.val) (Fin.last n)).card = j + 1
    rw [joinChoice_orbit t p.val q.val p.property.1.2, blockChoice_left_card]

private theorem fixedJoin_injective {r n j m : ℕ} (hj : r ≤ j) :
    Function.Injective (fixedJoin (r := r) (n := n) (j := j) (m := m) hj) := by
  rintro ⟨t, i, p, q⟩ ⟨t', i', p', q'⟩ h
  have hval : joinChoice t p.val q.val = joinChoice t' p'.val q'.val :=
    congrArg (fun σ : LastBlockOfSize r n j m => σ.val.val) h
  clear h
  have ht : t = t' := Subtype.ext <|
    joinChoice_label_injective t t' p.val q.val p'.val q'.val p.property.1.2 p'.property.1.2 hval
  subst t'
  have hprod := joinChoice_injective t p.val p'.val q.val q'.val hval
  have hp : p.val = p'.val := congrArg Prod.fst hprod
  have hq : q.val = q'.val := congrArg Prod.snd hprod
  have hi : i = i' := Subtype.ext <|
    p.property.2.symm.trans ((congrArg (excedanceCount (j + 1)) hp).trans p'.property.2)
  subst i'
  have hp' : p = p' := Subtype.ext hp
  have hq' : q = q' := Subtype.ext hq
  subst p' q'
  rfl

private theorem fixedJoin_surjective {r n j m : ℕ} (hj : r ≤ j) :
    Function.Surjective (fixedJoin (r := r) (n := n) (j := j) (m := m) hj) := by
  rintro ⟨⟨σ, hσ, hm⟩, hcard⟩
  let t₀ := blockLabel σ
  let s := markedBlock t₀
  have hs : s = orbitFinset σ (Fin.last n) := markedBlock_label σ
  have ht₀ : t₀.card = j := by
    have h := markedBlock_card t₀
    change s.card = t₀.card + 1 at h
    rw [hs, hcard] at h
    omega
  let t : BlockChoice n j := ⟨t₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht₀⟩⟩
  have ha : s.card = j + 1 := by rw [markedBlock_card, ht₀]
  have hb : sᶜ.card = n - j := by rw [markedBlock_compl_card, ht₀]
  have hpres (x : Fin (n + 1)) : σ x ∈ s ↔ x ∈ s := by
    rw [hs, mem_orbitFinset, mem_orbitFinset, sameCycle_apply_right]
  let p := restrictBlock s ha σ hpres
  let q := restrictBlock sᶜ hb σ (fun x =>
    by simpa only [Finset.mem_compl] using not_congr (hpres x))
  have hjoin : joinChoice t p q = σ := spliceBlocks_restrictBlock s ha hb σ hpres
  have hp : ∀ x y, p.SameCycle x y := by
    apply (spliceBlocks_orbit_eq_iff s ha hb p q (last_mem_markedBlock t₀)).mp
    change orbitFinset (joinChoice t p q) (Fin.last n) = s
    exact hjoin.symm ▸ hs.symm
  have hq : IsRAssociatedCyclePerm r (n - j) q := by
    apply ((spliceBlocks_associated_iff s ha hb p q).mp ?_).2
    change IsRAssociatedCyclePerm r (n + 1) (joinChoice t p q)
    exact hjoin.symm ▸ hσ
  have he : excedanceCount (j + 1) p + excedanceCount (n - j) q = m := by
    rw [← spliceBlocks_excedances s ha hb p q]
    change excedanceCount (n + 1) (joinChoice t p q) = m
    rwa [hjoin]
  let i : ↥(Finset.range (m + 1)) :=
    ⟨excedanceCount (j + 1) p, Finset.mem_range.mpr (by omega)⟩
  have hqe : excedanceCount (n - j) q = m - i.val := by
    change _ = m - excedanceCount (j + 1) p
    omega
  refine ⟨⟨t, i, ⟨p, ⟨Nat.succ_pos _, hp⟩, rfl⟩, ⟨q, hq, hqe⟩⟩, ?_⟩
  exact Subtype.ext (Subtype.ext hjoin)

/-- **Permutations whose largest point lies in a cycle of a given length.** For natural numbers
$r \le j$, $n$ and $m$, the number of permutations $\sigma$ of $\{0, \dots, n\}$ all of whose
cycles, fixed points counted as cycles of length one, have length greater than $r$, that have
exactly $m$ excedances, and whose cycle through the largest point $n$ has exactly $j + 1$ points,
is $\binom{n}{j} \sum_{i=0}^{m} C_{j+1,i} A^r_{n-j,m-i}$, where $C$ denotes the circular Eulerian
numbers and $A^r$ the $r$-associated Stirling Eulerian numbers: the other $j$ points of that cycle
can be any $j$ of the points $0, \dots, n - 1$, the cycle is order-isomorphic to a circular
permutation of $j + 1$ points, and the remaining $n - j$ points carry an $r$-associated
permutation, excedances adding up.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, proofs of Theorems 30 and 31 (the cycle containing the largest point). -/
theorem card_rAssociated_lastCycle_card (r n j m : ℕ) (hj : r ≤ j) :
    ((Finset.univ.filter (IsRAssociatedCyclePerm r (n + 1))).filter (fun σ =>
        excedanceCount (n + 1) σ = m ∧
          (Finset.univ.filter fun x => σ.SameCycle (Fin.last n) x).card = j + 1)).card =
      n.choose j * ∑ i ∈ Finset.range (m + 1),
        circularEulerian (j + 1) i * rAssociatedStirlingEulerian r (n - j) (m - i) := by
  classical
  have horb (σ : Perm (Fin (n + 1))) :
      (Finset.univ.filter fun x => σ.SameCycle (Fin.last n) x) = orbitFinset σ (Fin.last n) := by
    ext x
    simp [mem_orbitFinset]
  let e : FixedBlockCase r n j m ≃ LastBlockOfSize r n j m :=
    Equiv.ofBijective (fixedJoin hj) ⟨fixedJoin_injective hj, fixedJoin_surjective hj⟩
  have hcard : Fintype.card (LastBlockOfSize r n j m) =
      ((Finset.univ.filter (IsRAssociatedCyclePerm r (n + 1))).filter (fun σ =>
        excedanceCount (n + 1) σ = m ∧
          (Finset.univ.filter fun x => σ.SameCycle (Fin.last n) x).card = j + 1)).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun σ _ => σ.val.val) ?_ ?_ ?_
    · intro σ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨σ.val.property.1, σ.val.property.2, (horb _).symm ▸ σ.property⟩
    · intro a _ b _ h
      exact Subtype.ext (Subtype.ext h)
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact ⟨⟨⟨σ, hσ.1, hσ.2.1⟩, (horb σ) ▸ hσ.2.2⟩, Finset.mem_univ _, rfl⟩
  rw [← hcard, ← Fintype.card_congr e]
  simp only [FixedBlockCase, Fintype.card_prod, Fintype.card_sigma, BlockChoice,
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    card_circularWithExcedances, card_associatedWithExcedances]
  rw [Finset.sum_coe_sort (Finset.range (m + 1)) (fun i =>
    circularEulerian (j + 1) i * rAssociatedStirlingEulerian r (n - j) (m - i))]

/-- **Orbit-size characterization of $r$-associated cycle permutations.** A permutation
$\sigma$ of $\{0, \dots, n-1\}$ has all its cycles, fixed points counted as cycles of length one,
of length greater than $r$ if and only if every point lies in a cycle with more than $r$ points.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Section 5 (cycle lengths of $r$-associated permutations). -/
theorem isRAssociatedCyclePerm_iff_card_sameCycle (r n : ℕ) (σ : Perm (Fin n)) :
    IsRAssociatedCyclePerm r n σ ↔
      ∀ x, r < (Finset.univ.filter fun y => σ.SameCycle x y).card := by
  classical
  rw [associated_iff_orbitFinset]
  refine forall_congr' fun x => ?_
  have h : (Finset.univ.filter fun y => σ.SameCycle x y) = orbitFinset σ x := by
    ext y
    simp [mem_orbitFinset]
  rw [h]

end

/-- **Convolution recurrence for the $r$-associated Stirling Eulerian numbers.** For natural
numbers $r$, $n$, $m$ let $A^r_{n,m}$ be the number of permutations $\sigma$ of
$\{0, \dots, n-1\}$ with exactly $m$ excedances (points $i$ with $\sigma(i) > i$) all of whose
cycles (fixed points counted as cycles of length one) have length greater than $r$, and for
natural numbers $a$, $b$ let $C_{a,b}$ be the circular Eulerian number, the number of
permutations of $\{0, \dots, a-1\}$, $a \ge 1$, that consist of a single cycle through all
points and have exactly $b$ excedances ($C_{0,b} = 0$). If $r \ge 1$, $m \le n$ and
$n \ge r + 1$, then
$$A^r_{n+1,m} = \sum_{j=r}^{n} \binom{n}{j} \sum_{i=1}^{m} C_{j+1,i} A^r_{n-j,m-i}.$$

The hypothesis $r \ge 1$ is needed: for $r = 0$, $n = 1$, $m = 0$ the left side is
$A^0_{2,0} = 1$ (the identity) while the right side is $0$, every inner sum over $1 \le i \le 0$
being empty.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 31 (`jis-2025-25.5.7-thm-31`). -/
theorem rAssociatedStirlingEulerian_succ (r n m : ℕ) (hr : 1 ≤ r)
    (hm : m ≤ n) (hn : r + 1 ≤ n) :
    rAssociatedStirlingEulerian r (n + 1) m =
      ∑ j ∈ Finset.Icc r n, n.choose j *
        ∑ i ∈ Finset.Icc 1 m,
          circularEulerian (j + 1) i * rAssociatedStirlingEulerian r (n - j) (m - i) := by
  -- The bijection uses only the assumption excluding fixed points.
  have _ := hm
  have _ := hn
  classical
  rw [← card_associatedWithExcedances]
  let e : ConvolutionCase r n m ≃ AssociatedWithExcedances r (n + 1) m :=
    Equiv.ofBijective joinCase ⟨joinCase_injective r n m, joinCase_surjective hr⟩
  rw [← Fintype.card_congr e]
  simp only [ConvolutionCase, Fintype.card_sigma, Fintype.card_prod, BlockChoice,
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    card_circularWithExcedances, card_associatedWithExcedances]
  rw [Finset.sum_coe_sort (Finset.Icc r n) (fun j => n.choose j *
    ∑ i : ↥(Finset.Icc 1 m),
      circularEulerian (j + 1) i * rAssociatedStirlingEulerian r (n - j) (m - i.val))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_coe_sort (Finset.Icc 1 m) (fun i =>
    circularEulerian (j + 1) i * rAssociatedStirlingEulerian r (n - j) (m - i))]

end
end MetaMathlibExt
