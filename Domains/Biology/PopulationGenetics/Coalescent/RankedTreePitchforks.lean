/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Probability.ConditionalProbability

/-!
# Cherries and pitchforks of an unordered ranked binary tree

A pitchfork is a fringe subtree with three leaves: the root has a leaf child and a cherry
child in either order. Its three-leaf block is counted once, even if it persists across ranks.
Deleting all leaves gives a tree on `m = n - 1` increasing internal ranks. Unlike a generating
polynomial for the random-joining law, the enumerator counts each distinct ranked shape once.

Source: Disanto and Wiehe, *Exact enumeration of cherries and pitchforks in ranked trees under
the coalescent model*, §3.2, Propositions 3–4,
[arXiv:1112.1295v3](https://arxiv.org/abs/1112.1295v3).
-/

@[expose] public section

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Finset

namespace MathlibExt.Biology.PopulationGenetics.Coalescent

open Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

/-- For an unordered ranked shape $t$, let $U$ be the union of the partitions of any labeled
representative. Its pitchfork count is $r(t)=|\{B\in U: |B|=3\}|$. Each three-leaf block is a
fringe subtree whose two children are a leaf and a cherry, in either order. -/
def RankedTreeShape.pitchforks {n : ℕ} (t : RankedTreeShape n 1) : ℕ :=
  shapeBlockCount 3 t

/-- For a labeled history $h$, let $U$ be the union of its ancestral partitions. Its pitchfork
count is $r(h)=|\{B\in U: |B|=3\}|$: a three-leaf block that persists across ranks counts once. -/
def RankedHistory.pitchforks {n : ℕ} (h : RankedHistory n) : ℕ :=
  historyBlockCount 3 h

@[simp] theorem RankedHistory.pitchforks_rankedTreeShape {m : ℕ} (h : RankedHistory (m + 1)) :
    h.rankedTreeShape.pitchforks = h.pitchforks := shapeBlockCount_rankedTreeShape 3 h

end MathlibExt.Biology.PopulationGenetics.Coalescent

namespace Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

/-- Matrix and marks of a history: the matrix distinguishes *all* ranks, so distinct
shapes of the same pair of marks still contribute separately to the enumerator. -/
def markedKey {n : ℕ} (h : RankedHistory n) := (h.fMatrix, h.cherries, h.pitchforks)

/-- The matrix-and-marks key identifies precisely the quotient by leaf relabeling. -/
theorem markedKey_eq_iff {m : ℕ} (a b : RankedHistory (m + 1)) :
    markedKey a = markedKey b ↔ a.rankedTreeShape = b.rankedTreeShape := by
  constructor
  · intro h
    exact (RankedHistory.rankedTreeShape_eq_iff a b).2
      ((RankedHistory.fMatrix_eq_fMatrix_iff a b).1 (congrArg Prod.fst h))
  · intro h
    exact Prod.ext (congrArg RankedTreeShape.fMatrix h) (Prod.ext
      (congrArg RankedTreeShape.cherries h) (congrArg RankedTreeShape.pitchforks h))

/-- The exponent vector of `x^k v^j`; `false` marks cherries and `true` marks pitchforks. -/
noncomputable def markDegrees (k j : ℕ) : Bool →₀ ℕ :=
  Finsupp.single false k + Finsupp.single true j

private theorem markDegrees_eq_iff (a b k j : ℕ) :
    markDegrees a b = markDegrees k j ↔ a = k ∧ b = j := by
  constructor
  · intro h
    exact ⟨by simpa [markDegrees] using DFunLike.congr_fun h false,
      by simpa [markDegrees] using DFunLike.congr_fun h true⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The unweighted number of ranked shapes on `m + 1` leaves with exactly `k` cherries and
`j` pitchforks. The finite image removes repeated leaf labelings before counting. -/
def jointCount (m k j : ℕ) : ℕ :=
  ((Finset.univ.image (markedKey (n := m + 1))).filter fun t => t.2 = (k, j)).card

/-- Let $T_m$ consist of the distinct unordered ranked shapes of histories on $m+1$ leaves
($m$ internal ranks). The unweighted enumerator is

$$
P_m(x,v)=\sum_{t\in T_m}x^{c(t)}v^{r(t)},
$$

where $c$ counts cherries and $r$ pitchforks. Each shape contributes once, regardless of how
many labelings give it. For $m\ge 1$ the source's fixed-size term is $Y_m(x,v,z)=z^mP_m(x,v)/m!$,
where $z$ marks the $m$ internal ranks. -/
noncomputable def jointPolynomial (m : ℕ) : MvPolynomial Bool ℚ :=
  ∑ t ∈ Finset.univ.image (markedKey (n := m + 1)),
    MvPolynomial.monomial (markDegrees t.2.1 t.2.2) 1

/-- Extracting a coefficient counts distinct ranked shapes, not labeled histories. -/
theorem coeff_jointPolynomial (m k j : ℕ) :
    (jointPolynomial m).coeff (markDegrees k j) = (jointCount m k j : ℚ) := by
  simp only [jointPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    markDegrees_eq_iff, jointCount, Prod.ext_iff]
  simp

/-- One internal rank means two leaves, one cherry and no pitchfork: `P_1 = x`. -/
theorem jointPolynomial_one : jointPolynomial 1 = MvPolynomial.X false := by
  let h : RankedHistory 2 := fun _ => Classical.ofNonempty
  have hunique : ∀ a b : RankedHistory 2, a = b := by decide +kernel
  have he : Finset.univ.image (markedKey (n := 2)) = {markedKey h} := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      rw [hunique a h]
    · exact fun ht => ⟨h, ht.symm⟩
  have hc : ∀ a : RankedHistory 2, a.cherries = 1 ∧ a.pitchforks = 0 := by decide +kernel
  rw [jointPolynomial, he, Finset.sum_singleton]
  simp [markedKey, (hc h).1, (hc h).2, markDegrees, MvPolynomial.X]

/-- Writing $H_n$ for the set of equiprobable ranked labeled histories on $n$ leaves, and $c(h)$
and $r(h)$ for the cherry and pitchfork counts of $h$, the joint mass at $k$ cherries and $j$
pitchforks is

$$
\frac{|\{h\in H_n:c(h)=k,\ r(h)=j\}|}{|H_n|}.
$$

This counts histories; the unweighted joint polynomial counts distinct shapes. -/
def jointMass (n k j : ℕ) : ℚ :=
  ((Finset.univ.filter (fun h : RankedHistory n => h.cherries = k ∧ h.pitchforks = j)).card : ℚ) /
    Fintype.card (RankedHistory n)

/-- The joint history count divided by the number of histories agrees with random joining. -/
theorem randomJoining_jointMass (n k j : ℕ) :
    ((randomJoining n) {h : RankedHistory n | h.cherries = k ∧ h.pitchforks = j}).toReal =
      (jointMass n k j : ℝ) := by
  let s := Finset.univ.filter (fun h : RankedHistory n => h.cherries = k ∧ h.pitchforks = j)
  have hs : (s : Set (RankedHistory n)) = {h | h.cherries = k ∧ h.pitchforks = j} := by
    ext h
    simp [s]
  rw [← hs, ← MeasureTheory.sum_measure_singleton]
  simp_rw [randomJoining_singleton_eq_inv, ← card_rankedHistory]
  simp [jointMass, s, div_eq_mul_inv, ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- Under random joining on $n$ leaves let $A$ be the event of $k$ cherries and $B$ the event
of $j$ pitchforks. If $\Pr(A)>0$, conditioning assigns $A$ probability one and gives

$$
\Pr(B\mid A)=\frac{\Pr(A\cap B)}{\Pr(A)}
             =\frac{\mathrm{jointMass}(n,k,j)}{\mathrm{mass}(n,k)}.
$$ -/
theorem cond_pitchforks_of_cherries (n k j : ℕ) (hk : 0 < mass n k) :
    let A := {h : RankedHistory n | h.cherries = k}
    let B := {h : RankedHistory n | h.pitchforks = j}
    let ν := ProbabilityTheory.cond (randomJoining n) A
    ν A = 1 ∧ (ν B).toReal = (jointMass n k j : ℝ) / (mass n k : ℝ) := by
  dsimp only
  constructor
  · apply ProbabilityTheory.cond_apply_self _ (MeasureTheory.measure_ne_top _ _)
    intro hz
    have h := randomJoining_cherries n k
    rw [hz, ENNReal.toReal_zero] at h
    exact (ne_of_gt (show (0 : ℝ) < (mass n k : ℝ) by exact_mod_cast hk)) h.symm
  · rw [ProbabilityTheory.cond_apply (Set.toFinite _).measurableSet, ENNReal.toReal_mul,
      ENNReal.toReal_inv, randomJoining_cherries]
    change (mass n k : ℝ)⁻¹ *
      ((randomJoining n) {h : RankedHistory n | h.cherries = k ∧ h.pitchforks = j}).toReal = _
    rw [randomJoining_jointMass, div_eq_mul_inv, mul_comm]

end Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries
