/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Int.ModEq
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraph
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdNegTwoNegTwoCycles
import Mathlib.Tactic.Linarith

/-!
# Cyclic vertices of `G(-2n + 1, -2n + a)` for `a ≡ 2 mod 3`

For an integer `a` and a sign `s ∈ {1, -1}` the map `x ↦ s * (3 * x - 1)` sends the edges of
`G(-2n + 1, -2n + a)` to the edges of `G(-2n, -2n + s * 3 * (a - 1))`, and every walk of the latter
digraph that starts at a point of the image stays in the image and lifts. Choosing the sign that
makes the offset a positive odd natural number, the cyclic vertices are the preimages of the
cyclic interval of `ecsd_neg_two_neg_two_cycles`. For `a ≡ 2 mod 3` that preimage is an interval
of length `|a - 1|` whose endpoints form a two-vertex cycle, and the residue statements follow.

Statements from Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and
Non-Standard Binary Representations of Integers*, INTEGERS 26 (2026), Article A107.
-/

namespace MetaMathlibExt

-- An edge of `G(-2n + 1, -2n + a)` maps under `x ↦ s * (3 * x - 1)` to a normalized edge.
private theorem signedMapEdge (a s : ℤ) (B : ℕ) (hs : s = 1 ∨ s = -1)
    (hB : (B : ℤ) = s * (3 * (a - 1))) (x y : ℤ)
    (h : ecsdAdj ![-2, -2] ![1, a] x y) :
    ecsdAdj ![-2, -2] ![0, (B : ℤ)] (s * (3 * x - 1)) (s * (3 * y - 1)) := by
  rw [ecsdAdj_two] at h ⊢
  rcases h with h | h
  · left
    rcases hs with rfl | rfl <;> omega
  · right
    rcases hs with rfl | rfl <;> omega

-- A normalized walk starting at `s * (3 * p - 1)` stays in the image and lifts to `p`.
private theorem signedLiftWalk (a s : ℤ) (B : ℕ) (hs : s = 1 ∨ s = -1)
    (hB : (B : ℤ) = s * (3 * (a - 1))) {p y : ℤ}
    (h : Relation.TransGen (ecsdAdj ![-2, -2] ![0, (B : ℤ)]) (s * (3 * p - 1)) y) :
    ∃ n : ℤ, y = s * (3 * n - 1) ∧
      Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) p n := by
  have liftEdge : ∀ {u v : ℤ} (w : ℤ), u = s * (3 * w - 1) →
      ecsdAdj ![-2, -2] ![0, (B : ℤ)] u v →
      ∃ q : ℤ, v = s * (3 * q - 1) ∧ ecsdAdj ![-2, -2] ![1, a] w q := by
    intro u v w hw he
    rw [ecsdAdj_two] at he
    rcases he with he | he
    · refine ⟨-2 * w + 1, ?_, (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl rfl)⟩
      rcases hs with rfl | rfl <;> omega
    · refine ⟨-2 * w + a, ?_, (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr rfl)⟩
      rcases hs with rfl | rfl <;> omega
  induction h with
  | single he =>
    obtain ⟨n, hn, he'⟩ := liftEdge p rfl he
    exact ⟨n, hn, .single he'⟩
  | tail _ he ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    obtain ⟨n, hn, he'⟩ := liftEdge w hw he
    exact ⟨n, hn, hw'.tail he'⟩

-- The cyclic vertices of `G(-2n + 1, -2n + a)`, through the normalized digraph.
private theorem signedCyclicIff (a s : ℤ) (B : ℕ) (hs : s = 1 ∨ s = -1)
    (hB : (B : ℤ) = s * (3 * (a - 1))) (hodd : Odd B) (m : ℤ) :
    Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m ↔
      -(B : ℤ) ≤ 3 * (s * (3 * m - 1)) ∧ 3 * (s * (3 * m - 1)) ≤ 2 * B := by
  rw [← (ecsd_neg_two_neg_two_cycles B hodd).2.1 (s * (3 * m - 1))]
  constructor
  · intro hm
    exact Relation.TransGen.lift (fun x => s * (3 * x - 1))
      (signedMapEdge a s B hs hB) _ _ hm
  · intro hw
    obtain ⟨n, hn, hmn⟩ := signedLiftWalk a s B hs hB hw
    have hnm : n = m := by rcases hs with rfl | rfl <;> omega
    exact hnm ▸ hmn

-- The residue and cycle statements from an interval of cyclic vertices of length `|a - 1|`.
private theorem cyclicIntervalFinish (a lo hi : ℤ) (hlen : |a - 1| = hi - lo)
    (hpos : 0 < hi - lo)
    (hcyc : ∀ m : ℤ, Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m ↔ lo ≤ m ∧ m ≤ hi)
    (hlh : ecsdAdj ![-2, -2] ![1, a] lo hi) (hhl : ecsdAdj ![-2, -2] ![1, a] hi lo) :
    (∀ c : ℤ, ∃ m : ℤ,
      Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m ∧ m ≡ c [ZMOD |a - 1|]) ∧
    ∃ lo hi : ℤ,
      Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) lo lo ∧
      Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) hi hi ∧
      (∀ m : ℤ, Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m → lo ≤ m ∧ m ≤ hi) ∧
      lo ≡ hi [ZMOD |a - 1|] ∧
      IsDigraphCycle (ecsdAdj ![-2, -2] ![1, a]) [lo, hi] ∧
      ∀ m m' : ℤ, Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m →
        Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m' m' → m ≡ m' [ZMOD |a - 1|] →
        m ≠ m' → ({m, m'} : Set ℤ) = {lo, hi} := by
  rw [hlen]
  have hlo : Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) lo lo :=
    (hcyc lo).mpr ⟨le_refl _, le_of_lt (sub_pos.mp hpos)⟩
  have hhi : Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) hi hi :=
    (hcyc hi).mpr ⟨le_of_lt (sub_pos.mp hpos), le_refl _⟩
  refine ⟨?_, lo, hi, hlo, hhi, fun m hm => (hcyc m).mp hm, ?_, ?_, ?_⟩
  · intro c
    have h0 := Int.emod_nonneg (c - lo) (ne_of_gt hpos)
    have h1 := Int.emod_lt_of_pos (c - lo) hpos
    have hm1 : lo ≤ lo + (c - lo) % (hi - lo) := by linarith
    have hm2 : lo + (c - lo) % (hi - lo) ≤ hi := by linarith
    refine ⟨lo + (c - lo) % (hi - lo), (hcyc _).mpr ⟨hm1, hm2⟩, ?_⟩
    have hmod := (Int.mod_modEq (c - lo) (hi - lo)).add_left lo
    have e : lo + (c - lo) = c := by omega
    rw [e] at hmod
    exact hmod
  · rw [Int.modEq_iff_dvd]
  · rw [isDigraphCycle_pair]
    exact ⟨by omega, hlh, hhl⟩
  · intro m m' hm hm' hmod hne
    have b1 := (hcyc m).mp hm
    have b2 := (hcyc m').mp hm'
    rw [Int.modEq_iff_dvd] at hmod
    obtain ⟨t, ht⟩ := hmod
    have hle : t ≤ 1 := by
      by_contra h
      have h' : (hi - lo) * 2 ≤ (hi - lo) * t :=
        mul_le_mul_of_nonneg_left (by omega) (by linarith)
      linarith
    have hge : -1 ≤ t := by
      by_contra h
      have h' : (hi - lo) * t ≤ (hi - lo) * (-2) :=
        mul_le_mul_of_nonneg_left (by omega) (by linarith)
      linarith
    have hne0 : t ≠ 0 := by
      rintro rfl
      apply hne
      linarith
    have ht' : t = 1 ∨ t = -1 := by omega
    rcases ht' with rfl | rfl
    · have e1 : m = lo := by linarith
      have e2 : m' = hi := by linarith
      rw [e1, e2]
    · have e1 : m = hi := by linarith
      have e2 : m' = lo := by linarith
      rw [e1, e2]
      exact Set.pair_comm _ _

@[expose] public section

/-- **Cyclic vertices of $G(-2n + 1, -2n + a)$ and their residues when $a \equiv 2 \pmod 3$.** Let
$a$ be an even integer with $a \equiv 2 \pmod 3$, and call an integer $m$ cyclic if the digraph
$G(-2n + 1, -2n + a)$ on $\mathbb{Z}$, with an edge $x \to -2x + 1$ and an edge $x \to -2x + a$
for every integer $x$, has a directed walk of positive length from $m$ back to $m$. Then: if
$a \ge 2$, every integer $m$ with $-(a - 1)/3 < m < 2a/3$ is cyclic; if $a \le -2$, every integer
$m$ with $-2(|a| + 1)/3 < m < (|a| + 3)/3$ is cyclic; every residue class modulo $|a - 1|$
contains a cyclic integer; and there are a least cyclic integer $\ell$ and a greatest cyclic
integer $h$ such that $\ell \equiv h \pmod{|a - 1|}$, the list $(\ell, h)$ is a cycle, and any
two distinct cyclic integers that are congruent modulo $|a - 1|$ are $\ell$ and $h$.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Theorem 13
(`integers-2026-A107-thm-13`). -/
public theorem ecsd_type_three_three_cyclic (a : ℤ) (ha : Even a) (ha3 : a % 3 = 2) :
    (∀ m : ℤ, ((2 ≤ a ∧ -(a - 1) < 3 * m ∧ 3 * m < 2 * a) ∨
        (a ≤ -2 ∧ -2 * (|a| + 1) < 3 * m ∧ 3 * m < |a| + 3)) →
      Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m) ∧
    (∀ c : ℤ, ∃ m : ℤ,
      Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m ∧ m ≡ c [ZMOD |a - 1|]) ∧
    ∃ lo hi : ℤ,
      Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) lo lo ∧
      Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) hi hi ∧
      (∀ m : ℤ, Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m → lo ≤ m ∧ m ≤ hi) ∧
      lo ≡ hi [ZMOD |a - 1|] ∧
      IsDigraphCycle (ecsdAdj ![-2, -2] ![1, a]) [lo, hi] ∧
      ∀ m m' : ℤ, Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m →
        Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m' m' → m ≡ m' [ZMOD |a - 1|] →
        m ≠ m' → ({m, m'} : Set ℤ) = {lo, hi} := by
  obtain ⟨j, hj⟩ : ∃ j : ℤ, a = 3 * j + 2 := ⟨a / 3, by omega⟩
  obtain ⟨k, hk⟩ := ha
  by_cases h2 : 2 ≤ a
  · -- `a ≥ 2`: the map `x ↦ 3 * x - 1`, with cyclic interval `[-j, 2 * j + 1]`.
    obtain ⟨B, hB⟩ : ∃ B : ℕ, (B : ℤ) = 1 * (3 * (a - 1)) := ⟨(3 * (a - 1)).toNat, by omega⟩
    have hodd : Odd B := ⟨B / 2, by omega⟩
    have hcyc : ∀ m : ℤ,
        Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m ↔ -j ≤ m ∧ m ≤ 2 * j + 1 := by
      intro m
      rw [signedCyclicIff a 1 B (Or.inl rfl) hB hodd m]
      constructor <;> intro h <;> omega
    have hlen : |a - 1| = 2 * j + 1 - -j := by
      rw [abs_of_pos (by omega)]
      omega
    refine ⟨?_, cyclicIntervalFinish a (-j) (2 * j + 1) hlen (by omega) hcyc
      ((ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl (by omega)))
      ((ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr (by omega)))⟩
    intro m hm
    rcases hm with ⟨_, hl, hu⟩ | ⟨hneg, _, _⟩
    · exact (hcyc m).mpr ⟨by omega, by omega⟩
    · omega
  · -- `a ≤ -4`: the map `x ↦ 1 - 3 * x`, with cyclic interval `[2 * j + 1, -j]`.
    obtain ⟨B, hB⟩ : ∃ B : ℕ, (B : ℤ) = -1 * (3 * (a - 1)) :=
      ⟨(-1 * (3 * (a - 1))).toNat, by omega⟩
    have hodd : Odd B := ⟨B / 2, by omega⟩
    have hcyc : ∀ m : ℤ,
        Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m ↔ 2 * j + 1 ≤ m ∧ m ≤ -j := by
      intro m
      rw [signedCyclicIff a (-1) B (Or.inr rfl) hB hodd m]
      constructor <;> intro h <;> omega
    have hlen : |a - 1| = -j - (2 * j + 1) := by
      rw [abs_of_neg (by omega)]
      omega
    refine ⟨?_, cyclicIntervalFinish a (2 * j + 1) (-j) hlen (by omega) hcyc
      ((ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr (by omega)))
      ((ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl (by omega)))⟩
    intro m hm
    rcases hm with ⟨hpos, _, _⟩ | ⟨_, hl, hu⟩
    · omega
    · rw [abs_of_neg (by omega : a < 0)] at hl hu
      exact (hcyc m).mpr ⟨by omega, by omega⟩

end

end MetaMathlibExt
