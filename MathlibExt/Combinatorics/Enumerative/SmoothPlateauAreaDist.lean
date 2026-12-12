/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Find
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
public import MathlibExt.Combinatorics.Enumerative.CatalanGrowthAreaDist

/-!
# Area distribution of smooth words from a top letter to itself

In a smooth word of length at least two beginning and ending at its greatest letter `j`,
inspect the last occurrence of `j` before the closing letter. It either precedes the closing
letter immediately or is followed by a nonempty segment beginning and ending at `j - 1`.
For every positive `j`, the recurrence for these pieces gives a finite continued fraction
for the area generating function.

## References

- Toufik Mansour and Mark Shattuck, [*Enumeration of Catalan and Smooth Words According to
  Capacity*](https://math.colgate.edu/~integers/z5/z5.pdf), INTEGERS 25 (2025), Article A5,
  pp. 1–36. The recurrence uses §3, Lemma 6, equation (25), p. 18. The generating function
  is §3, Lemma 8, p. 20; the denominator also supports the variant in §4, Lemma 10.
-/

namespace MetaMathlibExt

open Finset Polynomial

@[expose] public section

/-- **Area distribution of smooth words from $j$ to $j$.** For natural numbers $m$ and $j$, let
$\mathcal{T}_{m,j}$ be the set of words $w = w_1 \cdots w_m$ with letters in $\{1, \dots, j\}$
such that $w_1 = w_m = j$ and $|w_{i+1} - w_i| \le 1$ for $1 \le i < m$; in particular
$\mathcal{T}_{0,j}$ is empty. The area distribution of $\mathcal{T}_{m,j}$ is the polynomial
$t(m, j; q) = \sum_{w \in \mathcal{T}_{m,j}} q^{w_1 + \cdots + w_m}$ in $\mathbb{Z}[q]$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Section 3, definition of `𝒯_{m,j}` and
`t(m, j; q)`. -/
public noncomputable def smoothPlateauAreaDist (m j : ℕ) : ℤ[X] :=
  areaDist (wordsEndingIn ((Fintype.piFinset fun _ : Fin m => Finset.Icc 1 j).filter fun w =>
    (∀ i : Fin m, i.val = 0 → w i = j) ∧
      ∀ i k : Fin m, k.val = i.val + 1 → w k ≤ w i + 1 ∧ w i ≤ w k + 1) j)

end

namespace SmoothPlateauAreaDist

private def plateauWords (m j : ℕ) : Finset (Fin m → ℕ) :=
  wordsEndingIn ((Fintype.piFinset fun _ : Fin m => Finset.Icc 1 j).filter fun w =>
    (∀ i : Fin m, i.val = 0 → w i = j) ∧
      ∀ i k : Fin m, k.val = i.val + 1 → w k ≤ w i + 1 ∧ w i ≤ w k + 1) j

private theorem dist_eq_sum (m j : ℕ) :
    smoothPlateauAreaDist m j = ∑ w ∈ plateauWords m j, (X : ℤ[X]) ^ wordArea w := rfl

private def Step (a b : ℕ) : Prop := b ≤ a + 1 ∧ a ≤ b + 1

private structure Valid {n : ℕ} (j : ℕ) (w : Fin n → ℕ) : Prop where
  bounds (i : Fin n) : 1 ≤ w i ∧ w i ≤ j
  step (i k : Fin n) (h : k.val = i.val + 1) : Step (w i) (w k)

private theorem mem_plateauWords {n j : ℕ} {w : Fin n → ℕ} :
    w ∈ plateauWords n j ↔
      Valid j w ∧ (∀ i : Fin n, i.val = 0 → w i = j) ∧
        ∃ i : Fin n, i.val + 1 = n ∧ w i = j := by
  simp only [plateauWords, wordsEndingIn, mem_filter, Fintype.mem_piFinset, mem_Icc]
  exact ⟨fun ⟨⟨hb, hf, hs⟩, he⟩ => ⟨⟨hb, hs⟩, hf, he⟩,
    fun ⟨⟨hb, hs⟩, hf, he⟩ => ⟨⟨hb, hf, hs⟩, he⟩⟩

private theorem plateau_last {n j : ℕ} {w : Fin n → ℕ} (hw : w ∈ plateauWords n j)
    (i : Fin n) (hi : i.val + 1 = n) : w i = j := by
  obtain ⟨k, hk, hk'⟩ := (mem_plateauWords.mp hw).2.2
  rwa [show i = k from Fin.ext (by omega)]

private theorem Valid.mono {n j k : ℕ} {w : Fin n → ℕ} (hw : Valid j w) (h : j ≤ k) :
    Valid k w := ⟨fun i => ⟨(hw.bounds i).1, (hw.bounds i).2.trans h⟩, hw.step⟩

private def window {n : ℕ} (w : Fin n → ℕ) (a b : ℕ) (h : a + b ≤ n) : Fin b → ℕ :=
  fun i => w ⟨a + i.val, by have := i.isLt; omega⟩

private theorem Valid.window {n j a b : ℕ} {w : Fin n → ℕ} (hw : Valid j w) (h : a + b ≤ n) :
    Valid j (window w a b h) :=
  ⟨fun i => hw.bounds _, fun i k hk => hw.step _ _ (by dsimp; omega)⟩

private theorem Valid.append {p l j : ℕ} {u : Fin p → ℕ} {v : Fin l → ℕ}
    (hu : Valid j u) (hv : Valid j v)
    (h : ∀ (i : Fin p) (k : Fin l), i.val + 1 = p → k.val = 0 → Step (u i) (v k)) :
    Valid j (Fin.append u v) := by
  constructor
  · exact Fin.addCases (fun i => by simpa using hu.bounds i) (fun i => by simpa using hv.bounds i)
  · refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · refine Fin.addCases (fun k hk => ?_) (fun k hk => ?_)
      · simpa using hu.step i k (by simpa using hk)
      · have hi := i.isLt
        have hk' : p + k.val = i.val + 1 := by simpa [Fin.val_natAdd] using hk
        simpa using h i k (by omega) (by omega)
    · refine Fin.addCases (fun k hk => ?_) (fun k hk => ?_)
      · have hk' : k.val = p + i.val + 1 := by simpa [Fin.val_natAdd] using hk
        have hk'' := k.isLt
        omega
      · have hk' : p + k.val = p + i.val + 1 := by simpa [Fin.val_natAdd] using hk
        simpa using hv.step i k (by omega)

private theorem Valid.snoc {n j a : ℕ} {w : Fin n → ℕ} (hw : Valid j w)
    (ha : 1 ≤ a ∧ a ≤ j) (h : ∀ (i : Fin n), i.val + 1 = n → Step (w i) a) :
    Valid j (Fin.snoc w a) := by
  have zero_index (i : Fin 1) : i = 0 := Fin.ext (by have := i.isLt; omega)
  rw [Fin.snoc_eq_append]
  apply hw.append
  · exact ⟨fun i => by rw [zero_index i]; simpa using ha,
      fun i k hk => by rw [zero_index k, zero_index i] at hk; omega⟩
  · intro i k hi _
    rw [zero_index k]
    simpa using h i hi

private theorem wordArea_snoc {n : ℕ} (w : Fin n → ℕ) (j : ℕ) :
    wordArea (Fin.snoc w j) = wordArea w + j := by
  simp [wordArea, Fin.sum_univ_castSucc]

-- The predecessor of the closing letter is not necessarily the last earlier `j`.
-- Index the fibers by the number of letters strictly between those two `j`s.
private noncomputable def trail {n : ℕ} (w : Fin (n + 2) → ℕ) (j : ℕ) : ℕ := by
  classical
  exact n - Nat.findGreatest (fun k => ∃ i : Fin (n + 2), i.val = k ∧ w i = j) n

private theorem trail_le {n : ℕ} (w : Fin (n + 2) → ℕ) (j : ℕ) : trail w j ≤ n := by
  classical
  exact Nat.sub_le ..

private theorem trail_eq {n j : ℕ} {w : Fin (n + 2) → ℕ} (i : Fin (n + 2))
    (hi : i.val ≤ n) (hw : w i = j)
    (h : ∀ k : Fin (n + 2), i.val < k.val → k.val ≤ n → w k ≠ j) :
    trail w j = n - i.val := by
  classical
  unfold trail
  congr 1
  exact Nat.findGreatest_eq_iff.mpr ⟨hi, fun _ => ⟨i, rfl, hw⟩,
    fun _ hk hkn ⟨k, hkv, hkw⟩ => h k (hkv.symm ▸ hk) (hkv.symm ▸ hkn) hkw⟩

private theorem trail_spec {n j : ℕ} {w : Fin (n + 2) → ℕ} (hw : w 0 = j) :
    w ⟨n - trail w j, by omega⟩ = j ∧
      ∀ k : Fin (n + 2), n - trail w j < k.val → k.val ≤ n → w k ≠ j := by
  classical
  let P (k : ℕ) := ∃ i : Fin (n + 2), i.val = k ∧ w i = j
  let q := Nat.findGreatest P n
  have hq : q ≤ n := Nat.findGreatest_le n
  have hval : n - trail w j = q := by
    change n - (n - q) = q
    omega
  obtain ⟨i, hi, hwi⟩ : P q := Nat.findGreatest_spec (Nat.zero_le n) ⟨0, rfl, hw⟩
  refine ⟨?_, fun k hk hkn he => ?_⟩
  · rwa [show (⟨n - trail w j, by omega⟩ : Fin (n + 2)) = i from Fin.ext (hval.trans hi.symm)]
  · have hlt : q < k.val := by omega
    exact Nat.findGreatest_is_greatest hlt hkn (show P k.val from ⟨k, rfl, he⟩)

private theorem snoc_eq_of_last {n j : ℕ} {w : Fin (n + 1) → ℕ}
    (h : w (Fin.last n) = j) : Fin.snoc (Fin.init w) j = w := by
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simpa using h.symm
  · rw [Fin.snoc_castSucc]
    rfl

private theorem fiber_zero {n j : ℕ} (hj : 1 ≤ j) :
    ∑ w ∈ (plateauWords (n + 2) j).filter (fun w => trail w j = 0), (X : ℤ[X]) ^ wordArea w =
      X ^ j * smoothPlateauAreaDist (n + 1) j := by
  rw [dist_eq_sum, mul_sum, eq_comm]
  refine Finset.sum_bij (fun w _ => Fin.snoc w j) ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨hv, hf, _⟩ := mem_plateauWords.mp hw
    have hlast := plateau_last hw (Fin.last n) rfl
    have hs : Valid j (Fin.snoc w j) := hv.snoc ⟨hj, le_rfl⟩ fun i hi => by
      rw [plateau_last hw i hi]
      exact ⟨Nat.le_succ _, Nat.le_succ _⟩
    apply mem_filter.mpr
    refine ⟨mem_plateauWords.mpr ⟨hs, ?_, ⟨Fin.last (n + 1), rfl, Fin.snoc_last _ _⟩⟩, ?_⟩
    · intro i hi
      rw [Fin.val_eq_zero_iff.mp hi, Fin.snoc_apply_zero]
      exact hf 0 rfl
    · simpa using trail_eq (Fin.last n).castSucc (by simp)
        (by simpa using hlast) (fun k hk hkn => by simp at hk; omega)
  · intro u _ v _ h
    simpa using congrArg Fin.init h
  · intro w hw
    obtain ⟨hw, ht⟩ := mem_filter.mp hw
    obtain ⟨hv, hf, _⟩ := mem_plateauWords.mp hw
    have hprev := (trail_spec (hf 0 rfl)).1
    have hp : (⟨n - trail w j, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc :=
      Fin.ext (by simp [ht])
    rw [hp] at hprev
    refine ⟨Fin.init w, mem_plateauWords.mpr ⟨?_, ?_, ⟨Fin.last n, rfl, hprev⟩⟩, ?_⟩
    · exact ⟨fun i => hv.bounds i.castSucc, fun i k h => hv.step i.castSucc k.castSucc h⟩
    · intro i hi
      exact hf i.castSucc hi
    · exact snoc_eq_of_last (plateau_last hw (Fin.last (n + 1)) rfl)
  · intro w _
    rw [wordArea_snoc, pow_add, mul_comm]

-- Concatenation, with the length equality kept separate from the words.
private def concat {p l n : ℕ} (h : p + l = n) (u : Fin p → ℕ) (v : Fin l → ℕ) :
    Fin n → ℕ := fun i => Fin.append u v (Fin.cast h.symm i)

private theorem concat_left {p l n : ℕ} (h : p + l = n) (u : Fin p → ℕ) (v : Fin l → ℕ)
    (i : Fin p) : concat h u v ⟨i.val, by have := i.isLt; omega⟩ = u i := by
  subst n
  exact Fin.append_left u v i

private theorem concat_right {p l n : ℕ} (h : p + l = n) (u : Fin p → ℕ) (v : Fin l → ℕ)
    (i : Fin l) : concat h u v ⟨p + i.val, by have := i.isLt; omega⟩ = v i := by
  subst n
  exact Fin.append_right u v i

private theorem Valid.concat {p l n j : ℕ} (h : p + l = n) {u : Fin p → ℕ} {v : Fin l → ℕ}
    (hu : Valid j u) (hv : Valid j v)
    (hs : ∀ (i : Fin p) (k : Fin l), i.val + 1 = p → k.val = 0 → Step (u i) (v k)) :
    Valid j (concat h u v) := by
  subst n
  exact hu.append hv hs

private theorem wordArea_concat {p l n : ℕ} (h : p + l = n) (u : Fin p → ℕ) (v : Fin l → ℕ) :
    wordArea (concat h u v) = wordArea u + wordArea v := by
  subst n
  simp [wordArea, concat, Fin.sum_univ_add]

private theorem closed_left {p l n j : ℕ} (h : p + l = n) (u : Fin p → ℕ) (v : Fin l → ℕ)
    (i : Fin p) : (Fin.snoc (concat h u v) j : Fin (n + 1) → ℕ)
      ⟨i.val, by have := i.isLt; omega⟩ = u i := by
  let k : Fin n := ⟨i.val, by have := i.isLt; omega⟩
  change (Fin.snoc (concat h u v) j : Fin (n + 1) → ℕ) k.castSucc = u i
  rw [Fin.snoc_castSucc]
  exact concat_left h u v i

private theorem closed_right {p l n j : ℕ} (h : p + l = n) (u : Fin p → ℕ) (v : Fin l → ℕ)
    (i : Fin l) : (Fin.snoc (concat h u v) j : Fin (n + 1) → ℕ)
      ⟨p + i.val, by have := i.isLt; omega⟩ = v i := by
  let k : Fin n := ⟨p + i.val, by have := i.isLt; omega⟩
  change (Fin.snoc (concat h u v) j : Fin (n + 1) → ℕ) k.castSucc = v i
  rw [Fin.snoc_castSucc]
  exact concat_right h u v i

private theorem lower_step {j : ℕ} (hj : 1 ≤ j) : Step (j - 1) j ∧ Step j (j - 1) := by
  unfold Step
  omega

private theorem glue_mem {n p l j : ℕ} (hj : 2 ≤ j) (hp : 0 < p) (hl : 0 < l)
    (h : p + l = n + 1) {u : Fin p → ℕ} {v : Fin l → ℕ}
    (hu : u ∈ plateauWords p j) (hv : v ∈ plateauWords l (j - 1)) :
    Fin.snoc (concat h u v) j ∈ (plateauWords (n + 2) j).filter (fun w => trail w j = l) := by
  obtain ⟨huv, huf, _⟩ := mem_plateauWords.mp hu
  obtain ⟨hvv, hvf, _⟩ := mem_plateauWords.mp hv
  let z : Fin (n + 1) → ℕ := concat h u v
  let w : Fin (n + 2) → ℕ := Fin.snoc z j
  have hz : Valid j z := Valid.concat h huv (hvv.mono (Nat.sub_le ..)) fun i k hi hk => by
    rw [plateau_last hu i hi, hvf k hk]
    exact (lower_step (by omega)).2
  have hw : Valid j w := hz.snoc ⟨by omega, le_rfl⟩ fun i hi => by
    let k : Fin l := ⟨l - 1, by omega⟩
    rw [show i = ⟨p + k.val, by have := k.isLt; omega⟩ from Fin.ext (by dsimp [k]; omega)]
    dsimp only [z]
    rw [concat_right h u v k, plateau_last hv k (by dsimp [k]; omega)]
    exact (lower_step (by omega)).1
  have hfirst : w 0 = j := by
    have hzero : (0 : Fin (n + 2)) = ⟨0, by omega⟩ := Fin.ext (by simp)
    rw [hzero]
    exact (closed_left (j := j) h u v ⟨0, hp⟩).trans (huf _ rfl)
  let i : Fin (n + 2) := ⟨p - 1, by omega⟩
  have hi : w i = j :=
    (closed_left (j := j) h u v ⟨p - 1, by omega⟩).trans (plateau_last hu _ (by dsimp; omega))
  have htrail : trail w j = l := by
    rw [trail_eq i (by dsimp [i]; omega) hi]
    · dsimp [i]; omega
    · intro k hik hkn he
      let r : Fin l := ⟨k.val - p, by dsimp [i] at hik; omega⟩
      have hk : k = ⟨p + r.val, by have := r.isLt; omega⟩ := Fin.ext (by
        dsimp [r, i] at *; omega)
      have hvj := (hvv.bounds r).2
      change (Fin.snoc (concat h u v) j : Fin (n + 2) → ℕ) k = j at he
      rw [hk, closed_right h u v r] at he
      omega
  exact mem_filter.mpr ⟨mem_plateauWords.mpr ⟨hw, fun k hk => by
    rwa [Fin.val_eq_zero_iff.mp hk], ⟨Fin.last (n + 1), rfl, Fin.snoc_last _ _⟩⟩, htrail⟩

-- Cut a word in a positive fiber into the two plateaus and reconstruct it by closing the join.
private theorem cut_fiber {n l j : ℕ} (hj : 2 ≤ j) (hl : 1 ≤ l) (hln : l ≤ n)
    {w : Fin (n + 2) → ℕ} (hw : w ∈ plateauWords (n + 2) j) (ht : trail w j = l) :
    let p := n + 1 - l
    let h : p + l = n + 1 := by dsimp [p]; omega
    ∃ u ∈ plateauWords p j, ∃ v ∈ plateauWords l (j - 1), Fin.snoc (concat h u v) j = w := by
  dsimp only
  let p := n + 1 - l
  have hp : 0 < p := by dsimp [p]; omega
  have h : p + l = n + 1 := by dsimp [p]; omega
  let u := window w 0 p (by omega)
  let v := window w p l (by omega)
  obtain ⟨hvalid, hfirst, _⟩ := mem_plateauWords.mp hw
  obtain ⟨hcut, hafter⟩ := trail_spec (hfirst 0 rfl)
  rw [ht] at hafter
  have hlast := plateau_last hw (Fin.last (n + 1)) rfl
  have htop : w ⟨p - 1, by omega⟩ = j := by
    have heq : (⟨p - 1, by omega⟩ : Fin (n + 2)) = ⟨n - trail w j, by omega⟩ :=
      Fin.ext (by dsimp [p]; omega)
    rwa [heq]
  have hbelow (i : Fin l) : v i ≤ j - 1 := by
    let k : Fin (n + 2) := ⟨p + i.val, by have := i.isLt; omega⟩
    have hi := i.isLt
    have hh := (hvalid.bounds k).2
    have hn := hafter k (by dsimp [k, p]; omega) (by dsimp [k]; omega)
    change w k ≤ j - 1
    omega
  have huv : Valid j u := hvalid.window _
  have hvv : Valid j v := hvalid.window _
  have hu : u ∈ plateauWords p j := by
    apply mem_plateauWords.mpr
    refine ⟨huv, fun i hi => hfirst _ (by simpa using hi), ⟨⟨p - 1, by omega⟩, ?_, ?_⟩⟩
    · dsimp; omega
    · simpa [u, window] using htop
  have hv : v ∈ plateauWords l (j - 1) := by
    apply mem_plateauWords.mpr
    refine ⟨⟨fun i => ⟨(hvv.bounds i).1, hbelow i⟩, hvv.step⟩, ?_, ?_⟩
    · intro i hi
      have hs := (hvalid.step ⟨p - 1, by omega⟩ ⟨p + i.val, by have := i.isLt; omega⟩
        (by dsimp; omega)).2
      change w ⟨p - 1, by omega⟩ ≤ v i + 1 at hs
      rw [htop] at hs
      exact le_antisymm (hbelow i) (by omega)
    · let i : Fin l := ⟨l - 1, by omega⟩
      have hs := (hvalid.step ⟨p + i.val, by have := i.isLt; omega⟩ (Fin.last (n + 1))
        (by simp [i]; omega)).1
      change w (Fin.last (n + 1)) ≤ v i + 1 at hs
      rw [hlast] at hs
      exact ⟨i, by dsimp [i]; omega, le_antisymm (hbelow i) (by omega)⟩
  refine ⟨u, hu, v, hv, ?_⟩
  funext i
  by_cases hend : i.val = n + 1
  · rw [show i = Fin.last (n + 1) from Fin.ext hend, Fin.snoc_last, hlast]
  · by_cases hleft : i.val < p
    · simpa [u, window] using closed_left (j := j) h u v ⟨i.val, hleft⟩
    · let k : Fin l := ⟨i.val - p, by have := i.isLt; omega⟩
      have hk : (⟨p + k.val, by have := k.isLt; omega⟩ : Fin (n + 2)) = i :=
        Fin.ext (by dsimp [k]; omega)
      calc
        _ = v k := by
          rw [← hk]
          exact closed_right (j := j) h u v k
        _ = _ := congrArg w hk

private theorem fiber_pos {n l j : ℕ} (hj : 2 ≤ j) (hl : 1 ≤ l) (hln : l ≤ n) :
    ∑ w ∈ (plateauWords (n + 2) j).filter (fun w => trail w j = l), (X : ℤ[X]) ^ wordArea w =
      X ^ j * (smoothPlateauAreaDist l (j - 1) * smoothPlateauAreaDist (n + 1 - l) j) := by
  let p := n + 1 - l
  have hp : 0 < p := by dsimp [p]; omega
  have h : p + l = n + 1 := by dsimp [p]; omega
  calc
    _ = ∑ uv ∈ plateauWords p j ×ˢ plateauWords l (j - 1),
        (X : ℤ[X]) ^ j * (X ^ wordArea uv.1 * X ^ wordArea uv.2) := by
      symm
      refine Finset.sum_bij (fun uv _ => Fin.snoc (concat h uv.1 uv.2) j) ?_ ?_ ?_ ?_
      · intro uv huv
        exact glue_mem hj hp hl h (mem_product.mp huv).1 (mem_product.mp huv).2
      · intro ab _ cd _ he
        apply Prod.ext
        · funext i
          simpa only [closed_left h] using congrFun he ⟨i.val, by have := i.isLt; omega⟩
        · funext i
          simpa only [closed_right h] using congrFun he ⟨p + i.val, by have := i.isLt; omega⟩
      · intro w hw
        obtain ⟨hw, ht⟩ := mem_filter.mp hw
        obtain ⟨u, hu, v, hv, hcat⟩ := cut_fiber hj hl hln hw ht
        exact ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, hcat⟩
      · intro uv _
        rw [wordArea_snoc, wordArea_concat, pow_add, pow_add]
        exact mul_comm _ _
    _ = _ := by
      rw [dist_eq_sum l, dist_eq_sum (n + 1 - l), ← mul_sum, Finset.sum_product]
      simp_rw [← mul_sum]
      rw [← sum_mul]
      exact congrArg (X ^ j * ·) (mul_comm _ _)

private theorem recurrence (n j : ℕ) (hj : 2 ≤ j) :
    smoothPlateauAreaDist (n + 2) j =
      X ^ j * smoothPlateauAreaDist (n + 1) j +
        X ^ j * ∑ l ∈ Icc 1 n, smoothPlateauAreaDist l (j - 1) *
          smoothPlateauAreaDist (n + 1 - l) j := by
  have hmaps (w : Fin (n + 2) → ℕ) : trail w j ∈ Finset.range (n + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (trail_le w j))
  have hrange : Finset.range (n + 1) = insert 0 (Icc 1 n) := by
    ext l
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [dist_eq_sum (n + 2), ← sum_fiberwise_of_maps_to (fun w _ => hmaps w), hrange,
    sum_insert (by simp), fiber_zero (by omega : 1 ≤ j), mul_sum]
  congr 1
  apply sum_congr rfl
  intro l hl
  exact fiber_pos hj (mem_Icc.mp hl).1 (mem_Icc.mp hl).2

private theorem constant_mem {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) :
    (fun _ : Fin n => j) ∈ plateauWords n j := by
  exact mem_plateauWords.mpr ⟨⟨fun _ => ⟨hj, le_rfl⟩, fun _ _ _ =>
    ⟨Nat.le_succ _, Nat.le_succ _⟩⟩, fun _ _ => rfl, ⟨⟨n - 1, by omega⟩, by dsimp; omega, rfl⟩⟩

private theorem height_one (k : ℕ) (hk : 1 ≤ k) : smoothPlateauAreaDist k 1 = X ^ k := by
  have h : plateauWords k 1 = {fun _ => 1} := by
    ext w
    rw [mem_singleton]
    constructor
    · intro hw
      funext i
      exact le_antisymm ((mem_plateauWords.mp hw).1.bounds i).2
        ((mem_plateauWords.mp hw).1.bounds i).1
    · rintro rfl
      exact constant_mem hk le_rfl
  simp [dist_eq_sum, h, wordArea]

private theorem length_one (k : ℕ) (hk : 1 ≤ k) : smoothPlateauAreaDist 1 k = X ^ k := by
  have h : plateauWords 1 k = {fun _ => k} := by
    ext w
    rw [mem_singleton]
    constructor
    · intro hw
      funext i
      exact (mem_plateauWords.mp hw).2.1 i (by have := i.isLt; omega)
    · rintro rfl
      exact constant_mem le_rfl hk
  simp [dist_eq_sum, h, wordArea]

end SmoothPlateauAreaDist

open SmoothPlateauAreaDist in
/-- **Recurrence for the area distribution of smooth words from $j$ to $j$.** Let $t(m, j; q)$ be
the area distribution of the words of length $m$ over $\{1, \dots, j\}$ that begin and end with $j$
and whose consecutive letters differ by at most $1$. For all $m \ge 2$ and $j \ge 2$,
$$t(m, j; q) = q^j\, t(m-1, j; q) + q^j \sum_{\ell=1}^{m-2} t(\ell, j-1; q)\, t(m-\ell-1, j; q),$$
and for every $k \ge 1$, $t(k, 1; q) = t(1, k; q) = q^k$ (Mansour and Shattuck's Lemma 6).

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Lemma 6 (`integers-2025-A5-lem-6`). -/
public theorem smoothPlateauAreaDist_recurrence (m j : ℕ) (hm : 2 ≤ m) (hj : 2 ≤ j) :
    smoothPlateauAreaDist m j =
        X ^ j * smoothPlateauAreaDist (m - 1) j +
          X ^ j * ∑ ℓ ∈ Finset.Icc 1 (m - 2),
            smoothPlateauAreaDist ℓ (j - 1) * smoothPlateauAreaDist (m - ℓ - 1) j ∧
      ∀ k : ℕ, 1 ≤ k → smoothPlateauAreaDist k 1 = X ^ k ∧ smoothPlateauAreaDist 1 k = X ^ k := by
  refine ⟨?_, fun k hk => ⟨height_one k hk, length_one k hk⟩⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hlen (l : ℕ) : n + 2 - l - 1 = n + 1 - l := by omega
  simpa [hlen] using recurrence n j hj


@[expose] public section

/-- **Continued-fraction denominators.** Given a power series $B$ in $x$ over $\mathbb{Z}[q]$,
define power series $K_k$ in $x$ over $\mathbb{Z}[q]$ by $K_0 = 1$, $K_1 = B$ and, for $k \ge 2$,
$K_k = 1 - q^k x - q^{2k-1} x^2 K_{k-1}^{-1}$. Here $K_{k-1}^{-1}$ is the formal inverse of
$K_{k-1}$ computed with constant term $1$. It is the true inverse whenever $K_{k-1}$ has constant
term $1$, which always holds for $k \ge 3$, and for $k = 2$ when $B$ has constant term $1$.
Lemma 8 takes $B = 1 - qx$ and Lemma 10 takes $B = 1$; the value $K_0$ is unused.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Lemmas 8 and 10. -/
public noncomputable def capacityContinuedFractionDen (base : PowerSeries ℤ[X]) :
    ℕ → PowerSeries ℤ[X]
  | 0 => 1
  | 1 => base
  | k + 2 => 1 - PowerSeries.C (X ^ (k + 2)) * PowerSeries.X -
      PowerSeries.C (X ^ (2 * k + 3)) * PowerSeries.X ^ 2 *
        PowerSeries.invOfUnit (capacityContinuedFractionDen base (k + 1)) 1

/-- **Continued-fraction denominators have constant term one.** Let $B$ be a power series in $x$
over $\mathbb{Z}[q]$ with constant term $1$, and define power series $K_k$ in $x$ over
$\mathbb{Z}[q]$ by $K_0 = 1$, $K_1 = B$ and $K_k = 1 - q^k x - q^{2k-1} x^2 / K_{k-1}$ for
$k \ge 2$. Then $K_k$ has constant term $1$ for every $k \ge 0$.

Consequently every $K_k$ is invertible as a power series in $x$, and the inverses of $K_{k-1}$
used to define $K_k$ are genuine inverses.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Lemmas 8 and 10. -/
public theorem constantCoeff_capacityContinuedFractionDen (base : PowerSeries ℤ[X])
    (h : PowerSeries.constantCoeff base = 1) :
    ∀ k, PowerSeries.constantCoeff (capacityContinuedFractionDen base k) = 1
  | 0 => by simp [capacityContinuedFractionDen]
  | 1 => by simpa [capacityContinuedFractionDen] using h
  | k + 2 => by simp [capacityContinuedFractionDen]

end

/-- **Factored recurrence for the continued-fraction denominator.** For any base power series
$B$ over $\mathbb{Z}[q]$ and any $k \ge 0$, the denominator at height $k+2$ is
$1-q^{k+2}x(1+q^{k+1}x K_{k+1}^{-1})$, with the lower inverse computed with constant term $1$. -/
public theorem capacityContinuedFractionDen_eq_sub_mul (base : PowerSeries ℤ[X]) (k : ℕ) :
    capacityContinuedFractionDen base (k + 2) =
      1 - PowerSeries.C (X ^ (k + 2)) * PowerSeries.X *
        (1 + PowerSeries.C (X ^ (k + 1)) * PowerSeries.X *
          PowerSeries.invOfUnit (capacityContinuedFractionDen base (k + 1)) 1) := by
  have hp : PowerSeries.C (X ^ (2 * k + 3) : ℤ[X]) =
      PowerSeries.C (X ^ (k + 2)) * PowerSeries.C (X ^ (k + 1)) := by
    rw [← map_mul, ← pow_add, show 2 * k + 3 = (k + 2) + (k + 1) by omega]
  rw [capacityContinuedFractionDen, hp]
  ring

private theorem plateau_zero (j : ℕ) : smoothPlateauAreaDist 0 j = 0 := by
  rw [SmoothPlateauAreaDist.dist_eq_sum]
  have he : SmoothPlateauAreaDist.plateauWords 0 j = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨i, -, -⟩ := (SmoothPlateauAreaDist.mem_plateauWords.mp hw).2.2
    exact i.elim0
  simp [he]

private noncomputable abbrev plateauSeries (j : ℕ) : PowerSeries ℤ[X] :=
  PowerSeries.mk (fun m => smoothPlateauAreaDist m j)

-- The two boundary terms in the antidiagonal vanish because there is no empty plateau.
private theorem coeff_product_of_zero (F : ℕ → ℕ → ℤ[X]) (zero : ∀ j, F 0 j = 0) (a b n : ℕ) :
    PowerSeries.coeff (n + 1) ((PowerSeries.mk (fun m ↦ F m a)) *
      (PowerSeries.mk (fun m ↦ F m b))) = ∑ l ∈ Icc 1 n, F l a * F (n + 1 - l) b := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]; symm
  apply Finset.sum_subset
  · intro l hl; simp only [mem_range, mem_Icc] at hl ⊢; omega
  · intro l hl hout; simp only [mem_range, mem_Icc] at hl hout
    rcases (show l = 0 ∨ l = n + 1 by omega) with rfl | rfl <;> simp [zero]

private theorem plateau_series_one :
    plateauSeries 1 = PowerSeries.C X * PowerSeries.X * (1 + plateauSeries 1) := by
  have hr := (smoothPlateauAreaDist_recurrence 2 2 le_rfl le_rfl).2
  apply PowerSeries.ext
  intro m
  cases m with
  | zero => simp [plateauSeries, plateau_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_add,
      PowerSeries.coeff_one]
    simp only [plateauSeries, PowerSeries.coeff_mk, (hr (n + 1) (by omega)).1]
    cases n with
    | zero => simp [plateau_zero]
    | succ n => simp [(hr (n + 1) (by omega)).1, pow_succ']

private theorem plateau_series_succ_succ (k : ℕ) :
    plateauSeries (k + 2) = PowerSeries.C (X ^ (k + 2)) * PowerSeries.X *
      (1 + plateauSeries (k + 2) + plateauSeries (k + 1) * plateauSeries (k + 2)) := by
  apply PowerSeries.ext
  intro m
  cases m with
  | zero => simp [plateauSeries, plateau_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_add, map_add,
      PowerSeries.coeff_one]
    cases n with
    | zero =>
      have hr := (smoothPlateauAreaDist_recurrence 2 2 le_rfl le_rfl).2 (k + 2) (by omega)
      rw [PowerSeries.coeff_mk]
      simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply, plateau_zero] using hr.2
    | succ n =>
      rw [coeff_product_of_zero smoothPlateauAreaDist plateau_zero]
      have hlen (l : ℕ) : n + 2 - l - 1 = n + 1 - l := by omega
      have hr := (smoothPlateauAreaDist_recurrence (n + 2) (k + 2) (by omega) (by omega)).1
      simpa [plateauSeries, Nat.succ_eq_add_one, mul_add, hlen] using hr

private theorem eq_mul_inv_of_mul_eq {K F A : PowerSeries ℤ[X]}
    (hK : PowerSeries.constantCoeff K = 1) (h : K * F = A) :
    F = A * PowerSeries.invOfUnit K 1 := by
  rw [← h, mul_comm K F, mul_assoc, PowerSeries.mul_invOfUnit K 1 (by simpa using hK), mul_one]

-- Solve the same height recurrence for either bottom denominator.
private theorem continuedFraction_of_step (F : ℕ → PowerSeries ℤ[X]) (B : PowerSeries ℤ[X])
    (hB : PowerSeries.constantCoeff B = 1) (one : B * F 1 = PowerSeries.C X * PowerSeries.X)
    (step : ∀ k, F (k + 2) = PowerSeries.C (X ^ (k + 2)) * PowerSeries.X *
      (1 + F (k + 2) + F (k + 1) * F (k + 2))) (j : ℕ) (hj : 1 ≤ j) :
    F j = PowerSeries.C (X ^ j) * PowerSeries.X *
      PowerSeries.invOfUnit (capacityContinuedFractionDen B j) 1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    apply eq_mul_inv_of_mul_eq (constantCoeff_capacityContinuedFractionDen B hB _)
    cases j with
    | zero => simpa [capacityContinuedFractionDen] using one
    | succ k =>
      rw [capacityContinuedFractionDen_eq_sub_mul, ← ih (by omega)]
      linear_combination step k

/-- **Continued fraction for smooth words from $j$ to $j$ by area.** Let $t(m, j; q)$ be the area
distribution of the words of length $m$ over $\{1, \dots, j\}$ that begin and end with $j$ and whose
consecutive letters differ by at most $1$. Define power series $K_k$ in $x$ over $\mathbb{Z}[q]$ by
$K_1 = 1 - qx$ and $K_k = 1 - q^k x - q^{2k-1} x^2 / K_{k-1}$ for $k \ge 2$; each $K_k$ has constant
term $1$. Then for every $j \ge 1$, in $\mathbb{Z}[q][[x]]$,
$$\sum_{m \ge 0} t(m, j; q)\, x^m = \frac{q^j x}{K_j}.$$
This is Mansour and Shattuck's Lemma 8: $q^j x / K_j$ is the finite continued fraction
$q^j x / (1 - q^j x - q^{2j-1} x^2 / (1 - q^{j-1} x - \cdots / (1 - q^2 x - q^3 x^2 / (1 - qx))))$,
and for $j = 1$ it is $qx / (1 - qx)$. The term $m = 0$ vanishes.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Lemma 8 (`integers-2025-A5-lem-8`). -/
public theorem smoothPlateauAreaDist_genFun (j : ℕ) (hj : 1 ≤ j) :
    PowerSeries.mk (fun m => smoothPlateauAreaDist m j) =
      PowerSeries.C (X ^ j) * PowerSeries.X *
        PowerSeries.invOfUnit
          (capacityContinuedFractionDen (1 - PowerSeries.C X * PowerSeries.X) j) 1 := by
  apply continuedFraction_of_step plateauSeries _ (by simp) _ plateau_series_succ_succ j hj
  linear_combination plateau_series_one

end MetaMathlibExt
