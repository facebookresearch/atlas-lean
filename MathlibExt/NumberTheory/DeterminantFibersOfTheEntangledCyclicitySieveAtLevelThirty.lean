/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Determinant-conditioned identity obstructions at level thirty
-/
namespace EntangledThirtySieve
open Finset
private abbrev M (q : ℕ) :=
  (ZMod q × ZMod q) × (ZMod q × ZMod q)

private def det {q : ℕ} (a : M q) : ZMod q :=
  a.1.1 * a.2.2 - a.1.2 * a.2.1

private def oneM (q : ℕ) : M q :=
  ((1, 0), (0, 1))

private def vec : Fin 3 → (ZMod 2 × ZMod 2) :=
  ![(0, 1), (1, 0), (1, 1)]

private def im (a : M 2) (j : Fin 3) : ℕ :=
  let x := vec j
  (a.1.1 * x.1 + a.1.2 * x.2).val * 2 + (a.2.1 * x.1 + a.2.2 * x.2).val

private def even (a : M 2) : Bool :=
  decide
    (((univ : Finset (Fin 3 × Fin 3)).filter fun (i, j) => i < j ∧ im a j < im a i).card %
        2 =
      0)

private def compatible (u : ZMod 3) (v : ZMod 5) : Bool :=
  decide ((u = 1) ↔ (v = 1 ∨ v = 4))

private def left (u : ZMod 3) (v : ZMod 5) : Finset (M 2) :=
  univ.filter fun a => det a ≠ 0 ∧ even a = compatible u v

private def mid (u : ZMod 3) : Finset (M 3) :=
  univ.filter fun a => det a = u

private def right (v : ZMod 5) : Finset (M 5) :=
  univ.filter fun a => det a = v

private lemma loc :
    (∀ u : ZMod 3,
        ∀ v : ZMod 5,
          u ≠ 0 →
            v ≠ 0 → (left u v).card = 3 ∧ (oneM 2 ∈ left u v ↔ compatible u v = true)) ∧
      (∀ u : ZMod 3, u ≠ 0 → (mid u).card = 24 ∧ (oneM 3 ∈ mid u ↔ u = 1)) ∧
        (∀ v : ZMod 5, v ≠ 0 → (right v).card = 120 ∧ (oneM 5 ∈ right v ↔ v = 1)) :=
  by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

private def indicator {α : Type*} [DecidableEq α] (b : Fin 2) (e : α) (x : α) : Prop :=
  (b = 1 ↔ x = e)

private instance instIdentityIndicatorDec {α : Type*} [DecidableEq α] (b : Fin 2)
    (e x : α) : Decidable (indicator b e x) := by unfold indicator; infer_instance

private lemma factor {α : Type*} [DecidableEq α] (s : Finset α) (b : Fin 2) (e : α) :
    (s.filter (indicator b e)).card =
      if b = 1 then (if e ∈ s then 1 else 0) else s.card - (if e ∈ s then 1 else 0) := by
  by_cases h : b = 1
  · have eq : s.filter (indicator b e) = s.filter (fun x => x = e) := by
      apply filter_congr; intro x _; simp [indicator, h]
    rw [eq]; by_cases he : e ∈ s <;> simp [h, Finset.filter_eq', he]
  · have eq : s.filter (indicator b e) = s.erase e := by
      ext x
      simp [indicator, h, ne_comm, and_comm]
    simp only [h, ↓reduceIte, eq]; by_cases he : e ∈ s <;> simp [he, card_erase_of_mem]

private def bit (k : Fin 8) (i : ℕ) : Fin 2 :=
  ⟨k.val / 2 ^ i % 2, by omega⟩

private def cell (u : ZMod 3) (v : ZMod 5) (k : Fin 8) : Finset (M 2 × M 3 × M 5) :=
  ((left u v).filter (indicator (bit k 0) (oneM 2))) ×ˢ
    (((mid u).filter (indicator (bit k 1) (oneM 3))) ×ˢ
      ((right v).filter (indicator (bit k 2) (oneM 5))))

private def size (n j : ℕ) (b : Fin 2) : ℕ :=
  if b = 1 then j else n - j

private def count (u : ZMod 3) (v : ZMod 5) (k : Fin 8) : ℕ :=
  size 3 (if compatible u v then 1 else 0) (bit k 0) *
      size 24 (if u = 1 then 1 else 0) (bit k 1) *
    size 120 (if v = 1 then 1 else 0) (bit k 2)

private lemma evaluate (u : ZMod 3) (v : ZMod 5) (k : Fin 8) (hu : u ≠ 0) (hv : v ≠ 0) :
    (cell u v k).card = count u v k := by
  obtain ⟨a, b⟩ := loc.1 u v hu hv; obtain ⟨c, d⟩ := loc.2.1 u hu
  obtain ⟨e, f⟩ := loc.2.2 v hv
  simp only [cell, card_product, factor, a, b, c, d, e, f, count, size, mul_assoc]

private def ud (i : Fin 2) : ZMod 3 :=
  (i.val + 1 : ℕ)

private def vd (i : Fin 4) : ZMod 5 :=
  (i.val + 1 : ℕ)

private def hist : Fin 8 → ℕ :=
  ![56282, 11257, 1198, 239, 118, 23, 2, 1]

private lemma sums :
    (∀ k : Fin 8, ∑ i : Fin 2, ∑ j : Fin 4, count (ud i) (vd j) k = hist k) ∧
      (∀ i : Fin 2, ∀ j : Fin 4, ∑ k : Fin 8, count (ud i) (vd j) k = 8640) ∧
        ∑ k : Fin 8, hist k = 69120 :=
  by decide +kernel

private def weight (k : Fin 8) (x y z : ℤ) : ℤ :=
  (if bit k 0 = 1 then x else 1) * (if bit k 1 = 1 then y else 1) *
    (if bit k 2 = 1 then z else 1)

private lemma generate (u : ZMod 3) (v : ZMod 5) (x y z : ℤ) :
    ∑ k : Fin 8, (count u v k : ℤ) * weight k x y z =
      (3 + (if compatible u v then x - 1 else 0)) * (24 + (if u = 1 then y - 1 else 0)) *
        (120 + (if v = 1 then z - 1 else 0)) := by
  let core (a b c : Bool) (k : Fin 8) : ℕ :=
    size 3 (if a then 1 else 0) (bit k 0) * size 24 (if b then 1 else 0) (bit k 1) *
      size 120 (if c then 1 else 0) (bit k 2)
  have id (a b c : Bool) :
    ∑ k : Fin 8, (core a b c k : ℤ) * weight k x y z =
      (3 + (if a then x - 1 else 0)) * (24 + (if b then y - 1 else 0)) *
        (120 + (if c then z - 1 else 0)) := by
    cases a <;> cases b <;> cases c <;>
        norm_num [core, Fin.sum_univ_succ, size, weight, bit] <;>
      ring
  simpa only [core, count, decide_eq_true_eq] using
    id (compatible u v) (decide (u = 1)) (decide (v = 1))

private lemma cells (u : ZMod 3) (v : ZMod 5) (k : Fin 8) (x : M 2 × M 3 × M 5) :
    x ∈ cell u v k ↔
      det x.1 ≠ 0 ∧
        even x.1 = compatible u v ∧
          det x.2.1 = u ∧
            det x.2.2 = v ∧
              (bit k 0 = 1 ↔ x.1 = oneM 2) ∧
                (bit k 1 = 1 ↔ x.2.1 = oneM 3) ∧ (bit k 2 = 1 ↔ x.2.2 = oneM 5) := by
  simp only [cell, left, mid, right, mem_product, mem_filter, mem_univ, true_and,
    indicator]
  tauto

private lemma essential :
    (∀ i, ud i ≠ 0) ∧
      (∀ j, vd j ≠ 0) ∧
        (∀ u : ZMod 3, u ≠ 0 ↔ ∃ i : Fin 2, ud i = u) ∧
          (∀ v : ZMod 5, v ≠ 0 ↔ ∃ i : Fin 4, vd i = v) :=
  by decide +kernel

/-- **The determinant fibers of a level-thirty cyclicity sieve.**
In the product of $\mathrm{GL}_2(\mathbf F_\ell)$ for $\ell=2,3,5$, impose
$\operatorname{sgn}(g_2)=\chi_3(\det g_3)\chi_5(\det g_5)$, where the sign is
taken on the three nonzero vectors and the characters are quadratic. An obstruction
at $\ell$ means $g_\ell=I$. Of $69120$ elements, $56282$ avoid every obstruction.
Their proportion $28141/34560$ is smaller than the independent product by $1/138240$.

For $u=\det g_3$ and $v=\det g_5$, put $e=[\chi_3(u)\chi_5(v)=1]$. On this fiber
the generating polynomial for the three identity events is
$$(3+e(X-1))(24+[u=1](Y-1))(120+[v=1](Z-1)).$$
Indeed three matrices have each sign at two and the determinant kernels at three
and five have sizes 24 and 120. With a single obstruction at two, three or five
the counts are $11257,1198,118$. With just the obstructions at two and three,
two and five, or three and five the counts are $239,23,2$; all three occur once.
These are counts for the specified finite subgroup, not densities of primes.

Source: A. C. Cojocaru, [Primes, elliptic curves and cyclic groups: a synopsis](https://swc-math.github.io/aws/2016/2016CojocaruNotes.pdf#page=17),
Lemma 43 and eq. (11), p. 17; Lemma 31 and Proposition 33, p. 12, and Proposition 59,
p. 32. The complete-splitting sieve and index-two constraint are inputs. The finite
character relation and its fiber counts are the specialization derived here. -/
public theorem determinant_fibers_of_the_entangled_cyclicity_sieve_at_level_thirty :
    let M (q : ℕ) := (ZMod q × ZMod q) × (ZMod q × ZMod q)
    let det (q : ℕ) (a : M q) := a.1.1 * a.2.2 - a.1.2 * a.2.1
    let idm (q : ℕ) : M q := ((1, 0), (0, 1))
    let vec : Fin 3 → (ZMod 2 × ZMod 2) := ![(0, 1), (1, 0), (1, 1)]
    let im (a : M 2) (j : Fin 3) :=
      let v := vec j
      (a.1.1 * v.1 + a.1.2 * v.2).val * 2 + (a.2.1 * v.1 + a.2.2 * v.2).val
    let even (a : M 2) :=
      decide
        (((univ : Finset (Fin 3 × Fin 3)).filter fun (i, j) =>
                i < j ∧ im a j < im a i).card %
            2 =
          0)
    let s (u : ZMod 3) (v : ZMod 5) := decide ((u = 1) ↔ (v = 1 ∨ v = 4))
    let ud (i : Fin 2) : ZMod 3 := (i.val + 1 : ℕ)
    let vd (j : Fin 4) : ZMod 5 := (j.val + 1 : ℕ)
    let bit (k : Fin 8) (i : ℕ) : Fin 2 := ⟨k.val / 2 ^ i % 2, by omega⟩
    ∃ F : ZMod 3 → ZMod 5 → Fin 8 → Finset (M 2 × M 3 × M 5),
      (∀ u v k x,
          x ∈ F u v k ↔
            det 2 x.1 ≠ 0 ∧
              even x.1 = s u v ∧
                det 3 x.2.1 = u ∧
                  det 5 x.2.2 = v ∧
                    (bit k 0 = 1 ↔ x.1 = idm 2) ∧
                      (bit k 1 = 1 ↔ x.2.1 = idm 3) ∧ (bit k 2 = 1 ↔ x.2.2 = idm 5)) ∧
        (∀ u v,
            u ≠ 0 →
              v ≠ 0 →
                ∀ x y z : ℤ,
                  (∑ k : Fin 8,
                      ((F u v k).card : ℤ) *
                        ((if bit k 0 = 1 then x else 1) * (if bit k 1 = 1 then y else 1) *
                          (if bit k 2 = 1 then z else 1))) =
                    (3 + (if s u v then x - 1 else 0)) *
                        (24 + (if u = 1 then y - 1 else 0)) *
                      (120 + (if v = 1 then z - 1 else 0))) ∧
          (∀ i : Fin 2, ∀ j : Fin 4, (∑ k : Fin 8, (F (ud i) (vd j) k).card) = 8640) ∧
            let totals (k : Fin 8) := ∑ i : Fin 2, ∑ j : Fin 4, (F (ud i) (vd j) k).card
            (∀ k, totals k = ![56282, 11257, 1198, 239, 118, 23, 2, 1] k) ∧
              (∑ k, totals k) = 69120 ∧
                (totals 0 : ℚ) / 69120 = 28141 / 34560 ∧
                  (5 / 6 : ℚ) * (47 / 48) * (479 / 480) - (totals 0 : ℚ) / 69120 =
                    1 / 138240 := by
  intro M det idm vec im even s ud vd bit; refine ⟨cell, cells, ?_, ?_, ?_⟩
  · intro u v hu hv x y z
    change (∑ k : Fin 8, ((cell u v k).card : ℤ) * weight k x y z) = _
    simp only [evaluate u v _ hu hv]; exact generate u v x y z
  · intro i j
    change
      (∑ k : Fin 8,
          (cell (EntangledThirtySieve.ud i) (EntangledThirtySieve.vd j) k).card) =
        8640
    simp only [evaluate _ _ _ (essential.1 i) (essential.2.1 j)]; exact sums.2.1 i j
  · intro totals
    have e (k : Fin 8) : totals k = hist k := by
      change
        (∑ i : Fin 2,
            ∑ j : Fin 4,
              (cell (EntangledThirtySieve.ud i) (EntangledThirtySieve.vd j) k).card) =
          hist k
      simpa only [evaluate _ _ _ (essential.1 _) (essential.2.1 _)] using (sums.1 k)
    exact
      ⟨e, by simpa only [e] using sums.2.2, by rw [e]; norm_num [hist], by
        rw [e]
        norm_num [hist]⟩


end EntangledThirtySieve
