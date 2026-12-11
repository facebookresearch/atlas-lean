/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Complex balancing and detailed balancing under formal balancing

For a reversible mass-action system with finitely many vertices and species, complex balance
at a positive concentration and formal balance of the rate constants imply detailed balance
at that concentration. A strict flux inequality would propagate to a simple directed cycle;
multiplying around this cycle contradicts formal balance. Conversely, detailed balance implies
complex balance by summation and formal balance by multiplication around each cycle.

## References

* Alicia Dickenstein and Mercedes Pérez Millán, *How Far is Complex Balancing from Detailed
  Balancing?*, Bulletin of Mathematical Biology 73 (2011), 811–828, Theorem 1.1.
  https://doi.org/10.1007/s11538-010-9611-7
* Martin Feinberg, *Necessary and sufficient conditions for detailed balancing in mass action
  systems of arbitrary complexity*, Chemical Engineering Science 44 (1989), 1819–1827
  (detailed balance implies formal balance, as cited by Dickenstein and Pérez Millán).

Sources: A. Dickenstein, M. Pérez Millán, "How far is complex balancing from detailed
balancing?", Bull. Math. Biol. 73 (2011) 811–828, Section 1, Theorem 1.1 (arXiv:1001.0947);
M. Feinberg, "Necessary and sufficient conditions for detailed balancing in mass action
systems of arbitrary complexity", Chem. Eng. Sci. 44 (1989) 1819–1827.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.ComplexDetailedBalance

variable {V S : Type*} [Fintype V] [Fintype S]

/-- The monomial `c^y = ∏_s c_s ^ y_s`. -/
noncomputable def monomial (c : S → ℝ) (y : S → ℕ) : ℝ :=
  ∏ s, c s ^ y s

/-- `κ` is the rate matrix of a reversible mass-action system on the vertices `V`: no loops,
nonnegative entries, and `κ i j > 0` exactly when `κ j i > 0` (every edge has its reverse). -/
def IsReversibleRates (κ : V → V → ℝ) : Prop :=
  (∀ i, κ i i = 0) ∧ (∀ i j, 0 ≤ κ i j) ∧ ∀ i j, 0 < κ i j → 0 < κ j i

/-- The system is complex balanced: some positive `c` has `Ψ(c) A_κ = 0`, that is, at every
vertex `i`, `∑_j κ_{ji} c^{y_j} = (∑_j κ_{ij}) c^{y_i}`. -/
def IsComplexBalanced (y : V → S → ℕ) (κ : V → V → ℝ) : Prop :=
  ∃ c : S → ℝ, (∀ s, 0 < c s) ∧
    ∀ i, ∑ j, κ j i * monomial c (y j) = (∑ j, κ i j) * monomial c (y i)

/-- The system is detailed balanced: some positive `c` has `κ_{ij} c^{y_i} = κ_{ji} c^{y_j}` for
all vertices `i`, `j` (for reversible rates, `IsReversibleRates`, both sides vanish on
non-edges). -/
def IsDetailedBalanced (y : V → S → ℕ) (κ : V → V → ℝ) : Prop :=
  ∃ c : S → ℝ, (∀ s, 0 < c s) ∧ ∀ i j, κ i j * monomial c (y i) = κ j i * monomial c (y j)

/-- The rate constants are formally balanced: for every cycle `v_0, …, v_{m+2}` of `m + 3 ≥ 3`
distinct vertices with `κ (v i) (v (i + 1)) > 0` for every `i` (indices mod `m + 3`), the product
of the rate constants along the cycle equals the product along the reversed cycle. -/
def IsFormallyBalanced (κ : V → V → ℝ) : Prop :=
  ∀ (m : ℕ) (v : Fin (m + 3) → V), Function.Injective v →
    (∀ i, 0 < κ (v i) (v (i + 1))) →
      ∏ i, κ (v i) (v (i + 1)) = ∏ i, κ (v (i + 1)) (v i)

/- The concentration monomial as a product of species powers. -/
theorem monomial_eq_prod (c : S → ℝ) (y : S → ℕ) : monomial c y = ∏ s, c s ^ y s := rfl

omit [Fintype V] in
/- The diagonal, sign and reverse-edge conditions on the rate constants. -/
theorem isReversibleRates_iff (κ : V → V → ℝ) :
    IsReversibleRates κ ↔
      (∀ i, κ i i = 0) ∧ (∀ i j, 0 ≤ κ i j) ∧ ∀ i j, 0 < κ i j → 0 < κ j i := Iff.rfl

/-- **Complex balance as equality of flux sums.** For finitely many vertices and species,
a system is complex balanced exactly when some positive concentration makes the incoming
and outgoing mass-action flux sums equal at every vertex. -/
theorem isComplexBalanced_iff (y : V → S → ℕ) (κ : V → V → ℝ) :
    IsComplexBalanced y κ ↔
      ∃ c : S → ℝ, (∀ s, 0 < c s) ∧
        ∀ i, ∑ j, κ j i * monomial c (y j) = ∑ j, κ i j * monomial c (y i) := by
  simp only [IsComplexBalanced, Finset.sum_mul]

omit [Fintype V] in
/- Detailed balance in terms of the two fluxes on each pair. -/
theorem isDetailedBalanced_iff (y : V → S → ℕ) (κ : V → V → ℝ) :
    IsDetailedBalanced y κ ↔
      ∃ c : S → ℝ, (∀ s, 0 < c s) ∧
        ∀ i j, κ i j * monomial c (y i) = κ j i * monomial c (y j) := Iff.rfl

omit [Fintype V] in
/- The product criterion for formal balance on simple cycles. -/
theorem isFormallyBalanced_iff (κ : V → V → ℝ) :
    IsFormallyBalanced κ ↔
      ∀ (m : ℕ) (v : Fin (m + 3) → V), Function.Injective v →
        (∀ i, 0 < κ (v i) (v (i + 1))) →
          ∏ i, κ (v i) (v (i + 1)) = ∏ i, κ (v (i + 1)) (v i) := Iff.rfl

/-- **Complex balance under formal balance is detailed balance** (Dickenstein–Pérez Millán 2011,
Theorem 1.1). Let `V` and `S` be finite, let `y : V → S → ℕ` label the vertices by complexes
(not necessarily distinct), and let `κ` be the rate matrix of a reversible mass-action system:
`κ i i = 0`, `κ i j ≥ 0`, and `κ i j > 0` implies `κ j i > 0`. Then the rate constants are
formally balanced and the system is complex balanced (some positive `c` has `Ψ(c) A_κ = 0`) if
and only if the system is detailed balanced (some positive `c` has
`κ_{ij} c^{y_i} = κ_{ji} c^{y_j}` for all `i`, `j`).

Source: A. Dickenstein, M. Pérez Millán, Bull. Math. Biol. 73 (2011) 811–828, Theorem 1.1. -/
theorem isFormallyBalanced_and_isComplexBalanced_iff_isDetailedBalanced
    (y : V → S → ℕ) {κ : V → V → ℝ} (hκ : IsReversibleRates κ) :
    IsFormallyBalanced κ ∧ IsComplexBalanced y κ ↔ IsDetailedBalanced y κ := by
  classical
  have hr := (isReversibleRates_iff κ).mp hκ
  have hmon {c : S → ℝ} (hc : ∀ s, 0 < c s) (i : V) : 0 < monomial c (y i) := by
    rw [monomial_eq_prod]
    exact Finset.prod_pos fun s _ => pow_pos (hc s) _
  -- Rotating the cycle only permutes the concentration factors in the product of fluxes.
  have hcycle {c : S → ℝ} (hc : ∀ s, 0 < c s) (m : ℕ) (v : Fin (m + 3) → V) :
      (∏ i, κ (v i) (v (i + 1)) * monomial c (y (v i))) =
          (∏ i, κ (v (i + 1)) (v i) * monomial c (y (v (i + 1)))) ↔
        (∏ i, κ (v i) (v (i + 1))) = ∏ i, κ (v (i + 1)) (v i) := by
    have hrot : (∏ i, monomial c (y (v (i + 1)))) = ∏ i, monomial c (y (v i)) :=
      Fintype.prod_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
    simp only [Finset.prod_mul_distrib, hrot]
    constructor
    · intro h
      exact mul_right_cancel₀ (Finset.prod_pos fun i _ => hmon hc (v i)).ne' h
    · intro h
      rw [h]
  constructor
  · rintro ⟨hf, hb⟩
    obtain ⟨c, hc, hb⟩ := (isComplexBalanced_iff y κ).mp hb
    refine (isDetailedBalanced_iff y κ).mpr ⟨c, hc, ?_⟩
    let flux (i j : V) := κ i j * monomial c (y i)
    have hn (i j : V) : 0 ≤ flux i j := mul_nonneg (hr.2.1 i j) (hmon hc i).le
    have hsum (i : V) : ∑ j, (flux i j - flux j i) = 0 := by
      rw [Finset.sum_sub_distrib, hb i, sub_self]
    suffices noStrict : ¬ ∃ i j, flux j i < flux i j by
      intro i j
      exact le_antisymm (le_of_not_gt fun h => noStrict ⟨i, j, h⟩)
        (le_of_not_gt fun h => noStrict ⟨j, i, h⟩)
    rintro ⟨i, j, hij⟩
    -- Each vertex reached by a strict edge has a strict edge leaving it, by vertex balance.
    have forward {a b : V} (hab : flux b a < flux a b) : ∃ d, flux d b < flux b d := by
      by_contra! h
      have hs := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
        (f := fun d => flux b d - flux d b) (g := fun _ => (0 : ℝ))
        (fun d _ => sub_nonpos.mpr (h d)) ⟨a, Finset.mem_univ a, sub_neg.mpr hab⟩
      simp only [hsum, Finset.sum_const_zero, lt_irrefl] at hs
    let Active := {a : V // ∃ b, flux b a < flux a b}
    let next (a : Active) : Active :=
      ⟨a.property.choose, forward a.property.choose_spec⟩
    have hnext (a : Active) : flux (next a).val a.val < flux a.val (next a).val :=
      a.property.choose_spec
    let start : Active := ⟨i, j, hij⟩
    -- An orbit in the finite active set repeats; take one minimal period after the repeat.
    obtain ⟨a, b, hab, heq⟩ : ∃ a b : ℕ, a < b ∧ next^[a] start = next^[b] start := by
      obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => next^[n] start)
      rcases lt_or_gt_of_ne hab with hab | hba
      · exact ⟨a, b, hab, heq⟩
      · exact ⟨b, a, hba, heq.symm⟩
    let first := next^[a] start
    have hp : Function.IsPeriodicPt next (b - a) first := by
      change next^[b - a] (next^[a] start) = next^[a] start
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le, heq]
    let n := Function.minimalPeriod next first
    have hnpos : 0 < n := hp.minimalPeriod_pos (Nat.sub_pos_of_lt hab)
    have hnfix : next^[n] first = first := Function.iterate_minimalPeriod
    have hnlarge : 3 ≤ n := by
      by_contra! h
      have hcases : n = 1 ∨ n = 2 := by omega
      rcases hcases with h | h
      · rw [h, Function.iterate_one] at hnfix
        exact (lt_irrefl _) (by simpa only [hnfix] using hnext first)
      · rw [h, Function.iterate_succ_apply', Function.iterate_one] at hnfix
        exact (not_lt_of_gt (hnext first)) (by simpa only [hnfix] using hnext (next first))
    let m := n - 3
    have hm : m + 3 = n := Nat.sub_add_cancel hnlarge
    let orbit (k : Fin (m + 3)) := next^[k.val] first
    let v (k : Fin (m + 3)) : V := (orbit k).val
    have hv : Function.Injective v := by
      intro r s hrs
      apply Fin.ext
      have hr' : r.val < n := by simpa only [hm] using r.isLt
      have hs' : s.val < n := by simpa only [hm] using s.isLt
      exact Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.mpr hr')
        (Set.mem_Iio.mpr hs') (Subtype.ext hrs)
    have hstep (k : Fin (m + 3)) : orbit (k + 1) = next (orbit k) := by
      change next^[(k + 1).val] first = next (next^[k.val] first)
      rw [← Function.iterate_succ_apply' next k.val first, Fin.val_add, Fin.val_one]
      by_cases hlast : k.val + 1 = m + 3
      · have hk : k.val.succ = n := hlast.trans hm
        rw [hlast, Nat.mod_self, Function.iterate_zero_apply, hk, hnfix]
      · rw [Nat.mod_eq_of_lt (lt_of_le_of_ne (Nat.succ_le_of_lt k.isLt) hlast)]
    have hstrict (k : Fin (m + 3)) : flux (v (k + 1)) (v k) < flux (v k) (v (k + 1)) := by
      simpa only [v, hstep] using hnext (orbit k)
    have hκpos (k : Fin (m + 3)) : 0 < κ (v k) (v (k + 1)) :=
      pos_of_mul_pos_left ((hn _ _).trans_lt (hstrict k)) (hmon hc _).le
    have hlt : (∏ k, flux (v (k + 1)) (v k)) < ∏ k, flux (v k) (v (k + 1)) :=
      Finset.prod_lt_prod_of_nonempty₀
        (fun k _ => mul_pos (hr.2.2 _ _ (hκpos k)) (hmon hc _))
        (fun k _ => hstrict k) Finset.univ_nonempty
    have he := (hcycle hc m v).mpr ((isFormallyBalanced_iff κ).mp hf m v hv hκpos)
    exact (ne_of_gt hlt) he
  · intro hd
    obtain ⟨c, hc, hd⟩ := (isDetailedBalanced_iff y κ).mp hd
    refine ⟨(isFormallyBalanced_iff κ).mpr ?_, (isComplexBalanced_iff y κ).mpr ⟨c, hc, ?_⟩⟩
    · intro m v _ _
      exact (hcycle hc m v).mp (Finset.prod_congr rfl fun k _ => hd (v k) (v (k + 1)))
    · intro i
      exact Finset.sum_congr rfl fun j _ => hd j i

end Domains.Biology.Dynamics.ComplexDetailedBalance
