/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Sym.Card

/-!
# Lopsided and blocked set disjointness

In lopsided set disjointness Alice has exactly `N` elements of `[N] × [B]`, while Bob may
have any subset. In the blocked restriction Alice has one element per row.

## Proof of the reduction

The witnesses in this proof encode Alice's row counts in the message. They give each
original row one new row per element of Alice's set in it. Alice puts a different element
in each new row and Bob copies his original row into each of its new rows. This preserves
disjointness, even when some original rows are empty on Alice's side. The theorem does not
require other witnesses to use this construction.

Reference: M. Pătraşcu, *Unifying the Landscape of Cell-Probe Lower Bounds*, SIAM Journal
on Computing 40(3) (2011), §1.2 and §3, Lemma 9, https://arxiv.org/abs/1010.3783.
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Computability.CommunicationComplexity.LopsidedDisjointness

/-- Alice's input to lopsided set disjointness on `[N] × [B]`: an `N`-element subset. -/
abbrev LopsidedInput (N B : ℕ) := {S : Finset (Fin N × Fin B) // S.card = N}

/-- Alice's input to blocked lopsided set disjointness on `[N] × [B]`: a choice of one
column in each of the `N` rows. -/
abbrev BlockedInput (N B : ℕ) := Fin N → Fin B

/-- Bob's input to either version of lopsided set disjointness on `[N] × [B]`: any subset. -/
abbrev BobInput (N B : ℕ) := Finset (Fin N × Fin B)

/-- **Lopsided set disjointness.** In the universe `[N] × [B]`, Alice holds an `N`-element
set `S` and Bob holds an arbitrary set `T`. The answer is yes exactly when the sets are
disjoint. See Pătraşcu, *Unifying the Landscape of Cell-Probe Lower Bounds*, §1.2. -/
def Lopsided {N B : ℕ} (S : LopsidedInput N B) (T : BobInput N B) : Prop :=
  Disjoint S.val T

/-- **Blocked lopsided set disjointness.** In the universe `[N] × [B]`, Alice holds one
column `a i` in each row `i` and Bob holds an arbitrary set `T`. The answer is yes
exactly when none of the pairs `(i, a i)` belongs to `T`. See Pătraşcu, *Unifying the
Landscape of Cell-Probe Lower Bounds*, §3. -/
def Blocked {N B : ℕ} (a : BlockedInput N B) (T : BobInput N B) : Prop :=
  ∀ i, (i, a i) ∉ T

/-- The number of possible `N`-element inputs for Alice on `[N] × [B]` is `choose (N * B) N`. -/
theorem card_lopsidedInput (N B : ℕ) :
    Fintype.card (LopsidedInput N B) = (N * B).choose N := by
  simp only [LopsidedInput, Fintype.card_finset_len, Fintype.card_prod, Fintype.card_fin]

/-- Alice has `B ^ N` possible inputs when she picks exactly one column per row. -/
theorem card_blockedInput (N B : ℕ) : Fintype.card (BlockedInput N B) = B ^ N := by
  simp only [BlockedInput, Fintype.card_fun, Fintype.card_fin]

/-- Bob has `2 ^ (N * B)` possible inputs in either version. -/
theorem card_bobInput (N B : ℕ) : Fintype.card (BobInput N B) = 2 ^ (N * B) := by
  simp only [BobInput, Fintype.card_finset, Fintype.card_prod, Fintype.card_fin]

private abbrev RowCounts (N : ℕ) := {c : Fin N → ℕ // ∑ i, c i = N}

private abbrev RowFiber {N B : ℕ} (S : LopsidedInput N B) (i : Fin N) :=
  {z : ↥S.val // z.val.1 = i}

private noncomputable def rowCounts {N B : ℕ} (S : LopsidedInput N B) : RowCounts N :=
  ⟨fun i ↦ Fintype.card (RowFiber S i), by
    calc
      ∑ i, Fintype.card (RowFiber S i) = Fintype.card (Σ i, RowFiber S i) := by
        rw [Fintype.card_sigma]
      _ = Fintype.card ↥S.val :=
        Fintype.card_congr (Equiv.sigmaFiberEquiv (fun z : ↥S.val ↦ z.val.1))
      _ = N := (Fintype.card_coe S.val).trans S.property⟩

-- This choice of row labels depends only on the transmitted counts.
private noncomputable def slotEquiv {N : ℕ} (c : RowCounts N) :
    Fin N ≃ (Σ i : Fin N, Fin (c.val i)) := by
  have hc : Fintype.card (Σ i : Fin N, Fin (c.val i)) = N := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using c.property
  exact (Fintype.equivFinOfCardEq hc).symm

private noncomputable def rowEquiv {N B : ℕ} (S : LopsidedInput N B) (i : Fin N) :
    Fin ((rowCounts S).val i) ≃ RowFiber S i :=
  (Fintype.equivFin (RowFiber S i)).symm

private noncomputable def elementEquiv {N B : ℕ} (S : LopsidedInput N B) : Fin N ≃ ↥S.val :=
  (slotEquiv (rowCounts S)).trans
    ((Equiv.sigmaCongrRight (rowEquiv S)).trans
      (Equiv.sigmaFiberEquiv (fun z : ↥S.val ↦ z.val.1)))

private theorem elementEquiv_row {N B : ℕ} (S : LopsidedInput N B) (j : Fin N) :
    (elementEquiv S j).val.1 = (slotEquiv (rowCounts S) j).1 :=
  (rowEquiv S (slotEquiv (rowCounts S) j).1 (slotEquiv (rowCounts S) j).2).property

private noncomputable def aliceByCounts {N B : ℕ} (S : LopsidedInput N B) : BlockedInput N B :=
  fun j ↦ (elementEquiv S j).val.2

private noncomputable def bobByCounts {N B : ℕ} (c : RowCounts N) (T : BobInput N B) :
    BobInput N B :=
  Finset.univ.filter fun z ↦ ((slotEquiv c z.1).1, z.2) ∈ T

private theorem lopsided_iff_blocked_by_counts {N B : ℕ} (S : LopsidedInput N B)
    (T : BobInput N B) : Lopsided S T ↔ Blocked (aliceByCounts S) (bobByCounts (rowCounts S) T) := by
  rw [Lopsided, Finset.disjoint_left]
  unfold Blocked
  constructor
  · intro hd j hj
    have hm := (Finset.mem_filter.mp hj).2
    change ((slotEquiv (rowCounts S) j).1, (elementEquiv S j).val.2) ∈ T at hm
    rw [← elementEquiv_row S j] at hm
    exact hd (elementEquiv S j).property hm
  · intro hb z hz hT
    obtain ⟨j, hj⟩ := (elementEquiv S).surjective ⟨z, hz⟩
    apply hb j
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change ((slotEquiv (rowCounts S) j).1, (elementEquiv S j).val.2) ∈ T
    rw [← elementEquiv_row S j, hj]
    exact hT

-- Count messages by weak compositions (stars and bars), as in Pătraşcu's proof.
private noncomputable def countCode (N : ℕ) : RowCounts N ↪ (Fin (2 * N) → Bool) := by
  classical
  let e := Sym.equivNatSumOfFintype (Fin N) N
  letI : Fintype (RowCounts N) := Fintype.ofEquiv (Sym (Fin N) N) e
  have hc : Fintype.card (RowCounts N) = (N + N - 1).choose N := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e.symm, Nat.card_eq_fintype_card,
      Sym.card_sym_eq_choose, Fintype.card_fin]
  have hle : Fintype.card (RowCounts N) ≤ Fintype.card (Fin (2 * N) → Bool) := by
    rw [hc, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact (Fintype.equivFin (RowCounts N)).toEmbedding.trans
    ((Fin.castLEEmb hle).trans (Fintype.equivFin (Fin (2 * N) → Bool)).symm.toEmbedding)

/-- **Reduction from lopsided to blocked set disjointness.** For sets on `[N] × [B]`
with Alice's set of size `N`, there exist a `2 * N`-bit message and a blocked input, each
determined by Alice's set alone, and a transformation of Bob's set depending only on his
own input and the message. The original sets are disjoint exactly when the resulting
blocked instance is disjoint. This is a nonuniform one-way preprocessing bound, not a
bound on the cost of solving the resulting blocked instance.

Source: M. Pătraşcu, *Unifying the Landscape of Cell-Probe Lower Bounds*, SIAM Journal
on Computing 40(3) (2011), §3, Lemma 9, https://arxiv.org/abs/1010.3783. -/
theorem reduces_to_blocked (N B : ℕ) :
    ∃ send : LopsidedInput N B → (Fin (2 * N) → Bool),
      ∃ alice : LopsidedInput N B → BlockedInput N B,
        ∃ bob : (Fin (2 * N) → Bool) → BobInput N B → BobInput N B,
          ∀ S T, Lopsided S T ↔ Blocked (alice S) (bob (send S) T) := by
  classical
  let code := countCode N
  refine ⟨fun S ↦ code (rowCounts S), aliceByCounts,
    (fun w T ↦ if h : ∃ c : RowCounts N, code c = w then bobByCounts h.choose T else ∅), ?_⟩
  intro S T
  have h : ∃ c : RowCounts N, code c = code (rowCounts S) := ⟨rowCounts S, rfl⟩
  have hc : h.choose = rowCounts S := code.injective h.choose_spec
  rw [dif_pos h, hc]
  exact lopsided_iff_blocked_by_counts S T

end MathlibExt.Computability.CommunicationComplexity.LopsidedDisjointness
