/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# List size and advice for reconstruction from a statistical test

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.1, Definition 7.65, pp. 261–262; §7.7.2, Proposition 7.72, pp. 266–267; The source
characterizes unbounded-time black-box reconstruction by a list bound; here advice counting is
separated from the generator-specific test. -/

@[expose] public section
namespace Complexity.AdviceReconstruction

open Finset
variable {I S Y : Type*} [Fintype I] [DecidableEq I] [Fintype S] [Fintype Y] [DecidableEq Y]

/-- **Truth tables distinguished by an output event.** For each Boolean truth table $f$ on
finite $I$, a generator maps a uniform seed to an output. The list for event $T$ contains
exactly the tables for which the fraction of seeds landing in $T$ exceeds the fraction of
outputs in $T$ by strictly more than $e$. Empty averages are interpreted as zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.2, Construction 7.71 and Proposition 7.72, pp. 266–267; The source indexes rows by oracle
truth tables; here membership means positive acceptance excess strictly above e on finite
alphabets. -/
noncomputable def distinguished (G : (I → Bool) → S → Y) (e : ℝ) (T : Finset Y) :
    Finset (I → Bool) := open Classical in univ.filter fun f ↦
  (T.card : ℝ) / Fintype.card Y + e < (univ.filter fun s ↦ G f s ∈ T).card / (Fintype.card S : ℝ)

/-- **Per-input reconstruction with one advice value.** Given a list `C T` of truth tables
for each test `T` and a finite coin type `R`, there is a single reduction
`red : Finset Y → Fin K → I → R → Bool` such that, for each test `T` and each table `f` in the
list `C T`, some advice value `z` makes `red T z i` agree with `f i` on at least two thirds of
the coins `r : R`, for every input `i`. The advice may depend on the test and table but not on
the input or coins, and computation is unrestricted. When `R` is nonempty this is success
probability at least $2/3$ under uniform coins; when `R` is empty the condition holds
trivially, so the theorems below assume `[Nonempty R]`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.1, Definition 7.65, pp. 261–262; §7.7.2, Proposition 7.72, pp. 266–267; The definition has
a time-t reduction and k advice bits; here time is unrestricted, advice has K values, and one
advice choice must work on every input with success ≥2/3. -/
def Reconstructs (C : Finset Y → Finset (I → Bool)) (K : ℕ) (R : Type*) [Fintype R] :=
  ∃ red : Finset Y → Fin K → I → R → Bool, ∀ T, ∀ f ∈ C T, ∃ z, ∀ i,
    2 * Fintype.card R ≤ 3 * (univ.filter (fun r ↦ red T z i r = f i)).card

omit [DecidableEq I] [Fintype I] [Fintype Y] [DecidableEq Y] in
private lemma one_table {R : Type*} [Fintype R] [Nonempty R] (g : I → R → Bool) (f h : I → Bool)
    (hf : ∀ i, 2 * Fintype.card R ≤ 3 * (univ.filter fun r ↦ g i r = f i).card)
    (hh : ∀ i, 2 * Fintype.card R ≤ 3 * (univ.filter fun r ↦ g i r = h i).card) : f = h := by
  classical
  funext i; by_contra hn
  let A := univ.filter fun r ↦ g i r = f i
  let B := univ.filter fun r ↦ g i r = h i
  have hd : Disjoint A B := disjoint_left.mpr fun r ha hb ↦
    hn ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have hc : A.card + B.card ≤ Fintype.card R := by
    rw [← card_union_of_disjoint hd]; exact card_le_univ _
  have ha : 2 * Fintype.card R ≤ 3 * A.card := hf i
  have hb : 2 * Fintype.card R ≤ 3 * B.card := hh i
  have hR := Fintype.card_pos (α := R); omega

omit [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y] in
/-- **Counting advice is equivalent to counting candidates.** For each test on a finite
output type, specify a finite list of Boolean truth tables. A randomized decoder with any
nonempty finite coin space can reconstruct all listed tables with per-input success at least
$2/3$ using $K$ advice values exactly when each list has at most $K$ members. The decoder
in the reverse direction is deterministic and does not need a common numbering across tests.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.2, Proposition 7.72, pp. 266–267; The proof counts and enumerates each test’s distinguished
tables; here that argument works for arbitrary finite candidate lists and K advice values. -/
theorem advice_iff (C : Finset Y → Finset (I → Bool)) (K : ℕ) (R : Type*) [Fintype R] [Nonempty R] :
    Reconstructs C K R ↔ ∀ T, (C T).card ≤ K := by
  classical
  constructor
  · rintro ⟨red, h⟩ T
    choose z hz using (fun f : C T ↦ h T f f.property)
    have hi : Function.Injective z := by
      intro f g e; apply Subtype.ext; apply one_table (red T (z f)) _ _ (hz f)
      simpa only [e] using hz g
    simpa using Fintype.card_le_of_injective z hi
  · intro h
    let ix (T : Finset Y) (f : C T) : Fin K :=
      Fin.castLE (by simpa using h T) (Fintype.equivFin (C T) f)
    have inj (T : Finset Y) : Function.Injective (ix T) := by
      intro f g e
      exact (Fintype.equivFin (C T)).injective (Fin.ext (congrArg (fun u : Fin K ↦ u.val) e))
    let red (T : Finset Y) : Fin K → I → Bool :=
      Function.extend (ix T) Subtype.val (fun _ _ ↦ false)
    refine ⟨fun T z i _ ↦ red T z i, ?_⟩
    intro T f hf; let v : C T := ⟨f,hf⟩; refine ⟨ix T v, ?_⟩; intro i
    have hr : red T (ix T v) = v.val := (inj T).extend_apply _ _ _
    simp [hr,v]; omega

/-- **Advice characterization for a generator table.** On finite inputs, nonempty finite
seeds and outputs, give one generator to each Boolean truth table. A reduction with $k$
advice bits and nonempty finite uniform coins can reconstruct every table distinguished
by a test with one-sided advantage strictly above $e$ exactly when no test distinguishes
more than $2^k$ tables. No running-time guarantee is imposed on the reconstruction.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.2, Construction 7.71 and Proposition 7.72, pp. 266–267; The source gives the unbounded-time
equivalence with list size ≤2ᵏ; here it is proved for finite generator tables, uniform seeds and
per-input randomized reconstruction. -/
theorem generator_advice (G : (I → Bool) → S → Y) (e : ℝ) (k : ℕ) (R : Type*)
    [Fintype R] [Nonempty R] : Reconstructs (distinguished G e) (2^k) R ↔
      ∀ T, (distinguished G e T).card ≤ 2^k := advice_iff _ _ _

end Complexity.AdviceReconstruction
