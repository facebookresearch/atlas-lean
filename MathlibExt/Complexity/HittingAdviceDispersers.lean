/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# Exact advice capacity for black-box hitting and flat dispersers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.8(4), pp. 273–274; §6.2, Definition 6.19, p. 182. The exercise asks for a
definition and an equivalence with dispersers at unbounded reduction time. §7.7, Construction 7.71
and Proposition 7.72, pp. 266–267, prove the corresponding characterization for black-box PRG
constructions, and Chapter 8, p. 286, leaves the hitting-set generator case as an exercise. No
efficient reconstruction bound is claimed.
-/

@[expose] public section
open Finset

namespace HittingAdviceDispersers

variable {n d m : ℕ}
local notation "Truth" n => Fin n → Bool
local notation "Table" n "," d "," m => (Fin n → Bool) → Fin d → Fin m

/-- **Strictly dense Boolean test.** Among `m` output symbols the support of `T` must contain
strictly more than `ε*m` symbols. In particular equality does not make the test dense.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.8, p. 273, uses strict density. Here it is written without division on the size
of the finite output type. -/
def Dense (ε : ℝ) (T : Fin m → Bool) : Prop := ε * m < (#{y | T y = true} : ℝ)

/-- **Completely missed truth tables.** Given one generator row `G f` per Boolean truth table
`f` and a Boolean output test `T`, keep exactly those `f` for which no seed produces an accepted
output. Repeated output symbols in a row do not count as extra hits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.8(4), p. 274. This exceptional set implements the finite black-box hitting
condition chosen here. -/
def missed (G : Table n,d,m) (T : Fin m → Bool) : Finset (Truth n) :=
  univ.filter fun f => ∀ s, T (G f s) = false

/-- **Reachable output support.** From a source support `A` of truth tables, collect all `G f s`
for a table in `A` and any of the `d` seed positions. This is an image support, not a count
of paths or a requirement that output probabilities be close to uniform.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, Definition 6.19 and Proposition 6.20, p. 182, describe dispersal by support and
neighborhood size. Here the source elements are truth tables. -/
def reach (G : Table n,d,m) (A : Finset (Truth n)) : Finset (Fin m) :=
  A.biUnion fun f => univ.image (G f)

/-- **Flat-support disperser.** Every set of at least `q` possible source truths, when combined
with all seeds, reaches at least `(1-ε)*m` outputs. At positive `q` these sets are precisely the
possible supports of flat sources of support size at least `q`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, Definition 6.19 and Proposition 6.20, p. 182, give the support and expansion formulations.
Here the integer support threshold is explicit. -/
def Flat (G : Table n,d,m) (q : ℕ) (ε : ℝ) : Prop :=
  ∀ A : Finset (Truth n), q ≤ A.card → (1 - ε) * m ≤ ((reach G A).card : ℝ)

/-- **One unbounded deterministic reconstructor.** There exists one map `red` from a test
oracle and an advice value in `Fin K` to a Boolean function on the `n` input positions. For
any dense `T` and missed `f`, one advice value depending on `T,f`, but not on the queried
position, makes the reconstruction equal to the whole table `f`. No time bound is imposed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.8(4), p. 274, asks for such a definition; compare §7.7.1, Definition 7.65, pp.
261–262, for advice in a related black-box PRG definition. -/
def Reconstructs (G : Table n,d,m) (K : ℕ) (ε : ℝ) : Prop :=
  ∃ red : (Fin m → Bool) → Fin K → Truth n, ∀ T, Dense ε T →
    ∀ f ∈ missed G T, ∃ z, red T z = f

private def addr (n : ℕ) : (Truth n) ≃ Fin (2 ^ n) :=
  ((Equiv.refl (Fin n)).arrowCongr finTwoEquiv.symm).trans finFunctionFinEquiv

/-- **Canonical enumeration of the missed tables.** Enumerate all binary truth tables in
integer order, retaining a candidate when every one of its generator outputs fails `T`.
The order is fixed independently of the test and of the advice.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.8(4), p. 274, asks about unbounded reconstruction. The proof of Proposition 7.72,
pp. 266–267, uses any fixed enumeration of the list; this one fixes the integer order. -/
def listing (G : Table n,d,m) (T : Fin m → Bool) : List (Truth n) :=
  (List.ofFn (fun i : Fin (2 ^ n) => fun j => finTwoEquiv (finFunctionFinEquiv.symm i j))).filter
    fun f => decide (∀ s, T (G f s) = false)

private theorem list_spec (G : Table n,d,m) (T : Fin m → Bool) :
    (listing G T).toFinset = missed G T ∧ (listing G T).length = (missed G T).card := by
  have allf (f : Truth n) : f ∈ List.ofFn (addr n).symm :=
    List.mem_ofFn.mpr ⟨addr n f, (addr n).symm_apply_apply f⟩
  have en : listing G T = (List.ofFn (addr n).symm).filter
      (fun f => decide (∀ s, T (G f s) = false)) := rfl
  have hset : (listing G T).toFinset = missed G T := by
    ext f
    simp only [en, List.mem_toFinset, List.mem_filter, allf, true_and, decide_eq_true_eq,
      missed, mem_filter, mem_univ]
  have nodup : (listing G T).Nodup := by
    rw [en]; exact (List.nodup_ofFn.mpr (addr n).symm.injective).filter _
  exact ⟨hset, hset ▸ (List.toFinset_card_of_nodup nodup).symm⟩

/-- **Oracle-only recovery by rank.** Query the test on every output symbol into one shared
vector. Using only these answers, the fixed generator and the advice number, select the indexed
missed truth table, defaulting to the all-false table on unused ranks. Return its Boolean
function and the cache length (one test answer per slot). No `f` is an input to this decoder.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.8(4), p. 274, allows unbounded time. The proof of Proposition 7.72, pp. 266–267,
decodes advice `z` as the `z`-th element of a fixed enumeration of the list. -/
def recover (G : Table n,d,m) (T : Fin m → Bool) {K : ℕ} (z : Fin K) : (Truth n) × ℕ :=
  let cache := Vector.ofFn T
  let rows := listing G (fun i => cache[i])
  (rows[z.val]?.getD (fun _ => false), cache.toArray.size)

/-- **Exact deterministic advice capacity.** A common whole-table reconstructor with `K`
advice values exists exactly when every strictly dense test misses at most `K` truth tables.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.8(4), p. 274, asks for the hitting-generator/disperser connection. §7.7,
Proposition 7.72, pp. 266–267, proves the corresponding characterization of (∞, k, ε) black-box
PRG constructions, |LIST(T, µ(T) + ε)| ≤ K; Chapter 8, p. 286, leaves the black-box hitting-set
generator case (Problem 7.8, pp. 273–274) as an exercise. -/
theorem capacity_iff (G : Table n,d,m) (K : ℕ) (ε : ℝ) : Reconstructs G K ε ↔
    ∀ T, Dense ε T → (missed G T).card ≤ K := by
  constructor
  · rintro ⟨red, hr⟩ T hT
    have sub : missed G T ⊆ univ.image (red T) := fun f hf => by
      obtain ⟨z, hz⟩ := hr T hT f hf
      exact mem_image.mpr ⟨z, mem_univ _, hz⟩
    simpa only [card_univ, Fintype.card_fin] using (card_le_card sub).trans card_image_le
  · intro h
    refine ⟨fun T z => (recover G T z).1, ?_⟩
    intro T hT f hf
    have hmem : f ∈ listing G T := List.mem_toFinset.mp ((list_spec G T).1.symm ▸ hf)
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    have hlen := (list_spec G T).2.trans_le (h T hT)
    refine ⟨⟨i.val, i.isLt.trans_le hlen⟩, ?_⟩
    simpa [recover, Fin.getElem_fin, i.isLt] using hi

/-- **Strict dense tests are dual to non-strict dispersion.** For a capacity of `K` advice
values, reconstruction is equivalent to dispersion on every support of size at least `K+1`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.8(4), p. 274, asks for equivalence with Definition 6.19, p. 182. Problem 7.8,
p. 273, uses tests accepting more than an ε fraction, and Definition 6.19 asks for support of
size at least (1 − ε)·2^m. -/
theorem disperser_iff (G : Table n,d,m) (K : ℕ) (ε : ℝ) :
    Reconstructs G K ε ↔ Flat G (K + 1) ε := by
  -- If a support of size at least `K+1` violates dispersion, the complement of its reachable
  -- output set is a strictly dense test. Conversely, the missed tables of any dense test reach
  -- only rejected outputs.
  rw [capacity_iff]
  constructor
  · intro h A ha
    by_contra! small
    let B := reach G A
    let T (y : Fin m) := decide (y ∉ B)
    have count : #{y | T y = true} = Bᶜ.card := by congr 1; ext; simp [T]
    have part := card_compl_add_card B
    simp only [Fintype.card_fin] at part
    have hd : Dense ε T := by
      unfold Dense; rw [count]; change (1 - ε) * m > (B.card : ℝ) at small
      have eq : (Bᶜ.card : ℝ) + B.card = m := by exact_mod_cast part
      linarith
    have sub : A ⊆ missed G T := by
      intro f hf
      refine mem_filter.mpr ⟨mem_univ _, fun s => ?_⟩
      have hy : G f s ∈ B := mem_biUnion.mpr ⟨f, hf, mem_image_of_mem _ (mem_univ s)⟩
      simp [T, hy]
    have := (card_le_card sub).trans (h T hd)
    omega
  · intro h T ht
    by_contra! large
    have bound := h (missed G T) large
    let Y := univ.filter fun y => T y = true
    have sub : reach G (missed G T) ⊆ Yᶜ := by
      intro y hy
      obtain ⟨f, hf, hs⟩ := mem_biUnion.mp hy
      obtain ⟨s, _, rfl⟩ := mem_image.mp hs
      have hn := (mem_filter.mp hf).2 s
      simp [Y, hn]
    have le : ((reach G (missed G T)).card : ℝ) ≤ Yᶜ.card := by exact_mod_cast card_le_card sub
    have part : (Yᶜ.card : ℝ) + Y.card = m := by
      exact_mod_cast (by simp : Yᶜ.card + Y.card = m)
    change ε * m < (Y.card : ℝ) at ht
    linarith

/-- **Testing just the exact-size flat supports.** A budget of `K` reconstructing advice values
is sufficient and necessary exactly when every set of *exactly* `K+1` truth tables reaches the
required support fraction. If there are fewer than `K+1` possible tables, the universal
expansion requirement is vacuous, as it should be.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, Proposition 6.20, p. 182, uses exact-size vertex expansion. For Problem 7.8(4), p. 274, the
precise size is tied here to the chosen advice convention. -/
theorem flat_exact (G : Table n,d,m) (K : ℕ) (ε : ℝ) : Reconstructs G K ε ↔
    ∀ A : Finset (Truth n), A.card = K + 1 → (1 - ε) * m ≤ ((reach G A).card : ℝ) := by
  -- Larger supports contain a subset of size `K+1`.
  rw [disperser_iff]
  constructor
  · exact fun h A he => h A he.ge
  · intro h A he
    obtain ⟨B, hs, hb⟩ := exists_subset_card_eq he
    have incl : reach G B ⊆ reach G A := by
      intro y hy
      obtain ⟨f, hf, hmem⟩ := mem_biUnion.mp hy
      exact mem_biUnion.mpr ⟨f, hs hf, hmem⟩
    exact (h B hb).trans (Nat.cast_le.mpr (card_le_card incl))

/-- **Randomized pointwise reconstruction.** A single oracle procedure, given one advice value
for a missed table, must answer *every* coordinate with success strictly above one half on
fresh uniform coins in the finite type `R`. Advice cannot depend on the coordinate or the coins.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.1, Definition 7.65, pp. 261–262, uses pointwise success at least two thirds for PRG
reconstruction. For Problem 7.8(4), p. 274, the unbounded model here only requires strict
majority at each bit. -/
def RandomRec (R : Type) [Fintype R] (G : Table n,d,m) (K : ℕ) (ε : ℝ) : Prop :=
  ∃ red : (Fin m → Bool) → Fin K → Fin n → R → Bool, ∀ T, Dense ε T →
    ∀ f ∈ missed G T, ∃ z, ∀ x, Fintype.card R < 2 * #{r | red T z x r = f x}

/-- **Randomized and deterministic advice coincide without time limits.** For any nonempty
finite coin set, strict pointwise majority reconstructs no additional truth tables. No single
globally correct coin is presumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.8(4), p. 274, asks about unbounded reconstruction; this proof relates the
randomized and exact definitions at the same finite advice capacity. -/
theorem random_iff (R : Type) [Fintype R] [Nonempty R] (G : Table n,d,m) (K : ℕ) (ε : ℝ) :
    RandomRec R G K ε ↔ Reconstructs G K ε := by
  -- Take the majority separately at each coordinate for each fixed oracle and advice.
  -- Conversely, a deterministic reconstructor ignores its coins.
  constructor
  · rintro ⟨red, hr⟩
    refine ⟨fun T z x => decide (Fintype.card R < 2 * #{r | red T z x r = true}), ?_⟩
    intro T hT f hf
    obtain ⟨z, hz⟩ := hr T hT f hf
    refine ⟨z, funext fun x => ?_⟩
    have hu := card_filter_add_card_filter_not (s := (univ : Finset R))
      (fun r => red T z x r = true)
    have hx := hz x
    simp only [card_univ, Bool.not_eq_true] at hu
    cases e : f x <;> simp [e] at hx ⊢ <;> omega
  · rintro ⟨red, hr⟩
    refine ⟨fun T z x _ => red T z x, ?_⟩
    intro T hT f hf
    obtain ⟨z, hz⟩ := hr T hT f hf
    refine ⟨z, fun x => ?_⟩
    simp [hz, Fintype.card_pos]

/-- **Minimum number of advice values.** Maximize the number of missed truth tables over all
strictly dense tests, treating a nondense test as contributing zero. If there are no qualifying
tests no advice values are needed. This is a count of values, not bits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.8(4), p. 274, asks about reconstructors and dispersers. This optimization over
the finite test family is given here. -/
noncomputable def needed (G : Table n,d,m) (ε : ℝ) : ℕ := by
  classical
  exact univ.sup fun T => if Dense ε T then (missed G T).card else 0

/-- **Optimal advice, including the endpoint.** For a generator `G`, strict density threshold
`ε` and budget `K`, reconstruction is possible exactly when the maximum exceptional-set size
is at most `K`. Thus equality suffices, while one fewer value does not suffice at a positive
optimum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.8(4), p. 274, asks for the correspondence. This restates `capacity_iff` through
`needed`; compare Proposition 7.72, pp. 266–267. -/
theorem optimal (G : Table n,d,m) (ε : ℝ) (K : ℕ) : Reconstructs G K ε ↔ needed G ε ≤ K := by
  classical
  rw [capacity_iff, needed, Finset.sup_le_iff]
  simp only [mem_univ, forall_const]
  constructor
  · intro h T; split <;> simp_all
  · intro h T hd; simpa [hd] using h T

/-- **Seed-enumeration hitting simulation.** Given a truth table, evaluate a Boolean test at
every generated symbol and return the first accepted seed, if any. The trace size is the
number of seed positions; it does not count test or generator runtime.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.8(1), p. 273, asks for an RP simulation from hitting sets. This finite
enumeration returns an actual accepting seed and charges the full batch. -/
def hit (G : Table n,d,m) (f : Truth n) (T : Fin m → Bool) : Option (Fin d) × ℕ :=
  let batch := Vector.ofFn fun s => T (G f s)
  ((List.finRange d).find? (fun s => batch[s]), batch.toArray.size)

/-- **One-sided decision guarantee from reconstruction hardness.** Fix a reconstructor which
works with `K` advice values whenever a dense test misses a truth table. For a specific dense
`T`, if no advice reconstructs `f`, the enumeration returns a seed hitting `T`. When `T` is
identically false, enumeration instead rejects on every `f`. Both cases use `d` batch entries.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.8(1),(4), pp. 273–274. This finite yes/no test does not assert a full uniform
derandomization or class inclusion. -/
theorem hit_spec (G : Table n,d,m) (K : ℕ) (ε : ℝ) (red : (Fin m → Bool) → Fin K → Truth n)
    (hr : ∀ T, Dense ε T → ∀ g ∈ missed G T, ∃ z, red T z = g) (f : Truth n) (T : Fin m → Bool) :
    (hit G f T).2 = d ∧ ((∀ y, T y = false) → (hit G f T).1 = none) ∧
      (Dense ε T → (∀ z, red T z ≠ f) → ∃ s, (hit G f T).1 = some s ∧ T (G f s) = true) := by
  have none : (hit G f T).1 = none ↔ ∀ s, T (G f s) = false := by
    simp [hit, Fin.getElem_fin, List.find?_eq_none]
  refine ⟨by simp [hit], fun h => none.mpr fun _ => h _, fun hd hh => ?_⟩
  cases he : (hit G f T).1 with
  | none =>
    obtain ⟨z, hz⟩ := hr T hd f (mem_filter.mpr ⟨mem_univ _, none.mp he⟩)
    exact (hh z hz).elim
  | some s =>
    have he' : (List.finRange d).find? (fun i => T (G f i)) = some s := by
      simpa [hit, Fin.getElem_fin] using he
    exact ⟨s, rfl, List.find?_some (p := fun i => T (G f i)) he'⟩

end HittingAdviceDispersers
