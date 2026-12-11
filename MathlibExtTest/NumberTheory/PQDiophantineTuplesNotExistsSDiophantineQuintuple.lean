/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PQDiophantineTuplesNotExistsSDiophantineQuintuple

/-!
# Applications of nonexistence of `{p, q}`-Diophantine quintuples

The quintuple theorem bounds the cardinality of every `{p, q}`-Diophantine tuple by four.
The tests specialize this bound to distinct odd primes and rule out extending the
`{2, 3}`-Diophantine triple `{1, 3, 5}` and the `{2, 5}`-Diophantine triple `{1, 7, 9}`
by two larger entries.

Source: Volker Ziegler, *On the Existence of `{p, q}`-Diophantine Quadruples and Quintuples*,
INTEGERS 25 (2025), Article A92, Theorem 2 (`integers-2025-A92-thm-2`).
-/

namespace MathlibExtTest.NumberTheory.PQDiophantineTuplesNotExistsSDiophantineQuintuple

open MetaMathlibExt

public section

private theorem card_le_four {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {s : Finset ℕ}
    (hS : IsSDiophantineTuple {p, q} s) : s.card ≤ 4 := by
  by_contra! hcard
  obtain ⟨t, ht, hfive⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ s.card)
  apply not_exists_sDiophantine_quintuple hp hq hpq
  exact ⟨t, hfive, ⟨fun a ha ↦ hS.1 a (ht ha),
    fun a ha b hb hab ↦ hS.2 a (ht ha) b (ht hb) hab⟩⟩

/-- A tuple supported on the odd primes `3` and `5` has at most four entries. -/
public theorem card_le_four_three_five {s : Finset ℕ}
    (hS : IsSDiophantineTuple {3, 5} s) : s.card ≤ 4 :=
  card_le_four Nat.prime_three Nat.prime_five (by decide) hS

/-- A tuple supported on the primes `5` and `13`, both `1` modulo `4`, has at most four entries. -/
public theorem card_le_four_five_thirteen {s : Finset ℕ}
    (hS : IsSDiophantineTuple {5, 13} s) : s.card ≤ 4 :=
  card_le_four Nat.prime_five (by decide) (by decide) hS

/-- The `{2, 3}`-Diophantine triple `{1, 3, 5}` cannot be extended by two larger entries. -/
public theorem no_extension_two_three {u v : ℕ} (hu : 5 < u) (hv : u < v) :
    ¬IsSDiophantineTuple {2, 3} {u, v, 1, 3, 5} := by
  intro hS
  have hcard := card_le_four Nat.prime_two Nat.prime_three (by decide) hS
  have hmemu : u ∉ ({v, 1, 3, 5} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  have hmemv : v ∉ ({1, 3, 5} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  simp only [Finset.card_insert_of_notMem hmemu, Finset.card_insert_of_notMem hmemv] at hcard
  have hbase : ({1, 3, 5} : Finset ℕ).card = 3 := by decide
  omega

/-- The `{2, 5}`-Diophantine triple `{1, 7, 9}` cannot be extended by two larger entries. -/
public theorem no_extension_two_five {u v : ℕ} (hu : 9 < u) (hv : u < v) :
    ¬IsSDiophantineTuple {2, 5} {u, v, 1, 7, 9} := by
  intro hS
  have hcard := card_le_four Nat.prime_two Nat.prime_five (by decide) hS
  have hmemu : u ∉ ({v, 1, 7, 9} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  have hmemv : v ∉ ({1, 7, 9} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  simp only [Finset.card_insert_of_notMem hmemu, Finset.card_insert_of_notMem hmemv] at hcard
  have hbase : ({1, 7, 9} : Finset ℕ).card = 3 := by decide
  omega

end

end MathlibExtTest.NumberTheory.PQDiophantineTuplesNotExistsSDiophantineQuintuple
