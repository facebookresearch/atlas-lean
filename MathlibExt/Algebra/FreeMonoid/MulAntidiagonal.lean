/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Factorizations of a word into two words
-/
module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Order.Antidiag.Prod

/-!
# Factorizations of a word into two words

A word $w$ of the free monoid has exactly $|w| + 1$ factorizations $w = uv$: the prefix of
length $i$ followed by the rest, for $0 \le i \le |w|$. This gives the free monoid a
`Finset.HasMulAntidiagonal` instance, so convolutions over it, such as the product of the total
monoid algebra, are finite sums over the factorizations of a word.

## References

- Manfred Droste and Dietrich Kuske, *Weighted automata*, in J.-É. Pin (ed.), *Handbook of
  Automata Theory*, vol. I, EMS Press (2021), Chapter 4, §4: a word has finitely many
  factorizations $w = uv$, which makes the Cauchy product of series well defined.
-/

@[expose] public section

namespace FreeMonoid

variable {α : Type*}

/-- **Decidable equality of words.** Two words are equal exactly when their lists of letters
are. -/
instance instDecidableEq [DecidableEq α] : DecidableEq (FreeMonoid α) := fun a b =>
  decidable_of_iff (a.toList = b.toList) FreeMonoid.ext_iff.symm

/-- **Cut of a word at a position.** For $0 \le i \le |w|$, the pair of the prefix of $w$ of
length $i$ and the remaining suffix. -/
def cutAt (w : FreeMonoid α) : Fin (w.toList.length + 1) ↪ FreeMonoid α × FreeMonoid α where
  toFun i := (ofList (w.toList.take (i : ℕ)), ofList (w.toList.drop (i : ℕ)))
  inj' i j h := by
    have h1 := congrArg (fun p : FreeMonoid α × FreeMonoid α => p.1.toList.length) h
    simp only [List.length_take] at h1
    exact Fin.ext (by omega)

theorem cutAt_apply (w : FreeMonoid α) (i : Fin (w.toList.length + 1)) :
    cutAt w i = (ofList (w.toList.take (i : ℕ)), ofList (w.toList.drop (i : ℕ))) := rfl

/-- **Cuts of a word.** For $0 \le i \le |w|$, the pair of the prefix of length $i$ of $w$ and the
remaining suffix. -/
def cuts (w : FreeMonoid α) : Finset (FreeMonoid α × FreeMonoid α) :=
  (Finset.univ : Finset (Fin (w.toList.length + 1))).map (cutAt w)

/-- **The cuts are the factorizations.** A pair $(u, v)$ is a cut of $w$ exactly when
$uv = w$. -/
theorem mem_cuts {w : FreeMonoid α} {p : FreeMonoid α × FreeMonoid α} :
    p ∈ cuts w ↔ p.1 * p.2 = w := by
  obtain ⟨u, v⟩ := p
  rw [cuts, Finset.mem_map]
  constructor
  · rintro ⟨i, -, h⟩
    rw [cutAt_apply, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    ext1
    exact List.take_append_drop _ _
  · rintro rfl
    refine ⟨⟨u.toList.length, by simp only [toList_mul, List.length_append]; omega⟩,
      Finset.mem_univ _, ?_⟩
    rw [cutAt_apply, Prod.mk.injEq]
    constructor <;> ext1 <;> simp [toList_mul]

/-- **Factorizations as a multiplicative antidiagonal.** The free monoid has
`Finset.HasMulAntidiagonal`: the pairs $(u, v)$ with $uv = w$ form the finite set `cuts w`. -/
instance instHasMulAntidiagonal : Finset.HasMulAntidiagonal (FreeMonoid α) where
  mulAntidiagonal := cuts
  mem_mulAntidiagonal := mem_cuts

theorem mulAntidiagonal_eq_cuts (w : FreeMonoid α) :
    Finset.mulAntidiagonal w = cuts w := rfl

/-- **Number of factorizations.** A word $w$ has exactly $|w| + 1$ factorizations $w = uv$. -/
theorem card_mulAntidiagonal (w : FreeMonoid α) :
    (Finset.mulAntidiagonal w).card = w.toList.length + 1 := by
  simp [mulAntidiagonal_eq_cuts, cuts]

end FreeMonoid
