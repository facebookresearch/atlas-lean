/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Basic

/-!
# Radicals, simple modules and indecomposable summands of finite-dimensional algebras

Target statements about a unital associative algebra `A` over an algebraically closed field `k`:
the radical (the elements killing every simple module) is the largest nilpotent two-sided ideal;
the squared dimensions of the simple modules sum to at most `dim A`; finite-dimensional modules
satisfy the Krull–Schmidt theorem; and the irreducible representations of a product of two finite
groups are the outer tensor products of irreducible representations of the factors.

## References

* P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina,
  *Introduction to representation theory*, Student Mathematical Library 59, AMS, 2011,
  <https://math.mit.edu/~etingof/reprbook.pdf>.
-/

@[expose] public section

universe u v w

namespace MathlibExt.Algebra.FinDimAlgebraRadicalKrullSchmidtWanted

open Module

/-- **The radical of a finite-dimensional algebra is its largest nilpotent ideal.** Let `A` be a
finite-dimensional unital associative algebra over an algebraically closed field `k`. The set `J`
of elements of `A` acting by zero on every simple left `A`-module is a two-sided ideal; it is
nilpotent (for some positive `m`, every product of `m` elements of `J` vanishes, that is
`J ^ m = 0`), and it contains every nilpotent two-sided ideal of `A`. Simple modules are taken in
the universe of `A`, which contains a copy of each (a quotient of `A`).

Source: P. Etingof et al., *Introduction to representation theory*, Student Mathematical
Library 59, §3.5, Definition 3.5.1 and Propositions 3.5.2–3.5.3, pp. 49–50,
https://math.mit.edu/~etingof/reprbook.pdf. -/
theorem_wanted radical_isNilpotent_and_largest (k : Type u) [Field k] [IsAlgClosed k]
    (A : Type v) [Ring A] [Algebra k A] [FiniteDimensional k A] :
    ∃ J : TwoSidedIdeal A,
      (∀ a : A, a ∈ J ↔ ∀ (S : Type v) [AddCommGroup S] [Module A S], IsSimpleModule A S →
        ∀ s : S, a • s = 0) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ x : Fin m → A, (∀ i, x i ∈ J) → (List.ofFn x).prod = 0) ∧
      ∀ I : TwoSidedIdeal A,
        (∃ m : ℕ, 0 < m ∧ ∀ x : Fin m → A, (∀ i, x i ∈ I) → (List.ofFn x).prod = 0) → I ≤ J

/-- **A sum-of-squares bound for the dimensions of simple modules.** Let `A` be a
finite-dimensional unital associative algebra over an algebraically closed field `k`, and let
`S i` run over one simple left `A`-module from each isomorphism class (pairwise non-isomorphic,
and every simple module in the universe of `A` isomorphic to one of them). Then there are
finitely many classes, each `S i` is finite-dimensional over `k`, and
`∑ i, (dim_k S i) ^ 2 ≤ dim_k A`.

Source: P. Etingof et al., *Introduction to representation theory*, Student Mathematical
Library 59, §3.5, Theorem 3.5.4 and Corollary 3.5.5, pp. 50–51,
https://math.mit.edu/~etingof/reprbook.pdf. -/
theorem_wanted sum_finrank_sq_le_finrank (k : Type u) [Field k] [IsAlgClosed k]
    (A : Type v) [Ring A] [Algebra k A] [FiniteDimensional k A]
    {ι : Type w} (S : ι → Type v) [∀ i, AddCommGroup (S i)] [∀ i, Module A (S i)]
    [∀ i, Module k (S i)] [∀ i, IsScalarTower k A (S i)] [∀ i, IsSimpleModule A (S i)]
    (hinj : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hsurj : ∀ (M : Type v) [AddCommGroup M] [Module A M], IsSimpleModule A M →
      ∃ i, Nonempty (M ≃ₗ[A] S i)) :
    ∃ _ : Fintype ι, (∀ i, FiniteDimensional k (S i)) ∧
      ∑ i, finrank k (S i) ^ 2 ≤ finrank k A

/-- **Krull–Schmidt for finite-dimensional algebra modules.** Let `A` be a unital associative
algebra over an algebraically closed field `k` and `V` a left `A`-module of finite dimension over
`k`. Then `V` is an internal direct sum of finitely many indecomposable submodules, where a module
is indecomposable when it is nonzero and of any two complementary submodules one is zero. Any two
such decompositions have the same number of summands and, after a permutation, corresponding
summands are isomorphic as `A`-modules.

Source: P. Etingof et al., *Introduction to representation theory*, Student Mathematical
Library 59, §2.3, Definition 2.3.8, p. 11, and §3.8, Theorem 3.8.1, pp. 54–55,
https://math.mit.edu/~etingof/reprbook.pdf. -/
theorem_wanted krull_schmidt (k : Type u) [Field k] [IsAlgClosed k]
    (A : Type v) [Ring A] [Algebra k A]
    (V : Type w) [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V]
    [FiniteDimensional k V] :
    (∃ (n : ℕ) (N : Fin n → Submodule A V), DirectSum.IsInternal N ∧
        ∀ i, Nontrivial (N i) ∧ ∀ P Q : Submodule A (N i), IsCompl P Q → P = ⊥ ∨ Q = ⊥) ∧
    ∀ (n m : ℕ) (N : Fin n → Submodule A V) (N' : Fin m → Submodule A V),
      DirectSum.IsInternal N → DirectSum.IsInternal N' →
      (∀ i, Nontrivial (N i) ∧ ∀ P Q : Submodule A (N i), IsCompl P Q → P = ⊥ ∨ Q = ⊥) →
      (∀ j, Nontrivial (N' j) ∧ ∀ P Q : Submodule A (N' j), IsCompl P Q → P = ⊥ ∨ Q = ⊥) →
      ∃ e : Fin n ≃ Fin m, ∀ i, Nonempty (N i ≃ₗ[A] N' (e i))

/-- **Irreducible representations of a product of finite groups.** Let `G` and `H` be finite
groups and `k` an algebraically closed field of any characteristic. Let `ρ i` run over one
irreducible `k`-representation of `G` from each equivalence class, and `σ j` likewise for `H`.
Then the representations `V i ⊗[k] W j` of `G × H`, where `(g, h)` acts on `v ⊗ w` as
`g v ⊗ h w`, give exactly one representative of each class: each is irreducible, no two are
equivalent, and every irreducible `k`-representation of `G × H` is equivalent to one of them.

Source: P. Etingof et al., *Introduction to representation theory*, Student Mathematical
Library 59, §2.2, p. 8, §2.11, p. 32, and §5.6, Theorem 5.6.1, p. 107,
https://math.mit.edu/~etingof/reprbook.pdf. -/
theorem_wanted irreducible_prod_tprod (k : Type u) [Field k] [IsAlgClosed k]
    (G H : Type v) [Group G] [Group H] [Finite G] [Finite H]
    {ι κ : Type w} (V : ι → Type w) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i))
    (W : κ → Type w) [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
    (σ : ∀ j, Representation k H (W j))
    (hρ : ∀ i, (ρ i).IsIrreducible)
    (hρinj : ∀ i i', Nonempty ((ρ i).Equiv (ρ i')) → i = i')
    (hρsurj : ∀ (X : Type w) [AddCommGroup X] [Module k X] (τ : Representation k G X),
      τ.IsIrreducible → ∃ i, Nonempty (τ.Equiv (ρ i)))
    (hσ : ∀ j, (σ j).IsIrreducible)
    (hσinj : ∀ j j', Nonempty ((σ j).Equiv (σ j')) → j = j')
    (hσsurj : ∀ (X : Type w) [AddCommGroup X] [Module k X] (τ : Representation k H X),
      τ.IsIrreducible → ∃ j, Nonempty (τ.Equiv (σ j))) :
    let π : ∀ p : ι × κ, Representation k (G × H) (TensorProduct k (V p.1) (W p.2)) :=
      fun p => Representation.tprod ((ρ p.1).comp (MonoidHom.fst G H))
        ((σ p.2).comp (MonoidHom.snd G H))
    (∀ p, (π p).IsIrreducible) ∧
      (∀ p p', Nonempty ((π p).Equiv (π p')) → p = p') ∧
      ∀ (X : Type w) [AddCommGroup X] [Module k X] (τ : Representation k (G × H) X),
        τ.IsIrreducible → ∃ p, Nonempty (τ.Equiv (π p))

end MathlibExt.Algebra.FinDimAlgebraRadicalKrullSchmidtWanted
