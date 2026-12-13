/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.PrimitivePowers.Coproduct
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Tactic

/-!
# Unique coordinates of primitive polynomials
-/

@[expose] public noncomputable section
open Polynomial
namespace Polynomial.PrimitivePowers
variable {K A : Type*} [Field K]

-- Shift coefficients along i ↦ p^i, without a cutoff or completion.
def assemble (p : ℕ) : (ℕ →₀ K) →ₗ[K] K[X] :=
  (basisMonomials K).repr.symm.toLinearMap.comp (Finsupp.lmapDomain K K (p ^ ·))

lemma assemble_sum (p : ℕ) (a : ℕ →₀ K) :
    assemble p a = a.sum (fun i k => C k * X ^ (p ^ i)) := by
  change (basisMonomials K).repr.symm (Finsupp.mapDomain (p ^ ·) a) = _
  rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_mapDomain]
  simp [Finsupp.linearCombination_apply, Function.comp_def, monomial_one_right_eq_X_pow,
    smul_eq_C_mul]

private lemma pow_inj (p : ℕ) [Fact p.Prime] : Function.Injective (p ^ · : ℕ → ℕ) :=
  Nat.pow_right_injective (Fact.out : p.Prime).one_lt

lemma assemble_coeff (p : ℕ) [Fact p.Prime] (a : ℕ →₀ K) (i : ℕ) :
    (assemble p a).coeff (p ^ i) = a i := Finsupp.mapDomain_apply_of_injective (pow_inj p) a i

lemma range_assemble (p : ℕ) [Fact p.Prime] (f : K[X]) :
    f ∈ (assemble (K := K) p).range ↔ ∀ n, f.coeff n ≠ 0 → ∃ i : ℕ, n = p ^ i := by
  have h := Finsupp.mem_range_mapDomain_iff (p ^ ·) (pow_inj p) ((basisMonomials K).repr f)
  change (∃ a : ℕ →₀ K, assemble p a = f) ↔ _
  constructor
  · rintro ⟨a, rfl⟩ n hn
    by_contra! bad
    have e := Finsupp.mapDomain_of_notMem_range a n (show n ∉ Set.range (p ^ ·) by
      rintro ⟨i, rfl⟩; exact bad i rfl)
    exact hn e
  · intro hf
    obtain ⟨a, ha⟩ := h.mpr (by
      intro n hn; by_contra! hne
      obtain ⟨i, rfl⟩ := hf n hne; exact hn ⟨i, rfl⟩)
    exact ⟨a, (basisMonomials K).repr.symm_apply_eq.mpr ha⟩

lemma assemble_injective (p : ℕ) [Fact p.Prime] : Function.Injective (assemble (K := K) p) := by
  intro a b h; ext i
  simpa only [assemble_coeff] using congrArg (fun f : K[X] => f.coeff (p ^ i)) h

variable [CommRing A] [Bialgebra K A]

/-- **The Frobenius powers give unique finite coordinates on the primitive subspace.**
For a polynomial algebra over a field of prime characteristic $p$ with primitive generator $x$,
the primitive subspace is linearly isomorphic to the space of finitely supported families
$(a_i)_{i\geq0}$. The coordinate $a_i$ is the coefficient of $x^{p^i}$, so this is a direct
sum, not an infinite series expansion.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 7, printed p. 291 (prime field), in the ordinary tensor-product case: even-degree
generator or characteristic two, as distinguished in Example 3C.1, printed p. 284.
The linear equivalence and its coordinate formula are derived here. -/
def coordinateEquiv (p : ℕ) [Fact p.Prime] [CharP K p] (e : K[X] ≃ₐ[K] A)
    (hx : Bialgebra.IsPrimitiveElem K (e X)) :
    (ℕ →₀ K) ≃ₗ[K] Coalgebra.skewPrimitive K (1 : A) 1 := by
  let g := e.toLinearEquiv.toLinearMap.comp (assemble p)
  have hg : g.range = Coalgebra.skewPrimitive K (1 : A) 1 := by
    ext x
    obtain ⟨f, rfl⟩ := e.surjective x
    change (∃ a, e (assemble p a) = e f) ↔ Bialgebra.IsPrimitiveElem K (e f)
    rw [primitive_iff p e hx f, ← range_assemble p]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, e.injective ha⟩, fun ⟨a, ha⟩ => ⟨a, congrArg e ha⟩⟩
  exact (LinearEquiv.ofInjective g (e.injective.comp (assemble_injective p))).trans
    (LinearEquiv.ofEq _ _ hg)

lemma coordinateEquiv_apply (p : ℕ) [Fact p.Prime] [CharP K p] (e : K[X] ≃ₐ[K] A) (hx) (a) :
    (coordinateEquiv p e hx a).val = e (assemble p a) := by rfl

lemma coordinateEquiv_read (p : ℕ) [Fact p.Prime] [CharP K p] (e : K[X] ≃ₐ[K] A) (hx) (v) (i) :
    (coordinateEquiv p e hx).symm v i = (e.symm v.val).coeff (p ^ i) := by
  obtain ⟨a, rfl⟩ := (coordinateEquiv p e hx).surjective v
  rw [LinearEquiv.symm_apply_apply, coordinateEquiv_apply, e.symm_apply_apply, assemble_coeff]

end Polynomial.PrimitivePowers
