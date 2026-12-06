/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion

open CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace ModularForm

/-- The transformation law defining type `(k, ε)` on `Γ₀(N)` (Deligne–Serre, §1.5). -/
public def hasTypeKEpsilon (N : ℕ) (k : ℤ) (ε : DirichletCharacter ℂ N)
    (f : ModularForm (Gamma1 N) k) : Prop :=
  ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∀ z : UpperHalfPlane,
    f (γ • z) = ε ((γ 1 1 : ℤ) : ZMod N) *
      ((((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ k * f z)

/-- The coefficient of `qⁿ` in Deligne–Serre's formula (1.6.1). -/
public noncomputable def heckeTypeCoefficient (N : ℕ) (k : ℤ)
    (ε : DirichletCharacter ℂ N) (f : UpperHalfPlane → ℂ) (p n : ℕ) : ℂ :=
  (qExpansion 1 f).coeff (p * n) + ε (p : ZMod N) * (p : ℂ) ^ (k - 1) *
    (if p ∣ n then (qExpansion 1 f).coeff (n / p) else 0)

/-- **Modular forms of type `(k, ε)` on `Γ₀(N)` and their Hecke eigenvectors.**
For a positive level `N`, integer weight `k`, and Dirichlet character `ε` with
`ε(-1) = (-1)^k`, the forms are the complex subspace `S` of modular forms on `Γ₁(N)`
satisfying `hasTypeKEpsilon`. The underlying `ModularForm` requires holomorphy on the
upper half-plane, slash invariance under `Γ₁(N)`, and holomorphy at every cusp.
Its integral slash translates have expansions in `exp(2πiz/N)` with nonnegative powers.
It is periodic with period one, and its expansion at infinity is in `q = exp(2πiz)`.
The cusp forms of this type are exactly those represented by a `CuspForm (Gamma1 N) k`,
equivalently those whose constant coefficient vanishes at every integral slash translate.
The transformation law with incompatible parity forces the zero form.

For every prime `p ∤ N` there is a complex-linear endomorphism `T_p` of `S` with expansion
`∑ c_{pn} qⁿ + ε(p) p^(k-1) ∑ c_n q^(pn)`. Thus its coefficient at `n`, including `n = 0`,
is `heckeTypeCoefficient N k ε f p n`, with `c_{n/p} = 0` when `p ∤ n`.
For an independently supplied eigenvalue `a`, `Module.End.HasEigenvector T_p a f` is
 equivalent to `f ≠ 0` and this coefficient being `a c_n` for every `n`.
The simultaneous condition uses the same nonzero form at all primes away from `N`.
No normalization or cuspidality is imposed on an eigenvector.

`DirichletCharacter ℂ N` is the units-group character extended by zero on nonunits;
for a matrix in `Γ₀(N)`, its lower-right entry is a unit modulo `N`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm.
Sup. (4) 7 (1974), 507–530, [§§1.1–1.6, pp. 507–509](https://doi.org/10.24033/asens.1277),
especially §1.5 and formula (1.6.1). The nonzero eigenvector convention also appears in
Théorème 4.1 (p. 513) and Proposition 5.1 (p. 518). -/
public theorem_wanted exists_heckeOperators_of_typeKEpsilon
    (N : ℕ) [NeZero N] (k : ℤ) (ε : DirichletCharacter ℂ N)
    (hε : ε (-1) = (-1 : ℂ) ^ k) :
    (∀ f : ModularForm (Gamma1 N) k,
      Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1 ∧
      (∀ z : UpperHalfPlane,
        HasSum (fun n : ℕ ↦ (qExpansion 1 f).coeff n *
          Function.Periodic.qParam 1 (z : ℂ) ^ n) (f z)) ∧
      ∀ σ : SL(2, ℤ), ∀ z : UpperHalfPlane,
        HasSum (fun n : ℕ ↦ (qExpansion (N : ℝ) ((f : UpperHalfPlane → ℂ) ∣[k] σ)).coeff n *
          Function.Periodic.qParam (N : ℝ) (z : ℂ) ^ n)
          (((f : UpperHalfPlane → ℂ) ∣[k] σ) z)) ∧
    (∀ ε' : DirichletCharacter ℂ N, ∀ f : ModularForm (Gamma1 N) k,
      ε' (-1) ≠ (-1 : ℂ) ^ k → hasTypeKEpsilon N k ε' f → f = 0) ∧
    ∃ S : Submodule ℂ (ModularForm (Gamma1 N) k),
      (∀ f : ModularForm (Gamma1 N) k, f ∈ S ↔ hasTypeKEpsilon N k ε f) ∧
      (∀ f : S,
        (∃ g : CuspForm (Gamma1 N) k, (g : UpperHalfPlane → ℂ) = (f.1 : UpperHalfPlane → ℂ)) ↔
          ∀ σ : SL(2, ℤ),
            (qExpansion (N : ℝ) ((f.1 : UpperHalfPlane → ℂ) ∣[k] σ)).coeff 0 = 0) ∧
      ∃ T : (p : ℕ) → p.Prime → ¬ p ∣ N → Module.End ℂ S,
        (∀ (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N) (f : S) (n : ℕ),
          (qExpansion 1 ((T p hp hpN f).1 : UpperHalfPlane → ℂ)).coeff n =
            heckeTypeCoefficient N k ε f.1 p n) ∧
        (∀ (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N) (f : S) (a : ℂ),
          Module.End.HasEigenvector (T p hp hpN) a f ↔
            f ≠ 0 ∧ ∀ n : ℕ,
              heckeTypeCoefficient N k ε f.1 p n = a * (qExpansion 1 f.1).coeff n) ∧
        (∀ (f : S) (a : ℕ → ℂ),
          (∀ (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N),
            Module.End.HasEigenvector (T p hp hpN) (a p) f) ↔
          f ≠ 0 ∧ ∀ (p : ℕ), p.Prime → ¬ p ∣ N → ∀ n : ℕ,
            heckeTypeCoefficient N k ε f.1 p n = a p * (qExpansion 1 f.1).coeff n)

end ModularForm
