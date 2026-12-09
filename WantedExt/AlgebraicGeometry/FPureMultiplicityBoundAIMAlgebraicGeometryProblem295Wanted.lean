/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Multiplicity of F-pure local rings (AimPL, Test ideals and multiplier ideals, Problem 2.45)

AimPL, Test ideals and multiplier ideals, Problem 2.45 (K. Schwede): if `R` is a local,
equidimensional, `F`-pure ring of dimension `d` with embedding dimension `n`, is the multiplicity of
`R` at most `(n choose d)`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.KrullDimension.Basic
public import MathlibExt.RingTheory.HilbertSamuel.Function

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.FPureMultiplicityBoundAIMAlgebraicGeometryProblem295Wanted

/-!
Source: AimPL: Test ideals and multiplier ideals, Problem 2.45 (K. Schwede),
http://aimpl.org/testandmultiplierideals/2/ (remark: answered positively by Huneke-Watanabe at the
AIM workshop). UnsolvedMath record UM-20000295 (`AIM-ALGEBRAIC_GEOMETRY-0295`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Rings are Noetherian local rings of prime characteristic `p`, the setting of `F`-purity. `F`-pure is
Huneke and Watanabe's definition (3): `M → M ⊗_R F_* R`, `m ↦ m ⊗ 1`, is injective for every
`R`-module `M`, where `F_* R` is `R` with `r • x = r ^ p * x`; modules range over the universe of
`R`. The embedding dimension `dim_k 𝔪 / 𝔪²` (the question's `n`) is written `v`, as by Huneke and
Watanabe. The multiplicity is `e(R) = lim_m d! ℓ(R / 𝔪ᵐ) / mᵈ`; the bound is stated on the limit
superior (for every `ε > 0`, eventually `d! ℓ(R / 𝔪ᵐ) ≤ ((v choose d) + ε) mᵈ`), which equals `e(R)`
because the limit exists (Hilbert-Samuel). The question's equidimensionality hypothesis is dropped:
Huneke and Watanabe's theorem does not assume it, so the statement is stronger than the question.
-/

universe u

/-- The Frobenius pushforward `F_* R` (written `R^{1/p}` by Huneke and Watanabe): a copy of the
additive group of `R`, made an `R`-module below through `r • x = r ^ p * x`. -/
def FrobeniusPushforward (R : Type u) (_p : ℕ) : Type u := R

/-- `F_* R` has the additive group of `R`. -/
instance (R : Type u) [CommRing R] (p : ℕ) : AddCommGroup (FrobeniusPushforward R p) :=
  inferInstanceAs (AddCommGroup R)

/-- `R` acts on `F_* R` through the Frobenius: `r • x = r ^ p * x`. -/
noncomputable instance (R : Type u) [CommRing R] (p : ℕ) [ExpChar R p] :
    Module R (FrobeniusPushforward R p) :=
  Module.compHom R (frobenius R p)

/-- `R` is `F`-pure: for every `R`-module `M` the map `M → M ⊗_R F_* R`, `m ↦ m ⊗ 1`, is
injective (Huneke and Watanabe, definition (3)). -/
def IsFPure (R : Type u) [CommRing R] (p : ℕ) [ExpChar R p] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M],
    Function.Injective fun m : M => m ⊗ₜ[R] (show FrobeniusPushforward R p from (1 : R))

/-- The embedding dimension `dim_k 𝔪 / 𝔪²` of a local ring. -/
noncomputable def embeddingDimension (R : Type u) [CommRing R] [IsLocalRing R] : ℕ :=
  Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R)

/-- Schwede's question (AimPL, Test ideals and multiplier ideals, Problem 2.45): a Noetherian
`F`-pure local ring of prime characteristic, dimension `d` and embedding dimension `v` has
multiplicity `e(R) = lim d! ℓ(R / 𝔪ⁿ) / nᵈ` at most `(v choose d)`, stated as
`limsup d! ℓ(R / 𝔪ⁿ) / nᵈ ≤ (v choose d)`, with `ℓ(R / 𝔪ⁿ)` MathlibExt's
`Ideal.hilbertSamuelFunction` of `𝔪`, which is `(Module.length R (R ⧸ 𝔪 ^ n)).toNat`
(`Ideal.hilbertSamuelFunction_eq_length_quotient` in
`MathlibExt.RingTheory.HilbertSamuel.FunctionBridge`). -/
def fPureMultiplicityBound : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p], IsFPure R p → ∀ d : ℕ, ringKrullDim R = d → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in Filter.atTop,
        (d.factorial : ℝ) * (IsLocalRing.maximalIdeal R).hilbertSamuelFunction R n ≤
          (((embeddingDimension R).choose d : ℕ) + ε) * (n : ℝ) ^ d

/--
Resolved true: Huneke and Watanabe proved that every Noetherian `F`-pure local ring of prime
characteristic with dimension `d` and embedding dimension `v` has multiplicity `e(R) ≤ (v choose
d)`, without the question's equidimensionality hypothesis; AimPL records the problem as answered
positively by Huneke and Watanabe. Source: AimPL: Test ideals and multiplier ideals, Problem 2.45
(K. Schwede), http://aimpl.org/testandmultiplierideals/2/ (remark: answered positively by
Huneke-Watanabe at the AIM workshop); resolution: C. Huneke and K.-i. Watanabe, Upper bound of
multiplicity of F-pure rings, Proc. Amer. Math. Soc. 143 (2015), 5021-5026, arXiv:1310.0584, Theorem
3.1(2): a Noetherian local ring (R, m) of dimension d and embedding dimension v that is F-pure has
e(R) ≤ (v choose d); AimPL records Problem 2.45 as answered positively by Huneke-Watanabe,
https://doi.org/10.1090/proc/12851.
-/
public theorem_wanted fPureMultiplicityBound_holds : fPureMultiplicityBound

end MathlibExt.AlgebraicGeometry.FPureMultiplicityBoundAIMAlgebraicGeometryProblem295Wanted
