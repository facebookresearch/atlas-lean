/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.LocalRingComplex

open NumberField IsDedekindDomain MetaMathlibExt.NumberFieldLocalRing

-- The ring is a discrete valuation ring.
example {K : Type} [Field K] [NumberField K] (σK : K →+* ℂ) (v : HeightOneSpectrum (𝓞 K)) :
    IsDiscreteValuationRing (localRing σK v) :=
  (localRing_properties σK v).1

-- The image of `x ∈ 𝓞 K` in the local ring, viewed in `ℂ`, is `σK x`.
example {K : Type} [Field K] [NumberField K] (σK : K →+* ℂ) (v : HeightOneSpectrum (𝓞 K))
    (x : 𝓞 K) : ((algebraMap (𝓞 K) (localRing σK v) x : localRing σK v) : ℂ) = σK x :=
  algebraMap_coe σK v x

-- The residue of the image of `x ∈ 𝓞 K` vanishes exactly when `x ∈ v`.
example {K : Type} [Field K] [NumberField K] (σK : K →+* ℂ) (v : HeightOneSpectrum (𝓞 K))
    (x : 𝓞 K) :
    IsLocalRing.residue (localRing σK v) (algebraMap (𝓞 K) (localRing σK v) x) = 0 ↔
      x ∈ v.asIdeal := by
  rw [IsLocalRing.residue_eq_zero_iff]
  exact algebraMap_mem_maximalIdeal_iff σK v x

-- For `r : 𝓞 K →+* ZMod ℓ` surjective with kernel `v`, `resZModEquiv` sends the residue of the
-- image of `x` to `r x`.
example {K : Type} [Field K] [NumberField K] (σK : K →+* ℂ) (v : HeightOneSpectrum (𝓞 K))
    {ℓ : ℕ} (r : 𝓞 K →+* ZMod ℓ) (hr : Function.Surjective r) (hker : RingHom.ker r = v.asIdeal)
    (x : 𝓞 K) :
    resZModEquiv σK v r hr hker
      (IsLocalRing.residue _ (algebraMap (𝓞 K) (localRing σK v) x)) = r x :=
  resZModEquiv_residue σK v r hr hker x
