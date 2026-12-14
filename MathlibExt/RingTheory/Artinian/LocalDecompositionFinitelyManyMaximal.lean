/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Spectrum.Maximal.Localization
public import Mathlib.RingTheory.Jacobson.Ideal

/-!
# Local decomposition for finitely many maximal ideals and a nil Jacobson radical

If a commutative ring has finitely many maximal ideals and every element of its Jacobson radical
is nilpotent, every prime ideal contains the Jacobson radical, a finite intersection of maximal
ideals, hence one of them, so it is maximal. The prime spectrum is then finite and `T1`, hence
discrete, and Mathlib's `MaximalSpectrum.toPiLocalizationEquiv` is the isomorphism with the product
of the localizations at the maximal ideals.

Source: The Stacks Project, Lemma 10.53.5 (Tag 00JA).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Local decomposition for finitely many maximal ideals and a nil Jacobson radical.** Let $R$
be a commutative ring with identity and list its distinct maximal ideals as
$\mathfrak m_1, \ldots, \mathfrak m_n$. Assume each element of their intersection, the Jacobson
radical, has a positive power equal to zero. The localization maps then give a ring isomorphism
$R \cong R_{\mathfrak m_1} \times \cdots \times R_{\mathfrak m_n}$, where $R_{\mathfrak m_i}$ is the
localization of $R$ at the multiplicative set $R \setminus \mathfrak m_i$. Moreover every prime
ideal of $R$ is maximal. The case $n = 0$ is the zero ring, which is the empty product.

Here the maximal ideals are the points of the finite type `MaximalSpectrum R`, the Jacobson radical
is `(⊥ : Ideal R).jacobson`, and the map is `MaximalSpectrum.toPiLocalization R`.

Source: The Stacks Project, version 58aa526, Lemma 10.53.5,
<https://stacks.math.columbia.edu/tag/00JA>. -/
public theorem bijective_toPiLocalization_and_isMaximal_of_isPrime (R : Type*) [CommRing R]
    [Finite (MaximalSpectrum R)] (hnil : ∀ x ∈ (⊥ : Ideal R).jacobson, IsNilpotent x) :
    Function.Bijective (MaximalSpectrum.toPiLocalization R) ∧
      ∀ p : Ideal R, p.IsPrime → p.IsMaximal := by
  classical
  have : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  have hmax : ∀ p : Ideal R, p.IsPrime → p.IsMaximal := by
    intro p hp
    have hJ : (⊥ : Ideal R).jacobson ≤ p := fun x hx => by
      obtain ⟨n, hn⟩ := hnil x hx
      exact hp.mem_of_pow_mem n (hn ▸ p.zero_mem)
    have hinf : (Finset.univ.inf fun m : MaximalSpectrum R => m.asIdeal) ≤ p := by
      refine le_trans ?_ hJ
      rw [Finset.inf_univ_eq_iInf]
      exact le_sInf fun I hI => iInf_le (fun m : MaximalSpectrum R => m.asIdeal) ⟨I, hI.2⟩
    obtain ⟨m, -, hm⟩ := (hp.inf_le').mp hinf
    rw [← m.isMaximal.eq_of_le hp.ne_top hm]
    exact m.isMaximal
  refine ⟨?_, hmax⟩
  have : T1Space (PrimeSpectrum R) :=
    ⟨fun x => (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr (hmax _ x.isPrime)⟩
  have : Finite (PrimeSpectrum R) :=
    Finite.of_injective (fun x : PrimeSpectrum R => (⟨x.asIdeal, hmax _ x.isPrime⟩ :
      MaximalSpectrum R)) fun x y h => PrimeSpectrum.ext (congrArg MaximalSpectrum.asIdeal h)
  convert (MaximalSpectrum.toPiLocalizationEquiv R).bijective using 1
  ext x : 1
  rw [MaximalSpectrum.toPiLocalizationEquiv_apply]
  rfl

end

end MetaMathlibExt
