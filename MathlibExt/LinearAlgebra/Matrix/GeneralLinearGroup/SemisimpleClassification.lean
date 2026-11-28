/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.CartanDihedral
public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.SpecialLinearGroupLe
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import MathlibExt.GroupTheory.DicksonPGL2Tame
import MathlibExt.GroupTheory.DicksonPGL2Wild
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.IntervalCases

/-!
# Semisimple subgroups of `GL₂(𝔽_ℓ)`

`Matrix.GeneralLinearGroup.semisimple_classification`: a semisimple subgroup `G` of `GL₂(𝔽_ℓ)`
contains `SL₂(𝔽_ℓ)`, lies in a Cartan subgroup, lies in the normalizer of a Cartan subgroup and not
in it, or has image in `PGL₂(𝔽_ℓ)` isomorphic to `A₄`, `S₄` or `A₅`.

Proof: if `ℓ ∣ |G|`, then `SL₂(𝔽_ℓ) ⊆ G` (`specialLinearGroup_le_of_dvd_card`). Otherwise the image
`H` of `G` in `PGL₂(𝔽_ℓ)` is cyclic when `ℓ = 2`, as `|G|` is odd and divides `6`; for odd `ℓ`, `H`
embeds in `PGL₂(𝔽̄_ℓ)` (`MetaMathlibExt.Dickson.projGenLinGroup_map_injective`), and Dickson's
classification in the tame case (`MetaMathlibExt.Dickson.classification_tame`) makes it trivial,
cyclic, dihedral, or `A₄`, `S₄`, `A₅`. A cyclic image gives a Cartan subgroup
(`exists_isCartanSubgroup_le_of_isCyclic`) and a dihedral one the normalizer of a Cartan subgroup
(`exists_isCartanSubgroup_le_normalizer_and_not_le_of_dihedral`).

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530: démonstration of Proposition 7.2, p. 524.
* A. V. Sutherland, *Computing images of Galois representations attached to elliptic curves*,
  Forum Math. Sigma 4 (2016), e4: Proposition 3.1, p. 10.
-/

@[expose] public section

set_option autoImplicit false

open Matrix

namespace Matrix.GeneralLinearGroup

/-- **Semisimple subgroups of $\mathrm{GL}_2(\mathbb{F}_\ell)$.** Let $\ell$ be a prime and $G$ a
semisimple subgroup of $\mathrm{GL}_2(\mathbb{F}_\ell)$: every $G$-stable line $L$ of
$\mathbb{F}_\ell^2$ (a one-dimensional subspace with $g L \subseteq L$ for $g \in G$) has a
$G$-stable complement. Then one of the following holds:

1. $G$ contains $\mathrm{SL}_2(\mathbb{F}_\ell)$;
2. $G$ is contained in a Cartan subgroup $T$;
3. $G$ is contained in the normalizer of a Cartan subgroup $T$, and not in $T$;
4. the image of $G$ in $\mathrm{PGL}_2(\mathbb{F}_\ell) = \mathrm{GL}_2(\mathbb{F}_\ell)/Z$, $Z$ the
   center, is isomorphic to $A_4$, $S_4$ or $A_5$.

Cartan subgroups are those of `Matrix.GeneralLinearGroup.IsCartanSubgroup`, and the normalizer is
`Subgroup.normalizer`. The statement holds for every prime $\ell$, including $\ell = 2$, where a
subgroup of odd order of $\mathrm{GL}_2(\mathbb{F}_2)$, of order $6$, is cyclic. Semisimplicity
is used only when $\ell$ divides $|G|$.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, démonstration of Proposition 7.2, p. 524, conditions (a)–(d).

Source: A. V. Sutherland, *Computing images of Galois representations attached to elliptic
curves*, Forum Math. Sigma 4 (2016), e4, Proposition 3.1, p. 10, for odd $\ell$. -/
theorem semisimple_classification {ℓ : ℕ} [Fact ℓ.Prime] {G : Subgroup (GL (Fin 2) (ZMod ℓ))}
    (hss : ∀ L : Submodule (ZMod ℓ) (Fin 2 → ZMod ℓ), Module.finrank (ZMod ℓ) L = 1 →
      (∀ g ∈ G, ∀ v ∈ L, (g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ v ∈ L) →
      ∃ L' : Submodule (ZMod ℓ) (Fin 2 → ZMod ℓ), IsCompl L L' ∧
        ∀ g ∈ G, ∀ v ∈ L', (g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ v ∈ L') :
    (∀ X : SpecialLinearGroup (Fin 2) (ZMod ℓ), SpecialLinearGroup.toGL X ∈ G) ∨
      (∃ T : Subgroup (GL (Fin 2) (ZMod ℓ)), IsCartanSubgroup T ∧ G ≤ T) ∨
      (∃ T : Subgroup (GL (Fin 2) (ZMod ℓ)), IsCartanSubgroup T ∧
        G ≤ Subgroup.normalizer (T : Set (GL (Fin 2) (ZMod ℓ))) ∧ ¬G ≤ T) ∨
      Nonempty (G.map (QuotientGroup.mk' (Subgroup.center (GL (Fin 2) (ZMod ℓ)))) ≃*
        alternatingGroup (Fin 4)) ∨
      Nonempty (G.map (QuotientGroup.mk' (Subgroup.center (GL (Fin 2) (ZMod ℓ)))) ≃*
        Equiv.Perm (Fin 4)) ∨
      Nonempty (G.map (QuotientGroup.mk' (Subgroup.center (GL (Fin 2) (ZMod ℓ)))) ≃*
        alternatingGroup (Fin 5)) := by
  classical
  have hp := (Fact.out : ℓ.Prime)
  by_cases hdvd : ℓ ∣ Nat.card G
  · exact Or.inl (specialLinearGroup_le_of_dvd_card hdvd hss)
  have hG : ((Nat.card G : ℕ) : ZMod ℓ) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  set π := QuotientGroup.mk' (Subgroup.center (GL (Fin 2) (ZMod ℓ)))
  have hcyc : IsCyclic (G.map π) →
      ∃ T : Subgroup (GL (Fin 2) (ZMod ℓ)), IsCartanSubgroup T ∧ G ≤ T :=
    fun h => exists_isCartanSubgroup_le_of_isCyclic hG h
  have hGπ : IsCyclic G → IsCyclic (G.map π) := fun h =>
    isCyclic_of_surjective (π.subgroupMap G) (π.subgroupMap_surjective G)
  by_cases h2 : ℓ = 2
  · subst h2
    refine Or.inr (Or.inl (hcyc (hGπ ?_)))
    have hcardGL : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
      rw [Matrix.card_GL_field]
      simp [Fin.prod_univ_two]
    have hdiv : Nat.card G ∣ 6 := hcardGL ▸ Subgroup.card_subgroup_dvd_card G
    have hle : Nat.card G ≤ 6 := Nat.le_of_dvd (by norm_num) hdiv
    have hpos : 0 < Nat.card G := Nat.card_pos
    have hodd : ¬2 ∣ Nat.card G := hdvd
    interval_cases h : Nat.card G
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h).1
      exact isCyclic_of_subsingleton
    · exact absurd (dvd_refl 2) hodd
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact isCyclic_of_prime_card h
    · exact absurd (by norm_num : 2 ∣ 4) hodd
    · exact absurd hdiv (by norm_num)
    · exact absurd (by norm_num : 2 ∣ 6) hodd
  · have hodd : Fact (2 < ℓ) := ⟨lt_of_le_of_ne hp.two_le (Ne.symm h2)⟩
    set φ : Matrix.ProjGenLinGroup (Fin 2) (ZMod ℓ) →* MetaMathlibExt.Dickson.PGL ℓ :=
      Matrix.ProjGenLinGroup.map (algebraMap (ZMod ℓ) (MetaMathlibExt.Dickson.K ℓ))
    have hφ : Function.Injective φ :=
      MetaMathlibExt.Dickson.projGenLinGroup_map_injective _ (algebraMap (ZMod ℓ) _).injective
    set H : Subgroup (Matrix.ProjGenLinGroup (Fin 2) (ZMod ℓ)) := G.map π
    set H' : Subgroup (MetaMathlibExt.Dickson.PGL ℓ) := H.map φ
    let e : H ≃* H' := H.equivMapOfInjective φ hφ
    have : Finite H := Finite.of_surjective (π.subgroupMap G) (π.subgroupMap_surjective G)
    have : Finite H' := Finite.of_equiv H e
    have hcard : ¬ℓ ∣ Nat.card H' := by
      rw [Subgroup.card_map_of_injective hφ]
      exact fun h => hdvd (h.trans (Subgroup.card_map_dvd G π))
    by_cases htriv : Nontrivial H'
    · rcases MetaMathlibExt.Dickson.classification_tame ℓ H' hcard htriv with
        hc | ⟨n, hn, ⟨d⟩⟩ | ha | hs | ha5
      · exact Or.inr (Or.inl (hcyc ((MulEquiv.isCyclic e).2 hc)))
      · obtain ⟨⟨T, hT, hle⟩, hnot⟩ :=
          exists_isCartanSubgroup_le_normalizer_and_not_le_of_dihedral hG hn (e.trans d)
        exact Or.inr (Or.inr (Or.inl ⟨T, hT, hle, hnot T hT⟩))
      · obtain ⟨a⟩ := ha
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.trans a⟩)))
      · obtain ⟨s⟩ := hs
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.trans s⟩))))
      · obtain ⟨a5⟩ := ha5
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e.trans a5⟩))))
    · rw [not_nontrivial_iff_subsingleton] at htriv
      have hsub : Subsingleton H := e.injective.subsingleton
      exact Or.inr (Or.inl (hcyc (@isCyclic_of_subsingleton _ _ hsub)))

end Matrix.GeneralLinearGroup

end
