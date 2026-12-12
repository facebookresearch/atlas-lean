/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.Morley.Basic
import MathlibExt.ModelTheory.Morley.OmegaStableOfCategorical
import MathlibExt.ModelTheory.Morley.Saturation
import MathlibExt.ModelTheory.Morley.Stability
import MathlibExt.ModelTheory.Morley.TwoCardinal
import MathlibExt.ModelTheory.Morley.TwoCardinalOmegaStable

/-!
# Uncountably categorical theories have no Vaughtian pairs

A theory in a countable language with only infinite models that is categorical in some
uncountable cardinal $\kappa$ has no Vaughtian pair. This is the second half of one direction of
the Baldwin–Lachlan theorem.

The proof: `T` is $\omega$-stable. A Vaughtian pair gives an $(\aleph_1, \aleph_0)$-model
(Vaught's two-cardinal theorem), which $\omega$-stability lifts to a $(\kappa, \aleph_0)$-model
$M$, with a definable set $\varphi(M, a)$ of cardinality $\aleph_0$. On the other hand `T` has a
model $N$ of cardinality $\kappa$ in which every infinite definable set has at least $\aleph_1$
elements (an $\aleph_1$-saturated model). By categoricity there is an isomorphism
$e : M \cong N$, and it maps $\varphi(M, a)$ onto $\varphi(N, e a)$, an infinite definable set of
cardinality $\aleph_0 < \aleph_1$: a contradiction. Completeness of `T` is not needed, since a
Vaughtian pair already provides a model of `T`.

## Main results

* `FirstOrder.Language.Theory.not_hasVaughtianPair_of_categorical`: a theory in a countable
  language with only infinite models that is $\kappa$-categorical for some $\kappa > \aleph_0$
  has no Vaughtian pair.

## References

* N. Ramsey, *Morley's Categoricity Theorem*, UChicago VIGRE REU (2010), Theorem 5.4.
* D. Marker, *Model Theory: An Introduction*, Springer GTM 217 (2002), §4.3 and §6.1.
-/

@[expose] public section

open Cardinal

namespace FirstOrder.Language

variable {L : Language.{0, 0}}

/-- **Uncountable categoricity excludes Vaughtian pairs** (Ramsey, Theorem 5.4, second half): a
theory in a countable language (`hL`) all of whose models are infinite (`hInf`) that is
$\kappa$-categorical for some uncountable $\kappa$ has no Vaughtian pair. The source states it
for complete theories; completeness is not assumed here. -/
theorem Theory.not_hasVaughtianPair_of_categorical (hL : L.card ≤ ℵ₀) (T : L.Theory)
    (hInf : ∀ M : Theory.ModelType.{0, 0, 0} T, Infinite M) {κ : Cardinal.{0}} (hκ : ℵ₀ < κ)
    (hcat : κ.Categorical T) : ¬ T.HasVaughtianPair := by
  intro hVP
  have hT : T.IsSatisfiable := by
    obtain ⟨M, _, _, _, _, _, _, _, _, _, _, ha, _⟩ := hVP
    have : Nonempty M := ⟨ha.nonempty.some⟩
    exact Theory.Model.isSatisfiable M
  have hω : T.OmegaStable := Theory.omegaStable_of_categorical hL T hInf hκ hcat
  have hκ₁ : ℵ₁ ≤ κ := by rwa [← succ_aleph0, Order.succ_le_iff]
  -- A `(κ, ℵ₀)`-model.
  obtain ⟨M, _, _, n, φ, a, hM, hφ⟩ :=
    Theory.OmegaStable.hasTwoCardinalModel_of_aleph_one hL hω
      (Theory.hasTwoCardinalModel_of_hasVaughtianPair hL hVP) hκ₁
  -- A model of size `κ` whose infinite definable sets are uncountable.
  obtain ⟨N, _, _, _, hN, hsat⟩ := exists_model_card_eq_forall_aleph_one_le_mk_defSet hL hT hInf
    (fun M _ _ A hA => hω.mk_typesOver_le_mk hL (Set.infinite_coe_iff.1 (infinite_iff.2 hA)) Unit)
    hκ₁
  have : Nonempty M := mk_ne_zero_iff.1 (hM ▸ (aleph0_pos.trans hκ).ne')
  obtain ⟨e⟩ := hcat.nonempty_equiv_of_mk_eq M N hM hN
  have he : #(defSet φ (e ∘ a)) = ℵ₀ := by
    simpa [hφ] using lift_mk_defSet_equiv e (φ := φ) (a := a)
  have hinf : (defSet φ (e ∘ a)).Infinite := Set.infinite_coe_iff.1 (infinite_iff.2 he.ge)
  exact (aleph0_lt_aleph_one.trans_le (hsat n φ (e ∘ a) hinf)).ne he.symm

end FirstOrder.Language
