/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Homotopy.Basic

import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PiOneMapComposition

/-!
# Retractions and the fundamental group

A homotopy that fixes the basepoint does not change the induced homomorphism of fundamental
groups. If a space `X` retracts onto a subspace `A`, the inclusion of `A` induces an injective
homomorphism `π₁(A, a) → π₁(X, a)` for every `a ∈ A`; if `A` is a deformation retract of `X`, this
homomorphism is bijective.

A retraction of `X` onto `A` is given as a continuous map `r : C(X, A)` fixing every point of `A`.
A deformation retraction is given as a homotopy from the identity of `X` to a map `g : C(X, X)`
with values in `A`, relative to `A`: every stage of the homotopy fixes `A` pointwise.

## Main results

* `FundamentalGroup.mapOfEq_eq_of_homotopyRel`: a basepoint-preserving homotopy induces equal
  homomorphisms.
* `FundamentalGroup.map_subtypeVal_injective_of_retraction`: a retraction makes the
  inclusion-induced homomorphism injective.
* `FundamentalGroup.map_subtypeVal_bijective_of_homotopyRel`: a deformation retraction makes it
  bijective.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022),
  Chapter 0, pp. 2–3; Proposition 1.17, p. 36; and the based-homotopy statement before
  Proposition 1.18, p. 37. Page numbers here are those of that edition.
-/

@[expose] public section

noncomputable section

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **A basepoint-preserving homotopy induces the same homomorphism on fundamental groups.** Let
$\varphi_0, \varphi_1 \colon X \to Y$ be continuous maps and $S \subseteq X$ a subset containing
$x_0$, with $\varphi_0(x_0) = \varphi_1(x_0) = y_0$, joined by a homotopy $\varphi_t$ relative to
$S$, that is, with $\varphi_t(s) = \varphi_0(s)$ for all $t$ and all $s \in S$. Then the induced
homomorphisms $\varphi_{0*}, \varphi_{1*} \colon \pi_1(X, x_0) \to \pi_1(Y, y_0)$ are equal.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §1.1, p. 37 (based-homotopy invariance before Proposition 1.18),
for $S = \{x_0\}$. -/
theorem mapOfEq_eq_of_homotopyRel {f g : C(X, Y)} {S : Set X} (H : f.HomotopyRel g S) {x : X}
    (hx : x ∈ S) {y : Y} (hf : f x = y) (hg : g x = y) :
    mapOfEq f hf = mapOfEq g hg := by
  have hpath : (H.evalAt x).cast hf.symm hg.symm = Path.refl y := by
    ext t
    exact (H.eq_fst t hx).trans hf
  ext1 q
  have hn := mapOfEq_homotopy_naturality H.toHomotopy x hf hg q
  rw [hpath, fundamentalGroupMulEquivOfPath_refl] at hn
  exact hn

/-- **A retraction makes the inclusion injective on fundamental groups.** Let $A$ be a subspace of
a topological space $X$ and let $r \colon X \to A$ be a retraction, a continuous map with
$r(a) = a$ for every $a \in A$. Then for every $a \in A$ the homomorphism
$i_* \colon \pi_1(A, a) \to \pi_1(X, a)$ induced by the inclusion $i \colon A \to X$ is injective.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Proposition 1.17, p. 36 (retract case). -/
theorem map_subtypeVal_injective_of_retraction {A : Set X} (r : C(X, A)) (hr : ∀ a : A, r a = a)
    (a : A) : Function.Injective (map (ContinuousMap.subtypeVal A) a) := by
  have hid : r.comp (ContinuousMap.subtypeVal A) = ContinuousMap.id A :=
    ContinuousMap.ext hr
  have key := mapOfEq_comp (x := a) (y := (a : X)) (z := a) (ContinuousMap.subtypeVal A) r rfl
    (hr a) (hr a)
  have hleft : ∀ p : FundamentalGroup A a,
      mapOfEq r (hr a) (map (ContinuousMap.subtypeVal A) a p) = p := fun p ↦ by
    have k1 := DFunLike.congr_fun key p
    have k2 := DFunLike.congr_fun (mapOfEq_congr hid (hr a) rfl) p
    have k3 := DFunLike.congr_fun (mapOfEq_id a rfl) p
    have k4 := DFunLike.congr_fun (mapOfEq_rfl (ContinuousMap.subtypeVal A) a) p
    rw [MonoidHom.comp_apply] at k1
    rw [← k4]
    exact k1.symm.trans (k2.trans k3)
  exact Function.LeftInverse.injective hleft

/-- **A deformation retraction makes the inclusion bijective on fundamental groups.** Let $A$ be a
subspace of a topological space $X$, and let $f_t \colon X \to X$ be a deformation retraction of
$X$ onto $A$: a homotopy with $f_0 = \mathrm{id}_X$, $f_1(X) \subseteq A$ and $f_t(a) = a$ for all
$t$ and all $a \in A$. Then for every $a \in A$ the homomorphism
$i_* \colon \pi_1(A, a) \to \pi_1(X, a)$ induced by the inclusion $i \colon A \to X$ is bijective,
hence an isomorphism.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Proposition 1.17, p. 36 (deformation retract case); Chapter 0, p. 2
(definition of a deformation retraction). -/
theorem map_subtypeVal_bijective_of_homotopyRel {A : Set X} {g : C(X, X)}
    (H : (ContinuousMap.id X).HomotopyRel g A) (hg : ∀ x, g x ∈ A) (a : A) :
    Function.Bijective (map (ContinuousMap.subtypeVal A) a) := by
  let r : C(X, A) := ⟨fun x ↦ ⟨g x, hg x⟩, g.continuous.subtype_mk hg⟩
  have hga : ∀ b : A, g b = b := fun b ↦ (H.fst_eq_snd b.2).symm
  have hr : ∀ b : A, r b = b := fun b ↦ Subtype.ext (hga b)
  refine ⟨map_subtypeVal_injective_of_retraction r hr a, fun q ↦ ⟨mapOfEq r (hr a) q, ?_⟩⟩
  have key := mapOfEq_comp (x := (a : X)) (y := a) (z := (a : X)) r (ContinuousMap.subtypeVal A)
    (hr a) rfl (hga a)
  have hbase := DFunLike.congr_fun (mapOfEq_eq_of_homotopyRel H a.2 rfl (hga a)) q
  have hid := DFunLike.congr_fun (mapOfEq_id (a : X) rfl) q
  have k1 := DFunLike.congr_fun key q
  have k2 := DFunLike.congr_fun (mapOfEq_rfl (ContinuousMap.subtypeVal A) a) (mapOfEq r (hr a) q)
  rw [← k2]
  exact k1.symm.trans (hbase.symm.trans hid)

end FundamentalGroup

end
