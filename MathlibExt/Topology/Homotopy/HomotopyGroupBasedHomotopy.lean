/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.HomotopyGroupTrivial

/-!
# Based homotopies and maps of homotopy groups

Two continuous maps that are homotopic relative to the basepoint induce the same map on homotopy
groups, and consequently a homotopy equivalence in the based sense induces isomorphisms on all
homotopy groups (Hatcher, Section 4.1, page 342).

* `HomotopyGroup.mapOfEq_eq_of_homotopicRel`: maps homotopic relative to the basepoint induce the
  same map `HomotopyGroup N X x → HomotopyGroup N Y y`.
* `HomotopyGroup.mapOfEq_bijective_of_homotopicRel`: a based homotopy equivalence induces
  bijections `HomotopyGroup N X x → HomotopyGroup N Y y`.
* `HomotopyGroup.mapOfEqMonoidHom_pi_bijective_of_homotopicRel`: a based homotopy equivalence
  induces bijective homomorphisms `π_ (n + 1) X x →* π_ (n + 1) Y y`.

Homotopy equivalences whose homotopies may move the basepoint also induce isomorphisms on homotopy
groups; that needs the change-of-basepoint isomorphisms and is not proved here.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  §4.1, p. 342. Page numbers here are those of that edition.
-/

@[expose] public section

open scoped Topology Topology.Homotopy unitInterval

noncomputable section

variable {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

namespace HomotopyGroup

/-- **Based homotopic maps induce the same maps on homotopy groups.** Let $X, Y$ be topological
spaces, $x_0 \in X$, $y_0 \in Y$, and let $f_0, f_1\colon X \to Y$ be continuous maps with
$f_0(x_0) = f_1(x_0) = y_0$ that are homotopic relative to $\{x_0\}$. Then for every set $N$ the
induced maps $f_{0*}, f_{1*}\colon \pi_N(X, x_0) \to \pi_N(Y, y_0)$, $[g] \mapsto [f_k \circ g]$,
are equal. Here $\pi_N(Z, z)$ consists of homotopy classes of continuous maps $[0,1]^N \to Z$
that send each point with a coordinate equal to $0$ or $1$ to $z$, with homotopies fixed on all
such points.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§4.1, p. 342 (finite-dimensional cubes). The extension to arbitrary coordinate sets is derived
here. -/
theorem mapOfEq_eq_of_homotopicRel {f₀ f₁ : C(X, Y)} (hf : f₀.HomotopicRel f₁ {x})
    (h₀ : f₀ x = y) (h₁ : f₁ x = y) : mapOfEq (N := N) f₀ h₀ = mapOfEq f₁ h₁ := by
  obtain ⟨F⟩ := hf
  funext a
  induction a using Quotient.inductionOn with | h p => ?_
  rw [mapOfEq_mk, mapOfEq_mk]
  refine Quotient.sound ⟨⟨F.toHomotopy.compContinuousMap (p : C(I^N, X)), fun t u hu ↦ ?_⟩⟩
  change F (t, p u) = f₀ (p u)
  rw [GenLoop.boundary p u hu]
  exact F.eq_fst t rfl

/-- **A based homotopy equivalence induces bijections on homotopy groups.** Let $X, Y$ be
topological spaces, $x_0 \in X$, $y_0 \in Y$, and let $f\colon X \to Y$ and $g\colon Y \to X$ be
continuous maps with $f(x_0) = y_0$ and $g(y_0) = x_0$, such that $g \circ f$ is homotopic to
$\mathrm{id}_X$ relative to $\{x_0\}$ and $f \circ g$ is homotopic to $\mathrm{id}_Y$ relative to
$\{y_0\}$. Then for every set $N$ the induced map $f_*\colon \pi_N(X, x_0) \to \pi_N(Y, y_0)$,
$[h] \mapsto [f \circ h]$, is bijective. Here $\pi_N(Z, z)$ consists of homotopy classes of
continuous maps $[0,1]^N \to Z$ that send each point with a coordinate equal to $0$ or $1$ to
$z$, with homotopies fixed on all such points.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§4.1, p. 342 (based homotopy equivalences in finite degrees). The extension to arbitrary
coordinate sets is derived here. -/
theorem mapOfEq_bijective_of_homotopicRel {f : C(X, Y)} {g : C(Y, X)} (hf : f x = y)
    (hg : g y = x) (hgf : (g.comp f).HomotopicRel (ContinuousMap.id X) {x})
    (hfg : (f.comp g).HomotopicRel (ContinuousMap.id Y) {y}) :
    Function.Bijective (mapOfEq (N := N) f hf) := by
  have hgf' : mapOfEq g hg ∘ mapOfEq (N := N) f hf = id := by
    rw [← mapOfEq_comp]
    exact (mapOfEq_eq_of_homotopicRel hgf _ rfl).trans mapOfEq_id
  have hfg' : mapOfEq f hf ∘ mapOfEq (N := N) g hg = id := by
    rw [← mapOfEq_comp]
    exact (mapOfEq_eq_of_homotopicRel hfg _ rfl).trans mapOfEq_id
  exact ⟨Function.LeftInverse.injective (congr_fun hgf'),
    Function.RightInverse.surjective (congr_fun hfg')⟩

/-- **A based homotopy equivalence induces isomorphisms on homotopy groups.** Let $X, Y$ be
topological spaces, $x_0 \in X$, $y_0 \in Y$, and let $f\colon X \to Y$ and $g\colon Y \to X$ be
continuous maps with $f(x_0) = y_0$, such that $g \circ f$ is homotopic to $\mathrm{id}_X$ relative to
$\{x_0\}$ and $f \circ g$ is homotopic to $\mathrm{id}_Y$ relative to $\{y_0\}$. The first relative
homotopy implies $g(y_0) = x_0$. Then for every $n \ge 0$ the induced group homomorphism
$f_*\colon \pi_{n+1}(X, x_0) \to \pi_{n+1}(Y, y_0)$, $[h] \mapsto [f \circ h]$, is bijective, so it
is a group isomorphism. Thus $f_*$ is an isomorphism on $\pi_k$ for every $k \ge 1$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
Section 4.1, page 342. -/
theorem mapOfEqMonoidHom_pi_bijective_of_homotopicRel (n : ℕ) {f : C(X, Y)} {g : C(Y, X)}
    (hf : f x = y) (hgf : (g.comp f).HomotopicRel (ContinuousMap.id X) {x})
    (hfg : (f.comp g).HomotopicRel (ContinuousMap.id Y) {y}) :
    Function.Bijective (mapOfEqMonoidHom (N := Fin (n + 1)) f hf) := by
  have hg : g y = x := by
    simpa only [ContinuousMap.comp_apply, ContinuousMap.id_apply, hf] using
      hgf.fst_eq_snd (Set.mem_singleton x)
  exact mapOfEq_bijective_of_homotopicRel hf hg hgf hfg

end HomotopyGroup
