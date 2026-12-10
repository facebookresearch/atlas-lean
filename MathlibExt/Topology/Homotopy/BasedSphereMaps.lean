/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.HomotopyGroup
import MathlibExt.Topology.Convenient.QuotientProduct

/-!
# Homotopy groups as based sphere maps

A quotient presentation of the sphere by a cube with its boundary collapsed identifies based
homotopies of sphere maps with homotopies of cube maps relative to the boundary.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022),
  §4.1, pp. 340–341. Page numbers here are those of that edition.
-/

@[expose] public section

open Topology
open scoped unitInterval Topology.Homotopy

namespace ContinuousMap

variable {S X N : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- **Based homotopy classes.** For pointed spaces $(S,s)$ and $(X,x)$, take continuous maps
$g:S\to X$ with $g(s)=x$, identifying maps joined by a homotopy fixed at $s$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§4.1, pp. 340–341, for a sphere as domain. -/
def BasedHomotopyClass (s : S) (x : X) := Quotient
  (Setoid.comap (fun g : {g : C(S, X) // g s = x} ↦ g.1)
    ⟨_, HomotopicRel.equivalence (S := {s})⟩)

namespace BasedHomotopyClass

/-- **Class of a based map.** A continuous map $g:S\to X$ taking $s$ to $x$ determines its
homotopy class relative to $s$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§4.1, pp. 340–341. -/
def mk {s : S} {x : X} (g : C(S, X)) (hg : g s = x) : BasedHomotopyClass s x :=
  Quotient.mk _ ⟨g, hg⟩

/-- **Pullback of a based homotopy class to a cube.** Let $q:[0,1]^N\to S$ be continuous,
with $q(u)=s$ whenever some coordinate of $u$ equals $0$ or $1$. For each $x\in X$,
precomposition with $q$ sends a based class $[g]$ to $[g\circ q]$ in the cubical homotopy set
$\pi_N(X,x)$ (maps and homotopies fixed at $x$ on these boundary points).

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§4.1, pp. 340–341, uses the boundary quotient to the sphere for finite cubes; the formulation for
arbitrary $q$ and $N$ is derived here. -/
def precompCube {s : S} (x : X) (q : C(I^N, S)) (hb : ∀ u ∈ Cube.boundary N, q u = s) :
    BasedHomotopyClass s x → HomotopyGroup N X x :=
  Quotient.map (fun g ↦ (⟨g.1.comp q, fun u hu ↦ (congrArg g.1 (hb u hu)).trans g.2⟩ :
    GenLoop N X x))
    (by
      rintro f g ⟨F⟩
      exact ⟨⟨F.toHomotopy.compContinuousMap q, fun t u hu ↦ F.eq_fst t (hb u hu)⟩⟩)

@[simp] theorem precompCube_mk {s : S} {x : X} (q : C(I^N, S))
    (hb : ∀ u ∈ Cube.boundary N, q u = s) (g : C(S, X)) (hg : g s = x) :
    precompCube x q hb (mk g hg) =
      ⟦(⟨g.comp q, fun u hu ↦ (congrArg g (hb u hu)).trans hg⟩ : GenLoop N X x)⟧ := rfl

/-- **Homotopy groups as based sphere maps.** For $k\ge1$, let $q:[0,1]^k\to S^k$ be a
continuous surjection taking the boundary to $s$, with no other identifications: any two points
with the same image are equal or both on the boundary. Here $S^k$ is the unit sphere in
$\mathbb R^{k+1}$. For every pointed space $(X,x)$, precomposition with $q$ gives a bijection
from based homotopy classes of maps $(S^k,s)\to(X,x)$ to $\pi_k(X,x)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§4.1, pp. 340–341. -/
theorem precompCube_bijective_sphere (n : ℕ) (x : X)
    {s : Metric.sphere (0 : EuclideanSpace ℝ (Fin ((n + 1) + 1))) 1}
    (q : C(I^(Fin (n + 1)), Metric.sphere (0 : EuclideanSpace ℝ (Fin ((n + 1) + 1))) 1))
    (hq : Function.Surjective q) (hb : ∀ u ∈ Cube.boundary (Fin (n + 1)), q u = s)
    (hk : ∀ u v, q u = q v → u = v ∨ u ∈ Cube.boundary _ ∧ v ∈ Cube.boundary _) :
    Function.Bijective (precompCube x q hb) := by
  have hq' : IsQuotientMap q := .of_surjective_continuous hq q.continuous
  have h0 : (0 : I^Fin (n + 1)) ∈ Cube.boundary _ := ⟨0, Or.inl rfl⟩
  constructor
  · rintro ⟨f⟩ ⟨g⟩ he
    obtain ⟨H⟩ := Quotient.exact he
    let Q := (ContinuousMap.id I).prodMap q
    have hQ : IsQuotientMap Q := hq'.prodMap_right
    let F := H.toHomotopy.toContinuousMap
    have hfib : Function.FactorsThrough F Q := by
      rintro ⟨t,u⟩ ⟨t',v⟩ h
      obtain ⟨rfl, h'⟩ := Prod.mk.inj h
      rcases hk u v h' with rfl | ⟨hu, hv⟩
      · rfl
      · exact (H.eq_fst t hu).trans ((congrArg f.1 h').trans (H.eq_fst t hv).symm)
    let K := hQ.lift F hfib
    have hK (t : I) (u : I^Fin (n + 1)) : K (t, q u) = H (t, u) :=
      congrArg (fun l : C(_, X) ↦ l (t, u)) (hQ.lift_comp F hfib)
    apply Quotient.sound
    refine ⟨{ toContinuousMap := K, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
    · intro y; obtain ⟨u, rfl⟩ := hq y
      exact (hK 0 u).trans (H.apply_zero u)
    · intro y; obtain ⟨u, rfl⟩ := hq y
      exact (hK 1 u).trans (H.apply_one u)
    · intro t y hy
      have hy' : y = s := hy
      subst y
      change K (t, s) = f.1 s
      calc
        K (t, s) = K (t, q 0) := congrArg (fun z ↦ K (t, z)) (hb 0 h0).symm
        _ = H (t, 0) := hK t 0
        _ = f.1 (q 0) := H.eq_fst t h0
        _ = f.1 s := congrArg f.1 (hb 0 h0)
  · rintro ⟨p⟩
    have hfib : Function.FactorsThrough p.1 q := by
      intro u v h
      rcases hk u v h with rfl | ⟨hu, hv⟩
      · rfl
      · exact (p.2 u hu).trans (p.2 v hv).symm
    let g := hq'.lift p.1 hfib
    have hg : g.comp q = p.1 := hq'.lift_comp _ hfib
    have hg0 : g s = x := by
      rw [← hb 0 h0]; exact (congrArg (fun l : C(_, X) ↦ l 0) hg).trans (p.2 _ h0)
    refine ⟨mk g hg0, ?_⟩
    exact congrArg (Quotient.mk _) (Subtype.ext hg)

end BasedHomotopyClass
end ContinuousMap
