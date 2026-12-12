/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.MarkedMappingGroup
public import Mathlib.Topology.Homotopy.Path
public import MathlibExt.Topology.Homotopy.HomotopyGroupBasedHomotopy

/-!
# Exact basepoint tracks of homotopies into a group

Normalize a homotopy along its moving basepoint and reinstall any path with the same
endpoints. This concerns actual parametrized homotopies, not paths modulo homotopy.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §4.A, Exercise 1, printed p. 426.
-/

public noncomputable section

open Set ContinuousMap
open scoped unitInterval

namespace ContinuousMap.MarkedGroup

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
variable (z : X) {f g : C(X, G)}

private abbrev RelNorm (z : X) (f g : C(X, G)) :=
  HomotopyRel (normalized z f).val (normalized z g).val {z}

private def relativePart (H : f.Homotopy g) : RelNorm z f g where
  toFun p := H p * (H (p.1, z))⁻¹
  continuous_toFun := H.continuous.mul
    (H.continuous.comp (continuous_fst.prodMk continuous_const)).inv
  map_zero_left x := by simp
  map_one_left x := by simp
  prop' t x hx := by obtain rfl : x = z := hx; simp

private def assemble (K : RelNorm z f g) (p : Path (f z) (g z)) : f.Homotopy g where
  toFun q := K q * p q.1
  continuous_toFun := K.continuous.mul (p.continuous.comp continuous_fst)
  map_zero_left x := by simp [mul_assoc]
  map_one_left x := by simp [mul_assoc]

/-- **A homotopy into a topological group splits into a based part and its exact marked path.**
For maps $f,g:X\to G$ to a topological group and $z\in X$, put $u_f(x)=f(x)f(z)^{-1}$.
A homotopy $H:f\simeq g$ has coordinates
$K(t,x)=H(t,x)H(t,z)^{-1}$ and $p(t)=H(t,z)$. Here $K:u_f\simeq u_g$ fixes the value
at $z$, and $p$ is a parametrized path from $f(z)$ to $g(z)$. This is a bijection:
the inverse sends $(K,p)$ to $(t,x)\mapsto K(t,x)p(t)$. It requires no homotopy extension
property at the marked point.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§4.A, Exercise 1, p. 426, for free and based homotopies into a group.
The bijection between actual homotopies with the specified factors is derived here. -/
def homotopyCoordinates (f g : C(X, G)) : f.Homotopy g ≃
    HomotopyRel (normalized z f).val (normalized z g).val {z} × Path (f z) (g z) where
  toFun H := (relativePart z H, H.evalAt z)
  invFun p := assemble z p.1 p.2
  left_inv H := by
    apply Homotopy.ext; rintro ⟨t, x⟩
    change H (t, x) * (H (t, z))⁻¹ * H (t, z) = H (t, x); simp [mul_assoc]
  right_inv := by
    rintro ⟨K, p⟩
    have hz (t : I) : K (t, z) = 1 := (K.eq_fst t (mem_singleton z)).trans (normalized z f).2
    apply Prod.ext
    · apply HomotopyWith.ext; rintro ⟨t, x⟩
      change K (t, x) * p t * (K (t, z) * p t)⁻¹ = K (t, x); simp [hz, mul_assoc]
    · apply Path.ext; funext t; change K (t, z) * p t = p t; simp [hz]

/-- **A freely homotopic pair of group-valued maps admits every prescribed basepoint track.**
In a homotopy $H:f\simeq g$ into a topological group, the path at a marked point $z$ can
be replaced by any path $p$ from $f(z)$ to $g(z)$. The new homotopy is
$H'(t,x)=H(t,x)H(t,z)^{-1}p(t)$. It has the same endpoints, has marked path $p$,
and satisfies $H'(t,x)H'(t,z)^{-1}=H(t,x)H(t,z)^{-1}$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§4.A, Exercise 1, p. 426, for a stationary basepoint.
The replacement with an arbitrary exact path is derived here. -/
def withTrack (H : f.Homotopy g) (p : Path (f z) (g z)) : f.Homotopy g :=
  (homotopyCoordinates z f g).symm ((homotopyCoordinates z f g H).1, p)

@[simp] theorem withTrack_apply (H : f.Homotopy g) (p : Path (f z) (g z)) (t : I) (x : X) :
    withTrack z H p (t, x) = H (t, x) * (H (t, z))⁻¹ * p t := by
  unfold withTrack homotopyCoordinates; rfl

theorem withTrack_spec (H : f.Homotopy g) (p : Path (f z) (g z)) :
    (withTrack z H p).evalAt z = p ∧
    (homotopyCoordinates z f g (withTrack z H p)).1 = (homotopyCoordinates z f g H).1 := by
  have h := (homotopyCoordinates z f g).apply_symm_apply ((homotopyCoordinates z f g H).1, p)
  exact ⟨congrArg Prod.snd h, (congrArg Prod.fst h : _ = ((homotopyCoordinates z f g H).1, p).1)⟩

@[simp] theorem withTrack_evalAt (H : f.Homotopy g) : withTrack z H (H.evalAt z) = H :=
  (homotopyCoordinates z f g).symm_apply_apply H

@[simp] theorem withTrack_overwrite (H : f.Homotopy g) (p q : Path (f z) (g z)) :
    withTrack z (withTrack z H p) q = withTrack z H q := by
  unfold withTrack; rw [Equiv.apply_symm_apply]

/-- **A free homotopy into a topological group can fix a common basepoint value.**
If $f,g:X\to G$ send a marked point to the same element of a topological group, they
are freely homotopic exactly when they are homotopic keeping the value at that point
fixed. In particular this holds for maps based at the identity, for any marked domain.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§4.A, Exercise 1, printed p. 426, for the identity basepoint. The version for any common
basepoint value is derived here. -/
theorem homotopicRel_iff (h : f z = g z) : f.HomotopicRel g {z} ↔ f.Homotopic g := by
  refine ⟨HomotopicRel.homotopic, ?_⟩; rintro ⟨H⟩
  let p : Path (f z) (g z) := (Path.refl (f z)).cast rfl h.symm
  refine ⟨⟨withTrack z H p, ?_⟩⟩
  intro t x hx; obtain rfl : x = z := hx
  change withTrack x H p (t, x) = f x; simp [p]

/-- **Free homotopy into a group detects both a component and a based class.**
For maps $f,g$ into a topological group, free homotopy is equivalent to two conditions:
the values at the chosen point $z$ lie in the same path component, and the maps
$x\mapsto f(x)f(z)^{-1}$ and $x\mapsto g(x)g(z)^{-1}$ are homotopic relative to $z$.
The group is not required to be path-connected.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§4.A, Exercise 1, p. 426, for maps based at the identity. The component criterion for
unrestricted maps is derived here. -/
theorem homotopic_iff_normalized : f.Homotopic g ↔ Joined (f z) (g z) ∧
    (normalized z f).val.HomotopicRel (normalized z g).val {z} := by
  constructor
  · rintro ⟨H⟩; exact ⟨⟨H.evalAt z⟩, ⟨(homotopyCoordinates z f g H).1⟩⟩
  · rintro ⟨⟨p⟩, ⟨K⟩⟩; exact ⟨(homotopyCoordinates z f g).symm (K, p)⟩

/-- **Freely homotopic maps with a common marked value induce equal homotopy-group maps.**
If maps into a topological group agree at the marked point and are freely homotopic,
then their induced maps on all based cubical homotopy classes agree. This holds for
any coordinate set of the cube, in particular for every positive homotopy degree.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§4.A, Exercise 1, p. 426, for rectifying a free homotopy. The induced-map conclusion
for arbitrary cubical coordinate sets is derived here. -/
theorem induced_eq {N : Type*} {y : G} (hf : f z = y) (hg : g z = y) (H : f.Homotopic g) :
    HomotopyGroup.mapOfEq (N := N) f hf = HomotopyGroup.mapOfEq g hg :=
  HomotopyGroup.mapOfEq_eq_of_homotopicRel ((homotopicRel_iff z (hf.trans hg.symm)).2 H) hf hg

end ContinuousMap.MarkedGroup
