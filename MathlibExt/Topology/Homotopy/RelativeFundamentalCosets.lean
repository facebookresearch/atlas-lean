/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.RelativeOneDiskPaths
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.GroupTheory.Coset.Defs
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.LoopRepresentatives
import Mathlib.Order.Setoid.Basic

/-!
# The cosets of the relative fundamental pointed set

An initial subspace loop may be inserted before an ambient loop. Since multiplication
in Mathlib's fundamental group traverses the right factor first, these insertions are
right factors algebraically. The quotient below is a set, with no normality assumption.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §4.1, p. 343 and Exercise 5, printed p. 358.
-/

public noncomputable section

open Set Metric Function ContinuousMap CategoryTheory
open scoped unitInterval
namespace RelativeHomotopy.OneDisk

variable {X : Type*} [TopologicalSpace X] {A : Set X}
variable (s : {z : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 // ‖z.val‖ = 1}) (x : A)

/-- **An ambient loop class gives a relative one-disk class.**
Regard a loop at the basepoint as a path whose initial point is allowed to move in the
subspace but whose final point stays fixed. Endpoint-fixed homotopies of loops give
the same relative class. The constant loop gives the distinguished disk class.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.1, pp. 343–344, for the map from absolute to relative classes. -/
def ofLoop (g : FundamentalGroup X x.val) : DiskClass s x :=
  Quotient.liftOn g.toPath (ofPath s x) (fun _ _ h => ofPath_congr s x h)

@[simp] lemma ofLoop_mk (p : Path x.val x.val) :
    ofLoop s x (FundamentalGroup.fromPath (.mk p)) = ofPath s x p := by unfold ofLoop; rfl

@[simp] lemma ofLoop_one : ofLoop s x 1 = 0 := ofPath_refl s x

private lemma loop_rep {T : Type*} [TopologicalSpace T] {t : T} (g : FundamentalGroup T t) :
    ∃ p : Path t t, FundamentalGroup.fromPath (.mk p) = g := by
  exact ⟨FundamentalGroup.loopRepresentative g, FundamentalGroup.fromPath_loopRepresentative g⟩

/-- **Relative equality of loops is detected by the fundamental group image of the subspace.**
Two ambient loop classes $g,k$ at a point of the subspace agree as relative one-disk
classes exactly when $g^{-1}k$ belongs to the image of the subspace fundamental group.
Here multiplication traverses the right factor first: the condition means that $k$ is
obtained by traversing a subspace loop before $g$, up to endpoint-fixed homotopy.
Neither space needs to be path connected, and the image need not be normal.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§4.1, Exercise 5, p. 358, for the connected coset description. The loop criterion
without connectedness assumptions is derived here. -/
theorem ofLoop_eq_iff (g k : FundamentalGroup X x.val) :
    ofLoop s x g = ofLoop s x k ↔ g⁻¹ * k ∈ (FundamentalGroup.map (.subtypeVal A) x).range := by
  let i : FundamentalGroup A x →* FundamentalGroup X x.val :=
    FundamentalGroup.map (ContinuousMap.subtypeVal A) x
  obtain ⟨p,rfl⟩ := loop_rep g; obtain ⟨q,rfl⟩ := loop_rep k
  rw [ofLoop_mk, ofLoop_mk, eq_comm, ofPath_eq_iff]
  let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)
  let k := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)
  change _ ↔ ∃ t, i t = g⁻¹ * k
  constructor
  · rintro ⟨u,hu⟩; let t := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk u)
    have eq : k = g * i t := End.ext (Path.Homotopic.Quotient.eq.mpr hu)
    exact ⟨t, by rw [eq, inv_mul_cancel_left]⟩
  · rintro ⟨t,ht⟩; obtain ⟨u,rfl⟩ := loop_rep t
    refine ⟨u,Path.Homotopic.Quotient.eq.mp ?_⟩
    have eq := congrArg (g * ·) ht
    rw [mul_inv_cancel_left] at eq
    exact congrArg FundamentalGroup.toPath eq.symm

private def picked (c : DiskClass s x) : A := (exists_path s x c).choose
private def pickedPath (c : DiskClass s x) : Path (picked s x c).val x.val :=
  (exists_path s x c).choose_spec.choose
private lemma picked_eq (c : DiskClass s x) : ofPath s x (pickedPath s x c) = c :=
  (exists_path s x c).choose_spec.choose_spec

/-- **The moving endpoint of a relative one-disk has a well-defined subspace path component.**
Assign to each relative path class the path component, in the subspace, of its initial
point. The final endpoint is the marked basepoint; the initial component can differ
from its component in the subspace.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.1, pp. 343–344, for the boundary of a relative path class. -/
def startComponent (c : DiskClass s x) : ZerothHomotopy A := .mk (picked s x c)

theorem startComponent_ofPath {a : A} (p : Path a.val x.val) :
    startComponent s x (ofPath s x p) = ZerothHomotopy.mk a := by
  obtain ⟨u,_⟩ := (ofPath_eq_iff s x _ p).mp (picked_eq s x (ofPath s x p))
  exact ZerothHomotopy.sound u

/-- **Ambient loops represent exactly the relative paths starting in the marked component.**
The image of the ambient fundamental group in the relative one-disk pointed set is the
fiber of the initial-endpoint component over the subspace component of the basepoint.
This statement applies even when the subspace or the ambient space is disconnected.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§4.1, Exercise 8, p. 358, for this endpoint exactness; see also Theorem 4.3, p. 344. -/
theorem mem_range_iff (c : DiskClass s x) : c ∈ range (ofLoop s x) ↔
    startComponent s x c = ZerothHomotopy.mk x := by
  constructor
  · rintro ⟨g,rfl⟩; obtain ⟨p,rfl⟩ := loop_rep g
    rw [ofLoop_mk, startComponent_ofPath]
  · obtain ⟨a,p,rfl⟩ := exists_path s x c
    rw [startComponent_ofPath]; intro eq
    obtain ⟨u⟩ := (Quotient.exact eq.symm : Joined x a)
    let q := (u.map continuous_subtype_val).trans p
    exact ⟨FundamentalGroup.fromPath (.mk q), (ofPath_eq_iff s x q p).mpr ⟨u,.refl _⟩⟩

/-- **Cosets classify the relative one-disk classes over the marked subspace component.**
For any subspace and basepoint let $H$ be its fundamental group image in the ambient
group $G$. The coset represented by $g$ corresponds to the relative class of that loop.
This is a bijection onto the relative classes whose initial point can be joined to the
basepoint inside the subspace. With right-factor-first group multiplication the coset
is $gH$; with first-path-first multiplication it is $Hg$. No quotient group is asserted.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§4.1, Exercise 5, p. 358, for path-connected pairs. The fiber statement is derived here. -/
def componentEquiv : (FundamentalGroup X x.val ⧸ (FundamentalGroup.map (.subtypeVal A) x).range) ≃
    {c : DiskClass s x // startComponent s x c = ZerothHomotopy.mk x} := by
  let f (g : FundamentalGroup X x.val) : {c : DiskClass s x // startComponent s x c = .mk x} :=
    ⟨ofLoop s x g, (mem_range_iff s x _).mp ⟨g, rfl⟩⟩
  exact (Quotient.congrRight
    (r := QuotientGroup.leftRel (FundamentalGroup.map (.subtypeVal A) x).range)
    (r' := Setoid.ker f) fun g k ↦ by
      change _ ↔ f g = f k
      rw [Subtype.ext_iff]
      exact QuotientGroup.leftRel_apply.trans (ofLoop_eq_iff s x g k).symm).trans <|
    Setoid.quotientKerEquivOfSurjective f (fun ⟨c,h⟩ ↦ by
      obtain ⟨g,rfl⟩ := (mem_range_iff s x c).mpr h
      exact ⟨g,rfl⟩)

lemma componentEquiv_mk (g : FundamentalGroup X x.val) :
    (componentEquiv s x (QuotientGroup.mk g)).val = ofLoop s x g := by unfold componentEquiv; rfl

/-- **The relative fundamental pointed set of a path-connected subspace is a coset set.**
If the subspace $A$ is path connected and $x\in A$, the relative one-disk classes of
$(X,A,x)$ correspond bijectively to cosets of the image of $\pi_1(A,x)$ in $\pi_1(X,x)$.
The identity coset corresponds to the constant relative class. In first-path-first order
these are $Hg$; in right-factor-first group multiplication they are $gH$. No normality
or CW homotopy type is required, and the ambient space need not be path connected.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§4.1, Exercise 5, printed p. 358. Dropping ambient path connectedness is derived here. -/
def cosetEquiv [PathConnectedSpace A] :
    (FundamentalGroup X x.val ⧸ (FundamentalGroup.map (.subtypeVal A) x).range) ≃ DiskClass s x :=
  (componentEquiv s x).trans (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim ..)

lemma cosetEquiv_mk [PathConnectedSpace A] (g : FundamentalGroup X x.val) :
    cosetEquiv s x (QuotientGroup.mk g) = ofLoop s x g := componentEquiv_mk s x g

@[simp] lemma cosetEquiv_one [PathConnectedSpace A] :
    cosetEquiv s x (QuotientGroup.mk (1 : FundamentalGroup X x.val)) = 0 :=
  (cosetEquiv_mk s x 1).trans (ofLoop_one s x)

/-- **The coset description of the relative fundamental set is natural for maps of pairs.**
Let a continuous map carry one path-connected subspace into another, marking the image
of the source basepoint. If a coset represented by an ambient loop $g$ corresponds to
a relative one-disk $v$, the coset of the induced loop corresponds to the postcomposed
disk. Thus the description commutes with the actual maps on both kinds of representatives.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§4.1, Exercise 5, printed p. 358, for the natural coset identification of path-connected
pairs. Naturality for path-connected subspaces of arbitrary ambient spaces is derived here. -/
theorem cosetEquiv_natural {Y : Type*} [TopologicalSpace Y] {B : Set Y}
    [PathConnectedSpace A] [PathConnectedSpace B] (f : C(X, Y)) (hf : MapsTo f A B)
    (g : FundamentalGroup X x.val) (v : DiskMap s x)
    (hv : cosetEquiv s x (QuotientGroup.mk g) = v.toClass) :
    cosetEquiv s (⟨f x,hf x.property⟩ : B) (QuotientGroup.mk (FundamentalGroup.map f x.val g)) =
      DiskMap.toClass (s := s) (x := (⟨f x,hf x.property⟩ : B))
        ⟨f.comp v.val, hf.comp v.2.1, congrArg f v.2.2⟩ := by
  obtain ⟨p,rfl⟩ := loop_rep g
  rw [cosetEquiv_mk, ofLoop_mk] at hv
  rw [cosetEquiv_mk]; exact post_ofPath s x f hf p v hv

end RelativeHomotopy.OneDisk
