/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.RelativeDiskLoopAction
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-! # All endpoint fibers of the relative fundamental set -/
noncomputable section
open Set Metric Topology Function CategoryTheory
namespace RelativeHomotopy.Endpoint
variable {X : Type*} [TopologicalSpace X] {A : Set X}
variable (s : {z : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 // ‖z.val‖ = 1}) (x : A)
local notation "G" => FundamentalGroup X x.val
/-- **Exactness from ambient loops through relative paths to path components.**
The image of the loop map into relative one-disks is the preimage under boundary of the
marked subspace component. The boundary image in turn consists exactly of the subspace
components mapping to the marked ambient component. These are pointed-set assertions,
with no connectedness or normality assumptions.

Source: Posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, §4.1, Exercise 8, p. 358; see also Theorem
4.3, p. 344. -/
public theorem low_exact : range (fun g : G ↦ fromPath s x g.toPath) =
      (boundary s x) ⁻¹' {ZerothHomotopy.mk x} ∧
    range (boundary s x) = (TopCat.zerothHomotopyMap (TopCat.ofHom
      (ContinuousMap.subtypeVal A))) ⁻¹'
      {ZerothHomotopy.mk x.val} := by
  constructor
  · have h (g : G) : g • (0 : DiskClass s x) = fromPath s x g.toPath := by
      rw [← from_refl s x, smul_path, Path.Homotopic.Quotient.refl_trans]
    rw [← boundary_zero s x,← orbit_eq]; ext c; change (∃ g : G, _ = c) ↔ ∃ g : G, _ = c
    simp only [h]
  · ext b; obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective b
    change (∃ c, boundary s x c = .mk a) ↔ ZerothHomotopy.mk a.val = .mk x.val
    constructor
    · rintro ⟨c, h⟩; obtain ⟨b, p, rfl⟩ := represents s x c; rw [boundary_path] at h
      obtain ⟨u⟩ := (Quotient.exact h.symm : Joined a b)
      obtain ⟨r, _⟩ := Path.Homotopic.Quotient.mk_surjective p
      exact ZerothHomotopy.sound ((u.map continuous_subtype_val).trans r)
    · intro h; obtain ⟨p⟩ := (Quotient.exact h : Joined a.val x.val)
      exact ⟨fromPath s x (.mk p), boundary_path ..⟩

/-- **Loop-action orbits correspond to the subspace components reachable from the mark.**
The quotient of the relative one-disk set by the ambient loop action bijects with those
path components of the subspace that map to the marked path component of the ambient
space. The bijection reads the component of the disk's moving endpoint.

Source: Derived here for the exactness posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, §4.1, Exercise 8, p. 358. -/
public def orbitComponents : MulAction.orbitRel.Quotient G (DiskClass s x) ≃
    {b : ZerothHomotopy A // TopCat.zerothHomotopyMap (TopCat.ofHom
      (ContinuousMap.subtypeVal A)) b =
      ZerothHomotopy.mk x.val} := by
  let f (c : DiskClass s x) : {b : ZerothHomotopy A //
      TopCat.zerothHomotopyMap (TopCat.ofHom (ContinuousMap.subtypeVal A)) b = .mk x.val} :=
    ⟨boundary s x c, (Set.ext_iff.mp (low_exact s x).2 _).mp ⟨c, rfl⟩⟩
  refine (Quotient.congrRight (r := MulAction.orbitRel G (DiskClass s x)) (r' := Setoid.ker f)
    (fun c d ↦ ?_)).trans (Setoid.quotientKerEquivOfSurjective f ?_)
  · change c ∈ MulAction.orbit G d ↔ f c = f d
    rw [orbit_eq, Subtype.ext_iff]; rfl
  · rintro ⟨d, hd⟩; obtain ⟨c, hc⟩ := (Set.ext_iff.mp (low_exact s x).2 d).mpr hd
    exact ⟨c, Subtype.ext hc⟩

public theorem orbitComponents_mk (c : DiskClass s x) :
    (orbitComponents s x (Quotient.mk (MulAction.orbitRel G _) c)).val = boundary s x c := by
  unfold orbitComponents; rfl

variable {a : A} (p : Path a.val x.val)

/-- **Every reachable endpoint fiber is a marked ambient coset space.**
For a path $p:a\to x$ the left cosets of the transported subspace loop image biject
with all relative disks ending at $x$ whose moving endpoint is in the subspace component
of $a$. The coset of $g$ represents first traversing $p$ and then $g$; left translation
on cosets corresponds to the ambient loop action. The quotient is a set, not in general
a quotient group.

Source: Derived here using the orbit description for the exactness posed as an exercise in A.
Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge
University Press, 2002; author's online edition, PDF dated 26 October 2022, §4.1, Exercise 8, p.
358; compare Exercise 5 for the marked fiber (not read; unverified). -/
public theorem fiber_cosets :
    let H := ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
      (FundamentalGroup.map (ContinuousMap.subtypeVal A) a)).range
    ∃ e : (G ⧸ H) ≃ {c : DiskClass s x // boundary s x c = ZerothHomotopy.mk a},
      (∀ g : G, (e (QuotientGroup.mk g)).val = fromPath s x
        ((Path.Homotopic.Quotient.mk p).trans g.toPath)) ∧
      ∀ (g : G) (u : G ⧸ H), (e (g • u)).val = g • (e u).val := by
  intro H; let c := fromPath s x (.mk p)
  have ho : MulAction.orbit G c = {d | boundary s x d = ZerothHomotopy.mk a} := by
    rw [orbit_eq, boundary_path]; rfl
  have hs : H = MulAction.stabilizer G c := (stabilizer_path s x p).symm
  let e := (Subgroup.quotientEquivOfEq hs).trans
    ((MulAction.orbitEquivQuotientStabilizer G c).symm.trans (Set.equivOfEq ho))
  have read (g : G) : (e (QuotientGroup.mk g)).val = g • c := by
    change (MulAction.ofQuotientStabilizer G c ((Subgroup.quotientEquivOfEq hs)
      (QuotientGroup.mk g))) = _
    rw [Subgroup.quotientEquivOfEq_mk, MulAction.ofQuotientStabilizer_mk]
  refine ⟨e, fun g ↦ (read g).trans (smul_path s x g _),?_⟩
  intro g u; induction u using Quotient.inductionOn' with
  | h v => change (e (QuotientGroup.mk (g * v))).val = g • (e (QuotientGroup.mk v)).val
           rw [read, read, mul_smul]

end RelativeHomotopy.Endpoint
end
