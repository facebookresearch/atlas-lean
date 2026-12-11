/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Compression of a relative homotopy class

The distinguished class of the relative homotopy set can be detected by a deformation that
fixes the whole boundary of the disk, not just its basepoint.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.1, p. 343.
  Page numbers here are those of that edition.
-/

@[expose] public section

open Metric Set ContinuousMap
open scoped unitInterval

namespace RelativeHomotopy

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {A : Set X}

local notation "𝔻" => Subtype (Membership.mem (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
local notation "∂𝔻" => (Set.ofPred fun z : 𝔻 ↦ ‖Subtype.val z‖ = 1)

/-- **Relative disk maps.** Fix a boundary point $s$ of the Euclidean unit disk $D^n$ and
$x\in A\subseteq X$. A representative is a continuous $f:D^n\to X$ that takes the boundary
sphere into $A$ and satisfies $f(s)=x$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 343. -/
abbrev DiskMap (s : ∂𝔻) (x : A) := {f : C(𝔻, X) // MapsTo f ∂𝔻 A ∧ f s = x}

/-- **Relative homotopy classes in the disk model.** For $x\in A\subseteq X$ and a boundary
point $s$ of $D^n$, take the quotient of the maps $(D^n,S^{n-1},s)\to(X,A,x)$ by homotopies
whose every time slice is again such a map.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 343. -/
def DiskClass (s : ∂𝔻) (x : A) := Quotient
  (⟨fun f g : DiskMap s x ↦ f.1.HomotopicWith g.1 (fun h ↦ MapsTo h ∂𝔻 A ∧ h s = x),
    ⟨fun f ↦ HomotopicWith.refl _ f.2, fun h ↦ h.symm, fun h k ↦ h.trans k⟩⟩ : Setoid _)

/-- **Class of a relative disk map.** A continuous map of triples determines its class under
homotopies through maps of triples.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 343. -/
def DiskMap.toClass {s : ∂𝔻} {x : A} (f : DiskMap s x) : DiskClass s x := Quotient.mk _ f

/-- **Distinguished relative homotopy class.** The basepoint of the relative homotopy set of
$(X,A,x)$ is represented by the constant disk map with value $x$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 343. -/
instance instZeroDiskClass (s : ∂𝔻) (x : A) : Zero (DiskClass s x) :=
  ⟨DiskMap.toClass (s := s) (x := x) ⟨const _ x.val, fun _ _ ↦ x.property, rfl⟩⟩

-- For time t and radius r, rescale by max(1-t/2,r), a number in [1/2,1].
private noncomputable def scale (p : I × 𝔻) : ℝ := max (1 - (p.1 : ℝ) / 2) ‖p.2.1‖

private theorem scale_half (p : I × 𝔻) : 1 / 2 ≤ scale p :=
  (show 1 / 2 ≤ 1 - (p.1 : ℝ) / 2 by linarith [p.1.2.2]).trans (le_max_left _ _)

private theorem scale_pos (p : I × 𝔻) : 0 < scale p := lt_of_lt_of_le (by norm_num) (scale_half p)

private theorem scale_le_one (p : I × 𝔻) : scale p ≤ 1 :=
  max_le (by linarith [p.1.2.1]) (mem_closedBall_zero_iff.mp p.2.2)

private theorem continuous_scale : Continuous (scale (n := n)) := by unfold scale; fun_prop

-- Sweep the bottom disk to the union of the top disk and the side of the cylinder,
-- keeping its boundary on the bottom rim. The positive scale also handles the centre.
private noncomputable def sweep : C(I × 𝔻, I × 𝔻) where
  toFun p := (⟨2 * (1 - scale p), by constructor <;> linarith [scale_half p, scale_le_one p]⟩,
    ⟨(scale p)⁻¹ • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (scale_pos p))]
      rw [← div_eq_inv_mul, div_le_one (scale_pos p)]
      exact le_max_right _ _⟩)
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_const.mul (continuous_const.sub continuous_scale)
    · apply Continuous.subtype_mk
      exact (continuous_scale.inv₀ (fun p ↦ (scale_pos p).ne')).smul
        (continuous_subtype_val.comp continuous_snd)

private theorem sweep_eq {t : I} {z : 𝔻} (h : scale (t, z) = 1) : sweep (t, z) = (0, z) := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [sweep, h]

private theorem sweep_zero (z : 𝔻) : sweep (0, z) = (0, z) := by
  apply sweep_eq
  simp [scale, max_eq_left (mem_closedBall_zero_iff.mp z.2)]

private theorem sweep_boundary (t : I) {z : 𝔻} (hz : z ∈ ∂𝔻) : sweep (t, z) = (0, z) := by
  apply sweep_eq
  change ‖z.1‖ = 1 at hz
  simp only [scale, hz]
  exact max_eq_right (by linarith [t.2.1])

private theorem sweep_one (z : 𝔻) : (sweep (1, z)).1 = 1 ∨ (sweep (1, z)).2 ∈ ∂𝔻 := by
  by_cases hz : ‖z.1‖ ≤ 1 / 2
  · left; apply Subtype.ext
    have h : scale (1, z) = 1 / 2 := by norm_num [scale, max_eq_left hz]
    change 2 * (1 - scale (1, z)) = (1 : ℝ)
    rw [h]; norm_num
  · right
    have h : scale (1, z) = ‖z.1‖ := by norm_num [scale, max_eq_right (le_of_not_ge hz)]
    change ‖(scale (1, z))⁻¹ • z.1‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (scale_pos _)), ← h]
    exact inv_mul_cancel₀ (scale_pos _).ne'

private noncomputable def contract (s : 𝔻) : C(I × 𝔻, 𝔻) := by
  let c (p : I × 𝔻) := AffineMap.lineMap p.2.val s.val (p.1 : ℝ)
  have hc : Continuous c := by dsimp [c, AffineMap.lineMap_apply_module]; fun_prop
  have hmem (p : I × 𝔻) : c p ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).lineMap_mem
      (x := p.2.val) (y := s.val) p.2.2 s.2 p.1.2
  exact ⟨fun p ↦ ⟨c p, hmem p⟩, hc.subtype_mk _⟩

/-- **Compression criterion.** Let $n\ge 1$, $x\in A\subseteq X$, $s\in S^{n-1}\subset D^n$, and let
$f:(D^n,S^{n-1},s)\to(X,A,x)$ be a continuous map of triples. Its relative homotopy class is
the class of the constant map at $x$ if and only if there is a continuous $g:D^n\to X$ with
image in $A$ and a homotopy from $f$ to $g$ fixing $S^{n-1}$ pointwise. This includes the
pointed-set case $n=1$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, compression criterion, p. 343. -/
theorem DiskMap.toClass_eq_zero_iff {s : ∂𝔻} {x : A} (f : DiskMap s x) :
    f.toClass = 0 ↔ ∃ g : C(𝔻, X), (∀ z, g z ∈ A) ∧ f.1.HomotopicRel g ∂𝔻 := by
  constructor
  · intro h
    obtain ⟨F⟩ := Quotient.exact h
    let T := F.toHomotopy.toContinuousMap.comp sweep
    let g : C(𝔻, X) := T.comp ⟨fun z ↦ (1, z), continuous_const.prodMk continuous_id⟩
    refine ⟨g, fun z ↦ ?_, ⟨{
      toContinuousMap := T
      map_zero_left := ?_
      map_one_left := fun _ ↦ rfl
      prop' := ?_ }⟩⟩
    · change F (sweep (1, z)) ∈ A
      rcases sweep_one z with h | h
      · change F ((sweep (1, z)).1, (sweep (1, z)).2) ∈ A
        rw [h, F.apply_one]; exact x.2
      · exact (F.prop _).1 h
    · intro z; change F (sweep (0, z)) = f.1 z
      rw [sweep_zero, F.apply_zero]
    · intro t z hz; change F (sweep (t, z)) = f.1 z
      rw [sweep_boundary t hz, F.apply_zero]
  · rintro ⟨g, hg, ⟨H⟩⟩
    apply Quotient.sound
    refine HomotopicWith.trans (g := g) ⟨⟨H.toHomotopy, fun t ↦ ⟨?_, ?_⟩⟩⟩ ⟨?_⟩
    · intro z hz; change H (t, z) ∈ A
      rw [H.eq_fst t hz]; exact f.2.1 hz
    · exact (H.eq_fst t s.2).trans f.2.2
    · refine {
        toContinuousMap := g.comp (contract s.1)
        map_zero_left := ?_
        map_one_left := ?_
        prop' := fun t ↦ ⟨fun _ _ ↦ hg _, ?_⟩ }
      · intro z; apply congrArg g; apply Subtype.ext; simp [contract]
      · intro z; change g (contract s.1 (1, z)) = x
        have he : contract s.1 (1, z) = s.1 := by apply Subtype.ext; simp [contract]
        rw [he, ← H.fst_eq_snd s.2]; exact f.2.2
      · change g (contract s.1 (t, s.1)) = x
        have he : contract s.1 (t, s.1) = s.1 := by apply Subtype.ext; simp [contract]
        rw [he, ← H.fst_eq_snd s.2]; exact f.2.2

end RelativeHomotopy
