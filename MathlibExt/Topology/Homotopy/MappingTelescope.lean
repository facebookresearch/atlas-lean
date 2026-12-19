/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.MappingCylinder
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.CompactOpen
public import Mathlib.Data.Nat.EvenOddRec

/-!
# Homotopies of sequential mapping telescopes

Use one unit interval for each strip; its upper end is identified with the lower end of the
next strip by the bonding map. All topologies are ordinary quotient and product topologies.

## References

* A. Hatcher, *Algebraic Topology*, author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.F, p. 312,
  and proof of Proposition A.11, p. 528. Page numbers here are those of that edition.
-/

public noncomputable section
open Topology ContinuousMap Set
open scoped unitInterval

namespace Topology
universe u v
variable {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] (f : ∀ n, C(X n, X (n + 1)))

/-- **Mapping telescope of a sequence of spaces.** The mapping telescope of maps
$f_n:X_n\to X_{n+1}$ is the quotient of the disjoint union of the strips $I\times X_n$.
The point $(1,x)$ of strip $n$ is identified with $(0,f_n(x))$ of strip $n+1$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, p. 312, using unit coordinates on each strip. -/
abbrev MappingTelescope := Quot (fun a b : Σ n, I × X n ↦ ∃ (n : ℕ) (x : X n),
  a = ⟨n, 1, x⟩ ∧ b = ⟨n + 1, 0, f n x⟩)

namespace MappingTelescope
variable {Z : Type v} [TopologicalSpace Z]

def strip (n : ℕ) : C(I × X n, MappingTelescope f) :=
  ⟨fun z ↦ Quot.mk _ ⟨n, z⟩, continuous_quot_mk.comp continuous_sigmaMk⟩
def stage (n : ℕ) : C(X n, MappingTelescope f) :=
  (strip f n).comp ((ContinuousMap.const _ 0).prodMk (.id _))
@[simp] theorem strip_zero (n : ℕ) (x : X n) : strip f n (0, x) = stage f n x := by rfl
@[simp] theorem strip_one (n : ℕ) (x : X n) : strip f n (1, x) = stage f (n + 1) (f n x) :=
  Quot.sound ⟨n, x, rfl, rfl⟩

def desc (p : ∀ n, C(I × X n, Z)) (seam : ∀ n x, p n (1, x) = p (n + 1) (0, f n x)) :
    C(MappingTelescope f, Z) where
  toFun := Quot.lift (fun a ↦ p a.1 a.2) (by rintro _ _ ⟨n, x, rfl, rfl⟩; exact seam n x)
  continuous_toFun := continuous_quot_lift _ (continuous_sigma_iff.mpr fun n ↦ (p n).continuous)

@[simp] theorem desc_strip (p : ∀ n, C(I × X n, Z)) (h) (n : ℕ) (t : I) (x : X n) :
    desc f p h (strip f n (t, x)) = p n (t, x) := by rfl

@[simp] theorem desc_stage (p : ∀ n, C(I × X n, Z)) (h) (n : ℕ) (x : X n) :
    desc f p h (stage f n x) = p n (0, x) := by rfl

-- Glue a homotopy by currying the deformation time into a path in the target. Only the
-- unit interval has to be locally compact to evaluate the resulting path.
private def movie (p : ∀ n, C(I × (I × X n), Z))
    (h : ∀ n s x, p n (s, 1, x) = p (n + 1) (s, 0, f n x)) : C(I × MappingTelescope f, Z) :=
  let q n := ((p n).comp prodSwap).curry
  ((desc f q (fun n x ↦ ContinuousMap.ext fun s ↦ h n s x)).uncurry).comp prodSwap
private theorem movie_apply (p : ∀ n, C(I × (I × X n), Z)) (h) (s : I) (n : ℕ) (t : I) (x : X n) :
    movie f p h (s, strip f n (t, x)) = p n (s, t, x) := rfl

-- The inclusion and collapse of the tail are actual maps. The collapse sends every point
-- of the first strip to the image of its X-coordinate at the start of the second strip.
abbrev Tail := MappingTelescope (fun n ↦ f (n + 1))
def tailIn : C(Tail f, MappingTelescope f) :=
  desc _ (fun n ↦ strip f (n + 1)) (fun n x ↦ strip_one f (n + 1) x)
private abbrev attach : C(X 0, Tail f) :=
  (stage (X := fun n ↦ X (n + 1)) (fun n ↦ f (n + 1)) 0).comp (f 0)

private def intoCylinder : C(MappingTelescope f, MappingCylinder (attach f)) :=
  desc f (fun n ↦ match n with
    | 0 => (MappingCylinder.cylinder (attach f)).comp prodSwap
    | n + 1 => (MappingCylinder.target (attach f)).comp (strip (fun n ↦ f (n + 1)) n)) (by
      rintro (_ | n) x
      · exact MappingCylinder.cylinder_one (attach f) x
      · exact congrArg (MappingCylinder.target (attach f))
          (strip_one (X := fun n ↦ X (n + 1)) (fun n ↦ f (n + 1)) n x))

def tailRet : C(MappingTelescope f, Tail f) :=
  (MappingCylinder.retract (attach f)).comp (intoCylinder f)

theorem tailIn_strip (n : ℕ) (t : I) (x : X (n + 1)) :
    tailIn f (strip (X := fun n ↦ X (n + 1)) (fun n ↦ f (n + 1)) n (t, x)) =
      strip f (n + 1) (t, x) := by rfl

theorem tailRet_first (t : I) (x : X 0) :
    tailRet f (strip f 0 (t, x)) =
      stage (X := fun n ↦ X (n + 1)) (fun n ↦ f (n + 1)) 0 (f 0 x) := by
  rfl

theorem tailRet_tailIn (z : Tail f) : tailRet f (tailIn f z) = z := by
  obtain ⟨⟨n, t, x⟩⟩ := z; rfl

private def fromCylinder : C(MappingCylinder (attach f), MappingTelescope f) :=
  let j := (strip f 0).comp prodSwap
  ⟨Quot.lift (Sum.elim j (tailIn f)) (by rintro _ _ ⟨x, rfl, rfl⟩; exact strip_one f 0 x),
    continuous_quot_lift _ (j.continuous.sumElim (tailIn f).continuous)⟩

/-- **Cutting the telescope at its first seam gives a single mapping cylinder.** The
whole telescope is homeomorphic to the mapping cylinder of the first bonding map followed
by the inclusion of its target as the initial stage of the tail. The cylinder coordinate
parametrizes the first strip, and its target is the entire tail with its telescope topology.

Source: This homeomorphism is derived here from the telescope construction of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §3.F, p. 312, and the tail comparison in the proof of Proposition A.11, p. 528. -/
def headCylinderHomeomorph : MappingTelescope f ≃ₜ
    MappingCylinder ((stage (X := fun n ↦ X (n + 1)) (fun n ↦ f (n + 1)) 0).comp (f 0)) where
  toFun := intoCylinder f
  invFun := fromCylinder f
  continuous_toFun := (intoCylinder f).continuous
  continuous_invFun := (fromCylinder f).continuous
  left_inv := by rintro ⟨⟨(_ | n), t, x⟩⟩ <;> rfl
  right_inv := by
    rintro ⟨⟨x, t⟩ | ⟨⟨n, t, x⟩⟩⟩ <;> rfl

private lemma peel_tail (z : Tail f) : headCylinderHomeomorph f (tailIn f z) =
    MappingCylinder.target (attach f) z := by obtain ⟨⟨n, t, x⟩⟩ := z; rfl

/-- **The mapping telescope retracts by deformation onto its tail.** Omitting the first
stage and its cylinder leaves a subspace onto which the whole telescope deforms. The
homotopy fixes the included tail pointwise, including the first stage of that tail.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, proof of Proposition A.11, assertion (2), p. 528, for the homotopy
equivalence after deleting a stage. The stationary deformation is given here. -/
theorem tail_deformation : IsEmbedding (tailIn f) ∧
    Function.LeftInverse (tailRet f) (tailIn f) ∧
    (.id _ : C(MappingTelescope f, _)).HomotopicRel ((tailIn f).comp (tailRet f))
      (range (tailIn f)) := by
  let e := headCylinderHomeomorph f
  let H := MappingCylinder.deformation (attach f)
  have hi : Function.LeftInverse (tailRet f) (tailIn f) := tailRet_tailIn f
  refine ⟨hi.isEmbedding (tailRet f).continuous (tailIn f).continuous, hi,
    ⟨{ toFun := fun z ↦ e.symm (H (z.1, e z.2))
       continuous_toFun := by fun_prop
       map_zero_left := fun z ↦ (congrArg e.symm (H.apply_zero (e z))).trans (e.symm_apply_apply z)
       map_one_left := ?_
       prop' := ?_ }⟩⟩
  · intro z
    rw [H.apply_one]; apply e.injective
    rw [e.apply_symm_apply]; exact (peel_tail f (tailRet f z)).symm
  · rintro t _ ⟨z, rfl⟩
    have hm : e (tailIn f z) ∈ range (MappingCylinder.target (attach f)) :=
      ⟨z, (peel_tail f z).symm⟩
    exact (congrArg e.symm (H.eq_fst t hm)).trans (e.symm_apply_apply _)

section Change
variable {g : ∀ n, C(X n, X (n + 1))}
private def track (n : ℕ) : (stage f n).Homotopy ((stage f (n + 1)).comp (f n)) :=
  ⟨strip f n, strip_zero f n, strip_one f n⟩
private def detour (h : ∀ n, (g n).Homotopy (f n)) (n : ℕ) :
    (stage g n).Homotopy ((stage g (n + 1)).comp (f n)) :=
  (track g n).trans ((Homotopy.refl (stage g (n + 1))).comp (h n))

-- First traverse the new cylinder, then follow the specified homotopy in its top stage.
def comparison (h : ∀ n, (g n).Homotopy (f n)) : C(MappingTelescope f, MappingTelescope g) :=
  desc f (fun n ↦ (detour f h n).toContinuousMap) fun n x ↦
    ((detour f h n).apply_one x).trans ((detour f h (n + 1)).apply_zero (f n x)).symm

theorem change_stage (h : ∀ n, (g n).Homotopy (f n)) (n : ℕ) (x : X n) :
    comparison f h (stage f n x) = stage g n x := by exact (detour f h n).apply_zero x

private def lo (t : I) : I := ⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
private def hi (t : I) : I := ⟨(1 + (t : ℝ)) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
private theorem split_interval (t : I) : (∃ s, t = lo s) ∨ ∃ s, t = hi s := by
  by_cases h : (t : ℝ) ≤ 1 / 2
  · left; exact ⟨⟨2 * t, by constructor <;> linarith [t.2.1]⟩, Subtype.ext (by dsimp [lo]; ring)⟩
  · right
    exact ⟨⟨2 * t - 1, by constructor <;> linarith [t.2.2]⟩, Subtype.ext (by dsimp [hi]; ring)⟩

private theorem detour_lo (h : ∀ n, (g n).Homotopy (f n)) (n : ℕ) (t : I) (x : X n) :
    detour f h n (lo t, x) = strip g n (t, x) := by
  have ht : (lo t : ℝ) ≤ 1 / 2 := by dsimp [lo]; linarith [t.2.2]
  rw [detour, Homotopy.trans_apply, dite_eq_left ht]
  change strip g n (_, x) = _; congr 2; apply Subtype.ext; dsimp [lo]; ring
private theorem detour_hi (h : ∀ n, (g n).Homotopy (f n)) (n : ℕ) (t : I) (x : X n) :
    detour f h n (hi t, x) = stage g (n + 1) (h n (t, x)) := by
  by_cases hz : t = 0
  · subst t; rw [show hi 0 = lo 1 from Subtype.ext (by norm_num [hi, lo]), detour_lo, strip_one,
      (h n).apply_zero]
  · have pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (unitInterval.coe_ne_zero.mpr hz).symm
    have ht : ¬ (hi t : ℝ) ≤ 1 / 2 := by dsimp [hi]; linarith
    rw [detour, Homotopy.trans_apply, dite_eq_right ht]
    change stage g (n + 1) (h n (_, x)) = _; congr 3; apply Subtype.ext; dsimp [hi]; ring

-- For the round trip the same two-piece path is traversed first to time one, then back
-- to its midpoint. The original strip traverses that path only up to its midpoint.
private def turn (t : I) : I := ⟨min (2 * (t : ℝ)) (3 / 2 - t), by
  constructor
  · exact le_min (by linarith [t.2.1]) (by linarith [t.2.2])
  · by_cases h : (t : ℝ) ≤ 1 / 2
    · exact (min_le_left ..).trans (by linarith)
    · exact (min_le_right ..).trans (by linarith)⟩
private theorem turn_lo (t : I) : turn (lo t) = t := by
  apply Subtype.ext; dsimp [turn, lo]; rw [min_eq_left (by linarith [t.2.2])]; ring
private theorem turn_hi (t : I) : turn (hi t) = hi (unitInterval.symm t) := by
  apply Subtype.ext; dsimp [turn, hi, unitInterval.symm]
  rw [min_eq_right (by linarith [t.2.1])]; ring

private def backtrack (h : ∀ n, (g n).Homotopy (f n)) (n : ℕ) :
    C(I × (I × X n), MappingTelescope f) :=
  let k := detour g (fun n ↦ (h n).symm) n
  k.toContinuousMap.comp ⟨fun z ↦ (Icc.convexComb (turn z.2.1) (lo z.2.1) z.1, z.2.2), by
    apply Continuous.prodMk _ (continuous_snd.comp continuous_snd)
    have ht : Continuous turn := by unfold turn; fun_prop
    have hl : Continuous lo := by unfold lo; fun_prop
    exact Icc.continuous_convexComb_prod.comp ((ht.comp (continuous_fst.comp continuous_snd)).prodMk
      ((hl.comp (continuous_fst.comp continuous_snd)).prodMk continuous_fst))⟩

private theorem cancel (h : ∀ n, (g n).Homotopy (f n)) :
    ((comparison g (fun n ↦ (h n).symm)).comp (comparison f h)).Homotopic (.id _) := by
  have zero (s : I) : Icc.convexComb (turn 0) (lo 0) s = 0 := by
    have a : lo 0 = 0 := Subtype.ext (by norm_num [lo])
    have b : turn 0 = 0 := (congrArg turn a).symm.trans (turn_lo 0)
    rw [a, b, Icc.convexComb_eq]
  have one (s : I) : Icc.convexComb (turn 1) (lo 1) s = lo 1 := by
    have a : hi 1 = 1 := Subtype.ext (by norm_num [hi]); rw [← a, turn_hi, a, unitInterval.symm_one,
      show hi 0 = lo 1 from Subtype.ext (by norm_num [hi, lo]), Icc.convexComb_eq]
  have seam : ∀ n s x, backtrack f h n (s, 1, x) = backtrack f h (n + 1) (s, 0, f n x) := by
    intro n s x; change detour g (fun n ↦ (h n).symm) n (Icc.convexComb (turn 1) (lo 1) s, x) =
      detour g (fun n ↦ (h n).symm) (n + 1) (Icc.convexComb (turn 0) (lo 0) s, f n x)
    rw [one, zero, detour_lo, strip_one, Homotopy.apply_zero]
  refine ⟨{ toContinuousMap := movie f _ seam
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · rintro ⟨⟨n, t, x⟩⟩
    change detour g (fun n ↦ (h n).symm) n (Icc.convexComb (turn t) (lo t) 0, x) =
      comparison g (fun n ↦ (h n).symm) (detour f h n (t, x))
    rw [Icc.convexComb_zero]; rcases split_interval t with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [turn_lo, detour_lo]; rfl
    · rw [turn_hi, detour_hi, detour_hi, change_stage]; simp
  · rintro ⟨⟨n, t, x⟩⟩
    change detour g (fun n ↦ (h n).symm) n (Icc.convexComb (turn t) (lo t) 1, x) = _
    rw [Icc.convexComb_one, detour_lo]; rfl

/-- **Homotopic bonding maps give homotopy equivalent telescopes.** Suppose each map
$f_n:X_n\to X_{n+1}$ is homotopic to $g_n$. The two telescopes are homotopy equivalent.
On each included stage the forward and backward maps are the identities in stage coordinates.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, proof of Proposition A.11, assertion (1), p. 528, for the
homotopy equivalence; the stagewise formulas are given here. -/
def changeEquiv (h : ∀ n, (g n).Homotopy (f n)) :
    HomotopyEquiv (MappingTelescope f) (MappingTelescope g) where
  toFun := comparison f h
  invFun := comparison g (fun n ↦ (h n).symm)
  left_inv := cancel f h
  right_inv := by simpa only [Homotopy.symm_symm] using cancel g (fun n ↦ (h n).symm)

theorem changeEquiv_stage (h : ∀ n, (g n).Homotopy (f n)) (n : ℕ) (x : X n) :
    changeEquiv f h (stage f n x) = stage g n x := by exact change_stage f h n x

theorem changeEquiv_symm_stage (h : ∀ n, (g n).Homotopy (f n)) (n : ℕ) (x : X n) :
    (changeEquiv f h).symm (stage g n x) = stage f n x := by
  exact change_stage g (fun n ↦ (h n).symm) n x

end Change

section Shift
private abbrev clip := projIcc (0 : ℝ) 1 zero_le_one

-- Slide every point forward by one strip. Crossing a seam applies precisely one bonding
-- map; at the seam itself either coordinate formula gives the same quotient point.
private def slide (n : ℕ) :
    C(I × (I × X n), MappingTelescope f) :=
  let a (z : I × (I × X n)) := (z.1 : ℝ) + z.2.1
  let l (z : I × (I × X n)) := strip f n (clip (a z), z.2.2)
  let r (z : I × (I × X n)) := strip f (n + 1) (clip (a z - 1), f n z.2.2)
  have ca : Continuous a := (continuous_subtype_val.comp continuous_fst).add
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have cl : Continuous l := (strip f n).continuous.comp
    ((continuous_projIcc.comp ca).prodMk (continuous_snd.comp continuous_snd))
  have cr : Continuous r := (strip f (n + 1)).continuous.comp
    ((continuous_projIcc.comp (ca.sub continuous_const)).prodMk
      ((f n).continuous.comp (continuous_snd.comp continuous_snd)))
  ⟨fun z ↦ if a z ≤ 1 then l z else r z, cl.if_le cr ca continuous_const fun z e ↦ by
    simp [l, r, clip, e]⟩

private theorem slide_start (n : ℕ) (s : I) (x : X n) :
    slide f n (s, 0, x) = strip f n (s, x) := by simp [slide, clip, s.2.2]
private theorem slide_end (n : ℕ) (s : I) (x : X n) :
    slide f n (s, 1, x) = strip f (n + 1) (s, f n x) := by
  by_cases hs : s = 0
  · subst s; simp [slide, clip]
  · have pos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (unitInterval.coe_ne_zero.mpr hs).symm
    simp [slide, clip, show ¬ ((s : ℝ) + 1 ≤ 1) by linarith]

private def advance : C(MappingTelescope f, MappingTelescope f) :=
  desc f (fun n ↦ (strip f (n + 1)).comp ((ContinuousMap.id _).prodMap (f n)))
    (fun n x ↦ strip_one f (n + 1) (f n x))

private theorem advance_id : advance f |>.Homotopic (.id _) := by
  have seam n s x := (slide_end f n s x).trans (slide_start f (n + 1) s (f n x)).symm
  apply Homotopic.symm
  refine ⟨{ toContinuousMap := movie f _ seam
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · rintro ⟨⟨n, t, x⟩⟩; change slide f n (0, t, x) = _; simp [slide, clip, t.2.2]; rfl
  · rintro ⟨⟨n, t, x⟩⟩; change slide f n (1, t, x) = strip f (n + 1) (t, f n x)
    by_cases h : t = 0
    · subst t; simp [slide, clip]
    · have hp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (unitInterval.coe_ne_zero.mpr h).symm
      simp [slide, clip, add_comm (1 : ℝ) t, not_le_of_gt hp]

-- Suppose the bonding maps factor Xₙ → Yₙ → Xₙ₊₁. Starting at the Y stages instead
-- gives the reversed composites. The return map advances the stage index by one.
variable {Y : ℕ → Type v} [∀ n, TopologicalSpace (Y n)]
variable (a : ∀ n, C(X n, Y n)) (b : ∀ n, C(Y n, X (n + 1)))
private abbrev ab := fun n ↦ (b n).comp (a n)
private abbrev ba := fun n ↦ (a (n + 1)).comp (b n)
private def across : C(MappingTelescope (ab a b), MappingTelescope (ba a b)) :=
  desc _ (fun n ↦ (strip (ba a b) n).comp ((ContinuousMap.id _).prodMap (a n)))
    (fun n x ↦ strip_one (ba a b) n (a n x))
private def back : C(MappingTelescope (ba a b), MappingTelescope (ab a b)) :=
  desc _ (fun n ↦ (strip (ab a b) (n + 1)).comp ((ContinuousMap.id _).prodMap (b n)))
    (fun n y ↦ strip_one (ab a b) (n + 1) (b n y))

/-- **Interchanging factors in a sequence of bonding maps.** Given maps $a_n:X_n\to Y_n$
and $b_n:Y_n\to X_{n+1}$, the telescope of the composites $b_n a_n$ is homotopy equivalent
to that of $a_{n+1} b_n$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, proof of Proposition A.11, p. 528, for the interchange of composites
in the alternating telescope. The maps between varying families are constructed here. -/
def interchange : HomotopyEquiv (MappingTelescope (fun n ↦ (b n).comp (a n)))
    (MappingTelescope (fun n ↦ (a (n + 1)).comp (b n))) where
  toFun := across a b
  invFun := back a b
  left_inv := by
    have eq : (back a b).comp (across a b) = advance (ab a b) := by ext ⟨⟨n, t, x⟩⟩; rfl
    rw [eq]; exact advance_id _
  right_inv := by
    have eq : (across a b).comp (back a b) = advance (ba a b) := by ext ⟨⟨n, t, y⟩⟩; rfl
    rw [eq]; exact advance_id _

end Shift

section Pairs
-- Separate the even and odd strips with a dependent eliminator; no choice of casts is
-- needed at the end of an odd strip, since 2*(n+1) is definitionally 2*n+2.
private def parity {P : ℕ → Sort*} (even : ∀ n, P (2 * n)) (odd : ∀ n, P (2 * n + 1)) : ∀ n, P n :=
  Nat.evenOddRec (even 0) (fun n _ ↦ even n) (fun n _ ↦ odd n)
private theorem parity_even {P : ℕ → Sort*} (e : ∀ n, P (2 * n)) (o : ∀ n, P (2 * n + 1)) (n : ℕ) :
    parity e o (2 * n) = e n := Nat.evenOddRec_even (e 0) (fun i _ ↦ e i) (fun i _ ↦ o i) rfl n
private theorem parity_odd {P : ℕ → Sort*} (e : ∀ n, P (2 * n)) (o : ∀ n, P (2 * n + 1)) (n : ℕ) :
    parity e o (2 * n + 1) = o n := Nat.evenOddRec_odd (e 0) (fun i _ ↦ e i) (fun i _ ↦ o i) rfl n

abbrev paired := fun n ↦ (f (2 * n + 1)).comp (f (2 * n))
private def mergeStrip : ∀ n, C(I × X n, MappingTelescope (paired f)) :=
  parity (P := fun n ↦ C(I × X n, MappingTelescope (paired f)))
    (fun n ↦ strip (paired f) n)
    (fun n ↦ (stage (paired f) (n + 1)).comp ((f (2 * n + 1)).comp .snd))
private def merge : C(MappingTelescope f, MappingTelescope (paired f)) :=
  desc f (mergeStrip f) (by
    apply parity
    · intro n x; simp only [mergeStrip, parity_even, parity_odd]; exact strip_one (paired f) n x
    · intro n x; change mergeStrip f (2 * n + 1) (1, x) = mergeStrip f (2 * (n + 1)) (0, _)
      simp only [mergeStrip, parity_odd, parity_even]; rfl)
private def twoTracks (n : ℕ) :=
  (track f (2 * n)).trans ((track f (2 * n + 1)).compContinuousMap (f (2 * n)))
private def expand : C(MappingTelescope (paired f), MappingTelescope f) :=
  desc _ (fun n ↦ (twoTracks f n).toContinuousMap) (fun n x ↦
    ((twoTracks f n).apply_one x).trans ((twoTracks f (n + 1)).apply_zero _).symm)
private theorem expand_stage (n : ℕ) (x : X (2 * n)) : expand f (stage (paired f) n x) =
    stage f (2 * n) x := (twoTracks f n).apply_zero x
private theorem merge_even (n : ℕ) (t : I) (x : X (2 * n)) : merge f (strip f (2 * n) (t, x)) =
    strip (paired f) n (t, x) := by change mergeStrip f (2 * n) _ = _; rw [mergeStrip, parity_even]
private theorem merge_odd (n : ℕ) (t : I) (x : X (2 * n + 1)) :
    merge f (strip f (2 * n + 1) (t, x)) = stage (paired f) (n + 1) (f (2 * n + 1) x) := by
  change mergeStrip f (2 * n + 1) _ = _; rw [mergeStrip, parity_odd]; rfl

private def mergeMovie : ∀ n, C(I × (I × X n), MappingTelescope f) :=
  parity (P := fun n ↦ C(I × (I × X n), MappingTelescope f))
    (fun n ↦ (slide f (2 * n)).comp ⟨fun z ↦ (z.1 * z.2.1, z.2), by
      exact (((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp
        (continuous_fst.comp continuous_snd))).subtype_mk _).prodMk continuous_snd⟩)
    (fun n ↦ (strip f (2 * n + 1)).comp ⟨fun z ↦ (Icc.convexComb z.2.1 1 z.1, z.2.2),
      (Icc.continuous_convexComb_prod.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_const.prodMk continuous_fst))).prodMk (continuous_snd.comp continuous_snd)⟩)

private theorem expand_merge : ((expand f).comp (merge f)).Homotopic (.id _) := by
  have seam : ∀ n s x, mergeMovie f n (s, 1, x) = mergeMovie f (n + 1) (s, 0, f n x) := by
    apply parity
    · intro n s x; simp only [mergeMovie, parity_even, parity_odd, comp_apply, coe_mk, mul_one,
        Icc.convexComb_zero_one, slide_end]
    · intro n s x; change mergeMovie f (2 * n + 1) (s, 1, x) = mergeMovie f (2 * (n + 1)) (s, 0, _)
      simp only [mergeMovie, parity_odd, parity_even, comp_apply, coe_mk, mul_zero,
        Icc.convexComb_eq, slide_start, strip_one, strip_zero]; rfl
  apply Homotopic.symm
  refine ⟨{ toContinuousMap := movie f _ seam
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · rintro ⟨⟨n, t, x⟩⟩; revert t x
    apply parity (P := fun n ↦ ∀ t (x : X n), mergeMovie f n (0, t, x) = strip f n (t, x))
    · intro n t x; simp [mergeMovie, parity_even, slide, clip, t.2.2]
    · intro n t x; simp [mergeMovie, parity_odd]
  · rintro ⟨⟨n, t, x⟩⟩; revert t x
    apply parity (P := fun n ↦ ∀ t (x : X n),
      mergeMovie f n (1, t, x) = expand f (merge f (strip f n (t, x))))
    · intro n t x; rw [merge_even]; change mergeMovie f (2 * n) (1, t, x) = twoTracks f n (t, x)
      simp only [mergeMovie, parity_even, comp_apply, coe_mk, one_mul]
      rw [twoTracks, Homotopy.trans_apply]
      split_ifs with ht
      · simp only [slide, coe_mk, ite_eq_left (show (t : ℝ) + t ≤ 1 by linarith)]
        change strip f (2 * n) (_, x) = strip f (2 * n) (_, x); congr 2; apply Subtype.ext
        have hmem : (t : ℝ) + t ∈ I := ⟨by linarith [t.2.1], by linarith⟩
        rw [clip, projIcc_of_mem (hx := hmem)]; dsimp; ring
      · simp only [slide, coe_mk, ite_eq_right (show ¬ (t : ℝ) + t ≤ 1 by linarith)]
        change strip f (2 * n + 1) (_, f (2 * n) x) = strip f (2 * n + 1) (_, f (2 * n) x)
        congr 2; apply Subtype.ext
        have hmem : (t : ℝ) + t - 1 ∈ I := ⟨by linarith, by linarith [t.2.2]⟩
        rw [clip, projIcc_of_mem (hx := hmem)]; dsimp; ring
    · intro n t x; simp [mergeMovie, parity_odd, merge_odd, expand_stage]; rfl

private def speed : C(I, I) := ⟨fun t ↦ clip (2 * (t : ℝ)), continuous_projIcc.comp
  (continuous_const.mul continuous_subtype_val)⟩
private theorem merge_expand : ((merge f).comp (expand f)).Homotopic (.id _) := by
  let p (n : ℕ) : C(I × (I × X (2 * n)), MappingTelescope (paired f)) :=
    (strip (paired f) n).comp ⟨fun z ↦ (Icc.convexComb z.2.1 (speed z.2.1) z.1, z.2.2),
      (Icc.continuous_convexComb_prod.comp ((continuous_fst.comp continuous_snd).prodMk
        ((speed.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
          continuous_fst))).prodMk
        (continuous_snd.comp continuous_snd)⟩
  have seam n s x : p n (s, 1, x) = p (n + 1) (s, 0, paired f n x) := by
    have h1 : speed 1 = 1 := by
      change projIcc 0 1 zero_le_one (2 * (1 : ℝ)) = _; apply projIcc_of_right_le; norm_num
    have h0 : speed 0 = 0 := by simp [speed, clip]
    simp [p, h1, h0]
  apply Homotopic.symm
  refine ⟨{ toContinuousMap := movie (paired f) _ seam
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · rintro ⟨⟨n, t, x⟩⟩; change p n (0, t, x) = _; simp [p]; rfl
  · rintro ⟨⟨n, t, x⟩⟩; change p n (1, t, x) = merge f (twoTracks f n (t, x))
    simp only [p, comp_apply, coe_mk, Icc.convexComb_one, twoTracks, Homotopy.trans_apply]
    split_ifs with h
    · change strip _ n (speed t, x) = merge f (strip f (2 * n) (_, x)); rw [merge_even]
      congr 2; exact Subtype.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one
        (show 2 * (t : ℝ) ∈ I from ⟨by linarith [t.2.1], by linarith⟩)))
    · change strip _ n (speed t, x) = merge f (strip f (2 * n + 1) (_, f (2 * n) x)); rw [merge_odd]
      have hs : speed t = 1 := by
        change projIcc 0 1 zero_le_one (2 * (t : ℝ)) = _; apply projIcc_of_right_le; linarith
      rw [hs, strip_one]; rfl

/-- **Pairing bonding maps preserves the homotopy type of the telescope.** The telescope
of $X_0\to X_1\to X_2\to\cdots$ is homotopy equivalent to the telescope on the even
stages with bonding maps $X_{2n}\to X_{2n+2}$ given by the two successive maps.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, proof of Proposition A.11, assertion (3), p. 528. -/
def pairEquiv : HomotopyEquiv (MappingTelescope f) (MappingTelescope (paired f)) :=
  ⟨merge f, expand f, expand_merge f, merge_expand f⟩

theorem pairEquiv_even (n : ℕ) (t : I) (x : X (2 * n)) :
    pairEquiv f (strip f (2 * n) (t, x)) = strip (paired f) n (t, x) := by exact merge_even f n t x

theorem pairEquiv_odd (n : ℕ) (t : I) (x : X (2 * n + 1)) :
    pairEquiv f (strip f (2 * n + 1) (t, x)) = stage (paired f) (n + 1) (f (2 * n + 1) x) := by
  exact merge_odd f n t x

end Pairs

section Ray
open scoped NNReal
private def stamp (n : ℕ) (t : I) : ℝ≥0 := ⟨n + (t : ℝ), add_nonneg (Nat.cast_nonneg _) t.2.1⟩
private theorem continuous_stamp (n : ℕ) : Continuous (stamp n) := by unfold stamp; fun_prop

def height : C(MappingTelescope f, ℝ≥0) :=
  desc f (fun n ↦ ⟨fun z ↦ stamp n z.1, (continuous_stamp _).comp continuous_fst⟩)
    (by intro n x; apply Subtype.ext; change (n : ℝ) + 1 = (n + 1 : ℕ)+ (0 : ℝ); push_cast; ring)

theorem height_strip (n : ℕ) (t : I) (x : X n) : (height f (strip f n (t, x)) : ℝ) = n + t := by rfl

variable (U : Type u) [TopologicalSpace U]
abbrev Identity := MappingTelescope (X := fun _ ↦ U) (fun _ ↦ ContinuousMap.id U)
abbrev ids := fun (_ : ℕ) ↦ ContinuousMap.id U
private def onRay (z : ℝ≥0 × U) : Identity U :=
  let n := ⌊(z.1 : ℝ)⌋₊
  strip (ids U) n (clip ((z.1 : ℝ) - n), z.2)
private theorem onRay_stamp (n : ℕ) (t : I) (x : U) :
    onRay U (stamp n t, x) = strip (ids U) n (t, x) := by
  by_cases h : t = 1
  · subst t
    have hn : ⌊(stamp n 1 : ℝ)⌋₊ = n + 1 := by
      change ⌊(n : ℝ) + 1⌋₊ = n + 1; rw [← Nat.cast_succ, Nat.floor_natCast]
    simp only [onRay, hn]; change strip (ids U) (n + 1) (clip ((n : ℝ) + 1 - (n + 1 : ℕ)), x) = _
    push_cast; simp [clip, strip_one, ids]
  · have hn : ⌊(stamp n t : ℝ)⌋₊ = n := (Nat.floor_eq_iff (stamp n t).2).mpr (by
      change (n : ℝ) ≤ n + t ∧ (n : ℝ) + t < n + 1; constructor <;>
        linarith [t.2.1, lt_of_le_of_ne t.2.2 (unitInterval.coe_ne_one.mpr h)])
    simp only [onRay, hn]; change strip (ids U) n (clip ((n : ℝ) + t - n), x) = _
    rw [add_sub_cancel_left, clip, projIcc_val]

private theorem onRay_continuous : Continuous (onRay U) := by
  let K (n : ℕ) : Set (ℝ≥0 × U) := (fun z ↦ (z.1 : ℝ)) ⁻¹' Icc (n : ℝ) (n + 1)
  have c : Continuous (fun z : ℝ≥0 × U ↦ (z.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have lf : LocallyFinite K := by
    intro z; obtain ⟨N, hN⟩ := exists_nat_gt (z.1 : ℝ)
    refine ⟨(fun z : ℝ≥0 × U ↦ (z.1 : ℝ)) ⁻¹' Iio (N : ℝ), c.continuousAt (Iio_mem_nhds hN),
      (finite_Iio N).subset ?_⟩
    rintro n ⟨w, hw, hu⟩; exact_mod_cast (show (n : ℝ) < N from hw.1.trans_lt hu)
  apply lf.continuous
  · apply eq_univ_of_forall; intro z
    exact mem_iUnion.mpr ⟨⌊(z.1 : ℝ)⌋₊, Nat.floor_le z.1.2, (Nat.lt_floor_add_one _).le⟩
  · exact fun n ↦ isClosed_Icc.preimage c
  · intro n
    have hc : Continuous clip := continuous_projIcc
    have cg := (strip (ids U) n).continuous.comp
      ((hc.comp (c.sub (continuous_const (y := (n : ℝ))))).prodMk continuous_snd)
    apply cg.continuousOn.congr
    rintro ⟨v, x⟩ hv
    have hs : (v : ℝ) - n ∈ I := ⟨sub_nonneg.mpr hv.1, by linarith [hv.2]⟩
    let t : I := ⟨_, hs⟩
    have ev : stamp n t = v := Subtype.ext (by dsimp [stamp, t]; ring)
    have h := onRay_stamp U n t x
    rw [ev] at h; change onRay U (v, x) = strip (ids U) n (clip ((v : ℝ) - n), x)
    rw [clip, projIcc_of_mem (hx := hs)]; exact h

/-- **The identity telescope is a product with a ray.** The telescope of the constant
sequence of identity maps on $X$ is homeomorphic to $[0,\infty)\times X$. On its $n$th
strip the ray coordinate is $n+t$ and the space coordinate stays $x$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, proof of Proposition A.11, p. 528, for the identity telescope. -/
def identityHomeomorph : Identity U ≃ₜ ℝ≥0 × U where
  toFun := (height (ids U)).prodMk (desc (ids U) (fun _ ↦ .snd) (fun _ _ ↦ rfl))
  invFun := onRay U
  left_inv := by rintro ⟨⟨n, t, x⟩⟩; exact onRay_stamp U n t x
  right_inv := by
    rintro ⟨v, x⟩; refine Prod.ext ?_ rfl; apply Subtype.ext
    let n := ⌊(v : ℝ)⌋₊
    change (n : ℝ) + (clip ((v : ℝ) - n) : ℝ) = v
    rw [clip, projIcc_of_mem (hx := (show (v : ℝ) - n ∈ I from
      ⟨sub_nonneg.mpr (Nat.floor_le v.2), by linarith [Nat.lt_floor_add_one (v : ℝ)]⟩))]
    dsimp; ring
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := onRay_continuous U

theorem identityHomeomorph_strip (n : ℕ) (t : I) (x : U) :
    ((identityHomeomorph U (strip (ids U) n (t, x))).1 : ℝ) = n + t ∧
      (identityHomeomorph U (strip (ids U) n (t, x))).2 = x := by exact ⟨rfl, rfl⟩

private def rayEquiv : HomotopyEquiv (ℝ≥0 × U) U where
  toFun := .snd
  invFun := (ContinuousMap.const _ 0).prodMk (.id _)
  left_inv := ⟨{ toFun z := (⟨(z.1 : ℝ) * z.2.1, mul_nonneg z.1.2.1 z.2.1.2⟩, z.2.2)
                 continuous_toFun := by fun_prop
                 map_zero_left := by
                   intro z; refine Prod.ext ?_ rfl; apply Subtype.ext; exact zero_mul _
                 map_one_left := by
                   intro z; refine Prod.ext ?_ rfl; apply Subtype.ext; exact one_mul _ }⟩
  right_inv := Homotopic.refl _

/-- **Telescope model of a homotopy dominated space.** Suppose $i:V\to U$ and $r:U\to V$
are continuous and $ri$ is homotopic to the identity of $V$. Then $V$ is homotopy equivalent
to the telescope of $U$ under repeated application of $ir$. No equality $ri=1$ is needed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, proof of Proposition A.11, p. 528, for the telescope comparison.
The comparison is derived here without the CW hypothesis on the dominating space. -/
theorem dominated_model {V : Type v} [TopologicalSpace V] (i : C(V, U)) (r : C(U, V))
    (h : (r.comp i).Homotopic (.id V)) :
    Nonempty (HomotopyEquiv (MappingTelescope (X := fun _ ↦ U) (fun _ ↦ i.comp r)) V) := by
  obtain ⟨H⟩ := h
  let e := interchange (X := fun _ ↦ U) (Y := fun _ ↦ V) (fun _ ↦ r) (fun _ ↦ i)
  let d := changeEquiv (X := fun _ ↦ V) (f := fun _ ↦ r.comp i) (g := ids V) (fun _ ↦ H.symm)
  exact ⟨(((e.trans d).trans (identityHomeomorph V).toHomotopyEquiv).trans (rayEquiv V))⟩

end Ray

end MappingTelescope
end Topology
