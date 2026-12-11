/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Order.Compact

/-!
# Products of neighborhood deformation retract pairs

The control function cuts out the subspace at zero. Away from level one, the endpoint
of the deformation must land in the subspace; the deformation need not preserve this
neighborhood at intermediate times. In a product pair the subspace is the **union**
of the two coordinate subspaces.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, University of Chicago Press, 1999,
  author's revised online edition (https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
  Chapter 6, §4, pp. 45–46.
-/

public noncomputable section

open Topology Filter ContinuousMap
open scoped unitInterval

namespace Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Neighborhood deformation retract pair.** A subspace $A$ of $X$ is described by a
continuous height $u:X\to[0,1]$ with zero set $A$ and a homotopy starting at the identity
and fixing $A$ at every time. The time-one map sends every point of height strictly below
one into $A$. The data describe a DR-pair if all heights are strictly below one.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), author's revised
online edition, Chapter 6, §4, definition on p. 45. May works in compactly generated spaces;
the data here make sense for ordinary topological spaces. -/
structure NDRPair (A : Set X) where
  height : C(X, I)
  zero_iff : ∀ x, height x = 0 ↔ x ∈ A
  deform : C(I × X, X)
  start : ∀ x, deform (0, x) = x
  fixed : ∀ t x, x ∈ A → deform (t, x) = x
  finish : ∀ x, height x < 1 → deform (1, x) ∈ A

namespace NDRPair
variable {A : Set X} {B : Set Y}

abbrev IsDR (d : NDRPair A) := ∀ x, d.height x < 1

theorem isClosed (d : NDRPair A) : IsClosed A := by
  have e : A = d.height ⁻¹' {0} := Set.ext fun x ↦ (d.zero_iff x).symm
  exact e ▸ isClosed_singleton.preimage d.height.continuous

-- At full time a DR witness gives a retraction fixing the subspace pointwise.
theorem exists_retraction (d : NDRPair A) (h : d.IsDR) :
    ∃ r : C(X, A), Function.LeftInverse r Subtype.val :=
  ⟨⟨fun x ↦ ⟨d.deform (1, x), d.finish x (h x)⟩,
    (d.deform.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
    fun x ↦ Subtype.ext (d.fixed 1 x.val x.2)⟩

private def clock (u v : I) : I := projIcc 0 1 zero_le_one ((v : ℝ) / u)
private theorem clock_zero (u : I) : clock u 0 = 0 := by simp [clock]
private theorem clock_full {u v : I} (hu : u ≠ 0) (h : u ≤ v) : clock u v = 1 := by
  apply projIcc_of_right_le
  exact (one_le_div (lt_of_le_of_ne u.2.1 (unitInterval.coe_ne_zero.mpr hu).symm)).mpr h

-- The clock itself can jump at zero height. The whole motion is nevertheless continuous:
-- the entire time interval sends a zero-height point to the same point.
private def scaled (d : NDRPair A) : C((I × I) × X, X) where
  toFun z := d.deform (z.1.1 * clock (d.height z.2) z.1.2, z.2)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr; intro z
    by_cases hz : d.height z.2 = 0
    · have fix (s : I) := d.fixed s z.2 ((d.zero_iff _).mp hz)
      apply continuousAt_def.mpr; intro O hO
      obtain ⟨U, hUO, hU, hmem⟩ := mem_nhds_iff.mp hO
      have hx : z.2 ∈ U := by simpa only [fix] using hmem
      obtain ⟨T, V, _, hV, hT, hxV, hTV⟩ := generalized_tube_lemma (isCompact_univ (X := I))
        (isCompact_singleton (x := z.2)) (hU.preimage d.deform.continuous) (fun a ha ↦ by
          obtain ⟨t, x⟩ := a; obtain rfl : x = z.2 := ha.2
          change d.deform (t, z.2) ∈ U; rwa [fix])
      filter_upwards [continuous_snd.continuousAt (hV.mem_nhds (hxV rfl))] with z' hz'
      exact hUO (hTV ⟨hT (mem_univ _), hz'⟩)
    · apply d.deform.continuous.continuousAt.comp (x := z)
      apply ContinuousAt.prodMk _ continuous_snd.continuousAt
      apply tendsto_subtype_rng.mpr
      apply (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).continuousAt.mul
      apply continuous_subtype_val.continuousAt.comp
      apply continuous_projIcc.continuousAt.comp
      exact (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).continuousAt.div
        (continuous_subtype_val.comp (d.height.continuous.comp continuous_snd)).continuousAt
        (unitInterval.coe_ne_zero.mpr hz)

/-- **Product of neighborhood deformation retract pairs.** Given NDR data for $(X,A)$ and
$(Y,B)$, their product gives NDR data for $(X\times Y,(A\times Y)\cup(X\times B))$.
Its control function is the minimum of the two controls. A coordinate with the smaller
positive height runs for the full time, while the other runs for a proportion of that time.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), author's revised
online edition, Chapter 6, §4, product-pair lemma on p. 45, for compactly generated spaces.
Here the result is proved for ordinary product topologies. -/
def prod (d : NDRPair A) (e : NDRPair B) : NDRPair (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B) where
  height := ⟨fun z ↦ min (d.height z.1) (e.height z.2),
    (d.height.continuous.comp continuous_fst).min (e.height.continuous.comp continuous_snd)⟩
  zero_iff := by
    intro x
    change min (d.height x.1) (e.height x.2) = 0 ↔ x.1 ∈ A ∨ x.2 ∈ B
    rcases le_total (d.height x.1) (e.height x.2) with h | h
    · rw [min_eq_left h]; exact ⟨fun f ↦ Or.inl ((d.zero_iff _).mp f), fun f ↦ f.elim
        ((d.zero_iff _).mpr) (fun m ↦ le_antisymm (h.trans_eq ((e.zero_iff _).mpr m)) bot_le)⟩
    · rw [min_eq_right h]; exact ⟨fun f ↦ Or.inr ((e.zero_iff _).mp f), fun f ↦ f.elim
        (fun m ↦ le_antisymm (h.trans_eq ((d.zero_iff _).mpr m)) bot_le) ((e.zero_iff _).mpr)⟩
  deform := ((scaled d).comp ((ContinuousMap.fst.prodMk ((e.height.comp .snd).comp .snd)).prodMk
    (ContinuousMap.fst.comp .snd))).prodMk ((scaled e).comp
      ((ContinuousMap.fst.prodMk ((d.height.comp .fst).comp .snd)).prodMk
        (ContinuousMap.snd.comp .snd)))
  start := fun x ↦ Prod.ext (by simp [scaled, d.start]) (by simp [scaled, e.start])
  fixed := by
    rintro t ⟨x, y⟩ (h | h)
    · exact Prod.ext (d.fixed _ _ h) (by simp [scaled, (d.zero_iff _).mpr h, clock_zero, e.start])
    · exact Prod.ext (by simp [scaled, (e.zero_iff _).mpr h, clock_zero, d.start]) (e.fixed _ _ h)
  finish := by
    rintro ⟨x, y⟩ h
    change min (d.height x) (e.height y) < 1 at h
    rcases le_total (d.height x) (e.height y) with he | he
    · left; by_cases hx : d.height x = 0
      · change d.deform (_, x) ∈ A; rwa [d.fixed _ _ ((d.zero_iff _).mp hx), ← d.zero_iff]
      · change d.deform (1 * clock (d.height x) (e.height y), x) ∈ A
        rw [one_mul, clock_full hx he]; exact d.finish _ (min_eq_left he ▸ h)
    · right; by_cases hy : e.height y = 0
      · change e.deform (_, y) ∈ B; rwa [e.fixed _ _ ((e.zero_iff _).mp hy), ← e.zero_iff]
      · change e.deform (1 * clock (e.height y) (d.height x), y) ∈ B
        rw [one_mul, clock_full hy he]; exact e.finish _ (min_eq_right he ▸ h)

theorem prod_height (d : NDRPair A) (e : NDRPair B) (x : X) (y : Y) :
    (d.prod e).height (x, y) = min (d.height x) (e.height y) := by rfl

theorem prod_deform (d : NDRPair A) (e : NDRPair B) (t : I) (x : X) (y : Y) :
    (d.prod e).deform (t, x, y) =
      (d.deform (t * projIcc 0 1 zero_le_one ((e.height y : ℝ) / d.height x), x),
       e.deform (t * projIcc 0 1 zero_le_one ((d.height x : ℝ) / e.height y), y)) := by rfl

theorem isDR_prod (d : NDRPair A) (e : NDRPair B) (h : d.IsDR ∨ e.IsDR) : (d.prod e).IsDR :=
  fun (x, y) ↦ h.elim (fun i ↦ (min_le_left ..).trans_lt (i x))
    (fun i ↦ (min_le_right ..).trans_lt (i y))

-- The height t/2 makes the entire interval move to zero, including its far endpoint.
private def intervalZero : NDRPair ({0} : Set I) where
  height := ⟨fun t ↦ ⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩, by fun_prop⟩
  zero_iff t := by
    change (⟨_, _⟩ : I) = 0 ↔ t = 0; rw [Subtype.ext_iff, Subtype.ext_iff]; simp
  deform := ⟨fun z ↦ unitInterval.symm z.1 * z.2,
    (((continuous_subtype_val.comp unitInterval.continuous_symm).comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  start t := by change unitInterval.symm 0 * t = t; simp
  fixed t x h := by change x = 0 at h; subst x; exact mul_zero _
  finish x hx := by change unitInterval.symm 1 * x = 0; simp

private theorem intervalZero_isDR : intervalZero.IsDR := fun t ↦ by
  change (t : ℝ) / 2 < 1; linarith [t.2.2]

local notation "wall(" A ")" =>
  (Set.union (Set.preimage Prod.fst ({0} : Set I)) (Set.preimage Prod.snd A))

-- The product motion gives an ambient strong deformation, not just an endpoint retraction.
theorem exists_cylinder_dr (d : NDRPair A) : ∃ e : NDRPair wall(A), e.IsDR :=
  ⟨intervalZero.prod d, isDR_prod _ _ (Or.inl intervalZero_isDR)⟩

-- Recover the height from the largest delay of the time projection of a cylinder retraction.
private def delay (r : C(I × X, I × X)) (x : X) (t : I) : I :=
  projIcc 0 1 zero_le_one ((t : ℝ) - (r (t, x)).1)
private def delayHeight (r : C(I × X, I × X)) : C(X, I) :=
  ⟨fun x ↦ sSup (delay r x '' univ), isCompact_univ.continuous_sSup (f := delay r)
    ((show Continuous (projIcc 0 1 (zero_le_one : (0 : ℝ) ≤ 1)) from continuous_projIcc).comp
    ((continuous_subtype_val.comp continuous_snd).sub (continuous_subtype_val.comp
      (continuous_fst.comp (r.continuous.comp (continuous_snd.prodMk continuous_fst))))))⟩
private theorem delay_le (r : C(I × X, I × X)) (x : X) (t : I) :
    delay r x t ≤ delayHeight r x := by
  exact le_sSup (mem_image_of_mem (delay r x) (mem_univ t))

/-- **Cylinder retraction criterion for neighborhood deformation retract pairs.** For a
closed subspace $A$ of $X$, NDR data exist exactly when the bottom and side of the cylinder
are a retract of the entire cylinder. The retraction must fix both the bottom and the side
pointwise.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), author's revised
online edition, Chapter 6, §4, theorem (i) and (iii) on pp. 45–46, for compactly generated
spaces. This is the ordinary cylinder and subspace topology. -/
theorem nonempty_iff_cylinder_retract (hA : IsClosed A) : Nonempty (NDRPair A) ↔
    ∃ r : C(I × X, wall(A)), Function.LeftInverse r Subtype.val := by
  constructor
  · rintro ⟨d⟩; obtain ⟨e, he⟩ := d.exists_cylinder_dr
    exact e.exists_retraction he
  · rintro ⟨r, hr⟩
    let R := (subtypeVal wall(A)).comp r
    have fix (z : I × X) (hz : z ∈ wall(A)) : R z = z := congrArg Subtype.val (hr ⟨z, hz⟩)
    have bottom (x : X) : R (0, x) = (0, x) := fix _ (Or.inl rfl)
    have side (t : I) (x : X) (hx : x ∈ A) : R (t, x) = (t, x) := fix _ (Or.inr hx)
    have split (t : I) (x : X) : (R (t, x)).1 = 0 ∨ (R (t, x)).2 ∈ A := (r (t, x)).2
    refine ⟨⟨delayHeight R, ?_, ContinuousMap.snd.comp R, fun x ↦ congrArg Prod.snd (bottom x),
      fun t x hx ↦ congrArg Prod.snd (side t x hx), ?_⟩⟩
    · intro x; constructor
      · intro h
        have small (t : I) (ht : 0 < t) : (R (t, x)).2 ∈ A := by
          refine (split t x).resolve_left (fun e ↦ ?_)
          have eq : delay R x t = t := by simp [delay, e, projIcc_val]
          exact (not_le_of_gt ht) (eq ▸ h ▸ delay_le R x t)
        have hc : IsClosed ((fun t : I ↦ (R (t, x)).2) ⁻¹' A) :=
          hA.preimage (continuous_snd.comp
            (R.continuous.comp (continuous_id.prodMk continuous_const)))
        have inc : Ioi (0 : I) ⊆ (fun t : I ↦ (R (t, x)).2) ⁻¹' A := fun t ht ↦ small t ht
        have h₀ : (0 : I) ∈ closure (Ioi (0 : I)) := by
          rw [closure_Ioi' ⟨1, zero_lt_one⟩]; exact le_rfl
        have mem := closure_minimal inc hc h₀
        change (R (0, x)).2 ∈ A at mem; simpa [bottom] using mem
      · intro hx; apply le_antisymm _ bot_le
        apply sSup_le; rintro _ ⟨t, _, rfl⟩; simp [delay, side t x hx]; rfl
    · intro x h; refine (split 1 x).resolve_left ?_; intro e
      have eq : delay R x 1 = 1 := by simp [delay, e]
      exact (not_le_of_gt h) (eq ▸ delay_le R x 1)

/-- **Cylinder deformation criterion for neighborhood deformation retract pairs.** For closed
$A\subseteq X$, NDR data exist exactly when the cylinder has DR data for its bottom and
side. In particular the whole cylinder deforms into that union while fixing it pointwise
at each time, rather than merely admitting a retraction onto the union.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), author's revised
online edition, Chapter 6, §4, theorem (i) and (ii) on p. 45, for compactly generated
spaces. The product here has the ordinary topology. -/
theorem nonempty_iff_cylinder_dr (hA : IsClosed A) :
    Nonempty (NDRPair A) ↔ ∃ e : NDRPair wall(A), e.IsDR :=
  ⟨fun ⟨d⟩ ↦ d.exists_cylinder_dr, fun ⟨e, he⟩ ↦
    (nonempty_iff_cylinder_retract hA).mpr (e.exists_retraction he)⟩

end NDRPair
end Set
