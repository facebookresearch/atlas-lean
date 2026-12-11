/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Instances.ZMultiples
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.UnitInterval

/-!
# Mapping tori as bundles over the circle

We glue $(1,x)$ to $(0,h(x))$. Thus increasing the time coordinate by one applies $h$
to the fiber coordinate. The real-strip presentation admits convenient open charts; its
restriction to the closed unit strip is still a quotient map.

## References

* A. Hatcher, *Algebraic Topology*, author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Example 2.48,
  p. 151, and Example 4.43, p. 377. Page numbers here are those of that edition.
-/

public noncomputable section
open Set Topology Function Filter Bundle
open scoped unitInterval
namespace Topology
variable {F : Type*} [TopologicalSpace F]

/-- **Integer shifts of the unwrapped mapping torus.** An integer $n$ subtracts $n$ from
the real coordinate and applies $h^n$ to the fiber. Its orbits identify successive turns.

Source: This integer action is derived here from the end identification in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 2.48, p. 151, with time reversed. -/
@[expose, instance_reducible] def MappingTorus.shift (h : F ≃ₜ F) : AddAction ℤ (ℝ × F) where
  vadd n z := (z.1 - n, (h ^ n) z.2)
  zero_vadd z := by change (z.1 - ((0 : ℤ) : ℝ), (h ^ (0 : ℤ)) z.2) = z; simp
  add_vadd n m z := by
    change (z.1 - ((n + m : ℤ) : ℝ), (h ^ (n + m)) z.2) = (z.1 - m - n, (h ^ n) ((h ^ m) z.2))
    apply Prod.ext
    · change z.1 - ((n + m : ℤ) : ℝ) = z.1 - m - n; push_cast; ring
    · exact congrArg (fun g : F ≃ₜ F ↦ g z.2) (zpow_add h n m)

/-- **Mapping torus of a homeomorphism.** In the mapping torus of $h:F\to F$, one positive
turn sends the point with fiber coordinate $x$ to the one with coordinate $h(x)$. In the
real-strip presentation $(t+n,x)$ and $(t,h^n(x))$ represent the same point for every
integer $n$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 2.48, p. 151, for the end-glued strip. We reverse the time
coordinate from that description and give the real-strip presentation here. -/
abbrev MappingTorus (h : F ≃ₜ F) :=
  letI := MappingTorus.shift h
  Quotient (AddAction.orbitRel ℤ (ℝ × F))

namespace MappingTorus
variable (h : F ≃ₜ F)

/-- **Projection from the real strip to a mapping torus.** The quotient map sends a pair in
$\mathbb R\times F$ to its integer orbit. At fixed real time it gives one point of the fiber
for each $x\in F$.

Source: The real-strip map is derived here from the end-glued strip in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 2.48, p. 151. -/
@[expose] def wrap : C(ℝ × F, MappingTorus h) := by
  letI := shift h
  exact ⟨Quotient.mk (AddAction.orbitRel ℤ (ℝ × F)), continuous_quotient_mk'⟩

/-- **Equality of real-strip representatives in the mapping torus.** The pairs $(t,x)$ and
$(s,y)$ represent the same point if and only if $s=t+n$ and $x=h^n(y)$ for some integer $n$.

Source: The integer-coordinate criterion is derived here from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 2.48, p. 151, for gluing the ends of a unit strip. -/
theorem wrap_eq_iff (t s : ℝ) (x y : F) : wrap h (t, x) = wrap h (s, y) ↔
    ∃ n : ℤ, s = t + n ∧ x = (h ^ n) y := by
  let := shift h
  change Quotient.mk (AddAction.orbitRel ℤ (ℝ × F)) (t, x) = ⟦(s, y)⟧ ↔ _
  rw [Quotient.eq, AddAction.orbitRel_apply, AddAction.mem_orbit_iff]; constructor
  · rintro ⟨n, e⟩; refine ⟨n, ?_, (congrArg Prod.snd e).symm⟩
    have et : s - n = t := congrArg Prod.fst e; linarith
  · rintro ⟨n, ht, hx⟩; exact ⟨n, Prod.ext (show s - n = t by linarith) hx.symm⟩

theorem wrap_add_int (t : ℝ) (n : ℤ) (x : F) : wrap h (t + n, x) = wrap h (t, (h ^ n) x) :=
  ((wrap_eq_iff h ..).mpr ⟨n, rfl, rfl⟩).symm

/-- **The real-strip projection onto the mapping torus is an open quotient map.** It
is continuous and onto, and the image of every open subset of the entire real strip is
open in the torus. This assertion concerns the real strip, not the closed fundamental strip.

Source: This property of the orbit presentation is derived here for the end identification
in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 2.48, p. 151. -/
theorem isOpenQuotientMap_wrap : IsOpenQuotientMap (wrap h) := by
  let := shift h
  have : ContinuousConstVAdd ℤ (ℝ × F) := ⟨fun n ↦ (continuous_fst.sub continuous_const).prodMk
    ((h ^ n).continuous.comp continuous_snd)⟩
  exact AddAction.isOpenQuotientMap_quotientMk

private instance instOnePos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
private theorem period (t : ℝ) (n : ℤ) : ((t + n : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
  rw [AddCircle.coe_add, add_eq_left, AddCircle.coe_eq_zero_iff]
  exact ⟨n, by simp⟩

/-- **Projection of a mapping torus to the circle.** The circle coordinate of a point
represented by $(t,x)$ is the class of $t$ modulo one. It does not depend on the choice of
representative, including at an identified end of the unit strip.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.43, p. 377, for the projection in the interval-reflection
case. The projection for arbitrary homeomorphisms is given here. -/
def proj : C(MappingTorus h, UnitAddCircle) := by
  letI := shift h
  let g : MappingTorus h → UnitAddCircle := Quotient.lift (fun z : ℝ × F ↦ (z.1 : UnitAddCircle))
    (by intro p q hq
        obtain ⟨n, ht, _⟩ := (wrap_eq_iff h ..).mp (Quotient.sound hq)
        rw [ht, period])
  exact ⟨g, (isOpenQuotientMap_wrap h).isQuotientMap.continuous_iff.mpr
    ((AddCircle.continuous_mk' _).comp continuous_fst)⟩

@[simp] theorem proj_wrap (t : ℝ) (x : F) : proj h (wrap h (t, x)) = (t : AddCircle (1 : ℝ)) := by
  rfl

-- The half-open representative at a cut and its integer translation from any real lift.
private def rep (a : ℝ) (b : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 a b).val
private theorem rep_coe (a : ℝ) (b : UnitAddCircle) : (rep a b : UnitAddCircle) = b :=
  AddCircle.coe_equivIco
private theorem diff_int {s t : ℝ} (hs : (s : UnitAddCircle) = (t : UnitAddCircle)) :
    ∃ n : ℤ, t = s + n := by
  have eq : ((t - s : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, hs, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp eq
  refine ⟨n, ?_⟩; have hn' : (n : ℝ) = t - s := by simpa using hn
  linarith

private def frame (a : ℝ) (p : UnitAddCircle × F) : MappingTorus h := wrap h (rep a p.1, p.2)
private theorem frame_bij (a : ℝ) : Bijective (frame h a) := by
  constructor
  · rintro ⟨b, x⟩ ⟨c, y⟩ he; change wrap h (rep a b, x) = wrap h (rep a c, y) at he
    have bc : b = c := (rep_coe a b).symm.trans ((congrArg (proj h) he).trans (rep_coe a c))
    subst c; obtain ⟨n, ht, hx⟩ := (wrap_eq_iff h ..).mp he
    have hn : n = 0 := by exact_mod_cast (show (n : ℝ) = 0 by linarith)
    subst n; exact Prod.ext rfl (by simpa using hx)
  · intro z; obtain ⟨⟨t, x⟩, rfl⟩ := (isOpenQuotientMap_wrap h).surjective z
    obtain ⟨n, hn⟩ := diff_int (rep_coe a (t : UnitAddCircle))
    exact ⟨((t : UnitAddCircle), (h ^ n) x), (wrap_eq_iff h ..).mpr ⟨n, hn, rfl⟩⟩

private def frameEquiv (a : ℝ) := Equiv.ofBijective (frame h a) (frame_bij h a)

private theorem proj_frame (a : ℝ) (p : UnitAddCircle × F) : proj h (frame h a p) = p.1 :=
  (proj_wrap ..).trans (rep_coe ..)

private def base (a : ℝ) : Set UnitAddCircle := {(a : UnitAddCircle)}ᶜ
private def window (a : ℝ) : OpenPartialHomeomorph (UnitAddCircle × F) (ℝ × F) :=
  (AddCircle.openPartialHomeomorphCoe 1 a).symm.prod (OpenPartialHomeomorph.refl F)

private def partialFrame (a : ℝ) : PartialEquiv (UnitAddCircle × F) (MappingTorus h) :=
  (frameEquiv h a).toPartialEquivOfImageEq (base a ×ˢ univ) (proj h ⁻¹' base a) (by
    ext z; obtain ⟨p, rfl⟩ := (frameEquiv h a).surjective z
    rw [Set.mem_image_equiv, Equiv.symm_apply_apply]
    change (p.1 ∈ base a ∧ p.2 ∈ univ) ↔ proj h (frame h a p) ∈ base a
    rw [proj_frame]; simp)

private def openFrame (a : ℝ) : OpenPartialHomeomorph (UnitAddCircle × F) (MappingTorus h) := by
  apply OpenPartialHomeomorph.ofContinuousOpenRestrict (partialFrame h a)
  · exact (wrap h).continuous.comp_continuousOn (window (F := F) a).continuousOn
  · intro U hU
    let D := (partialFrame h a).source
    have od : IsOpen D := (window (F := F) a).open_source
    have ou := od.isOpenMap_subtype_val U hU
    have oq := (window (F := F) a).isOpen_image_of_subset_source ou
      (show Subtype.val '' U ⊆ D from fun _ ⟨x, _, e⟩ ↦ e ▸ x.2)
    convert (isOpenQuotientMap_wrap h).isOpenMap _ oq using 1
    ext z; simp only [image_image]; rfl
  · exact (window (F := F) a).open_source

/-- **Bundle charts for the mapping torus over the circle.** Cut the unit circle at the
class of $a$. Each remaining class has a unique representative $r$ in $(a,a+1)$. The chart
sends the class of $(r,x)$ to the pair consisting of the base point and $x$. The statement also
allows the empty fiber.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.43, p. 377, for the interval-reflection bundle. The
charts for arbitrary fiber homeomorphisms are derived here. -/
def chart (a : ℝ) : Trivialization F (proj h) where
  toOpenPartialHomeomorph := (openFrame h a).symm
  baseSet := base a
  open_baseSet := isOpen_compl_singleton
  source_eq := rfl
  target_eq := rfl
  proj_toFun z _ := by
    change ((frameEquiv h a).symm z).1 = proj h z
    rw [← proj_frame h a ((frameEquiv h a).symm z)]
    exact congrArg (proj h) ((frameEquiv h a).apply_symm_apply z)

theorem chart_baseSet (a : ℝ) : (chart h a).baseSet = {(a : AddCircle (1 : ℝ))}ᶜ := by rfl

theorem chart_wrap (a t : ℝ) (ht : t ∈ Ioo a (a + 1)) (x : F) :
    chart h a (wrap h (t, x)) = ((t : AddCircle (1 : ℝ)), x) := by
  change (frameEquiv h a).symm (wrap h (t, x)) = _
  apply (frameEquiv h a).injective; rw [Equiv.apply_symm_apply]
  change wrap h (t, x) = wrap h (rep a (t : UnitAddCircle), x)
  rw [rep, AddCircle.equivIco_coe_eq (Ioo_subset_Ico_self ht)]

/-- **The mapping torus of a homeomorphism is a fiber bundle over the circle.** Over every
point the projection admits a local product chart with the original space as its fiber.
No compactness, separation or connectedness hypothesis is imposed on the fiber.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.43, p. 377, for the Möbius band as an interval bundle.
The general statement for a homeomorphism is derived here. -/
theorem exists_chart (b : AddCircle (1 : ℝ)) : ∃ e : Trivialization F (proj h), b ∈ e.baseSet := by
  let t := rep 0 b
  refine ⟨chart h (t - 1 / 2), ?_⟩; rw [chart_baseSet]; intro bad
  have e : (t : UnitAddCircle) = ((t - 1 / 2 : ℝ) : UnitAddCircle) := (rep_coe 0 b).trans bad
  obtain ⟨n, hn⟩ := diff_int e
  have lt0 : n < 0 := by exact_mod_cast (show (n : ℝ) < 0 by linarith)
  have gt : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
  omega

/-- **A change of lift gives the chart transition in a mapping torus.** Suppose $t$ lies
in the real window $(a,a+1)$ of a circle chart. Reading the representative $(t+n,x)$ in
that chart gives the fiber coordinate $h^n(x)$ for any integer $n$.

Source: This formula is derived here from the endpoint relation of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 2.48, p. 151, with the stated time convention. -/
theorem chart_wrap_add_int (a t : ℝ) (ht : t ∈ Ioo a (a + 1)) (n : ℤ) (x : F) :
    chart h a (wrap h (t + n, x)) = ((t : UnitAddCircle), (h ^ n) x) := by
  rw [wrap_add_int, chart_wrap h a t ht]

/-- **Closed-strip presentation of the mapping torus.** The strip is $[0,1]\times F$;
its endpoint representatives satisfy $(1,x)\sim(0,h(x))$. Restriction of the real-strip
map gives the usual presentation without removing either boundary face.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 2.48, p. 151, with the interval coordinate reversed. -/
@[expose] def strip : C(I × F, MappingTorus h) :=
  (wrap h).comp ⟨fun z ↦ (z.1.val, z.2),
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd⟩

theorem strip_one (x : F) : strip h (1, x) = strip h (0, h x) := by
  simpa [strip] using wrap_add_int h 0 1 x

/-- **Equality of points of the closed strip in the mapping torus.** Two representatives
are equal in the quotient precisely when they are identical or are opposite endpoint
representatives paired by the gluing homeomorphism. No two distinct points in one fiber
at a fixed time in the strip are identified.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 2.48, p. 151, for the endpoint identification; the
representative criterion with reversed time is written here. -/
theorem strip_eq_iff (s t : I) (x y : F) : strip h (s, x) = strip h (t, y) ↔
    (s = t ∧ x = y) ∨ (s = 1 ∧ t = 0 ∧ h x = y) ∨ (s = 0 ∧ t = 1 ∧ x = h y) := by
  constructor
  · intro e; obtain ⟨n, ht, hx⟩ := (wrap_eq_iff h ..).mp e
    have upper : n ≤ 1 := by exact_mod_cast (show (n : ℝ) ≤ 1 by linarith [s.2.1, t.2.2])
    have lower : -1 ≤ n := by exact_mod_cast (show (-1 : ℝ) ≤ n by linarith [s.2.2, t.2.1])
    change (t : ℝ) = (s : ℝ) + n at ht
    change x = (h ^ n) y at hx
    rcases (show n = -1 ∨ n = 0 ∨ n = 1 by omega) with rfl | rfl | rfl
    · norm_num at ht hx; right; left
      exact ⟨Subtype.ext (by change (s : ℝ) = 1; linarith [s.2.2, t.2.1]),
        Subtype.ext (by change (t : ℝ) = 0; linarith [s.2.2, t.2.1]), by rw [hx]; simp⟩
    · norm_num at ht hx; exact Or.inl ⟨Subtype.ext ht.symm, hx⟩
    · norm_num at ht hx; right; right
      exact ⟨Subtype.ext (by change (s : ℝ) = 0; linarith [s.2.1, t.2.2]),
        Subtype.ext (by change (t : ℝ) = 1; linarith [s.2.1, t.2.2]), hx⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    exacts [rfl, strip_one h _, (strip_one h _).symm]

private def localOn (n : ℤ) (p : ℝ × F) : I × F :=
  (Set.projIcc 0 1 zero_le_one (p.1 - n), (h ^ n) p.2)
private theorem localOn_cont (n : ℤ) : Continuous (localOn h n) :=
  (continuous_projIcc.comp (continuous_fst.sub continuous_const)).prodMk
    ((h ^ n).continuous.comp continuous_snd)
private theorem localOn_eq (n : ℤ) (p : ℝ × F) (hp : p.1 ∈ Icc (n : ℝ) (n + 1)) :
    strip h (localOn h n p) = wrap h p := by
  have ht : p.1 - n ∈ I := ⟨sub_nonneg.mpr hp.1, by linarith [hp.2]⟩
  change wrap h ((Set.projIcc 0 1 zero_le_one (p.1 - n) : ℝ), (h ^ n) p.2) = wrap h p
  rw [Set.projIcc_of_mem (hx := ht)]
  exact (wrap_eq_iff h ..).mpr ⟨n, by simp, rfl⟩

/-- **The topology of a mapping torus is the quotient topology of the closed strip.**
A set in the mapping torus is closed exactly when its inverse image in $[0,1]\times F$ is
closed. Thus the real-line orbit presentation has precisely the topology obtained by gluing
the ends of one compact time interval, with no local compactness requirement on the fiber.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 2.48, p. 151, for the strip quotient. The identification
with the real-strip topology is derived here. -/
theorem isQuotientMap_strip : IsQuotientMap (strip h) := by
  let K (n : ℤ) : Set (ℝ × F) := Prod.fst ⁻¹' Icc (n : ℝ) (n + 1)
  have cov (p : ℝ × F) : p ∈ K ⌊p.1⌋ := ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have lf : LocallyFinite K := by
    apply LocallyFinite.preimage_continuous _ continuous_fst
    apply locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
    apply tendsto_atBot.mpr; intro r
    exact ((tendsto_intCast_atBot_iff.mpr tendsto_id).eventually_le_atBot (r - 1)).mono
      (fun n hn ↦ by change (n : ℝ) ≤ r - 1 at hn; linarith)
  apply isQuotientMap_iff_isClosed.mpr
  refine ⟨?_, fun V ↦ ⟨fun hc ↦ hc.preimage (strip h).continuous, fun hv ↦ ?_⟩⟩
  · intro z; obtain ⟨p, rfl⟩ := (isOpenQuotientMap_wrap h).surjective z
    exact ⟨localOn h ⌊p.1⌋ p, localOn_eq h _ p (cov p)⟩
  · apply (isOpenQuotientMap_wrap h).isQuotientMap.isClosed_preimage.mp
    let S (n : ℤ) := K n ∩ localOn h n ⁻¹' (strip h ⁻¹' V)
    have eq : wrap h ⁻¹' V = ⋃ n, S n := by
      ext p; constructor
      · intro hp; refine mem_iUnion.mpr ⟨⌊p.1⌋, cov p, ?_⟩
        change strip h (localOn h _ p) ∈ V; rwa [localOn_eq h _ p (cov p)]
      · intro hp; obtain ⟨n, hn, hs⟩ := mem_iUnion.mp hp
        change strip h (localOn h n p) ∈ V at hs; rwa [localOn_eq h n p hn] at hs
    rw [eq]; exact (lf.subset fun _ ↦ inter_subset_left).isClosed_iUnion fun n ↦
      (isClosed_Icc.preimage continuous_fst).inter (hv.preimage (localOn_cont h n))

private theorem wrap_injective (t : ℝ) : Injective (fun x ↦ wrap h (t, x)) := by
  intro x y e; obtain ⟨n, hn, hx⟩ := (wrap_eq_iff h ..).mp e
  obtain rfl : n = 0 := by exact_mod_cast (show (n : ℝ) = 0 by linarith)
  simpa using hx

/-- **Return map around a circle with discrete mapping-torus fiber.** For a discrete
fiber, the mapping-torus projection is a covering. Lifting the standard based circle loop of winding
$n$ from $(0,x)$ ends at the class of $(0,h^n(x))$, also for negative $n$.

Source: This return formula is derived here from the identification of the ends in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, Example 2.48, p. 151, using increasing time and the stated convention. -/
theorem monodromy_turns [DiscreteTopology F] (n : ℤ) (x : F) :
    let cov := IsFiberBundle.isCoveringMap (exists_chart h)
    let z : proj h ⁻¹' {((0 : ℝ) : UnitAddCircle)} := ⟨wrap h (0, x), proj_wrap ..⟩
    (cov.monodromy (.mk (AddCircle.zsmulLoop 1 0 n)) z).val = wrap h (0, (h ^ n) x) := by
  let cov := IsFiberBundle.isCoveringMap (exists_chart h)
  let z : proj h ⁻¹' {((0 : ℝ) : UnitAddCircle)} := ⟨wrap h (0, x), proj_wrap ..⟩
  let g : C(I, MappingTorus h) := (wrap h).comp
    ⟨fun t ↦ ((n : ℝ) * t.val, x),
      (continuous_const.mul continuous_subtype_val).prodMk continuous_const⟩
  have l : proj h ∘ g = AddCircle.zsmulLoop 1 0 n := by
    funext t; change proj h (wrap h (_, x)) = _
    rw [proj_wrap, AddCircle.zsmulLoop_apply]; simp
  have e : g 0 = z.val := by change wrap h ((n : ℝ) * 0, x) = _; rw [mul_zero]
  change (cov.monodromy (.mk (AddCircle.zsmulLoop 1 0 n)) z).val = _
  rw [cov.monodromy_eq_apply_one l e]; change wrap h ((n : ℝ) * 1, x) = _
  simpa using wrap_add_int h 0 n x

/-- **Monodromy of a discrete mapping torus at every loop class.** Let $g$ be any element
of the fundamental group of the unit circle at zero, of winding number $w$. On the fiber
at zero, its monodromy sends the label $x$ to $h^w(x)$.

Source: Derived here for the mapping-torus identification in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 2.48, p. 151, using increasing time. -/
theorem monodromy_winding [DiscreteTopology F]
    (g : FundamentalGroup UnitAddCircle ((0 : ℝ) : UnitAddCircle)) (x : F) :
    let cov := IsFiberBundle.isCoveringMap (exists_chart h)
    let z : proj h ⁻¹' {((0 : ℝ) : UnitAddCircle)} := ⟨wrap h (0, x), proj_wrap ..⟩
    (cov.monodromy g.asHom z).val = wrap h (0, (h ^ AddCircle.windingNumber g) x) := by
  let n := AddCircle.windingNumber g
  have hg : g = FundamentalGroup.fromPath (.mk (AddCircle.zsmulLoop 1 0 n)) := by
    apply (AddCircle.windingNumberIso _).injective
    exact (AddCircle.windingNumber_zsmulLoop 0 n).symm
  change _ = wrap h (0, (h ^ n) x)
  conv_lhs => rw [hg]
  exact monodromy_turns h n x

/-- **The Möbius interval bundle has no global product chart.** Reflect the unit interval
by $x\mapsto1-x$ when its time coordinate goes once around the circle. The resulting
projection has an interval-bundle chart near every base point, but none on the entire
circle. This is nontriviality as a bundle over the specified base.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.43, p. 377, for the nontrivial Möbius interval bundle.
We use the affinely rescaled fiber $[0,1]$ instead of $[-1,1]$. -/
theorem mobius_local_not_global :
    let f := unitInterval.symmHomeomorph
    (∀ b, ∃ e : Trivialization I (proj f), b ∈ e.baseSet) ∧
    ¬ ∃ e : Trivialization I (proj f), e.baseSet = univ := by
  let f := unitInterval.symmHomeomorph
  refine ⟨exists_chart f, ?_⟩; rintro ⟨e, he⟩
  have allSrc (z : MappingTorus f) : z ∈ e.source := e.mem_source.mpr (he ▸ mem_univ _)
  have ce : Continuous e := continuous_iff_continuousAt.mpr fun z ↦
    e.toOpenPartialHomeomorph.continuousAt (allSrc z)
  let g (x : I) (t : I) := (e (strip f (t, x))).2
  have cg (x : I) : Continuous (g x) := (ce.comp ((strip f).continuous.comp
    (continuous_id.prodMk continuous_const))).snd
  have end0 : g 0 1 = g 1 0 := by simp [g, strip_one, f]
  have end1 : g 1 1 = g 0 0 := by simp [g, strip_one, f]
  have meet : ∃ t, g 0 t = g 1 t := by
    rcases le_total (g 0 0) (g 1 0) with h | h
    · exact intermediate_value_univ₂ (cg 0) (cg 1) h (by rw [end0, end1]; exact h)
    · exact intermediate_value_univ₂ (cg 0) (cg 1) (a := 1) (by rw [end0, end1]; exact h) h
  obtain ⟨t, ht⟩ := meet
  have eq : e (strip f (t, 0)) = e (strip f (t, 1)) := by
    apply Prod.ext _ ht
    rw [e.coe_fst (allSrc _), e.coe_fst (allSrc _)]
    exact (proj_wrap f t 0).trans (proj_wrap f t 1).symm
  exact zero_ne_one ((wrap_injective f t.val) (e.injOn (allSrc _) (allSrc _) eq))

end MappingTorus
end Topology
