/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.CirclePhase
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import MathlibExt.Topology.Covering.LiftingCriterion

/-!
# Winding detects homotopies of circle maps

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §1.1, Theorem 1.7, pp. 29–31, and §1.3, Proposition 1.33,
  pp. 61–62, and Exercise 9, p. 79. Page numbers here are printed pages.
-/

public noncomputable section

open Function Set Topology ContinuousMap CategoryTheory
open scoped unitInterval

namespace AddCircle.Phase

variable {X : Type*} [TopologicalSpace X] {p : ℝ} [Fact (0 < p)]

/-- **The winding homomorphism of a circle-valued map.**
For a based source space and a continuous circle-valued map $f$, take each loop class to
the integer winding of its image, using the circle of positive period $p$. The target
basepoint is the actual value of $f$ at the source basepoint.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Theorem 1.7, pp. 29–31, for lifting loops to compute the
circle's fundamental group. Composition with the induced map and the general positive
period are used here. -/
abbrev winding (f : C(X, AddCircle p)) (x : X) : FundamentalGroup X x →* Multiplicative ℤ :=
  (AddCircle.windingNumberIso (f x)).toMonoidHom.comp (FundamentalGroup.map f x)

private lemma value_of_lift (f : C(X, AddCircle p)) {x : X} (c : Path x x) (u : C(I, ℝ))
    (hu : ((↑) : ℝ → AddCircle p) ∘ u = fun t => f (c t)) :
    (((winding f x (.of (.mk c))).toAdd : ℤ) : ℝ) = (u 1 - u 0) / p := by
  change (AddCircle.windingNumber (.of (.mk (c.map f.continuous))) : ℝ) = _
  exact AddCircle.windingNumber_eq_div _ u hu

private lemma lift_on_loop (f : C(X, AddCircle p)) {x : X} (c : Path x x) :
    ∃ u : C(I, ℝ), ((↑) : ℝ → AddCircle p) ∘ u = fun t => f (c t) := by
  let a := (AddCircle.equivIco p 0 (f x) : ℝ)
  exact ((AddCircle.isCoveringMap_coe p).exists_path_lifts (f.comp c.toContinuousMap) a
    (by change f (c 0) = ((AddCircle.equivIco p 0 (f x) : ℝ) : AddCircle p)
        rw [c.source, AddCircle.coe_equivIco])).imp (fun _ h => h.1)

/-- **Winding of a pointwise difference of circle maps.**
On each loop in the source, the winding of $g-f$ is the winding of $g$ minus the winding
of $f$. The target basepoints of the three loops need not be the same.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Theorem 1.7, pp. 29–31, for winding from the endpoint of a
lift. This comparison for pointwise differences and arbitrary positive period is derived here. -/
theorem winding_sub (f g : C(X, AddCircle p)) (x : X) (γ : FundamentalGroup X x) :
    (winding (g - f) x γ).toAdd = (winding g x γ).toAdd - (winding f x γ).toAdd := by
  obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective γ.asHom
  obtain rfl : γ = .of (.mk c) := End.ext hc.symm
  obtain ⟨u, hu⟩ := lift_on_loop f c
  obtain ⟨v, hv⟩ := lift_on_loop g c
  have hs : ((↑) : ℝ → AddCircle p) ∘ (v - u : C(I, ℝ)) = fun t => (g - f) (c t) := by
    funext t; exact (AddCircle.coe_sub p _ _).trans
      (congrArg₂ (fun a b : AddCircle p => a - b) (congrFun hv t) (congrFun hu t))
  apply Int.cast_injective (α := ℝ); rw [Int.cast_sub, value_of_lift _ c (v - u) hs,
    value_of_lift _ c v hv, value_of_lift _ c u hu]
  change ((v 1 - u 1) - (v 0 - u 0)) / p = _
  simp only [sub_div]; abel

/-- **Zero winding characterizes normalized real lifts.**
Let the source be path-connected and locally path-connected. For a continuous map into a
circle of positive period and any real representative of its value at a chosen basepoint,
there is a unique continuous real lift taking that specified value exactly when all source
loops have winding zero after applying the map.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Propositions 1.33 and 1.34, pp. 61–62, for based lifting
and uniqueness, and §1.1, Theorem 1.7, pp. 29–31, for the fundamental group of the
circle. This winding formulation uses the real covering of a circle of period $p$. -/
theorem unique_lift_iff [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (f : C(X, AddCircle p)) (x : X) (a : ℝ) (ha : (a : AddCircle p) = f x) :
    (∃! L : C(X, ℝ), L x = a ∧ ((↑) : ℝ → AddCircle p) ∘ L = f) ↔ winding f x = 1 := by
  let C := AddCircle.isCoveringMap_coe p
  have tr (γ : FundamentalGroup ℝ a) : γ = 1 := Subsingleton.elim ..
  constructor
  · rintro ⟨L, ⟨h₀, hL⟩, _⟩; ext γ
    obtain ⟨β, hβ⟩ := C.range_map_le_of_lift ha h₀ hL
      (show FundamentalGroup.map f x γ ∈ _ from ⟨γ, rfl⟩)
    have eq : FundamentalGroup.map f x γ = 1 := hβ.symm.trans (by rw [tr β, map_one])
    change AddCircle.windingNumberIso (f x) (FundamentalGroup.map f x γ) = 1; rw [eq, map_one]
  · intro h; apply C.existsUnique_continuousMap_lifts_of_range_le ha
    rintro _ ⟨γ, rfl⟩; refine ⟨1, ?_⟩; rw [map_one]; symm
    apply (AddCircle.windingNumberIso (f x)).injective
    rw [map_one]; exact DFunLike.congr_fun h γ

private lemma lift_iff_winding [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (f : C(X, AddCircle p)) (x : X) :
    (∃ L : C(X, ℝ), ∀ y, (L y : AddCircle p) = f y) ↔ winding f x = 1 := by
  constructor
  · rintro ⟨L, hL⟩; apply (unique_lift_iff f x (L x) (hL x)).mp
    refine ⟨L, ⟨rfl, funext hL⟩, ?_⟩
    intro M h; ext y
    exact congrFun ((AddCircle.isCoveringMap_coe p).eq_of_comp_eq M.continuous L.continuous
      (h.2.trans (funext hL).symm) x h.1) y
  · intro h
    obtain ⟨L, ⟨_, hL⟩, _⟩ := (unique_lift_iff f x (AddCircle.equivIco p 0 (f x))
      AddCircle.coe_equivIco).mpr h
    exact ⟨L, congrFun hL⟩

/-- **Two maps to the circle are homotopic exactly when all loop windings agree.**
For a path-connected, locally path-connected source, two circle-valued maps are freely
homotopic if and only if their winding homomorphisms agree on all loops at a chosen source
basepoint. No equality of the maps' values at that point is needed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Proposition 1.33, pp. 61–62, for the lifting criterion, and
Exercise 9, p. 79, which poses the finite fundamental group question. The two-map classification
by winding, without requiring a CW source, is derived here. -/
theorem homotopic_iff_winding_eq [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (f g : C(X, AddCircle p)) (x : X) : f.Homotopic g ↔ winding f x = winding g x := by
  refine (homotopic_iff f g).trans ((lift_iff_winding (g - f) x).trans ?_)
  constructor
  · intro h; ext γ; apply Multiplicative.toAdd.injective
    have e := DFunLike.congr_fun h γ
    have hz : (winding (g - f) x γ).toAdd = 0 := congrArg Multiplicative.toAdd e
    rw [winding_sub] at hz; exact (sub_eq_zero.mp hz).symm
  · intro h; ext γ; apply Multiplicative.toAdd.injective; change _ = (0 : ℤ)
    rw [winding_sub, h, sub_self]; rfl

/-- **Free and relative homotopy agree for circle maps agreeing on a connected set.**
Let $f,g$ be maps from a path-connected, locally path-connected space to a circle of
positive period. Suppose they agree on a preconnected subset $A$, possibly empty. They
are homotopic relative to $A$ if and only if they have the same winding homomorphism.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Propositions 1.33–1.34, pp. 61–62, for the based lifting
criterion and uniqueness. The preconnected marked-set classification is derived here. -/
theorem homotopicRel_iff_winding_eq [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (f g : C(X, AddCircle p)) (x : X) {A : Set X} (hA : IsPreconnected A) (he : EqOn f g A) :
    f.HomotopicRel g A ↔ winding f x = winding g x := by
  rw [← homotopic_iff_winding_eq f g x]
  refine ⟨HomotopicRel.homotopic, fun H => ?_⟩
  obtain ⟨L, hL⟩ := (homotopic_iff f g).mp H
  apply (homotopicRel_iff_phase_constant f g A he L hL).mpr
  have := isPreconnected_iff_preconnectedSpace.mp hA
  have zero (a : A) : ((L a : ℝ) : AddCircle p) = 0 := by rw [hL, he a.property, sub_self]
  intro a ha b hb
  exact (AddCircle.isCoveringMap_coe p).const_of_comp (L.continuous.comp continuous_subtype_val)
    (fun a b => (zero a).trans (zero b).symm) ⟨a, ha⟩ ⟨b, hb⟩

/-- **The difference loop along a path between marked points.**
If two circle-valued maps agree at the two endpoints of a path, their pointwise difference,
taken along that path in the order $g-f$, is a loop based at zero. The path need not lie
in the coincidence set of the maps.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Theorem 1.7, pp. 29–31, for winding of a circle loop. The
loop comparing two maps on a path with marked endpoints is defined here. -/
def differenceLoop (f g : C(X, AddCircle p)) {x y : X} (c : Path x y)
    (hx : f x = g x) (hy : f y = g y) : Path (0 : AddCircle p) 0 where
  toFun t := g (c t) - f (c t)
  continuous_toFun := (g.continuous.comp c.continuous).sub (f.continuous.comp c.continuous)
  source' := by rw [c.source, hx, sub_self]
  target' := by rw [c.target, hy, sub_self]

omit [Fact (0 < p)] in
lemma differenceLoop_apply (f g : C(X, AddCircle p)) {x y : X} (c : Path x y)
    (hx : f x = g x) (hy : f y = g y) (t : I) :
    differenceLoop f g c hx hy t = g (c t) - f (c t) := by rfl

/-- **Relative homotopy detected by winding on paths between marked points.**
Let the source be path-connected and locally path-connected and let $f,g$ agree on a set
$A$ containing $a$. They are homotopic relative to $A$ exactly when for every $b\in A$ and
every path in the ambient space from $a$ to $b$, the loop of differences $g-f$ has winding
zero. The paths tested may leave $A$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Theorem 1.7, pp. 29–31, for reading winding from lifted
endpoints, and §1.3, Proposition 1.33, pp. 61–62, for based lifting. The relative criterion
including disconnected marked sets is derived here. -/
theorem homotopicRel_iff_paths [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (f g : C(X, AddCircle p)) (A : Set X) (he : EqOn f g A) {a : X} (ha : a ∈ A) :
    f.HomotopicRel g A ↔ ∀ b (hb : b ∈ A) (c : Path a b),
      AddCircle.windingNumber (.of (.mk (differenceLoop f g c (he ha) (he hb)))) = 0 := by
  constructor
  · intro h; obtain ⟨L, hL, hA⟩ := (homotopicRel_iff ..).mp h
    intro b hb c
    apply Int.cast_injective (α := ℝ)
    rw [AddCircle.windingNumber_eq_div (differenceLoop f g c (he ha) (he hb))
      (L.comp c.toContinuousMap)
      (funext fun t => hL (c t))]
    change (L (c 1) - L (c 0)) / p = _; simp [hA a ha, hA b hb]
  · intro h
    have hw : winding (g - f) a = 1 := by
      apply MonoidHom.ext; intro γ
      obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective γ.asHom
      obtain rfl : γ = .of (.mk c) := End.ext hc.symm
      obtain ⟨u, hu⟩ := lift_on_loop (g - f) c
      have eq := AddCircle.windingNumber_eq_div (differenceLoop f g c (he ha) (he ha)) u hu
      rw [h a ha c, Int.cast_zero] at eq
      apply Multiplicative.toAdd.injective; apply Int.cast_injective (α := ℝ)
      change (((winding (g - f) a (.of (.mk c))).toAdd : ℤ) : ℝ) = ((0 : ℤ) : ℝ)
      rw [Int.cast_zero]; exact (value_of_lift _ c u hu).trans eq.symm
    have h₀ : ((0 : ℝ) : AddCircle p) = (g - f) a := by change 0 = g a - f a; rw [he ha, sub_self]
    obtain ⟨L, ⟨hLa, lift⟩, _⟩ := (unique_lift_iff (g - f) a 0 h₀).mpr hw
    refine (homotopicRel_iff ..).mpr ⟨L, congrFun lift, ?_⟩
    intro b hb; let c := PathConnectedSpace.somePath a b
    have e := AddCircle.windingNumber_eq_div (differenceLoop f g c (he ha) (he hb))
      (L.comp c.toContinuousMap) (funext fun t => congrFun lift (c t))
    rw [h b hb c, Int.cast_zero] at e; change 0 = (L (c 1) - L (c 0)) / p at e
    rw [c.target, c.source, hLa, sub_zero] at e
    exact (div_eq_zero_iff.mp e.symm).resolve_right (Fact.out : 0 < p).ne'

/-- **Circle maps from spaces with finite fundamental group are nullhomotopic.**
Let $X$ be path-connected and locally path-connected. If the fundamental group at a chosen
point of $X$ is finite, every continuous map from $X$ to the unit circle is nullhomotopic.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 9, p. 79. -/
theorem nullhomotopic_circle_of_finite [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (x : X) [Finite (FundamentalGroup X x)] (f : C(X, Circle)) : f.Nullhomotopic := by
  let p := (1 : ℝ)
  have : Fact (0 < p) := ⟨zero_lt_one⟩
  let e := AddCircle.homeomorphCircle (T := p) one_ne_zero
  let g := (ContinuousMap.ofClass e.symm).comp f
  have trivial (k : C(X, AddCircle p)) : winding k x = 1 := by
    ext γ; exact ((winding k x).isOfFinOrder (isOfFinOrder_of_finite γ)).eq_one'
  have hg := (homotopic_iff_winding_eq g (ContinuousMap.const X 0) x).mpr
    ((trivial g).trans (trivial _).symm)
  have null : g.Nullhomotopic := ⟨0, hg⟩
  have h := null.comp_right (ContinuousMap.ofClass e)
  have eq : (ContinuousMap.ofClass e).comp g = f := by
    apply ContinuousMap.ext; intro y; exact e.apply_symm_apply _
  exact eq ▸ h

end AddCircle.Phase
