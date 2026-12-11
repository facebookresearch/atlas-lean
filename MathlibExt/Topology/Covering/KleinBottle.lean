/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples
import MathlibExt.Topology.Covering.DeckTransformations

/-!
# The universal plane cover and torus double cover of the Klein bottle

Use a torus with horizontal period one and vertical period two. Dividing by the involution
$(x,y)\mapsto(-x,y+1)$ gives the Klein bottle. The plane covers it by integral translations
and glide reflections. The resulting identification of the fundamental group with a semidirect
product detects exactly which loops come from the torus.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.3,
  Proposition 1.39 and its proof, p. 71, Proposition 1.40, p. 72, and Example 1.42, p. 74.
  Page numbers here are those of that edition.
-/

open Set Function Topology FundamentalGroup
open scoped Topology

noncomputable section

/-- **Klein bottle as the quotient of a rectangular torus.** Give the torus horizontal period
one and vertical period two. Identify $(x,y)$ with $(-x,y+1)$ and give the result the quotient
topology.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=83),
online edition, §1.3, Example 1.42, p. 74 (the translation subgroup and the glide reflection). -/
@[expose] public def KleinBottle : Type :=
  Quot (fun u v : AddCircle (1 : ℝ) × AddCircle (2 : ℝ) ↦
    u = v ∨ u = (-v.1, v.2 + ((1 : ℝ) : AddCircle (2 : ℝ))))

namespace KleinBottle

local notation "DeckZ" => Multiplicative ℤ ⋊[zpowersHom _ (MulEquiv.inv (Multiplicative ℤ))]
  Multiplicative ℤ
private abbrev Plane := ℝ × ℝ
private abbrev T := AddCircle (1 : ℝ) × AddCircle (2 : ℝ)
private abbrev G₂ := Multiplicative (ZMod 2)
private abbrev shift : AddCircle (2 : ℝ) := ((1 : ℝ) : AddCircle (2 : ℝ))
private def flip (u : T) : T := (-u.1, u.2 + shift)

public instance : TopologicalSpace KleinBottle := by unfold KleinBottle; infer_instance

/-- **Projection of the rectangular torus onto the Klein bottle.** This continuous map sends
$(x,y)$ to its class under the identification with $(-x,y+1)$, with periods one and two.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=83),
online edition, §1.3, Example 1.42, p. 74. -/
@[expose] public def doubleProjection : C(AddCircle (1 : ℝ) × AddCircle (2 : ℝ), KleinBottle) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

/-- **Projection of the plane onto the Klein bottle.** Reduce the two real coordinates modulo
one and two respectively, then project the resulting torus point to its Klein bottle class.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=83),
online edition, §1.3, Example 1.42, p. 74. -/
@[expose] public def planeProjection : C(ℝ × ℝ, KleinBottle) :=
  doubleProjection.comp ⟨fun v ↦ (v.1, v.2), by fun_prop⟩

private lemma shift_shift : shift + shift = 0 := by
  rw [← AddCircle.coe_add, show (1 : ℝ) + 1 = 2 by norm_num]
  exact AddCircle.coe_period (2 : ℝ)

private lemma shift_ne : shift ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 : ℝ)).mp h
  rw [zsmul_eq_mul] at hk
  have he : k * 2 = (1 : ℤ) := by exact_mod_cast hk
  omega

private lemma flip_flip (v : T) : flip (flip v) = v := Prod.ext (neg_neg _) (by
  change v.2 + shift + shift = v.2
  rw [add_assoc, shift_shift, add_zero])

private lemma flip_ne (v : T) : flip v ≠ v := by
  intro h
  have hh := congrArg Prod.snd h
  change v.2 + shift = v.2 at hh
  exact shift_ne (add_left_cancel (hh.trans (add_zero _).symm))

private def act₂ (g : G₂) (u : T) := if g.toAdd = 0 then u else flip u

@[instance_reducible] private def action₂ : MulAction G₂ T where
  smul := act₂
  one_smul u := by change (if (0 : ZMod 2) = 0 then u else flip u) = u; simp
  mul_smul g h u := by
    change (if g.toAdd + h.toAdd = 0 then u else flip u) = act₂ g (act₂ h u)
    have cases₂ : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases cases₂ g.toAdd with hg | hg <;> rcases cases₂ h.toAdd with hh | hh <;>
      simp [act₂, hg, hh, show (1 : ZMod 2) + 1 = 0 by decide, flip_flip]

private def flipRel : Setoid T where
  r x y := x = y ∨ x = flip y
  iseqv := {
    refl := fun _ ↦ Or.inl rfl
    symm := fun {x y} ↦ by
      rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (flip_flip y).symm
    trans := fun {x y z} h k ↦ by
      rcases h with rfl | rfl
      · exact k
      · rcases k with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (flip_flip z) }

private lemma double_eq (u v : T) : doubleProjection u = doubleProjection v ↔ u = v ∨ u = flip v :=
  (Quotient.eq : Quotient.mk flipRel u = Quotient.mk flipRel v ↔ _)

private lemma double_cover : letI := action₂; IsQuotientCoveringMap doubleProjection G₂ := by
  let := action₂
  have : ContinuousConstSMul G₂ T := ⟨fun g ↦ by
    change Continuous (fun u ↦ if g.toAdd = 0 then u else flip u)
    split_ifs
    · exact continuous_id
    · exact continuous_fst.neg.prodMk (continuous_snd.add continuous_const)⟩
  have : IsCancelSMul G₂ T := isCancelSMul_iff_eq_one_of_smul_eq.mpr (fun g v h ↦ by
    by_cases hg : g.toAdd = 0
    · exact Multiplicative.toAdd.injective hg
    · change act₂ g v = v at h
      exact (flip_ne v (by simpa [act₂, hg] using h)).elim)
  have hq : IsQuotientMap doubleProjection := isQuotientMap_quot_mk
  apply hq.isQuotientCoveringMap_of_properlyDiscontinuousSMul
  intro x y
  rw [double_eq]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · refine ⟨Multiplicative.ofAdd 1, ?_⟩
      change (if (1 : ZMod 2) = 0 then y else flip y) = flip y
      simp
  · rintro ⟨g, rfl⟩
    change act₂ g y = y ∨ act₂ g y = flip y
    unfold act₂
    split_ifs <;> simp

private def grid (g : DeckZ) (v : Plane) : Plane :=
  ((g.left.toAdd : ℝ) + (-1 : ℝ) ^ g.right.toAdd * v.1, (g.right.toAdd : ℝ) + v.2)

private lemma sign_int (k a : Multiplicative ℤ) :
    (((zpowersHom _ (MulEquiv.inv (Multiplicative ℤ)) k) a).toAdd : ℝ) =
      (-1 : ℝ) ^ k.toAdd * (a.toAdd : ℝ) := by
  have hsq : (MulEquiv.inv (Multiplicative ℤ) : MulAut _) ^ (2 : ℤ) = 1 := by ext x; exact inv_inv x
  rcases Int.even_or_odd' k.toAdd with ⟨j, h | h⟩
  · simp [zpowersHom, h, zpow_mul, hsq]
  · simp [zpowersHom, h, zpow_add, zpow_add₀, zpow_mul, hsq]

@[instance_reducible] private def planeAction : MulAction DeckZ Plane where
  smul := grid
  one_smul v := by
    apply Prod.ext
    · change ((0 : ℤ) : ℝ) + (-1 : ℝ) ^ (0 : ℤ) * v.1 = v.1
      simp
    · change ((0 : ℤ) : ℝ) + v.2 = v.2
      simp
  mul_smul g h v := by
    apply Prod.ext
    · change ((g.left.toAdd + ((zpowersHom _ (MulEquiv.inv (Multiplicative ℤ)) g.right)
        h.left).toAdd : ℤ) : ℝ) + (-1 : ℝ) ^ (g.right.toAdd + h.right.toAdd) * v.1 = _
      rw [Int.cast_add, sign_int, zpow_add₀ (by norm_num)]
      change _ = (g.left.toAdd : ℝ) + (-1 : ℝ) ^ g.right.toAdd *
        ((h.left.toAdd : ℝ) + (-1 : ℝ) ^ h.right.toAdd * v.1)
      ring
    · change ((g.right.toAdd + h.right.toAdd : ℤ) : ℝ) + v.2 =
        (g.right.toAdd : ℝ) + ((h.right.toAdd : ℝ) + v.2)
      push_cast
      ring

private def torusWrap : C(Plane, T) := ⟨fun v ↦ (v.1, v.2), by fun_prop⟩

private lemma wrap_eq (t a b : ℝ) : (a : AddCircle t) = (b : AddCircle t) ↔
    ∃ k : ℤ, a = (k : ℝ) * t + b := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul]
  constructor <;> rintro ⟨k, h⟩ <;> exact ⟨k, by linarith⟩

private lemma planar_fibres (u v : Plane) : planeProjection u = planeProjection v ↔
    ∃ g : DeckZ, grid g v = u := by
  change doubleProjection (torusWrap u) = doubleProjection (torusWrap v) ↔ _
  rw [double_eq]
  constructor
  · rintro (he | he)
    · obtain ⟨ha, hb⟩ := Prod.ext_iff.mp he
      obtain ⟨m, hm⟩ := (wrap_eq 1 u.1 v.1).mp ha
      obtain ⟨k, hk⟩ := (wrap_eq 2 u.2 v.2).mp hb
      refine ⟨⟨.ofAdd m, .ofAdd (2 * k)⟩, Prod.ext ?_ ?_⟩
      · change (m : ℝ) + (-1 : ℝ) ^ (2 * k) * v.1 = u.1
        simp [zpow_mul, hm]
      · change ((2 * k : ℤ) : ℝ) + v.2 = u.2
        push_cast
        linarith
    · obtain ⟨ha, hb⟩ := Prod.ext_iff.mp he
      change (u.1 : AddCircle (1 : ℝ)) = -(v.1 : AddCircle (1 : ℝ)) at ha
      change (u.2 : AddCircle (2 : ℝ)) = (v.2 : AddCircle (2 : ℝ)) + shift at hb
      rw [← AddCircle.coe_neg] at ha
      rw [← AddCircle.coe_add] at hb
      obtain ⟨m, hm⟩ := (wrap_eq ..).mp ha
      obtain ⟨k, hk⟩ := (wrap_eq ..).mp hb
      refine ⟨⟨.ofAdd m, .ofAdd (2 * k + 1)⟩, Prod.ext ?_ ?_⟩
      · change (m : ℝ) + (-1 : ℝ) ^ (2 * k + 1) * v.1 = u.1
        simp [zpow_add₀, zpow_mul, hm]
      · change ((2 * k + 1 : ℤ) : ℝ) + v.2 = u.2
        push_cast
        linarith
  · rintro ⟨g, rfl⟩
    rcases Int.even_or_odd' g.right.toAdd with ⟨k, hk | hk⟩
    · left
      apply Prod.ext
      · exact (wrap_eq ..).mpr ⟨g.left.toAdd, by simp [grid, hk, zpow_mul]⟩
      · exact (wrap_eq ..).mpr ⟨k, by simp [grid, hk, mul_comm]⟩
    · right
      apply Prod.ext
      · change ((grid g v).1 : AddCircle (1 : ℝ)) = -(v.1 : AddCircle (1 : ℝ))
        rw [← AddCircle.coe_neg]
        exact (wrap_eq ..).mpr ⟨g.left.toAdd, by simp [grid, hk, zpow_add₀, zpow_mul]⟩
      · change ((grid g v).2 : AddCircle (2 : ℝ)) = (v.2 : AddCircle (2 : ℝ)) + shift
        rw [← AddCircle.coe_add]
        apply (wrap_eq ..).mpr
        refine ⟨k, ?_⟩
        simp [grid, hk]
        ring

private lemma small_integer (k : ℤ) (s t : ℝ) (h : |s - t| < 1 / 3)
    (h' : |(k : ℝ) + s - t| < 1 / 3) : k = 0 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h
  obtain ⟨h₃, h₄⟩ := abs_lt.mp h'
  have l : (-1 : ℝ) < (k : ℝ) := by linarith
  have r : (k : ℝ) < 1 := by linarith
  have l' : (-1 : ℤ) < k := by exact_mod_cast l
  have r' : k < 1 := by exact_mod_cast r
  omega

private lemma grid_cover : letI := planeAction; IsQuotientCoveringMap planeProjection DeckZ := by
  let := planeAction
  have h₁ := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isOpenQuotientMap
  have h₂ := (AddCircle.isAddQuotientCoveringMap_coe (2 : ℝ)).isOpenQuotientMap
  have hp : IsQuotientMap torusWrap := (h₁.prodMap h₂).isQuotientMap
  refine { toIsQuotientMap := (isQuotientMap_quot_mk : IsQuotientMap doubleProjection).comp hp
           continuous_const_smul := fun g ↦ ?_
           apply_eq_iff_mem_orbit := fun {u v} ↦ planar_fibres u v
           disjoint := ?_ }
  · change Continuous (grid g)
    unfold grid
    fun_prop
  · intro v
    refine ⟨Metric.ball v (1 / 3), Metric.ball_mem_nhds _ (by norm_num), ?_⟩
    rintro g ⟨_, ⟨w, hw, rfl⟩, hgw⟩
    change dist (grid g w) v < 1 / 3 at hgw
    change dist w v < 1 / 3 at hw
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hw hgw
    have hn := small_integer g.right.toAdd w.2 v.2 hw.2 hgw.2
    have hx := hgw.1
    change |((g.left.toAdd : ℝ) + (-1 : ℝ) ^ g.right.toAdd * w.1) - v.1| < 1 / 3 at hx
    rw [hn, zpow_zero, one_mul] at hx
    apply SemidirectProduct.ext
    · exact Multiplicative.toAdd.injective (small_integer g.left.toAdd w.1 v.1 hw.1 hx)
    · exact Multiplicative.toAdd.injective hn

/-- **The rectangular torus is a double cover of the Klein bottle.** The quotient projection
from $(\mathbb R/\mathbb Z)\times(\mathbb R/2\mathbb Z)$ is a covering map, and its fibre over
every point of the Klein bottle has exactly two elements.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=83),
online edition, §1.3, Example 1.42, p. 74. -/
public theorem twoSheeted : IsCoveringMap doubleProjection ∧
    ∀ x, Nat.card (doubleProjection ⁻¹' {x}) = 2 := by
  let := action₂
  let hp := double_cover
  refine ⟨hp.isCoveringMap, fun x ↦ ?_⟩
  obtain ⟨e, he⟩ := hp.surjective x
  exact (Nat.card_congr (hp.fiberEquivGroup ⟨e, he⟩)).trans (Nat.card_zmod _)

/-- **The plane universally covers the Klein bottle by translations and glide reflections.**
The projection from $\mathbb R^2$ to the Klein bottle is a surjective covering map with
contractible total space. Two points have the same image precisely when one is obtained from
the other by $(x,y)\mapsto(m+(-1)^n x,n+y)$ for some integers $m,n$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=83),
online edition, §1.3, Example 1.42, p. 74, and Proposition 1.40, p. 72. -/
public theorem universalCover : IsCoveringMap planeProjection ∧ Surjective planeProjection ∧
    ContractibleSpace (ℝ × ℝ) ∧ ∀ u v, planeProjection u = planeProjection v ↔
      ∃ m n : ℤ, u = ((m : ℝ) + (-1 : ℝ) ^ n * v.1, (n : ℝ) + v.2) := by
  let := planeAction
  let hp := grid_cover
  refine ⟨hp.isCoveringMap, hp.surjective, inferInstance, fun u v ↦ (planar_fibres u v).trans ?_⟩
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.left.toAdd, g.right.toAdd, rfl⟩
  · rintro ⟨m, n, h⟩
    exact ⟨⟨.ofAdd m, .ofAdd n⟩, h.symm⟩

private lemma closes_torus (g : DeckZ) (v : Plane) :
    torusWrap (grid g v) = torusWrap v ↔ Even g.right.toAdd := by
  rcases Int.even_or_odd' g.right.toAdd with ⟨k, hk | hk⟩
  · refine iff_of_true ?_ ⟨k, by omega⟩
    apply Prod.ext
    · exact (wrap_eq ..).mpr ⟨g.left.toAdd, by simp [grid, hk, zpow_mul]⟩
    · exact (wrap_eq ..).mpr ⟨k, by simp [grid, hk, mul_comm]⟩
  · have hn : ¬ Even g.right.toAdd := by rintro ⟨j, hj⟩; omega
    refine iff_of_false ?_ hn
    intro he
    have hy := congrArg Prod.snd he
    obtain ⟨j, hj⟩ := (wrap_eq (2 : ℝ) (grid g v).2 v.2).mp hy
    change (g.right.toAdd : ℝ) + v.2 = (j : ℝ) * 2 + v.2 at hj
    have ej : g.right.toAdd = j * 2 := by exact_mod_cast add_right_cancel hj
    omega

/-- **The Klein bottle fundamental group and its torus subgroup.** Fix a lift $v=(x,y)$ in
the plane of a basepoint of the Klein bottle. Its fundamental group is isomorphic to
$\mathbb Z\rtimes\mathbb Z$, where the second generator acts on the first factor by negation.
Under this isomorphism, a loop whose lift from $v$ ends at $(m+(-1)^n x,n+y)$ represents the
inverse of $(m,n)$, and conversely. The image of the fundamental group of the double covering
torus consists exactly of elements with even second coordinate.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=83),
online edition, §1.3, Example 1.42, p. 74, for the grid group and its index-two translation
subgroup; Propositions 1.39–1.40, pp. 71–72, for the description by lifted endpoints. The
inverse in the formula records the convention for composing based loops. -/
public theorem fundamentalGroup_and_torusRange (v : ℝ × ℝ) :
    ∃ F : FundamentalGroup KleinBottle (planeProjection v) ≃* DeckZ,
      (∀ (c : Path (planeProjection v) (planeProjection v)) (γ : C(unitInterval, ℝ × ℝ)),
        planeProjection ∘ γ = c → γ 0 = v → ∀ g : DeckZ, F (fromPath (.mk c)) = g⁻¹ ↔
          γ 1 = ((g.left.toAdd : ℝ) + (-1 : ℝ) ^ g.right.toAdd * v.1, (g.right.toAdd : ℝ) + v.2)) ∧
      ∀ q : FundamentalGroup KleinBottle (planeProjection v),
        q ∈ (mapOfEq doubleProjection (x := (v.1, v.2)) rfl).range ↔ Even (F q).right.toAdd := by
  let := planeAction
  let hp := grid_cover
  let e : planeProjection ⁻¹' {planeProjection v} := ⟨v, rfl⟩
  let F := (hp.fundamentalGroupEquiv e).trans (MulEquiv.inv' DeckZ).symm
  have hF (c : Path (planeProjection v) (planeProjection v)) (γ : C(unitInterval, Plane))
      (h : planeProjection ∘ γ = c) (h0 : γ 0 = v) (g : DeckZ) :
      F (fromPath (.mk c)) = g⁻¹ ↔ γ 1 = grid g v := by
    have ht := hp.isCoveringMap.monodromy_eq_apply_one (e := e) h h0
    change (MulEquiv.inv' DeckZ).symm (hp.fundamentalGroupToMulOpposite e (fromPath (.mk c))) =
      g⁻¹ ↔ _
    rw [MulEquiv.symm_apply_eq, MulEquiv.inv'_apply]
    simp only [Function.comp_apply, inv_inv]
    rw [hp.fundamentalGroupToMulOpposite_apply_eq_iff, ht]
    exact eq_comm
  refine ⟨F, hF, fun q ↦ ?_⟩
  obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective q.asHom
  obtain rfl : fromPath (.mk c) = q := CategoryTheory.End.ext hc
  let γ := hp.isCoveringMap.liftPath c.toContinuousMap v c.source
  have h : planeProjection ∘ γ = c := hp.isCoveringMap.liftPath_lifts ..
  have h0 : γ 0 = v := hp.isCoveringMap.liftPath_zero ..
  let g := (F (fromPath (.mk c)))⁻¹
  have h1 : γ 1 = grid g v := (hF c γ h h0 g).mp (inv_inv _).symm
  let b : doubleProjection ⁻¹' {planeProjection v} := ⟨torusWrap v, rfl⟩
  let hT := twoSheeted.1
  have ht := hT.monodromy_eq_apply_one (γ := c) (e := b) (Γ := torusWrap.comp γ) h
    (congrArg torusWrap h0)
  have hh := hT.mem_range_mapOfEq_iff_monodromy_eq b (fromPath (.mk c))
  change _ ↔ hT.monodromy (.mk c) b = b at hh
  refine hh.trans ?_
  rw [Subtype.ext_iff, ht]
  change torusWrap (γ 1) = torusWrap v ↔ _
  rw [h1, closes_torus]
  change Even (-(F (fromPath (.mk c))).right.toAdd) ↔ _
  exact even_neg

end KleinBottle

end
