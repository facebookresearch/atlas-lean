/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Covering.Deck
import Mathlib.Topology.Homotopy.Product
import MathlibExt.Topology.Covering.DeckTransformations
import MathlibExt.Topology.Covering.Lemmas

/-!
# Integer windings and the standard cover of a torus

Coordinate winding numbers classify based loops in a product of period-one circles. In finite
dimension the coordinate quotient from real space is a contractible cover. Its deck group acts
by integer translations, and lifting a loop acts on each fibre by its winding vector.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.1,
  Theorem 1.7 and its proof, pp. 29–30, and Example 1.13, p. 34; §1.3, Example 1.42, p. 74;
  §1.B, Example 1B.5, p. 88. Page numbers here are those of that edition.
-/

open Function FundamentalGroup CategoryTheory Set unitInterval

noncomputable section

namespace UnitAddTorus

variable {ι : Type*}

private def coordinate (x : UnitAddTorus ι) (i : ι) :
    FundamentalGroup (UnitAddTorus ι) x →* Multiplicative ℤ :=
  (AddCircle.windingNumberIso (x i)).toMonoidHom.comp (map ⟨_, continuous_apply i⟩ x)

/-- **Coordinate windings classify based loops in a product of circles.**
Let $T=(\mathbb R/\mathbb Z)^J$ with the product topology, and fix $x\in T$. Sending a loop
class at $x$ to the vector of winding numbers of its coordinate loops defines an isomorphism
from $\pi_1(T,x)$ to the additive group $\mathbb Z^J$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=43),
online edition, §1.1, Example 1.13, p. 34, for finite products of circles and the coordinate
windings on the two-torus. Here the product of circles may also be infinite. -/
public def windingEquiv (x : UnitAddTorus ι) :
    FundamentalGroup (UnitAddTorus ι) x ≃* Multiplicative (ι → ℤ) where
  toFun γ := Multiplicative.ofAdd fun i ↦ (coordinate x i γ).toAdd
  invFun n := .of (Path.Homotopic.pi fun i ↦
    ((AddCircle.windingNumberIso (x i)).symm (Multiplicative.ofAdd (n.toAdd i))).asHom)
  left_inv γ := by
    apply End.ext
    change (Path.Homotopic.pi fun i ↦
      ((AddCircle.windingNumberIso (x i)).symm (_ : Multiplicative ℤ)).asHom) = γ.asHom
    convert Path.Homotopic.pi_proj γ.asHom using 1
    congr 1
    funext i
    let e := AddCircle.windingNumberIso (x i)
    change (e.symm (e _)).asHom = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  right_inv n := by
    apply Multiplicative.toAdd.injective
    funext i
    apply Multiplicative.toAdd.injective (α := ℤ)
    change AddCircle.windingNumberIso (x i) (.of (Path.Homotopic.proj i (Path.Homotopic.pi _))) = _
    rw [Path.Homotopic.proj_pi]
    exact (AddCircle.windingNumberIso (x i)).apply_symm_apply _
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    funext i
    exact congrArg Multiplicative.toAdd ((coordinate x i).map_mul a b)

/-- **Winding coordinates are the displacements of a real lift.**
Let $c$ be a loop in $(\mathbb R/\mathbb Z)^J$ and let $C:[0,1]\to\mathbb R^J$ be any
continuous lift of $c$ under coordinatewise reduction modulo one. For each $i\in J$, the
$i$th winding number of $c$, viewed as a real number, is $C(1)_i-C(0)_i$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=39),
online edition, §1.1, proof of Theorem 1.7, pp. 29–30, for the integer endpoint of a lift
starting at zero; Example 1.13, p. 34, for the coordinate windings of a torus loop. The formula
here permits arbitrary starting lifts and index sets. -/
public theorem windingEquiv_of_lift {x : UnitAddTorus ι} (γ : Path x x) (Γ : C(I, ι → ℝ))
    (hΓ : (fun v : ι → ℝ ↦ (fun i ↦ (v i : UnitAddCircle))) ∘ Γ = γ) (i : ι) :
    (((windingEquiv x (fromPath (.mk γ))).toAdd i : ℤ) : ℝ) = Γ 1 i - Γ 0 i := by
  let pr : C(UnitAddTorus ι, UnitAddCircle) := ⟨_, continuous_apply i⟩
  let c := γ.map pr.continuous
  let g : C(I, ℝ) := ⟨fun t ↦ Γ t i, (continuous_apply i).comp Γ.continuous⟩
  have hg : ((↑) : ℝ → UnitAddCircle) ∘ g = c := funext fun t ↦ congrFun (congrFun hΓ t) i
  change (AddCircle.windingNumber (.of (Path.Homotopic.Quotient.map (.mk γ) pr)) : ℝ) = _
  rw [← Path.Homotopic.Quotient.mk_map]
  have hh := AddCircle.windingNumber_eq_div c g hg
  rw [div_one] at hh
  exact hh

private abbrev proj (ι : Type*) (v : ι → ℝ) : UnitAddTorus ι := fun i ↦ (v i : UnitAddCircle)

private def transHom : Multiplicative (ι → ℤ) →* deck (proj ι) where
  toFun n := ⟨Homeomorph.addLeft (fun i ↦ (n.toAdd i : ℝ)), by
    ext v i
    change (((n.toAdd i : ℝ) + v i : ℝ) : UnitAddCircle) = _
    have hz : ((n.toAdd i : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff _).mpr ⟨n.toAdd i, by simp⟩
    rw [AddCircle.coe_add, hz, zero_add]⟩
  map_one' := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro v
    funext i
    change ((0 : ℤ) : ℝ) + v i = v i
    simp
  map_mul' a b := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro v
    funext i
    change (((a.toAdd i + b.toAdd i : ℤ) : ℝ) + v i) =
      (a.toAdd i : ℝ) + ((b.toAdd i : ℝ) + v i)
    simp [add_assoc]

private lemma transHom_bijective (hp : IsCoveringMap (proj ι)) : Bijective (transHom (ι := ι)) := by
  constructor
  · intro m n heq
    apply Multiplicative.toAdd.injective
    funext i
    have h := congrArg (fun f : deck (proj ι) ↦ (f • (0 : ι → ℝ)) i) heq
    change (m.toAdd i : ℝ) + 0 = (n.toAdd i : ℝ) + 0 at h
    exact_mod_cast add_right_cancel h
  · intro g
    have h := deck.proj_smul g (0 : ι → ℝ)
    have hz (i) : ∃ n : ℤ, (n : ℝ) = (g • (0 : ι → ℝ)) i := by
      have hi := congrFun h i
      change (((g • (0 : ι → ℝ)) i : ℝ) : UnitAddCircle) = 0 at hi
      simpa using (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hi
    choose n hn using hz
    refine ⟨Multiplicative.ofAdd n, hp.deck_eq_of_smul_eq (e := 0) ?_⟩
    funext i
    change (n i : ℝ) + 0 = _
    simpa using hn i

/-- **The universal torus cover acts on each fibre by integer translations.**
For a finite set $J$, coordinate reduction $p:\mathbb R^J\to T=(\mathbb R/\mathbb Z)^J$ modulo
one is a surjective covering with contractible total space. There is a group isomorphism $D$
from $\mathbb Z^J$ onto its deck group, with $D(n)(v)=n+v$. For every loop class $g$ at $x\in T$
and every $e\in p^{-1}(x)$, the lift starting at $e$ ends at $D(w(g))(e)$, where $w(g)$ is the
vector of coordinate winding numbers.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=97),
online edition, §1.B, Example 1B.5, p. 88, for the product universal cover of the finite torus;
§1.3, Example 1.42, p. 74, for integer translations in dimension two; and §1.1, proof of Theorem
1.7, pp. 29–30, and Example 1.13, p. 34, for the lifted endpoint on the circle and the two-torus
windings. The simultaneous deck and endpoint formulas here are for any finite number of factors. -/
public theorem exists_universalCover_deckEquiv [Finite ι] :
    let p (v : ι → ℝ) : UnitAddTorus ι := fun i ↦ (v i : UnitAddCircle)
    Surjective p ∧ ContractibleSpace (ι → ℝ) ∧ ∃ (hp : IsCoveringMap p)
      (D : Multiplicative (ι → ℤ) ≃* deck p),
      (∀ (n : ι → ℤ) (v : ι → ℝ) (i : ι), (D (Multiplicative.ofAdd n) • v) i = (n i : ℝ) + v i) ∧
        ∀ (x : UnitAddTorus ι) (γ : FundamentalGroup (UnitAddTorus ι) x) (e : p ⁻¹' {x}),
          (hp.monodromy γ.asHom e).val = D (windingEquiv x γ) • e.val := by
  let hp : IsCoveringMap (proj ι) := IsCoveringMap.piMap fun _ ↦ AddCircle.isCoveringMap_coe (1 : ℝ)
  let D := MulEquiv.ofBijective transHom (transHom_bijective hp)
  refine ⟨Surjective.piMap (fun _ ↦ QuotientAddGroup.mk_surjective), inferInstance,
    hp, D, fun _ _ _ ↦ rfl, ?_⟩
  intro x γ e
  obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective γ.asHom
  have eqg : fromPath (.mk c) = γ := End.ext hc
  subst γ
  let Γ := hp.liftPath c.toContinuousMap e.val (c.source.trans e.2.symm)
  have hΓ : proj ι ∘ Γ = c := hp.liftPath_lifts ..
  have hz : Γ 0 = e.val := hp.liftPath_zero ..
  have ho : (hp.monodromy (.mk c) e).val = Γ 1 := hp.monodromy_eq_apply_one hΓ hz
  change (hp.monodromy (.mk c) e).val = _
  rw [ho]
  funext i
  change Γ 1 i = (((windingEquiv x (fromPath (.mk c))).toAdd i : ℤ) : ℝ) + e.val i
  rw [windingEquiv_of_lift c Γ hΓ i, ← hz, sub_add_cancel]

end UnitAddTorus

end
