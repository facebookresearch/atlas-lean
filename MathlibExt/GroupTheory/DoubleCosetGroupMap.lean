/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.GroupTheory.DoubleCoset

/-!
# **Maps of the existing double-coset quotient under subgroup-preserving homomorphisms**

If \(f:G\to G'\) sends \(H\) into \(H'\) and \(K\) into \(K'\),
then the existing double-coset quotients carry the map
\(HgK\mapsto H'f(g)K'\). Identity and composition are the original
homomorphism operations. No quotient or inverse comparison is added.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace DoubleCoset

universe u
variable {G G' G'' : Type u} [Group G] [Group G'] [Group G'']
variable {H K : Subgroup G} {H' K' : Subgroup G'} {H'' K'' : Subgroup G''}

/-- **The actual homomorphism descends to double-coset classes.** If
\(H\le f^{-1}H'\) and \(K\le f^{-1}K'\), the map sends \(HgK\) to \(H'f(g)K'\).

Source: derived here.
-/
def groupMap (f : G →* G') (hH : H ≤ H'.comap f) (hK : K ≤ K'.comap f) :
    Quotient (H : Set G) (K : Set G) → Quotient (H' : Set G') (K' : Set G') :=
  _root_.Quotient.map f fun x y hxy => by
    obtain ⟨h, hh, k, hk, hy⟩ := (rel_iff).mp hxy
    apply (rel_iff).mpr
    refine ⟨f h, hH hh, f k, hK hk, ?_⟩
    rw [hy, map_mul, map_mul]

/-- **The map reader retains the original group element.** For \(g\in G\),
\(\operatorname{map}_f(HgK)=H'f(g)K'\).

Source: derived here.
-/
@[simp]
theorem groupMap_mk (f : G →* G') (hH : H ≤ H'.comap f) (hK : K ≤ K'.comap f) (g : G) :
    groupMap f hH hK (mk H K g) = mk H' K' (f g) := rfl

/-- **The identity group map is the identity on the existing quotient.**
For \(f=1_G\), every original class \(HgK\) is retained.

Source: derived here.
-/
theorem groupMap_id :
    groupMap (H := H) (K := K) (H' := H) (K' := K) (MonoidHom.id G)
      (by intro x hx; exact hx) (by intro x hx; exact hx) = id := by
  funext q
  refine _root_.Quotient.inductionOn' q ?_
  intro g
  rfl

/-- **Actual subgroup inclusions compose along the group maps.** If
\(H\le f^{-1}H'\) and \(H'\le g^{-1}H''\), then \(H\le(gf)^{-1}H''\).

Source: derived here.
-/
theorem groupMap_subgroup_comp (f : G →* G') (g : G' →* G'')
    (hH : H ≤ H'.comap f) (hH' : H' ≤ H''.comap g) :
    H ≤ H''.comap (g.comp f) := fun _ hx => hH' (hH hx)

/-- **The double-coset maps have the original homomorphism composition.**
For \(f,g\), \(\operatorname{map}_g\operatorname{map}_f
=\operatorname{map}_{gf}\) on every original class.

Source: derived here.
-/
theorem groupMap_comp (f : G →* G') (g : G' →* G'')
    (hH : H ≤ H'.comap f) (hK : K ≤ K'.comap f)
    (hH' : H' ≤ H''.comap g) (hK' : K' ≤ K''.comap g) :
    groupMap g hH' hK' ∘ groupMap f hH hK =
      groupMap (g.comp f) (groupMap_subgroup_comp f g hH hH')
        (groupMap_subgroup_comp f g hK hK') := by
  funext q
  refine _root_.Quotient.inductionOn' q ?_
  intro x
  rfl

/-- **Changing only the subgroup-membership proof changes no quotient map.**
For the same \(f,H,H',K,K'\), all proof choices give the same map.

Source: derived here.
-/
theorem groupMap_proof_irrel (f : G →* G') (hH₁ hH₂ : H ≤ H'.comap f)
    (hK₁ hK₂ : K ≤ K'.comap f) : groupMap f hH₁ hK₁ = groupMap f hH₂ hK₂ := by
  cases Subsingleton.elim hH₁ hH₂
  cases Subsingleton.elim hK₁ hK₂
  rfl

end DoubleCoset
