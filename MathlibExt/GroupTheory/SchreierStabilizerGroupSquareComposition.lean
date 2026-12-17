/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.GroupTheory.SchreierStabilizerGroupSquare

/-!
# **Composition of the original stabilizer maps in group squares**

Two commuting squares of subgroup inclusions compose by their actual
group homomorphisms. The induced maps on the conjugation stabilizers
have the same identity and composition, and retain their original
ambient subgroup values.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace Subgroup

universe u
variable {G₀ G₁ G₂ : Type u} [Group G₀] [Group G₁] [Group G₂]

/-- **The subgroup-inclusion squares compose.** From
\(\iota_1\alpha=f\iota_0\) and \(\iota_2\alpha'=g\iota_1\),
one gets \(\iota_2\alpha'\alpha=gf\iota_0\).

Source: derived here.
-/
theorem schreierSubgroupSquare_comp {H₀ : Subgroup G₀} {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}
    (f : G₀ →* G₁) (g : G₁ →* G₂) (α : H₀ →* H₁) (α' : H₁ →* H₂)
    (h₀₁ : H₁.subtype.comp α = f.comp H₀.subtype)
    (h₁₂ : H₂.subtype.comp α' = g.comp H₁.subtype) :
    H₂.subtype.comp (α'.comp α) = (g.comp f).comp H₀.subtype := by
  rw [← MonoidHom.comp_assoc, h₁₂, MonoidHom.comp_assoc, h₀₁, ← MonoidHom.comp_assoc]

/-- **The actual stabilizer maps have the group-square composition law.**
For \(G_0\xrightarrow fG_1\xrightarrow gG_2\),
\(\sigma_{g,f(t)}\sigma_{f,t}=\sigma_{gf,t}\), with the given subgroup maps.

Source: derived here.
-/
theorem schreierStabilizerGroupSquare_comp
    {H₀ K₀ : Subgroup G₀} {H₁ K₁ : Subgroup G₁} {H₂ K₂ : Subgroup G₂}
    (f : G₀ →* G₁) (g : G₁ →* G₂)
    (α : H₀ →* H₁) (α' : H₁ →* H₂) (β : K₀ →* K₁) (β' : K₁ →* K₂)
    (hH₀₁ : H₁.subtype.comp α = f.comp H₀.subtype)
    (hH₁₂ : H₂.subtype.comp α' = g.comp H₁.subtype)
    (hK₀₁ : K₁.subtype.comp β = f.comp K₀.subtype)
    (hK₁₂ : K₂.subtype.comp β' = g.comp K₁.subtype) (t : G₀) :
    (schreierStabilizerGroupSquare g α' β' hH₁₂ hK₁₂ (f t)).comp
        (schreierStabilizerGroupSquare f α β hH₀₁ hK₀₁ t) =
      schreierStabilizerGroupSquare (g.comp f) (α'.comp α) (β'.comp β)
        (schreierSubgroupSquare_comp f g α α' hH₀₁ hH₁₂)
        (schreierSubgroupSquare_comp f g β β' hK₀₁ hK₁₂) t := by
  ext j
  apply Subtype.ext
  rfl

/-- **The composed map retains the original ambient subgroup composition.**
For \(j\in J_t\), the target subgroup value is \(\beta'\beta(j)\).

Source: derived here.
-/
theorem schreierStabilizerGroupSquare_comp_apply
    {H₀ K₀ : Subgroup G₀} {H₁ K₁ : Subgroup G₁} {H₂ K₂ : Subgroup G₂}
    (f : G₀ →* G₁) (g : G₁ →* G₂)
    (α : H₀ →* H₁) (α' : H₁ →* H₂) (β : K₀ →* K₁) (β' : K₁ →* K₂)
    (hH₀₁ : H₁.subtype.comp α = f.comp H₀.subtype)
    (hH₁₂ : H₂.subtype.comp α' = g.comp H₁.subtype)
    (hK₀₁ : K₁.subtype.comp β = f.comp K₀.subtype)
    (hK₁₂ : K₂.subtype.comp β' = g.comp K₁.subtype) (t : G₀)
    (j : schreierStabilizer H₀ K₀ t) :
    (schreierStabilizerGroupSquare g α' β' hH₁₂ hK₁₂ (f t)
      (schreierStabilizerGroupSquare f α β hH₀₁ hK₀₁ t j) : K₂) = β' (β (j : K₀)) := rfl

end Subgroup
