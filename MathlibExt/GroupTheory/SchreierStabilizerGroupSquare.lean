/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.GroupTheory.SchreierStabilizerCoordinates

/-!
# **Actual stabilizer maps induced by commuting subgroup squares**

Let \(f:G\to G'\), \(\alpha:H\to H'\), and \(\beta:K\to K'\) commute
with the subgroup inclusions. Then \(\beta\) maps the original stabilizer
\(J_t\le K\) into \(J'_{f(t)}\le K'\). The restricted homomorphism and
its conjugation square use the original subgroup preimages and maps.
No invertibility or expected comparison isomorphism is assumed.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace Subgroup

universe u
variable {G G' : Type u} [Group G] [Group G']
variable {H K : Subgroup G} {H' K' : Subgroup G'}

/-- **The commuting subgroup squares preserve the actual stabilizer.**
If \(\iota_{H'}\alpha=f\iota_H\) and \(\iota_{K'}\beta=f\iota_K\), then
\(\beta(J_t)\subseteq J'_{f(t)}\), equivalently \(J_t\le\beta^{-1}(J'_{f(t)})\).

Source: derived here.
-/
theorem schreierStabilizer_groupSquare_le (f : G →* G') (α : H →* H') (β : K →* K')
    (hH : H'.subtype.comp α = f.comp H.subtype)
    (hK : K'.subtype.comp β = f.comp K.subtype) (t : G) :
    schreierStabilizer H K t ≤ (schreierStabilizer H' K' (f t)).comap β := by
  intro j hj
  have hα (h : H) : (α h : G') = f (h : G) :=
    congrArg (fun m : H →* G' => m h) hH
  have hβ (k : K) : (β k : G') = f (k : G) :=
    congrArg (fun m : K →* G' => m k) hK
  have hmem : f (t * (j : G) * t⁻¹) ∈ H' := by
    rw [← hα ⟨t * (j : G) * t⁻¹, hj⟩]
    exact (α ⟨t * (j : G) * t⁻¹, hj⟩).property
  change f t * (β j : G') * (f t)⁻¹ ∈ H'
  simpa only [map_mul, map_inv, ← hβ] using hmem

/-- **The induced stabilizer homomorphism is a restriction of the given map.**
The map \(\sigma_t:J_t\to J'_{f(t)}\) is obtained by the subgroup inclusion
and the preimage homomorphism of \(\beta\).

Source: derived here.
-/
def schreierStabilizerGroupSquare (f : G →* G') (α : H →* H') (β : K →* K')
    (hH : H'.subtype.comp α = f.comp H.subtype)
    (hK : K'.subtype.comp β = f.comp K.subtype) (t : G) :
    schreierStabilizer H K t →* schreierStabilizer H' K' (f t) :=
  (β.subgroupComap (schreierStabilizer H' K' (f t))).comp
    (Subgroup.inclusion (schreierStabilizer_groupSquare_le f α β hH hK t))

/-- **The induced map has the original subgroup value.** For \(j\in J_t\),
\(\iota_{J'}(\sigma_t(j))=\beta(\iota_J(j))\).

Source: derived here.
-/
@[simp]
theorem schreierStabilizerGroupSquare_apply (f : G →* G') (α : H →* H') (β : K →* K')
    (hH : H'.subtype.comp α = f.comp H.subtype)
    (hK : K'.subtype.comp β = f.comp K.subtype) (t : G) (j : schreierStabilizer H K t) :
    (schreierStabilizerGroupSquare f α β hH hK t j : K') = β (j : K) := rfl

/-- **The original stabilizer inclusions form the actual commuting square.**
The equality is \(\iota_{J'}\sigma_t=\beta\iota_J\).

Source: derived here.
-/
theorem schreierStabilizerGroupSquare_subtype (f : G →* G') (α : H →* H') (β : K →* K')
    (hH : H'.subtype.comp α = f.comp H.subtype)
    (hK : K'.subtype.comp β = f.comp K.subtype) (t : G) :
    (schreierStabilizer H' K' (f t)).subtype.comp
        (schreierStabilizerGroupSquare f α β hH hK t) =
      β.comp (schreierStabilizer H K t).subtype := rfl

/-- **The conjugation maps commute with the induced stabilizer map.**
The actual square is \(\alpha c_t=c'_{f(t)}\sigma_t\).

Source: derived here.
-/
theorem schreierStabilizerGroupSquare_conjugation (f : G →* G')
    (α : H →* H') (β : K →* K')
    (hH : H'.subtype.comp α = f.comp H.subtype)
    (hK : K'.subtype.comp β = f.comp K.subtype) (t : G) :
    α.comp (schreierStabilizerConjHom H K t) =
      (schreierStabilizerConjHom H' K' (f t)).comp
        (schreierStabilizerGroupSquare f α β hH hK t) := by
  ext j
  apply Subtype.ext
  have hα (h : H) : (α h : G') = f (h : G) :=
    congrArg (fun m : H →* G' => m h) hH
  have hβ (k : K) : (β k : G') = f (k : G) :=
    congrArg (fun m : K →* G' => m k) hK
  change (α (schreierStabilizerConjHom H K t j) : G') =
    (schreierStabilizerConjHom H' K' (f t)
      (schreierStabilizerGroupSquare f α β hH hK t j) : G')
  rw [hα, schreierStabilizerConjHom_apply, schreierStabilizerConjHom_apply,
    schreierStabilizerGroupSquare_apply, hβ, map_mul, map_mul, map_inv]

/-- **The identity group square gives the identity stabilizer homomorphism.**
For \(f=1_G\), \(\alpha=1_H\), and \(\beta=1_K\), \(\sigma_t=1_{J_t}\).

Source: derived here.
-/
theorem schreierStabilizerGroupSquare_id (t : G) :
    schreierStabilizerGroupSquare (H := H) (K := K) (H' := H) (K' := K)
      (MonoidHom.id G) (MonoidHom.id H) (MonoidHom.id K) rfl rfl t =
        MonoidHom.id (schreierStabilizer H K t) := by
  ext j
  apply Subtype.ext
  rfl

end Subgroup
