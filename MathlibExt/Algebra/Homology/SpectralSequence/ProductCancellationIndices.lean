/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.ProductCancellationHomology

/-!
# Native indices of product cancellation pages

For the shape `(r,1-r)`, the predecessor of `(p,q)` is
`(p-r,q-1+r)` and the successor is `(p+r,q+1-r)`. The native short
complex at `(p,q)` is therefore the local cancellation short complex.
Its homology chart retains the original native cycle projection.
-/

@[expose] public noncomputable section

namespace CategoryTheory.SpectralSequence.ProductCancellation

open CategoryTheory Limits

universe u v

variable (R : Type u) [CommRing R]
  (O T : Type (max u v)) [AddCommGroup O] [Module R O]
  [AddCommGroup T] [Module R T]

private theorem page_d_of_eq (k : ℕ) (i j : ℤ × ℤ)
    (h : i + (2 + (k : ℤ), 1 - (2 + (k : ℤ))) = j) :
    (page R O T k).d i j = ModuleCat.ofHom (differential R O T k i.1 i.2) ≫
      eqToHom (congrArg (fun a : ℤ × ℤ => ModuleCat.of R (Cell O T k a.1 a.2)) h) := by
  change (if h' : i + (2 + (k : ℤ), 1 - (2 + (k : ℤ))) = j then
    ModuleCat.ofHom (differential R O T k i.1 i.2) ≫
      eqToHom (congrArg (fun a : ℤ × ℤ => ModuleCat.of R (Cell O T k a.1 a.2)) h')
    else 0) = _
  exact dif_pos h

/-- The native predecessor is the signed preceding position for page `2+k`. -/
theorem page_prev (k : ℕ) (p q : ℤ) :
    (ComplexShape.up' (⟨2 + (k : ℤ), 1 - (2 + (k : ℤ))⟩ : ℤ × ℤ)).prev (p, q) =
      (p - (2 + (k : ℤ)), q - (1 - (2 + (k : ℤ)))) := by
  apply (ComplexShape.up'
    (⟨2 + (k : ℤ), 1 - (2 + (k : ℤ))⟩ : ℤ × ℤ)).prev_eq'
  change (p - (2 + (k : ℤ)), q - (1 - (2 + (k : ℤ)))) +
    (2 + (k : ℤ), 1 - (2 + (k : ℤ))) = (p, q)
  ext <;> dsimp <;> omega

/-- The native successor is the signed next position for page `2+k`. -/
theorem page_next (k : ℕ) (p q : ℤ) :
    (ComplexShape.up' (⟨2 + (k : ℤ), 1 - (2 + (k : ℤ))⟩ : ℤ × ℤ)).next (p, q) =
      (p + (2 + (k : ℤ)), q + (1 - (2 + (k : ℤ)))) :=
  (ComplexShape.up' (⟨2 + (k : ℤ), 1 - (2 + (k : ℤ))⟩ : ℤ × ℤ)).next_eq' rfl

/-- The outgoing native differential is the original coordinate map. -/
theorem page_d_next (k : ℕ) (p q : ℤ) :
    (page R O T k).d (p, q)
      (p + (2 + (k : ℤ)), q + (1 - (2 + (k : ℤ)))) =
        ModuleCat.ofHom (differential R O T k p q) := by
  rw [page_d_of_eq R O T k _ _ rfl]
  simp

/-- The incoming native differential is the original boundary coordinate
map, after the explicit predecessor arithmetic. -/
theorem page_d_prev (k : ℕ) (p q : ℤ) :
    (page R O T k).d (p - (2 + (k : ℤ)), q - (1 - (2 + (k : ℤ)))) (p, q) =
      ModuleCat.ofHom (boundary R O T k p q) := by
  have h : (p - (2 + (k : ℤ)), q - (1 - (2 + (k : ℤ)))) +
      (2 + (k : ℤ), 1 - (2 + (k : ℤ))) = (p, q) := by
    ext <;> dsimp <;> omega
  rw [page_d_of_eq R O T k _ _ h]
  apply ModuleCat.hom_ext
  ext x <;> simp [differential, boundary, sub_add_cancel, sub_eq_zero]

/-- The actual native short complex identifies with the literal incoming
and outgoing cancellation maps. -/
def pageScIso (k : ℕ) (p q : ℤ) :
    (page R O T k).sc (p, q) ≅ localShortComplex R O T k p q :=
  (page R O T k).isoSc'
      (p - (2 + (k : ℤ)), q - (1 - (2 + (k : ℤ)))) (p, q)
      (p + (2 + (k : ℤ)), q + (1 - (2 + (k : ℤ))))
      (page_prev k p q) (page_next k p q) ≪≫
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simpa only [Category.comp_id, Category.id_comp] using (page_d_prev R O T k p q).symm)
      (by simpa only [Category.comp_id, Category.id_comp] using (page_d_next R O T k p q).symm)

/-- The native page homology is the next cancellation module, using the
actual short-complex isomorphism and the earned local homology chart. -/
def pageHomologyIso (k : ℕ) (p q : ℤ) :
    (page R O T k).homology (p, q) ≅ ModuleCat.of R (Cell O T (k + 1) p q) :=
  ShortComplex.homologyMapIso (pageScIso R O T k p q) ≪≫ homologyIso R O T k p q

/-- The actual native page cycles identify with the concrete kernel of the
original coordinate differential. -/
def pageCyclesIso (k : ℕ) (p q : ℤ) :
    (page R O T k).cycles (p, q) ≅ ModuleCat.of R (Cycles R O T k p q) :=
  ShortComplex.cyclesMapIso (pageScIso R O T k p q) ≪≫
    (localShortComplex R O T k p q).moduleCatCyclesIso

/-- The page-cycle chart retains the literal inclusion of the original
coordinate kernel into the page cell. -/
@[reassoc]
theorem pageCyclesIso_i (k : ℕ) (p q : ℤ) :
    (pageCyclesIso R O T k p q).hom ≫
      ModuleCat.ofHom (LinearMap.ker (differential R O T k p q)).subtype =
        (page R O T k).iCycles (p, q) := by
  change (ShortComplex.cyclesMap (pageScIso R O T k p q).hom ≫
    (localShortComplex R O T k p q).moduleCatCyclesIso.hom) ≫ _ = _
  rw [Category.assoc, (localShortComplex R O T k p q).moduleCatCyclesIso_hom_i,
    ShortComplex.cyclesMap_i]
  simp [pageScIso]

/-- The native page homology projection is read through the actual cycle
comparison and the original cycle readout. -/
@[reassoc]
theorem pageHomologyIso_π (k : ℕ) (p q : ℤ) :
    (page R O T k).homologyπ (p, q) ≫ (pageHomologyIso R O T k p q).hom =
      (ShortComplex.cyclesMapIso (pageScIso R O T k p q)).hom ≫
        (localShortComplex R O T k p q).moduleCatCyclesIso.hom ≫
          ModuleCat.ofHom (cyclesReadout R O T k p q) := by
  change ((page R O T k).sc (p, q)).homologyπ ≫
    (ShortComplex.homologyMap (pageScIso R O T k p q).hom ≫
      (homologyIso R O T k p q).hom) = _
  rw [← Category.assoc, ShortComplex.homologyπ_naturality, Category.assoc, homologyIso_π]

/-- The actual native homology projection is the concrete cycle readout
through the original page-cycle chart. -/
@[reassoc]
theorem pageHomologyIso_π_model (k : ℕ) (p q : ℤ) :
    (page R O T k).homologyπ (p, q) ≫ (pageHomologyIso R O T k p q).hom =
      (pageCyclesIso R O T k p q).hom ≫ ModuleCat.ofHom (cyclesReadout R O T k p q) := by
  simpa only [pageCyclesIso, Iso.trans_hom, Category.assoc] using
    pageHomologyIso_π R O T k p q

end CategoryTheory.SpectralSequence.ProductCancellation
