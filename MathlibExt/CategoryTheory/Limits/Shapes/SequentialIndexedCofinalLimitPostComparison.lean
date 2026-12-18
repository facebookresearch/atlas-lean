/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialIndexedCofinalLimits

/-!
# Actual indexed cofinal limit maps and arbitrary functor postcomparison

The original cofinal limit Isos and actual indexed coefficient maps retain
the native limit.post comparison for arbitrary functors. The proof uses
only the chosen limits in the statement, not global completeness, product
preservation, additivity or exactness. The inverse square follows from the
actual cofinal Iso rather than an assumed comparison inverse.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open CategoryTheory.Limits.SequentialSubsequence

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] {D : Type uD} [Category.{vD} D] (F : C ⥤ D)

/-- **Actual arbitrary-functor limit comparison retains an original coefficient map.**
Local setting: $C,D$ are arbitrary categories with independent universes, $F:C\to D$
is arbitrary and $A,B:\mathbb N^{op}\to C$ are inverse sequences.
All limits below are the actual chosen limits named in the hypotheses.
Write $p_{F,A}:F(\lim A)\to\lim(AF)$ for native limit.post;
for monotone cofinal $s$, $e_s^A:\lim A\cong\lim(s^*A)$ is the actual cofinal Iso.

Fix categories $C,D$ with independent universes, arbitrary $F:C\to D$ and
$f:A\to B$ between inverse sequences. Assume only the four chosen limits exist.
For $p_{F,A}:F(\lim A)\to\lim(AF)$ the actual native limit.post map,
$F(\lim f);p_{F,B}=p_{F,A};\lim(Ff)$ by the original cone legs.

Source: derived here.
-/
theorem originalLimitPost_coefficient {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    [HasLimit A] [HasLimit B] [HasLimit (A ⋙ F)] [HasLimit (B ⋙ F)] :
    F.map (limMap f) ≫ limit.post B F =
      limit.post A F ≫ limMap (Functor.whiskerRight f F) := by
  apply limit.hom_ext
  intro n
  simp only [Category.assoc, limit.post_π_assoc, limit.post_π,
    limMap_π_assoc, limMap_π, ← F.map_comp, Functor.whiskerRight_app]

/-- **Actual cofinal forward limit Iso retains arbitrary functor postcomparison.**
Local setting: $C,D$ are arbitrary categories with independent universes, $F:C\to D$
is arbitrary and $A,B:\mathbb N^{op}\to C$ are inverse sequences.
All limits below are the actual chosen limits named in the hypotheses.
Write $p_{F,A}:F(\lim A)\to\lim(AF)$ for native limit.post;
for monotone cofinal $s$, $e_s^A:\lim A\cong\lim(s^*A)$ is the actual cofinal Iso.

Fix $C,D,F,A$ as above, monotone cofinal $s$, and the actual limits of
$A,s^*A,AF,s^*(AF)$. Let $e_s^A:\lim A\cong\lim(s^*A)$ be the earned cofinal Iso.
Then $F(e_s^A.\mathrm{hom});p_{F,s^*A}=p_{F,A};e_s^{AF}.\mathrm{hom}$.

Source: derived here.
-/
theorem originalLimitPost_cofinal_hom (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C)
    [HasLimit A] [HasLimit (hs.functor.op ⋙ A)]
    [HasLimit (A ⋙ F)] [HasLimit (hs.functor.op ⋙ A ⋙ F)] :
    F.map (cofinalLimitIso s hs hc A).hom ≫ limit.post (hs.functor.op ⋙ A) F =
      limit.post A F ≫ (cofinalLimitIso s hs hc (A ⋙ F)).hom := by
  rw [cofinalLimitIso_hom, cofinalLimitIso_hom]
  exact limit.pre_post hs.functor.op A F

/-- **Actual cofinal inverse limit Iso retains arbitrary functor postcomparison.**
Local setting: $C,D$ are arbitrary categories with independent universes, $F:C\to D$
is arbitrary and $A,B:\mathbb N^{op}\to C$ are inverse sequences.
All limits below are the actual chosen limits named in the hypotheses.
Write $p_{F,A}:F(\lim A)\to\lim(AF)$ for native limit.post;
for monotone cofinal $s$, $e_s^A:\lim A\cong\lim(s^*A)$ is the actual cofinal Iso.

Fix $C,D,F,A,s$ and the four actual limits as above. The original cofinal Isos satisfy
$F(e_s^A.\mathrm{inv});p_{F,A}=p_{F,s^*A};e_s^{AF}.\mathrm{inv}$.
The proof cancels the actual cofinal target Iso and uses the forward square;
it assumes no preservation of limits by $F$.

Source: derived here.
-/
theorem originalLimitPost_cofinal_inv (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C)
    [HasLimit A] [HasLimit (hs.functor.op ⋙ A)]
    [HasLimit (A ⋙ F)] [HasLimit (hs.functor.op ⋙ A ⋙ F)] :
    F.map (cofinalLimitIso s hs hc A).inv ≫ limit.post A F =
      limit.post (hs.functor.op ⋙ A) F ≫ (cofinalLimitIso s hs hc (A ⋙ F)).inv := by
  let eA := cofinalLimitIso s hs hc A
  let eF := cofinalLimitIso s hs hc (A ⋙ F)
  apply (cancel_mono eF.hom).1
  calc
    _ = F.map eA.inv ≫ (limit.post A F ≫ eF.hom) := Category.assoc _ _ _
    _ = F.map eA.inv ≫ (F.map eA.hom ≫ limit.post (hs.functor.op ⋙ A) F) := by
      rw [← originalLimitPost_cofinal_hom F s hs hc A]
    _ = limit.post (hs.functor.op ⋙ A) F := by
      rw [← Category.assoc, ← F.map_comp, eA.inv_hom_id, F.map_id, Category.id_comp]
    _ = _ := by
      rw [Category.assoc, eF.inv_hom_id, Category.comp_id]

/-- **Actual indexed original limit maps retain arbitrary functor postcomparison.**
Local setting: $C,D$ are arbitrary categories with independent universes, $F:C\to D$
is arbitrary and $A,B:\mathbb N^{op}\to C$ are inverse sequences.
All limits below are the actual chosen limits named in the hypotheses.
Write $p_{F,A}:F(\lim A)\to\lim(AF)$ for native limit.post;
for monotone cofinal $s$, $e_s^A:\lim A\cong\lim(s^*A)$ is the actual cofinal Iso.

Fix $C,D,F$ as above, monotone cofinal schedules $r,s$, inverse sequences $A,B$
and an actual indexed coefficient $f:r^*A\to s^*B$. Assume the eight chosen limits exist.
Let $L_{r,s}(f)=e_r^A.\mathrm{hom};\lim(f);e_s^B.\mathrm{inv}$ be the original indexed map.
Then $F(L_{r,s}(f));p_{F,B}=p_{F,A};L_{r,s}(Ff)$.
The actual schedules and chosen objects are retained, with no coefficient invertibility premise.

Source: derived here.
-/
theorem originalIndexedLimitPost_exchange (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s)
    (hcr : ∀ n, ∃ k, n ≤ r k) (hcs : ∀ n, ∃ k, n ≤ s k)
    {A B : ℕᵒᵖ ⥤ C} (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B)
    [HasLimit A] [HasLimit B] [HasLimit (hr.functor.op ⋙ A)] [HasLimit (hs.functor.op ⋙ B)]
    [HasLimit (A ⋙ F)] [HasLimit (B ⋙ F)]
    [HasLimit (hr.functor.op ⋙ A ⋙ F)] [HasLimit (hs.functor.op ⋙ B ⋙ F)] :
    F.map (indexedCofinalLimitMap r s hr hs hcr hcs f) ≫ limit.post B F =
      limit.post A F ≫ indexedCofinalLimitMap r s hr hs hcr hcs (Functor.whiskerRight f F) := by
  let er := cofinalLimitIso r hr hcr A
  let es := cofinalLimitIso s hs hcs B
  let erF := cofinalLimitIso r hr hcr (A ⋙ F)
  let esF := cofinalLimitIso s hs hcs (B ⋙ F)
  have hsF := originalLimitPost_cofinal_inv F s hs hcs B
  have hf := originalLimitPost_coefficient F f
  have hrF := originalLimitPost_cofinal_hom F r hr hcr A
  calc
    _ = F.map er.hom ≫ F.map (limMap f) ≫
        (F.map es.inv ≫ limit.post B F) := by
      simp only [indexedCofinalLimitMap, F.map_comp, Category.assoc]
    _ = F.map er.hom ≫ F.map (limMap f) ≫
        (limit.post (hs.functor.op ⋙ B) F ≫ esF.inv) := by
      exact congrArg (fun q => F.map er.hom ≫ F.map (limMap f) ≫ q) hsF
    _ = F.map er.hom ≫ limit.post (hr.functor.op ⋙ A) F ≫
        limMap (Functor.whiskerRight f F) ≫ esF.inv := by
      simpa only [Category.assoc] using
        congrArg (fun q => F.map er.hom ≫ q ≫ esF.inv) hf
    _ = limit.post A F ≫ erF.hom ≫ limMap (Functor.whiskerRight f F) ≫ esF.inv := by
      simpa only [Category.assoc] using
        congrArg (fun q => q ≫ limMap (Functor.whiskerRight f F) ≫ esF.inv) hrF
    _ = _ := by
      simp only [indexedCofinalLimitMap, Category.assoc]

end CategoryTheory.Limits
