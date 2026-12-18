/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialWordCompletionCoefficients

/-!
# Actual identity-endomorphism zero-word refinement controls

For the literal identity endomorphism and zero word, the actual finite relation
vanishes. Native quotient descent gives its quotient isomorphism with the
original module. The reverse projection is invertible, while the forward
refinement acts by the actual repetition norm. This case also gives a nonzero
ambient completion map whenever the original module is nonzero.

Source: the actual finite relation, native cokernel descent and norm characteristics.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {R : Type uR} [Ring R]

/-- **The literal identity endomorphism and zero word have zero relation.**
For modules `M,N` over an arbitrary ring and every `d : ℕ`,
\[
 \rho_d(1_M,0)=0:M\times N\longrightarrow M.
\]
The power of the identity and every original word component are computed in
the actual relation; no zero-relation premise is assumed.

Source: the native finiteRelation expression. -/
theorem finiteRelation_identity_zero_word (M N : ModuleCat.{vM} R) (d : ℕ) :
    finiteRelation M N (𝟙 M) d (fun _ : Fin d => 0) = 0 := by
  have hi : ((End.of (𝟙 M)) ^ d).asHom = 𝟙 M := by
    change ((1 : End M) ^ d).asHom = 𝟙 M
    rw [one_pow]
    rfl
  simp only [finiteRelation, hi, sub_self, zero_comp, comp_zero,
    Finset.sum_const_zero]

/-- **The actual identity/zero-word quotient is the original module.**
For modules over an arbitrary ring and any length `d`, native quotient
descent of the proved zero relation constructs
\[
 E_d:\operatorname{coker}\rho_d(1_M,0)\cong M.
\]
The inverse is the original chosen cokernel projection.

Source: native cokernel.desc and its epic projection characteristic. -/
def identityZeroWordQuotientIso (M N : ModuleCat.{vM} R) (d : ℕ) :
    cokernel (finiteRelation M N (𝟙 M) d (fun _ : Fin d => 0)) ≅ M where
  hom := cokernel.desc _ (𝟙 M)
    (by rw [finiteRelation_identity_zero_word, zero_comp])
  inv := cokernel.π _
  hom_inv_id := by
    apply (cancel_epi (cokernel.π
      (finiteRelation M N (𝟙 M) d (fun _ : Fin d => 0)))).1
    rw [← Category.assoc, cokernel.π_desc, Category.id_comp, Category.comp_id]
  inv_hom_id := cokernel.π_desc _ _ _

/-- **The identity/zero-word chart retains every original quotient representative.**
For modules over a ring and `d : ℕ`,
\[
 \pi_d E_d=1_M.
\]
This is the inverse identity of the actually constructed native quotient isomorphism.

Source: native cokernel projection characteristic. -/
@[reassoc] theorem π_identityZeroWordQuotientIso (M N : ModuleCat.{vM} R) (d : ℕ) :
    cokernel.π (finiteRelation M N (𝟙 M) d (fun _ : Fin d => 0)) ≫
        (identityZeroWordQuotientIso M N d).hom = 𝟙 M :=
  (identityZeroWordQuotientIso M N d).inv_hom_id

/-- **The reverse zero-word projection is the identity through the native charts.**
For modules over a ring, positive length `d`, any endomorphism `u : N ⟶ N`,
and every `k : ℕ`,
\[
 P_Q=E_{dk}\,E_d^{-1}.
\]
The zero letters automatically satisfy the actual structural intertwining condition.
No invertibility of a norm is assumed.

Source: the actual reverse quotient representative characteristic. -/
theorem identityZeroWordProjection_eq (M N : ModuleCat.{vM} R)
    (u : N ⟶ N) (d : ℕ) (hd : 0 < d) (k : ℕ) :
    refinementQuotientProjection M N (𝟙 M) u d hd (fun _ : Fin d => 0)
        (by intro i; simp) k =
      (identityZeroWordQuotientIso M N (d * k)).hom ≫
        (identityZeroWordQuotientIso M N d).inv := by
  apply (cancel_epi (cokernel.π
    (finiteRelation M N (𝟙 M) (d * k) (repeatedWord hd (fun _ : Fin d => 0) k)))).1
  rw [π_refinementQuotientProjection, ← Category.assoc,
    π_identityZeroWordQuotientIso, Category.id_comp]
  rfl

/-- **Every actual reverse identity/zero-word projection is invertible.**
For modules over a ring, positive `d`, arbitrary auxiliary `u`, and any `k`,
\[
 \operatorname{IsIso}(P_Q).
\]
The proved identity chart formula, rather than a norm-invertibility premise,
earns this isomorphism property.

Source: identityZeroWordProjection_eq and native isomorphism composition. -/
theorem identityZeroWordProjection_isIso (M N : ModuleCat.{vM} R)
    (u : N ⟶ N) (d : ℕ) (hd : 0 < d) (k : ℕ) :
    IsIso (refinementQuotientProjection M N (𝟙 M) u d hd (fun _ : Fin d => 0)
      (by intro i; simp) k) := by
  rw [identityZeroWordProjection_eq]
  infer_instance

/-- **The forward zero-word refinement is the actual norm through the native charts.**
For modules over a ring, positive `d` and `k : ℕ`, the published forward
quotient refinement satisfies
\[
 E_d^{-1}I_QE_{dk}=N_{d,k}(1_M).
\]
This retains the original forward norm map on the original module.

Source: the published forward quotient characteristic and native zero-word chart. -/
theorem identityZeroWordForward_norm (M N : ModuleCat.{vM} R)
    (d : ℕ) (hd : 0 < d) (k : ℕ) :
    (identityZeroWordQuotientIso M N d).inv ≫
        refinementQuotientMap M N (𝟙 M) d hd (fun _ : Fin d => 0) k ≫
        (identityZeroWordQuotientIso M N (d * k)).hom = normMap (𝟙 M) d k := by
  change cokernel.π (finiteRelation M N (𝟙 M) d (fun _ : Fin d => 0)) ≫ _ ≫ _ = _
  rw [← Category.assoc, π_refinementQuotientMap, Category.assoc,
    π_identityZeroWordQuotientIso, Category.comp_id]

/-- **The actual identity norm for two repetitions is doubling.**
For a module over an arbitrary ring and any `d : ℕ`,
\[
 N_{d,2}(1_M)=2\,1_M.
\]
This is natural-number scalar multiplication in the original additive Hom group.

Source: normMap_two and the original identity endomorphism power. -/
theorem normMap_identity_two (M : ModuleCat.{vM} R) (d : ℕ) :
    normMap (𝟙 M) d 2 = (2 : ℕ) • 𝟙 M := by
  have hi : ((End.of (𝟙 M)) ^ d).asHom = 𝟙 M := by
    change ((1 : End M) ^ d).asHom = 𝟙 M
    rw [one_pow]
    rfl
  rw [normMap_two, hi]
  exact (two_nsmul (𝟙 M)).symm

/-- **A nonzero original module has a nonzero actual zero-word completion map.**
For modules over a ring, positive `d`, arbitrary auxiliary endomorphism `u`,
and an actual nonzero object `M`,
\[
 \widehat\pi:M\longrightarrow\lim Q(1_M,0)\quad\text{is nonzero}.
\]
The original stage-zero quotient chart detects the identity of `M`.
No completeness or injectivity outcome is assumed.

Source: the native completion projection and actual zero-word quotient chart. -/
theorem identityZeroWordCompletion_ne_zero (M N : ModuleCat.{vM} R)
    (u : N ⟶ N) (d : ℕ) (hd : 0 < d) (hM : ¬ IsZero M) :
    refinedWordCompletionMap M N (𝟙 M) u d hd (fun _ : Fin d => 0)
      (by intro i; simp) ≠ 0 := by
  intro h
  have hp := refinedWordCompletionMap_π M N (𝟙 M) u d hd (fun _ : Fin d => 0)
    (by intro i; simp) 0
  simp only [dyadicWordMultiplicity, Nat.mul_one, repeatedWord] at hp
  rw [h, zero_comp] at hp
  have he := π_identityZeroWordQuotientIso M N d
  rw [← hp, zero_comp] at he
  exact hM ((IsZero.iff_id_eq_zero M).2 he.symm)

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
