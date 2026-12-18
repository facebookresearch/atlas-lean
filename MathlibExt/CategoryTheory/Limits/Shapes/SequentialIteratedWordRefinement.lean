/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordQuotientNaturality
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodNormComposition

/-!
# Canonical comparisons for two successive word refinements

Repeating a positive word first `k` times and then `l` times gives the same
relation as repeating it `k*l` times. The equality is proved from the actual
norm factorization and norm composition, avoiding dependent identifications of
finite word-index types. Native kernel and cokernel maps then give the canonical
comparisons and the forward and reverse quotient composition laws.

Source: published repeated-word factorization and native kernel/cokernel comparisons.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {R : Type uR} [Ring R]

/-- **The actual twice-repeated relation.** For modules `M,N` over a ring,
an endomorphism `t`, a word `w` of length `d>0`, and `k>0`, define
\[
 \rho_{(dk)l}\bigl(\operatorname{repeat}_l(\operatorname{repeat}_k w)\bigr).
\]
The second repetition is performed on the actual word of length `dk`.
The final multiplier `l` may be zero.

Source: the original finite relation and repeatedWord construction. -/
def iteratedWordRelation (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (k : ℕ) (hk : 0 < k) (l : ℕ) : PeriodTwo.middle M N ⟶ M :=
  finiteRelation M N t ((d * k) * l)
    (repeatedWord (Nat.mul_pos hd hk) (repeatedWord hd w k) l)

/-- **Iterated and flattened word refinements have the same actual relation.**
For modules over an arbitrary ring, `t`, `d>0`, a word `w`, `k>0` and `l : ℕ`,
\[
 \rho_{(dk)l}(\operatorname{repeat}_l\operatorname{repeat}_k w)
 =\rho_{d(kl)}(\operatorname{repeat}_{kl}w).
\]
The equality uses `N_{d,kl}(t)=N_{d,k}(t)N_{dk,l}(t)`.

Source: the two actual repeated-word factorizations and normMap_comp. -/
theorem iteratedWordRelation_eq (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (k : ℕ) (hk : 0 < k) (l : ℕ) :
    iteratedWordRelation M N t d hd w k hk l =
      finiteRelation M N t (d * (k * l)) (repeatedWord hd w (k * l)) := by
  rw [iteratedWordRelation, finiteRelation_repeatedWord,
    finiteRelation_repeatedWord, finiteRelation_repeatedWord,
    Category.assoc, normMap_comp t d k l]

/-- **The native kernel comparison for iterated and flattened relations.**
For `R,M,N,t,d,w,k,l` with `d,k>0`, the proved relation equality gives
\[
 J_K:\ker\rho_{(dk)l}\longrightarrow\ker\rho_{d(kl)}.
\]
The comparison is invertible and has identity maps on the two ambient modules.
No kernel-model isomorphism is supplied as an input.

Source: native kernel.mapIso on the earned identity square. -/
def iteratedWordKernelIso (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (k : ℕ) (hk : 0 < k) (l : ℕ) :
    kernel (iteratedWordRelation M N t d hd w k hk l) ≅
      kernel (finiteRelation M N t (d * (k * l)) (repeatedWord hd w (k * l))) :=
  kernel.mapIso _ _ (Iso.refl _) (Iso.refl _)
    (by simpa only [Iso.refl_hom, Category.comp_id, Category.id_comp] using
      iteratedWordRelation_eq M N t d hd w k hk l)

/-- **The iterated kernel comparison preserves the original ambient element.**
For positive `d,k`, a finite word over a ring, and `l : ℕ`,
\[
 J_K\,\iota_{d(kl)}=\iota_{(dk)l}.
\]
Both arrows are the native chosen kernel inclusions into `M × N`.

Source: the native kernel lift characteristic. -/
@[reassoc] theorem iteratedWordKernelIso_hom_ι
    (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (k : ℕ) (hk : 0 < k) (l : ℕ) :
    (iteratedWordKernelIso M N t d hd w k hk l).hom ≫
        kernel.ι (finiteRelation M N t (d * (k * l)) (repeatedWord hd w (k * l))) =
      kernel.ι (iteratedWordRelation M N t d hd w k hk l) := by
  simp only [iteratedWordKernelIso, kernel.mapIso, kernel.map, kernel.lift_ι,
    Iso.refl_hom, Category.comp_id]

/-- **The native quotient comparison for iterated and flattened relations.**
For `R,M,N,t,d,w,k,l` with `d,k>0`, the earned identity square yields
\[
 J_Q:\operatorname{coker}\rho_{(dk)l}\cong
       \operatorname{coker}\rho_{d(kl)}.
\]
Its map on ambient quotient representatives in `M` is the identity.

Source: native cokernel.mapIso on the proved relation equality. -/
def iteratedWordQuotientIso (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (k : ℕ) (hk : 0 < k) (l : ℕ) :
    cokernel (iteratedWordRelation M N t d hd w k hk l) ≅
      cokernel (finiteRelation M N t (d * (k * l)) (repeatedWord hd w (k * l))) :=
  cokernel.mapIso _ _ (Iso.refl _) (Iso.refl _)
    (by simpa only [Iso.refl_hom, Category.comp_id, Category.id_comp] using
      iteratedWordRelation_eq M N t d hd w k hk l)

/-- **Flattening retains the actual quotient representative.**
For a finite word over a ring, positive `d,k` and `l : ℕ`,
\[
 \pi_{(dk)l}\,J_Q=\pi_{d(kl)}.
\]
The equation is on the original chosen cokernel projections.

Source: native cokernel descent characteristic. -/
@[reassoc] theorem π_iteratedWordQuotientIso_hom
    (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (k : ℕ) (hk : 0 < k) (l : ℕ) :
    cokernel.π (iteratedWordRelation M N t d hd w k hk l) ≫
        (iteratedWordQuotientIso M N t d hd w k hk l).hom =
      cokernel.π (finiteRelation M N t (d * (k * l)) (repeatedWord hd w (k * l))) := by
  simp only [iteratedWordQuotientIso, cokernel.mapIso, cokernel.map,
    cokernel.π_desc, Iso.refl_hom, Category.id_comp]

/-- **Unflattening retains the actual quotient representative.**
For positive `d,k`, a finite word over a ring and any `l`,
\[
 \pi_{d(kl)}\,J_Q^{-1}=\pi_{(dk)l}.
\]
The inverse comparison is the same native identity-square comparison.

Source: the forward representative law and the actual inverse identity. -/
@[reassoc] theorem π_iteratedWordQuotientIso_inv
    (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (k : ℕ) (hk : 0 < k) (l : ℕ) :
    cokernel.π (finiteRelation M N t (d * (k * l)) (repeatedWord hd w (k * l))) ≫
        (iteratedWordQuotientIso M N t d hd w k hk l).inv =
      cokernel.π (iteratedWordRelation M N t d hd w k hk l) := by
  calc
    _ = (cokernel.π (iteratedWordRelation M N t d hd w k hk l) ≫
          (iteratedWordQuotientIso M N t d hd w k hk l).hom) ≫
          (iteratedWordQuotientIso M N t d hd w k hk l).inv := by
      rw [π_iteratedWordQuotientIso_hom]
    _ = _ := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The two forward kernel refinements equal the flattened refinement.**
For a positive word of length `d` over a ring, `k>0` and any `l`, let
`I_k,I_l,I_{kl}` be the published identity-on-ambient kernel refinements. Then
\[
 (I_k I_l)J_K=I_{kl}.
\]
No zero-left-limit hypothesis is needed for this kernel-map equality.

Source: the three actual kernel inclusions and the flattening characteristic. -/
theorem iterated_refinementKernelMap_comp (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (k : ℕ) (hk : 0 < k) (l : ℕ) :
    (refinementKernelMap M N t d hd w k ≫
        refinementKernelMap M N t (d * k) (Nat.mul_pos hd hk)
          (repeatedWord hd w k) l) ≫
        (iteratedWordKernelIso M N t d hd w k hk l).hom =
      refinementKernelMap M N t d hd w (k * l) := by
  apply (cancel_mono (kernel.ι
    (finiteRelation M N t (d * (k * l)) (repeatedWord hd w (k * l))))).1
  rw [Category.assoc, iteratedWordKernelIso_hom_ι, Category.assoc,
    refinementKernelMap_ι, refinementKernelMap_ι, refinementKernelMap_ι]

/-- **The two forward quotient norm maps equal the flattened refinement.**
For a positive word over a ring and positive first multiplier `k`, the actual
forward quotient maps satisfy, for every `l : ℕ`,
\[
 (I^Q_k I^Q_l)J_Q=I^Q_{kl}.
\]
The norm composition is retained on every original representative in `M`.

Source: published quotient characteristics and the native norm composition law. -/
theorem iterated_refinementQuotientMap_comp (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (k : ℕ) (hk : 0 < k) (l : ℕ) :
    (refinementQuotientMap M N t d hd w k ≫
        refinementQuotientMap M N t (d * k) (Nat.mul_pos hd hk)
          (repeatedWord hd w k) l) ≫
        (iteratedWordQuotientIso M N t d hd w k hk l).hom =
      refinementQuotientMap M N t d hd w (k * l) := by
  apply (cancel_epi (cokernel.π (finiteRelation M N t d w))).1
  calc
    _ = normMap t d k ≫
        ((cokernel.π (finiteRelation M N t (d * k) (repeatedWord hd w k)) ≫
          refinementQuotientMap M N t (d * k) (Nat.mul_pos hd hk)
            (repeatedWord hd w k) l) ≫
          (iteratedWordQuotientIso M N t d hd w k hk l).hom) := by
      rw [← Category.assoc, ← Category.assoc, π_refinementQuotientMap]
      simp only [Category.assoc]
    _ = normMap t d k ≫ normMap t (d * k) l ≫
        (cokernel.π (iteratedWordRelation M N t d hd w k hk l) ≫
          (iteratedWordQuotientIso M N t d hd w k hk l).hom) := by
      rw [π_refinementQuotientMap]
      simp only [iteratedWordRelation, Category.assoc]
    _ = normMap t d (k * l) ≫ cokernel.π
        (finiteRelation M N t (d * (k * l)) (repeatedWord hd w (k * l))) := by
      rw [π_iteratedWordQuotientIso_hom,
        ← Category.assoc (normMap t d k) (normMap t (d * k) l),
        ← normMap_comp t d k l]
    _ = _ := (π_refinementQuotientMap M N t d hd w (k * l)).symm

/-- **Reverse quotient projections compose after canonical unflattening.**
For an arbitrary ring, positive word `w`, actual intertwining `t,u`, positive
`k` and any `l`, the original quotient projections satisfy
\[
 J_Q^{-1}P^Q_lP^Q_k=P^Q_{kl}.
\]
All three maps retain the identity on ambient representatives; no norm is assumed
invertible or monic.

Source: actual quotient projection characteristics and canonical unflattening. -/
theorem iterated_refinementQuotientProjection_comp (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t)
    (k : ℕ) (hk : 0 < k) (l : ℕ) :
    (iteratedWordQuotientIso M N t d hd w k hk l).inv ≫
        refinementQuotientProjection M N t u (d * k) (Nat.mul_pos hd hk)
          (repeatedWord hd w k)
          (fun i => hw ⟨i.val % d, Nat.mod_lt _ hd⟩) l ≫
        refinementQuotientProjection M N t u d hd w hw k =
      refinementQuotientProjection M N t u d hd w hw (k * l) := by
  apply (cancel_epi (cokernel.π
    (finiteRelation M N t (d * (k * l)) (repeatedWord hd w (k * l))))).1
  calc
    _ = cokernel.π (iteratedWordRelation M N t d hd w k hk l) ≫
        (refinementQuotientProjection M N t u (d * k) (Nat.mul_pos hd hk)
          (repeatedWord hd w k) (fun i => hw ⟨i.val % d, Nat.mod_lt _ hd⟩) l ≫
          refinementQuotientProjection M N t u d hd w hw k) := by
      rw [← Category.assoc, π_iteratedWordQuotientIso_inv]
    _ = cokernel.π (finiteRelation M N t (d * k) (repeatedWord hd w k)) ≫
        refinementQuotientProjection M N t u d hd w hw k := by
      rw [← Category.assoc]
      change (cokernel.π (finiteRelation M N t ((d * k) * l)
        (repeatedWord (Nat.mul_pos hd hk) (repeatedWord hd w k) l)) ≫ _) ≫ _ = _
      rw [π_refinementQuotientProjection]
    _ = cokernel.π (finiteRelation M N t d w) := by
      rw [π_refinementQuotientProjection]
    _ = _ := (π_refinementQuotientProjection M N t u d hd w hw (k * l)).symm

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
