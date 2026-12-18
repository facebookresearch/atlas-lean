/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodNormKernelCoherence
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordIntertwiner

/-!
# Reverse maps for repeated-word kernel and quotient models

Let `R` be a ring, `M,N` modules, and let `t : M ⟶ M`, `u : N ⟶ N`
intertwine a finite word `w : Fin d → (N ⟶ M)` by `u ≫ w i = w i ≫ t`.
The norm on both endpoints gives the reverse factorization of the repeated-word
relation. It induces a kernel projection and an epic quotient projection.

The forward norm maps and these reverse maps have norm composites. They need
not be mutually inverse, even when the forward kernel comparison is invertible
by the actual zero-left-limit criterion.

Source: native kernel/cokernel maps and the published finite-word norm factorization.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR vM uC vC

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {R : Type uR} [Ring R]

/-- **Norms of one endomorphism commute.** In a preadditive category `C`,
for `t : M ⟶ M` and natural numbers `d,k,e,l`, the actual norm maps satisfy
\[
 N_{d,k}(t)\,N_{e,l}(t)=N_{e,l}(t)\,N_{d,k}(t).
\]
No commutativity of the coefficient ring is required.

Source: native norm naturality applied to a norm endomorphism. -/
theorem normMap_comm {C : Type uC} [Category.{vC} C] [Preadditive C]
    {M : C} (t : M ⟶ M) (d k e l : ℕ) :
    normMap t d k ≫ normMap t e l = normMap t e l ≫ normMap t d k :=
  normMap_naturality t t (normMap t e l)
    (normMap_naturality t t t rfl e l).symm d k

/-- **The endpoint norm acts on the actual product module.** For modules
`M,N` over an arbitrary ring `R`, endomorphisms `t,u`, and `d,k : ℕ`, put
\[
 B_{d,k}(t,u)=N_{d,k}(t)\times N_{d,k}(u):M\times N\longrightarrow M\times N.
\]
This is the original module pair map.

Source: `PeriodTwo.pairMap` and the native norm maps. -/
def periodNormPair {M N : ModuleCat.{vM} R} (t : M ⟶ M) (u : N ⟶ N)
    (d k : ℕ) : PeriodTwo.middle M N ⟶ PeriodTwo.middle M N :=
  PeriodTwo.pairMap (normMap t d k) (normMap u d k)

/-- **The repeated-word relation factors through the endpoint norm.**
Let `R` be a ring, `M,N` modules, `d>0`, and `w : Fin d → (N ⟶ M)`.
For endomorphisms `t,u` with `u ≫ w i = w i ≫ t`, and any `k : ℕ`,
\[
 \rho_{dk}(\operatorname{repeat}_k w)=B_{d,k}(t,u)\,\rho_d(w).
\]
The intertwining conditions concern the actual word components.

Source: finite relation naturality and the published repeated-word factorization. -/
theorem finiteRelation_reverse_norm (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t) (k : ℕ) :
    finiteRelation M N t (d * k) (repeatedWord hd w k) =
      periodNormPair t u d k ≫ finiteRelation M N t d w := by
  rw [finiteRelation_repeatedWord]
  exact (finiteRelation_naturality t t d hd w w
    (normMap t d k) (normMap u d k)
    (normMap_naturality t t t rfl d k).symm
    (fun i => (normMap_naturality u t (w i) (hw i) d k).symm)).symm

/-- **The actual reverse kernel map uses the endpoint norm.**
For `R,M,N,t,u,d,w` as above and `k : ℕ`, the earned relation square gives
\[
 P_K:\ker\rho_{dk}(\operatorname{repeat}_k w)\longrightarrow\ker\rho_d(w).
\]
Its map on ambient modules is `B_{d,k}(t,u)`; no invertibility is assumed.

Source: native `kernel.map` and `finiteRelation_reverse_norm`. -/
def refinementKernelProjection (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t) (k : ℕ) :
    kernel (finiteRelation M N t (d * k) (repeatedWord hd w k)) ⟶
      kernel (finiteRelation M N t d w) :=
  kernel.map _ _ (periodNormPair t u d k) (𝟙 M)
    (by rw [Category.comp_id, finiteRelation_reverse_norm M N t u d hd w hw k])

/-- **The kernel projection retains the ambient norm readout.**
For an arbitrary ring `R`, modules `M,N`, a positive word length `d`,
intertwining `t,u,w`, and any `k : ℕ`,
\[
 P_K\,\iota_d=\iota_{dk}\,B_{d,k}(t,u).
\]
Both inclusions are the native chosen kernel inclusions.

Source: the native kernel-map characteristic. -/
@[reassoc] theorem refinementKernelProjection_ι (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t) (k : ℕ) :
    refinementKernelProjection M N t u d hd w hw k ≫
        kernel.ι (finiteRelation M N t d w) =
      kernel.ι (finiteRelation M N t (d * k) (repeatedWord hd w k)) ≫
        periodNormPair t u d k := by
  simp only [refinementKernelProjection, kernel.map, kernel.lift_ι]

/-- **The actual repeated-word quotient projects to the original quotient.**
For modules over an arbitrary ring, a positive finite word `w`, and
intertwining endomorphisms `t,u`, the actual relation square gives
\[
 P_Q:\operatorname{coker}\rho_{dk}(\operatorname{repeat}_k w)
       \longrightarrow\operatorname{coker}\rho_d(w).
\]
The map on quotient representatives in `M` is the identity.

Source: native `cokernel.map` and the earned reverse relation square. -/
def refinementQuotientProjection (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t) (k : ℕ) :
    cokernel (finiteRelation M N t (d * k) (repeatedWord hd w k)) ⟶
      cokernel (finiteRelation M N t d w) :=
  cokernel.map _ _ (periodNormPair t u d k) (𝟙 M)
    (by rw [Category.comp_id, finiteRelation_reverse_norm M N t u d hd w hw k])

/-- **Quotient representatives are unchanged by reverse projection.**
For a positive finite word over an arbitrary ring and the actual endpoint
intertwining data, with no restriction on `k`,
\[
 \pi_{dk}\,P_Q=\pi_d.
\]
The equality uses the original chosen cokernel projections.

Source: the native cokernel-map characteristic. -/
@[reassoc] theorem π_refinementQuotientProjection (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t) (k : ℕ) :
    cokernel.π (finiteRelation M N t (d * k) (repeatedWord hd w k)) ≫
        refinementQuotientProjection M N t u d hd w hw k =
      cokernel.π (finiteRelation M N t d w) := by
  simp only [refinementQuotientProjection, cokernel.map, cokernel.π_desc,
    Category.id_comp]

/-- **Every reverse quotient projection is epic.** For an arbitrary ring,
modules `M,N`, a word of length `d>0`, and actual `t,u` intertwining the word,
\[
 \operatorname{Epi}(P_Q)
\]
for every `k : ℕ`. No monomorphism or invertibility of the norm is needed.

Source: the native epic cokernel projection and unchanged representatives. -/
theorem refinementQuotientProjection_epi (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t) (k : ℕ) :
    Epi (refinementQuotientProjection M N t u d hd w hw k) := by
  constructor
  intro Z f g h
  apply (cancel_epi (cokernel.π (finiteRelation M N t d w))).1
  calc
    cokernel.π (finiteRelation M N t d w) ≫ f =
        cokernel.π (finiteRelation M N t (d * k) (repeatedWord hd w k)) ≫
          (refinementQuotientProjection M N t u d hd w hw k ≫ f) := by
      rw [← Category.assoc, π_refinementQuotientProjection]
    _ = cokernel.π (finiteRelation M N t (d * k) (repeatedWord hd w k)) ≫
          (refinementQuotientProjection M N t u d hd w hw k ≫ g) :=
      congrArg (fun v => cokernel.π
        (finiteRelation M N t (d * k) (repeatedWord hd w k)) ≫ v) h
    _ = cokernel.π (finiteRelation M N t d w) ≫ g := by
      rw [← Category.assoc, π_refinementQuotientProjection]

/-- **Forward then reverse kernel comparison is the ambient norm.**
For modules over an arbitrary ring and a positive finite word with actual
endpoint intertwining, the published forward kernel map `I_K` satisfies
\[
 (I_K P_K)\,\iota_d=\iota_d B_{d,k}(t,u).
\]
This describes the actual composite instead of asserting that it is an identity.

Source: the two native kernel inclusion characteristics. -/
theorem refinementKernel_forward_reverse_ι (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t) (k : ℕ) :
    (refinementKernelMap M N t d hd w k ≫
        refinementKernelProjection M N t u d hd w hw k) ≫
        kernel.ι (finiteRelation M N t d w) =
      kernel.ι (finiteRelation M N t d w) ≫ periodNormPair t u d k := by
  rw [Category.assoc, refinementKernelProjection_ι, ← Category.assoc,
    refinementKernelMap_ι]

/-- **Reverse then forward kernel comparison has the refined norm readout.**
For modules over an arbitrary ring and a positive finite word with actual
endpoint intertwining, on the repeated-word kernel one has
\[
 (P_K I_K)\,\iota_{dk}=\iota_{dk}B_{d,k}(t,u).
\]
The ambient norm, rather than an assumed inverse, controls this composite.

Source: native kernel characteristics of both maps. -/
theorem refinementKernel_reverse_forward_ι (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t) (k : ℕ) :
    (refinementKernelProjection M N t u d hd w hw k ≫
        refinementKernelMap M N t d hd w k) ≫
        kernel.ι (finiteRelation M N t (d * k) (repeatedWord hd w k)) =
      kernel.ι (finiteRelation M N t (d * k) (repeatedWord hd w k)) ≫
        periodNormPair t u d k := by
  rw [Category.assoc, refinementKernelMap_ι, refinementKernelProjection_ι]

/-- **Forward then reverse quotient comparison is the original norm action.**
For a positive finite word over an arbitrary ring, with intertwining `t,u`,
the published forward quotient map `I_Q` and reverse projection satisfy
\[
 \pi_d(I_QP_Q)=N_{d,k}(t)\,\pi_d.
\]
The equation holds for every quotient representative.

Source: the original forward and reverse cokernel characteristics. -/
theorem refinementQuotient_forward_reverse_π (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t) (k : ℕ) :
    cokernel.π (finiteRelation M N t d w) ≫
        (refinementQuotientMap M N t d hd w k ≫
          refinementQuotientProjection M N t u d hd w hw k) =
      normMap t d k ≫ cokernel.π (finiteRelation M N t d w) := by
  rw [← Category.assoc, π_refinementQuotientMap, Category.assoc,
    π_refinementQuotientProjection]

/-- **Reverse then forward quotient comparison is the refined norm action.**
For the repeated word over an arbitrary ring and actual intertwining `t,u`,
\[
 \pi_{dk}(P_QI_Q)=N_{d,k}(t)\,\pi_{dk}.
\]
Thus an epic projection can coexist with a noninvertible norm action.

Source: native cokernel projection characteristics. -/
theorem refinementQuotient_reverse_forward_π (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t) (k : ℕ) :
    cokernel.π (finiteRelation M N t (d * k) (repeatedWord hd w k)) ≫
        (refinementQuotientProjection M N t u d hd w hw k ≫
          refinementQuotientMap M N t d hd w k) =
      normMap t d k ≫
        cokernel.π (finiteRelation M N t (d * k) (repeatedWord hd w k)) := by
  rw [← Category.assoc, π_refinementQuotientProjection, π_refinementQuotientMap]

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
