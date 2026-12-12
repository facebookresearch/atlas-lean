/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Impredicative invariants without a later are inconsistent

Assertions form a frame that is also a unital commutative quantale, with an affine separating
product. `IsPersistenceModality` and `IsStrongUpdate` spell out the laws of a persistence modality
and of a strong update modality.

## Main results

`Cslib.Logic.SeparationLogic.impredicative_invariants_paradox`: invariants that can be opened
without a later modality, together with start and finish tokens, derive a mask-1 update of
falsity from truth.

The proof follows the source: it defines saved propositions from the invariants and the tokens,
shows that they can be allocated and that two saved propositions with the same name transfer a
persistent proof from one to the other, and then applies this to the assertion stating that the
saved proposition under its own name entails an update of falsity.

## References

- R. Jung, R. Krebbers, J.-H. Jourdan, A. Bizjak, L. Birkedal and D. Dreyer, *Iris from the
  ground up: a modular foundation for higher-order concurrent separation logic*, Journal of
  Functional Programming 28, e20 (2018), §8.2, Theorem 9,
  https://doi.org/10.1017/S0956796818000151.
- Iris Team, *The Iris 3.1 documentation* (April 29, 2019), §11.1 (Definition 23, Lemma 2 and
  Theorem 3) and §11.2 (Theorem 4, Definition 24 and Lemmas 3–4),
  https://plv.mpi-sws.org/iris/appendix-3.1.pdf.
-/

@[expose] public section

namespace Cslib.Logic.SeparationLogic

/-- On a frame with commutative monoid product `*`, `IsPersistenceModality box` means that the order
endomorphism `box` satisfies `box P ≤ P`, `box P ≤ box (box P)` and `box P ⊓ Q ≤ box P * Q` for all
`P,Q`, and `box (sInf s) = sInf (box '' s)` and `box (sSup s) ≤ sSup (box '' s)` for every set `s`.

Source: Iris Team, *The Iris 3.1 Documentation* (29 April 2019), §5.3, laws for the persistence
modality in affine separation logic, https://plv.mpi-sws.org/iris/appendix-3.1.pdf. -/
public def IsPersistenceModality {iProp : Type*} [Order.Frame iProp] [CommMonoid iProp]
    (box : iProp →o iProp) : Prop :=
  (∀ P, box P ≤ P) ∧
  (∀ P, box P ≤ box (box P)) ∧
  (∀ s : Set iProp, box (sInf s) = sInf (box '' s)) ∧
  (∀ s : Set iProp, box (sSup s) ≤ sSup (box '' s)) ∧
  (∀ P Q, box P ⊓ Q ≤ box P * Q)

/-- On a preorder with multiplication `*`, `IsStrongUpdate U` means that the order endomorphism `U`
satisfies `P ≤ U P` and `U (U P) ≤ U P` for every `P`, and `U P * Q ≤ U (P * Q)` for every `P,Q`.

Source: Iris Team, *The Iris 3.1 Documentation* (29 April 2019), §5.3, UPD-MONO, UPD-INTRO,
UPD-TRANS and UPD-FRAME in affine separation logic, https://plv.mpi-sws.org/iris/appendix-3.1.pdf.
-/
public def IsStrongUpdate {iProp : Type*} [Preorder iProp] [Mul iProp]
    (update : iProp →o iProp) : Prop :=
  (∀ P, P ≤ update P) ∧
  (∀ P, update (update P) ≤ update P) ∧
  (∀ P Q, update P * Q ≤ update (P * Q))

/-- **Impredicative invariants paradox.** In an affine frame with a unital commutative quantale
product and a persistence operator, let `U₀` and `U₁` be strong updates with `U₀ P ≤ U₁ P` for every
`P`. For types `I` and `G`, take `inv : I → iProp → iProp` and `S F : G → iProp`. Assume
`P ≤ U₁ (⨆ i, inv i P)`, `inv i P ≤ box (inv i P)`, and that `P * Q ≤ U₀ (P * R)` implies
`inv i P * Q ≤ U₁ R`, for all indicated assertions and names. Assume `⊤ ≤ U₀ (⨆ g, S g)` and, for
every `g`, `S g ≤ U₀ (F g)`, `S g * F g ≤ ⊥` and `F g ≤ F g * F g`. Then `⊤ ≤ U₁ ⊥`.

Here `≤` is entailment, `⊤` and `⊥` are logical true and false, `*` is separating conjunction,
and `1` is its unit. A frame supplies intuitionistic implication and arbitrary quantification
by meets and joins, including quantification over `iProp`; the commutative quantale supplies
separating implication. The hypothesis `haffine` is the source's affine BI convention,
allowing resources to be discarded and identifying `1` with `⊤` in this algebraic model.
Persistence and strong-update rules are written out in `IsPersistenceModality` and
`IsStrongUpdate`.

Sources: R. Jung, R. Krebbers, J.-H. Jourdan, A. Bizjak, L. Birkedal and D. Dreyer,
*Iris from the ground up: a modular foundation for higher-order concurrent separation logic*,
Journal of Functional Programming 28, e20 (2018), §8.2, Theorem 9,
https://doi.org/10.1017/S0956796818000151; *The Iris 3.1 documentation* (April 29, 2019),
§11.2, Theorem 4, Definition 24 and Lemmas 3–4, with its laws of affine bunched implications
and persistence, https://plv.mpi-sws.org/iris/appendix-3.1.pdf. -/
public theorem impredicative_invariants_paradox {iProp I G : Type*}
    [Order.Frame iProp] [CommMonoid iProp] [IsQuantale iProp]
    (haffine : ∀ P Q : iProp, P * Q ≤ P)
    (box : iProp →o iProp) (hbox : IsPersistenceModality box)
    (update : Fin 2 → iProp →o iProp) (hupdate : ∀ m, IsStrongUpdate (update m))
    (hweaken : ∀ P, update 0 P ≤ update 1 P)
    (inv : I → iProp → iProp) (S F : G → iProp)
    (hinv_alloc : ∀ P, P ≤ update 1 (⨆ ι, inv ι P))
    (hinv_persist : ∀ ι P, inv ι P ≤ box (inv ι P))
    (hinv_open : ∀ ι P Q R, P * Q ≤ update 0 (P * R) →
      inv ι P * Q ≤ update 1 R)
    (hstart_alloc : ⊤ ≤ update 0 (⨆ γ, S γ))
    (hstart_finish : ∀ γ, S γ ≤ update 0 (F γ))
    (hstart_not_finished : ∀ γ, S γ * F γ ≤ ⊥)
    (hfinished_dup : ∀ γ, F γ ≤ F γ * F γ) :
    ⊤ ≤ update 1 ⊥ := by
  obtain ⟨hbox_le, hbox_idem, hbox_sInf, -, hbox_mul⟩ := hbox
  have intro0 : ∀ P, P ≤ update 0 P := (hupdate 0).1
  have frame0 : ∀ P Q, update 0 P * Q ≤ update 0 (P * Q) := (hupdate 0).2.2
  have mono1 : ∀ {P Q : iProp}, P ≤ Q → update 1 P ≤ update 1 Q := fun h => (update 1).monotone h
  have bind1 : ∀ {P Q : iProp}, P ≤ update 1 Q → update 1 P ≤ update 1 Q :=
    fun h => (mono1 h).trans ((hupdate 1).2.1 _)
  have frame1 : ∀ P Q : iProp, Q * update 1 P ≤ update 1 (Q * P) := fun P Q => by
    rw [mul_comm Q (update 1 P), mul_comm Q P]
    exact (hupdate 1).2.2 P Q
  have mul_le_right : ∀ P Q : iProp, P * Q ≤ Q := fun P Q => by
    rw [mul_comm]
    exact haffine Q P
  -- A persistent conjunct can be traded for a separating one.
  have pers_inf_le_mul : ∀ X Y : iProp, X ≤ box X → X ⊓ Y ≤ X * Y := fun X Y hX =>
    (inf_le_inf_right Y hX).trans ((hbox_mul X Y).trans (mul_le_mul' (hbox_le X) le_rfl))
  have box_inf : ∀ P Q : iProp, box (P ⊓ Q) = box P ⊓ box Q := fun P Q => by
    simpa [sInf_pair, Set.image_pair] using hbox_sInf {P, Q}
  -- Saved propositions, defined from the invariants and the tokens.
  let saved : G → iProp → iProp := fun γ P => ⨆ ι, inv ι (S γ ⊔ F γ * box P)
  have saved_pers : ∀ γ P, saved γ P ≤ box (saved γ P) := fun γ P =>
    iSup_le fun ι => (hinv_persist ι _).trans
      (box.monotone (le_iSup (fun ι => inv ι (S γ ⊔ F γ * box P)) ι))
  have saved_alloc : ∀ Φ : G → iProp, ⊤ ≤ update 1 (⨆ γ, saved γ (Φ γ)) := fun Φ =>
    (hstart_alloc.trans (hweaken _)).trans (bind1 (iSup_le fun γ =>
      le_sup_left.trans ((hinv_alloc _).trans
        (mono1 (le_iSup (fun γ => saved γ (Φ γ)) γ)))))
  -- Opening the first invariant initializes it and yields the finished token.
  have open_first : ∀ γ P, saved γ P * box P ≤ update 1 (F γ) := by
    intro γ P
    rw [Quantale.iSup_mul_distrib]
    refine iSup_le fun ι => hinv_open ι _ _ _ ?_
    have key : F γ * box P ≤ (S γ ⊔ F γ * box P) * F γ :=
      calc F γ * box P ≤ F γ * F γ * box P := mul_le_mul' (hfinished_dup γ) le_rfl
        _ = F γ * box P * F γ := mul_right_comm _ _ _
        _ ≤ (S γ ⊔ F γ * box P) * F γ := mul_le_mul' le_sup_right le_rfl
    rw [Quantale.sup_mul_distrib]
    refine sup_le ?_ ((haffine _ _).trans (key.trans (intro0 _)))
    calc S γ * box P ≤ update 0 (F γ) * box P := mul_le_mul' (hstart_finish γ) le_rfl
      _ ≤ update 0 (F γ * box P) := frame0 _ _
      _ ≤ update 0 ((S γ ⊔ F γ * box P) * F γ) := (update 0).monotone key
  -- With the finished token, opening the second invariant yields its persistent assertion.
  have open_second : ∀ γ Q, saved γ Q * F γ ≤ update 1 (box Q) := by
    intro γ Q
    rw [Quantale.iSup_mul_distrib]
    refine iSup_le fun ι => hinv_open ι _ _ _ ?_
    have key : F γ * box Q ≤ (S γ ⊔ F γ * box Q) * box Q :=
      calc F γ * box Q ≤ box (box Q) ⊓ (F γ * box Q) :=
            le_inf ((mul_le_right _ _).trans (hbox_idem Q)) le_rfl
        _ ≤ box (box Q) * (F γ * box Q) := hbox_mul _ _
        _ ≤ box Q * (F γ * box Q) := mul_le_mul' (hbox_le _) le_rfl
        _ = F γ * box Q * box Q := mul_comm _ _
        _ ≤ (S γ ⊔ F γ * box Q) * box Q := mul_le_mul' le_sup_right le_rfl
    rw [Quantale.sup_mul_distrib]
    exact sup_le ((hstart_not_finished γ).trans bot_le)
      ((haffine _ _).trans (key.trans (intro0 _)))
  -- Two saved propositions with the same name transfer a persistent proof.
  have agree : ∀ γ P Q, saved γ Q * (saved γ P * box P) ≤ update 1 (box Q) := fun γ P Q =>
    calc saved γ Q * (saved γ P * box P) ≤ saved γ Q * update 1 (F γ) :=
          mul_le_mul' le_rfl (open_first γ P)
      _ ≤ update 1 (saved γ Q * F γ) := frame1 _ _
      _ ≤ update 1 (box Q) := bind1 (open_second γ Q)
  -- The assertion that the proposition saved under `γ` entails an update of falsity.
  let A : G → iProp := fun γ => ⨆ P : iProp, box (P ⇨ update 1 ⊥) ⊓ saved γ P
  have A_pers : ∀ γ, A γ ≤ box (A γ) := fun γ => iSup_le fun P =>
    calc box (P ⇨ update 1 ⊥) ⊓ saved γ P ≤ box (box (P ⇨ update 1 ⊥)) ⊓ box (saved γ P) :=
          inf_le_inf (hbox_idem _) (saved_pers γ P)
      _ = box (box (P ⇨ update 1 ⊥) ⊓ saved γ P) := (box_inf _ _).symm
      _ ≤ box (A γ) := box.monotone (le_iSup (fun P => box (P ⇨ update 1 ⊥) ⊓ saved γ P) P)
  have neg_A : ∀ γ, saved γ (A γ) ≤ box (A γ ⇨ update 1 ⊥) := by
    intro γ
    refine (saved_pers γ (A γ)).trans (box.monotone ?_)
    rw [le_himp_iff]
    change saved γ (A γ) ⊓ ⨆ P : iProp, box (P ⇨ update 1 ⊥) ⊓ saved γ P ≤ update 1 ⊥
    rw [inf_iSup_eq]
    refine iSup_le fun P => ?_
    have hTA : box (P ⇨ update 1 ⊥) ⊓ saved γ P ≤ A γ :=
      le_iSup (fun P => box (P ⇨ update 1 ⊥) ⊓ saved γ P) P
    have h1 : saved γ (A γ) ⊓ (box (P ⇨ update 1 ⊥) ⊓ saved γ P) ≤ update 1 (box P) :=
      calc saved γ (A γ) ⊓ (box (P ⇨ update 1 ⊥) ⊓ saved γ P)
          ≤ saved γ P ⊓ (saved γ (A γ) ⊓ box (A γ)) :=
            le_inf (inf_le_right.trans inf_le_right)
              (le_inf inf_le_left ((inf_le_right.trans hTA).trans (A_pers γ)))
        _ ≤ saved γ P * (saved γ (A γ) ⊓ box (A γ)) := pers_inf_le_mul _ _ (saved_pers γ P)
        _ ≤ saved γ P * (saved γ (A γ) * box (A γ)) :=
            mul_le_mul' le_rfl (pers_inf_le_mul _ _ (saved_pers γ (A γ)))
        _ ≤ update 1 (box P) := agree γ (A γ) P
    calc saved γ (A γ) ⊓ (box (P ⇨ update 1 ⊥) ⊓ saved γ P)
        ≤ box (P ⇨ update 1 ⊥) ⊓ update 1 (box P) := le_inf (inf_le_right.trans inf_le_left) h1
      _ ≤ box (P ⇨ update 1 ⊥) * update 1 (box P) := pers_inf_le_mul _ _ (hbox_idem _)
      _ ≤ update 1 (box (P ⇨ update 1 ⊥) * box P) := frame1 _ _
      _ ≤ update 1 ⊥ := bind1 <|
          calc box (P ⇨ update 1 ⊥) * box P ≤ box (P ⇨ update 1 ⊥) ⊓ box P :=
                le_inf (haffine _ _) (mul_le_right _ _)
            _ ≤ (P ⇨ update 1 ⊥) ⊓ P := inf_le_inf (hbox_le _) (hbox_le _)
            _ ≤ update 1 ⊥ := himp_inf_le
  have pos_A : ∀ γ, saved γ (A γ) ≤ A γ := fun γ =>
    (le_inf (neg_A γ) le_rfl).trans (le_iSup (fun P => box (P ⇨ update 1 ⊥) ⊓ saved γ P) (A γ))
  have contra : ∀ γ, saved γ (A γ) ≤ update 1 ⊥ := fun γ =>
    (le_inf (pos_A γ) ((neg_A γ).trans (hbox_le _))).trans inf_himp_le
  exact (saved_alloc A).trans (bind1 (iSup_le contra))

end Cslib.Logic.SeparationLogic
