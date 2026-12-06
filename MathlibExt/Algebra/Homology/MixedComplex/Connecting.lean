/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.ConnesConstruction
public import MathlibExt.Algebra.Homology.ExactFunctorConnecting

/-!
# Connecting morphisms of nonsplit mixed-complex sequences

Short exactness is required on the underlying chain complexes. No splitting of
the terms is chosen. The connecting morphisms are the native snake morphisms,
and the mixed operators anticommute with them, including the degree-zero end.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace MixedComplex.NonsplitConnecting

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The actual class of a cycle in a naturally graded chain complex. -/
def cycleClass (K : ChainComplex C ℕ) (n : ℕ) {A : C}
    (a : A ⟶ K.X n) (ha : a ≫ K.d n ((ComplexShape.down ℕ).next n) = 0) :
    A ⟶ K.homology n :=
  K.liftCycles a ((ComplexShape.down ℕ).next n) rfl ha ≫ K.homologyπ n

/-- The class map uses the original cycle lift and the native quotient. -/
theorem cycleClass_eq (K : ChainComplex C ℕ) (n : ℕ) {A : C}
    (a : A ⟶ K.X n) (ha : a ≫ K.d n ((ComplexShape.down ℕ).next n) = 0) :
    cycleClass K n a ha =
      K.liftCycles a ((ComplexShape.down ℕ).next n) rfl ha ≫ K.homologyπ n := rfl

/-- Equal raw cycles have the same actual homology class. -/
theorem cycleClass_congr (K : ChainComplex C ℕ) (n : ℕ) {A : C}
    {a b : A ⟶ K.X n}
    (ha : a ≫ K.d n ((ComplexShape.down ℕ).next n) = 0)
    (hb : b ≫ K.d n ((ComplexShape.down ℕ).next n) = 0) (h : a = b) :
    cycleClass K n a ha = cycleClass K n b hb := by
  subst b
  rfl

/-- The native cycle lift preserves negation. -/
theorem liftCycles_neg (K : ChainComplex C ℕ) (n : ℕ) {A : C}
    (a : A ⟶ K.X n) (ha : a ≫ K.d n ((ComplexShape.down ℕ).next n) = 0) :
    K.liftCycles (-a) ((ComplexShape.down ℕ).next n) rfl
        (by rw [neg_comp, ha, neg_zero]) =
      -(K.liftCycles a ((ComplexShape.down ℕ).next n) rfl ha) := by
  apply (cancel_mono (K.iCycles n)).1
  rw [K.liftCycles_i, neg_comp, K.liftCycles_i]

/-- Negating a raw cycle negates its actual homology class. -/
theorem cycleClass_neg (K : ChainComplex C ℕ) (n : ℕ) {A : C}
    (a : A ⟶ K.X n) (ha : a ≫ K.d n ((ComplexShape.down ℕ).next n) = 0) :
    cycleClass K n (-a) (by rw [neg_comp, ha, neg_zero]) =
      -(cycleClass K n a ha) := by
  dsimp only [cycleClass]
  rw [liftCycles_neg, neg_comp]

/-- The native cycle lift preserves sums of cycles. -/
theorem liftCycles_add (K : ChainComplex C ℕ) (n : ℕ) {A : C}
    (a b : A ⟶ K.X n)
    (ha : a ≫ K.d n ((ComplexShape.down ℕ).next n) = 0)
    (hb : b ≫ K.d n ((ComplexShape.down ℕ).next n) = 0) :
    K.liftCycles (a + b) ((ComplexShape.down ℕ).next n) rfl
        (by rw [add_comp, ha, hb, add_zero]) =
      K.liftCycles a ((ComplexShape.down ℕ).next n) rfl ha +
        K.liftCycles b ((ComplexShape.down ℕ).next n) rfl hb := by
  apply (cancel_mono (K.iCycles n)).1
  rw [K.liftCycles_i, add_comp, K.liftCycles_i, K.liftCycles_i]

/-- The actual quotient sends a sum of cycles to the sum of their classes. -/
theorem cycleClass_add (K : ChainComplex C ℕ) (n : ℕ) {A : C}
    (a b : A ⟶ K.X n)
    (ha : a ≫ K.d n ((ComplexShape.down ℕ).next n) = 0)
    (hb : b ≫ K.d n ((ComplexShape.down ℕ).next n) = 0) :
    cycleClass K n (a + b) (by rw [add_comp, ha, hb, add_zero]) =
      cycleClass K n a ha + cycleClass K n b hb := by
  dsimp only [cycleClass]
  rw [liftCycles_add, add_comp]

/-- A raw reader killing incoming boundaries descends through the actual homology quotient. -/
def classReadout (K : ChainComplex C ℕ) (n : ℕ) {P : C} (r : K.X n ⟶ P)
    (hr : K.d ((ComplexShape.down ℕ).prev n) n ≫ r = 0) : K.homology n ⟶ P :=
  (K.sc n).descHomology (K.iCycles n ≫ r) (by
    rw [← Category.assoc]
    change (K.toCycles ((ComplexShape.down ℕ).prev n) n ≫ K.iCycles n) ≫ r = 0
    rw [K.toCycles_i]
    exact hr)

/-- The descended reader has its prescribed value on actual cycle classes. -/
@[reassoc]
theorem cycleClass_readout (K : ChainComplex C ℕ) (n : ℕ) {A P : C}
    (a : A ⟶ K.X n) (ha : a ≫ K.d n ((ComplexShape.down ℕ).next n) = 0)
    (r : K.X n ⟶ P) (hr : K.d ((ComplexShape.down ℕ).prev n) n ≫ r = 0) :
    cycleClass K n a ha ≫ classReadout K n r hr = a ≫ r := by
  dsimp only [cycleClass, classReadout]
  rw [Category.assoc, (K.sc n).π_descHomology, ← Category.assoc, K.liftCycles_i]

/-- A mixed operator sends a raw cycle to an actual cycle in the next degree. -/
theorem cycle_B_isCycle (M : MixedComplex C) (n : ℕ) {A : C}
    (a : A ⟶ M.underlying.X n)
    (ha : a ≫ M.underlying.d n ((ComplexShape.down ℕ).next n) = 0) :
    (a ≫ M.B n) ≫ M.underlying.d (n + 1) n = 0 := by
  let z := M.underlying.liftCycles a ((ComplexShape.down ℕ).next n) rfl ha
  have hz : z ≫ M.underlying.iCycles n = a := M.underlying.liftCycles_i _ _ _ _
  rw [← hz]
  simpa only [Category.assoc, comp_zero] using congrArg (fun f => z ≫ f) (M.iCycles_B_d n)

/-- The actual mixed homology operator acts on the class of the raw B image. -/
@[reassoc]
theorem cycleClass_homologyB (M : MixedComplex C) (n : ℕ) {A : C}
    (a : A ⟶ M.underlying.X n)
    (ha : a ≫ M.underlying.d n ((ComplexShape.down ℕ).next n) = 0) :
    cycleClass M.underlying n a ha ≫ M.homologyB n =
      cycleClass M.underlying (n + 1) (a ≫ M.B n) (cycle_B_isCycle M n a ha) := by
  let z := M.underlying.liftCycles a ((ComplexShape.down ℕ).next n) rfl ha
  let zB := M.underlying.liftCycles (a ≫ M.B n) n rfl (cycle_B_isCycle M n a ha)
  have hz : z ≫ M.underlying.iCycles n = a := M.underlying.liftCycles_i _ _ _ _
  have hB : zB = z ≫ M.cyclesB n := by
    apply (cancel_mono (M.underlying.iCycles (n + 1))).1
    rw [M.underlying.liftCycles_i, Category.assoc, M.cyclesB_iCycles,
      ← Category.assoc, hz]
  change (z ≫ M.underlying.homologyπ n) ≫ M.homologyB n =
    zB ≫ M.underlying.homologyπ (n + 1)
  rw [Category.assoc, M.homologyπ_homologyB, ← Category.assoc, ← hB]

variable (S : ShortComplex (MixedComplex C))
  (hS : (S.map (MixedComplex.underlyingFunctor C)).ShortExact)

/-- The underlying short complex, retaining its original chain maps. -/
abbrev underlying : ShortComplex (ChainComplex C ℕ) :=
  S.map (MixedComplex.underlyingFunctor C)

/-- The connecting morphism is the native morphism of the underlying short exact sequence. -/
def connecting (n : ℕ) : S.X₃.underlying.homology (n + 1) ⟶ S.X₁.underlying.homology n :=
  hS.δ (n + 1) n (by rfl)

/-- The native connecting morphism kills the next map in the homology sequence. -/
@[reassoc (attr := simp)]
theorem connecting_comp (n : ℕ) :
    connecting S hS n ≫ HomologicalComplex.homologyMap S.f.underlying n = 0 :=
  hS.δ_comp (n + 1) n (by rfl)

/-- The previous map in the homology sequence lands in the kernel of the connecting morphism. -/
@[reassoc (attr := simp)]
theorem comp_connecting (n : ℕ) :
    HomologicalComplex.homologyMap S.g.underlying (n + 1) ≫ connecting S hS n = 0 :=
  hS.comp_δ (n + 1) n (by rfl)

/-- Exactness at the first term after the native connecting morphism. -/
theorem connecting_exact_left (n : ℕ) :
    (ShortComplex.mk (connecting S hS n) (HomologicalComplex.homologyMap S.f.underlying n)
      (connecting_comp S hS n)).Exact :=
  hS.homology_exact₁ (n + 1) n (by rfl)

/-- Exactness at the last term before the native connecting morphism. -/
theorem connecting_exact_right (n : ℕ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap S.g.underlying (n + 1))
      (connecting S hS n) (comp_connecting S hS n)).Exact :=
  hS.homology_exact₃ (n + 1) n (by rfl)

/-- The middle homology window is exact without choosing a degreewise splitting. -/
theorem homology_exact_middle (n : ℕ) :
    ((S.map (MixedComplex.underlyingFunctor C)).map
      (HomologicalComplex.homologyFunctor C (.down ℕ) n)).Exact :=
  hS.homology_exact₂ n

/-- The actual connecting morphism is natural under a diagram of short mixed complexes. -/
@[reassoc]
theorem connecting_naturality {T : ShortComplex (MixedComplex C)}
    (hT : (T.map (MixedComplex.underlyingFunctor C)).ShortExact) (φ : S ⟶ T) (n : ℕ) :
    connecting S hS n ≫ HomologicalComplex.homologyMap φ.τ₁.underlying n =
      HomologicalComplex.homologyMap φ.τ₃.underlying (n + 1) ≫ connecting T hT n :=
  HomologicalComplex.HomologySequence.δ_naturality
    ((MixedComplex.underlyingFunctor C).mapShortComplex.map φ) hS hT (n + 1) n (by rfl)

/-- A raw cycle, an actual middle lift and its divided boundary compute the connecting class. -/
theorem connecting_cycleClass (n : ℕ) {A : C}
    (a₃ : A ⟶ S.X₃.underlying.X (n + 1))
    (ha₃ : a₃ ≫ S.X₃.underlying.d (n + 1) n = 0)
    (a₂ : A ⟶ S.X₂.underlying.X (n + 1)) (ha₂ : a₂ ≫ S.g.underlying.f (n + 1) = a₃)
    (a₁ : A ⟶ S.X₁.underlying.X n)
    (ha₁ : a₁ ≫ S.f.underlying.f n = a₂ ≫ S.X₂.underlying.d (n + 1) n)
    (hc₁ : a₁ ≫ S.X₁.underlying.d n ((ComplexShape.down ℕ).next n) = 0) :
    cycleClass S.X₃.underlying (n + 1) a₃ ha₃ ≫ connecting S hS n =
      cycleClass S.X₁.underlying n a₁ hc₁ := by
  simpa only [connecting, cycleClass, Category.assoc] using
    hS.δ_eq (n + 1) n (by rfl) a₃ ha₃ a₂ ha₂ a₁ ha₁
      ((ComplexShape.down ℕ).next n) rfl

/-- The mixed operators anticommute with the actual nonsplit connecting morphism.
The proof computes both sides on an epimorphic family of lifted cycles. -/
theorem connecting_homologyB_add (n : ℕ) :
    connecting S hS n ≫ S.X₁.homologyB n +
      S.X₃.homologyB (n + 1) ≫ connecting S hS (n + 1) = 0 := by
  let T := underlying S
  let g := S.g.underlying.f (n + 1)
  let i := S.X₃.underlying.iCycles (n + 1)
  let A := pullback g i
  let a₂ : A ⟶ S.X₂.underlying.X (n + 1) := pullback.fst g i
  let v : A ⟶ S.X₃.underlying.cycles (n + 1) := pullback.snd g i
  let a₃ : A ⟶ S.X₃.underlying.X (n + 1) := v ≫ i
  have ha₂ : a₂ ≫ S.g.underlying.f (n + 1) = a₃ := pullback.condition
  have ha₃ : a₃ ≫ S.X₃.underlying.d (n + 1) n = 0 := by
    simp only [a₃, i, Category.assoc, HomologicalComplex.iCycles_d, comp_zero]
  let Sn := T.map (HomologicalComplex.eval C (.down ℕ) n)
  have hSn : Sn.ShortExact := (HomologicalComplex.shortExact_iff_degreewise_shortExact T).1 hS n
  let : Mono Sn.f := hSn.mono_f
  have hboundary : (a₂ ≫ S.X₂.underlying.d (n + 1) n) ≫ Sn.g = 0 := by
    rw [Category.assoc, ← S.g.underlying.comm, ← Category.assoc, ha₂, ha₃]
  let a₁ : A ⟶ S.X₁.underlying.X n := hSn.exact.lift _ hboundary
  have ha₁ : a₁ ≫ S.f.underlying.f n = a₂ ≫ S.X₂.underlying.d (n + 1) n :=
    hSn.exact.lift_f _ _
  let k := (ComplexShape.down ℕ).next n
  have hSk : (T.map (HomologicalComplex.eval C (.down ℕ) k)).ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact T).1 hS k
  let : Mono (S.f.underlying.f k) := hSk.mono_f
  have hc₁ : a₁ ≫ S.X₁.underlying.d n k = 0 := by
    apply (cancel_mono (S.f.underlying.f k)).1
    rw [Category.assoc, ← S.f.underlying.comm, ← Category.assoc, ha₁,
      Category.assoc, HomologicalComplex.d_comp_d, comp_zero, zero_comp]
  let q := cycleClass S.X₃.underlying (n + 1) a₃ ha₃
  have hq_cycle : S.X₃.underlying.liftCycles a₃ n rfl ha₃ = v := by
    apply (cancel_mono i).1
    exact S.X₃.underlying.liftCycles_i _ _ _ _
  have hq : q = v ≫ S.X₃.underlying.homologyπ (n + 1) := by
    dsimp only [q, cycleClass]
    rw [hq_cycle]
  let : Epi g := ((HomologicalComplex.shortExact_iff_degreewise_shortExact T).1 hS (n + 1)).epi_g
  let : Epi v := inferInstance
  let : Epi q := by rw [hq]; infer_instance
  have hδ : q ≫ connecting S hS n = cycleClass S.X₁.underlying n a₁ hc₁ :=
    connecting_cycleClass S hS n a₃ ha₃ a₂ ha₂ a₁ ha₁ hc₁
  let b₃ := a₃ ≫ S.X₃.B (n + 1)
  let b₂ := a₂ ≫ S.X₂.B (n + 1)
  let b₁ := a₁ ≫ S.X₁.B n
  have hb₃ : b₃ ≫ S.X₃.underlying.d (n + 2) (n + 1) = 0 :=
    cycle_B_isCycle S.X₃ (n + 1) a₃ ha₃
  have hb₁ : b₁ ≫ S.X₁.underlying.d (n + 1) n = 0 :=
    cycle_B_isCycle S.X₁ n a₁ hc₁
  have hb₂ : b₂ ≫ S.g.underlying.f (n + 2) = b₃ := by
    dsimp only [b₂, b₃]
    rw [Category.assoc, ← S.g.comm_B, ← Category.assoc, ha₂]
  have hanti : S.X₂.B (n + 1) ≫ S.X₂.underlying.d (n + 2) (n + 1) =
      -(S.X₂.underlying.d (n + 1) n ≫ S.X₂.B n) :=
    (eq_neg_iff_add_eq_zero).2 (S.X₂.anticomm n)
  have hbBoundary : (-b₁) ≫ S.f.underlying.f (n + 1) =
      b₂ ≫ S.X₂.underlying.d (n + 2) (n + 1) := by
    dsimp only [b₁, b₂]
    calc
      _ = -(a₁ ≫ (S.X₁.B n ≫ S.f.underlying.f (n + 1))) := by
        rw [neg_comp, Category.assoc]
      _ = -(a₁ ≫ (S.f.underlying.f n ≫ S.X₂.B n)) := by rw [← S.f.comm_B n]
      _ = -(a₂ ≫ (S.X₂.underlying.d (n + 1) n ≫ S.X₂.B n)) := by
        rw [← Category.assoc, ha₁, Category.assoc]
      _ = a₂ ≫ (S.X₂.B (n + 1) ≫ S.X₂.underlying.d (n + 2) (n + 1)) := by
        rw [hanti, comp_neg]
      _ = _ := (Category.assoc _ _ _).symm
  have hδB : cycleClass S.X₃.underlying (n + 2) b₃ hb₃ ≫ connecting S hS (n + 1) =
      -(cycleClass S.X₁.underlying (n + 1) b₁ hb₁) := by
    have h := connecting_cycleClass S hS (n + 1) b₃ hb₃ b₂ hb₂ (-b₁) hbBoundary
      (by rw [neg_comp, hb₁, neg_zero])
    exact h.trans (cycleClass_neg _ _ _ hb₁)
  have hleft : q ≫ (connecting S hS n ≫ S.X₁.homologyB n) =
      cycleClass S.X₁.underlying (n + 1) b₁ hb₁ := by
    rw [← Category.assoc, hδ]
    exact cycleClass_homologyB S.X₁ n a₁ hc₁
  have hright : q ≫ (S.X₃.homologyB (n + 1) ≫ connecting S hS (n + 1)) =
      -(cycleClass S.X₁.underlying (n + 1) b₁ hb₁) := by
    rw [← Category.assoc, cycleClass_homologyB S.X₃ (n + 1) a₃ ha₃]
    exact hδB
  apply (cancel_epi q).1
  rw [comp_add, hleft, hright, add_neg_cancel, comp_zero]

/-- The sign is the negative of the mixed operator followed by the next connecting map. -/
theorem connecting_homologyB_eq_neg (n : ℕ) :
    connecting S hS n ≫ S.X₁.homologyB n =
      -(S.X₃.homologyB (n + 1) ≫ connecting S hS (n + 1)) :=
  (eq_neg_iff_add_eq_zero).2 (connecting_homologyB_add S hS n)

/-- The reverse order has the same explicit minus sign. -/
theorem homologyB_connecting_eq_neg (n : ℕ) :
    S.X₃.homologyB (n + 1) ≫ connecting S hS (n + 1) =
      -(connecting S hS n ≫ S.X₁.homologyB n) := by
  apply (eq_neg_iff_add_eq_zero).2
  rw [add_comm]
  exact connecting_homologyB_add S hS n

end MixedComplex.NonsplitConnecting
