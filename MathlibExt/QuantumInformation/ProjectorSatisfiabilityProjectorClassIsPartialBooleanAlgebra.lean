/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.QuantumInformation.Foundations.PartialBooleanAlgebra
import Mathlib.Order.Defs.Lattice
import Mathlib.Order.Disjoint

/-!
# Projector algebras are partial Boolean algebras

The projector partial Boolean structures of nonzero real and complex Hilbert spaces are partial
Boolean algebras: every member of `projectorClassFinDim` and of `projectorClass` is a partial
Boolean algebra.

Source: A. Dawar and N. Shah, Complexity of satisfiability in Kochen–Specker partial Boolean
algebras, 41st Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2026), LIPIcs 380,
37:1–37:25, 2026, doi:10.4230/LIPIcs.LICS.2026.37; arXiv:2602.24164v1, Definitions 2.1 and 5.1.
-/

@[expose] public section

namespace MathlibExt.QuantumInformation.ProjectorSatisfiabilityProjectorClassIsPartialBooleanAlgebra

open MathlibExt.QuantumInformation.PartialBooleanAlgebra

universe u

namespace CommHelpers

private theorem op_distrib_key (R : Type*) [Ring R] {a b c : R}
    (ha : a * a = a) (hab : a * b = b * a) :
    a * (b * c) = (a * b) * (a * c) := by
  calc a * (b * c) = (a * b) * c := by rw [← mul_assoc a b c]
    _ = ((a * a) * b) * c := by conv_lhs => rw [← ha]
    _ = ((a * (a * b))) * c := by rw [mul_assoc a a b]
    _ = ((a * (b * a))) * c := by rw [hab]
    _ = (((a * b) * a)) * c := by rw [← mul_assoc a b a]
    _ = (a * b) * (a * c) := by rw [mul_assoc (a * b) a c]
private theorem op_distrib (R : Type*) [Ring R] {a b c : R}
    (ha : a * a = a) (hab : a * b = b * a) :
    a * (b + c - b * c) = a * b + a * c - (a * b) * (a * c) := by
  have h1 : a * (b + c - b * c) = a * b + a * c - a * (b * c) := by
    rw [mul_sub, mul_add]
  rw [h1, op_distrib_key R ha hab]
private theorem op_join_one_sub (R : Type*) [Ring R] {a : R} (ha : a * a = a) :
    a + (1 - a) - a * (1 - a) = 1 := by
  rw [IsIdempotentElem.mul_one_sub_self ha, sub_zero]
  calc a + (1 - a) = a + 1 - a := by rw [add_sub_assoc]
    _ = 1 := by rw [add_sub_cancel_left]

end CommHelpers

private inductive MemClosure (𝕜 : Type) [RCLike 𝕜] (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (S : Set (Projector 𝕜 H)) :
    Projector 𝕜 H → Prop
  | of_mem {E : Projector 𝕜 H} : E ∈ S → MemClosure 𝕜 H S E
  | zero : MemClosure 𝕜 H S (projectorStructure 𝕜 H).zero
  | one : MemClosure 𝕜 H S (projectorStructure 𝕜 H).one
  | neg {E : Projector 𝕜 H} : MemClosure 𝕜 H S E →
      MemClosure 𝕜 H S ((projectorStructure 𝕜 H).neg E)
  | join {E F : Projector 𝕜 H} (h : (projectorStructure 𝕜 H).commeas E F) :
      MemClosure 𝕜 H S E → MemClosure 𝕜 H S F →
      MemClosure 𝕜 H S ((projectorStructure 𝕜 H).join E F h)
  | meet {E F : Projector 𝕜 H} (h : (projectorStructure 𝕜 H).commeas E F) :
      MemClosure 𝕜 H S E → MemClosure 𝕜 H S F →
      MemClosure 𝕜 H S ((projectorStructure 𝕜 H).meet E F h)
private theorem memClosure_commeas (𝕜 : Type) [RCLike 𝕜] (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (S : Set (Projector 𝕜 H)) (hS : S.Pairwise (projectorStructure 𝕜 H).commeas)
    {E G : Projector 𝕜 H} (hE : MemClosure 𝕜 H S E) (hG : MemClosure 𝕜 H S G) :
    (projectorStructure 𝕜 H).commeas E G := by
  induction hE with
  | @of_mem E' hmem =>
    induction hG with
    | @of_mem G' hmem2 =>
      by_cases heq : E' = G'
      · subst heq
        rfl
      · exact hS hmem hmem2 heq
    | zero => exact (Commute.zero_right _).eq
    | one => exact (Commute.one_right _).eq
    | @neg G' _ ih => exact (Commute.sub_right (Commute.one_right _) ih).eq
    | @join G1 G2 _ _ _ ih1 ih2 =>
      exact (Commute.sub_right (Commute.add_right ih1 ih2)
        (Commute.mul_right ih1 ih2)).eq
    | @meet G1 G2 _ _ _ ih1 ih2 => exact (Commute.mul_right ih1 ih2).eq
  | zero => exact (Commute.zero_left _).eq
  | one => exact (Commute.one_left _).eq
  | @neg E' _ ih => exact ((Commute.one_left _).sub_left ih).eq
  | @join E1 E2 _ _ _ ih1 ih2 =>
    exact (Commute.sub_left (Commute.add_left ih1 ih2)
      (Commute.mul_left ih1 ih2)).eq
  | @meet E1 E2 _ _ _ ih1 ih2 =>
    exact (Commute.mul_left ih1 ih2).eq
private def closureSet (𝕜 : Type) [RCLike 𝕜] (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (S : Set (Projector 𝕜 H)) :
    Set (Projector 𝕜 H) :=
  {E | MemClosure 𝕜 H S E}
private theorem commeas_of_mem (𝕜 : Type) [RCLike 𝕜] (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (S : Set (Projector 𝕜 H)) (hS : S.Pairwise (projectorStructure 𝕜 H).commeas)
    (a b : ↥(closureSet 𝕜 H S)) : (projectorStructure 𝕜 H).commeas a.1 b.1 :=
  memClosure_commeas 𝕜 H S hS a.2 b.2
private theorem idem_of_mem (𝕜 : Type) [RCLike 𝕜] (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (S : Set (Projector 𝕜 H))
    (a : ↥(closureSet 𝕜 H S)) : (a.1 : H →L[𝕜] H) * a.1 = a.1 :=
  a.1.2.isIdempotentElem
@[instance_reducible]
private def closureSemilatticeInf (𝕜 : Type) [RCLike 𝕜] (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (S : Set (Projector 𝕜 H)) (hS : S.Pairwise (projectorStructure 𝕜 H).commeas) :
    SemilatticeInf ↥(closureSet 𝕜 H S) where
  le a b := (a.1 : H →L[𝕜] H) * b.1 = a.1
  le_refl a := idem_of_mem 𝕜 H S a
  le_trans a b c hab hbc := by
    calc (a.1 : H →L[𝕜] H) * c.1 = ((a.1 : H →L[𝕜] H) * b.1) * c.1 := by
            conv_lhs => rw [← hab]
      _ = (a.1 : H →L[𝕜] H) * ((b.1 : H →L[𝕜] H) * c.1) := by rw [mul_assoc]
      _ = (a.1 : H →L[𝕜] H) * b.1 := by rw [hbc]
      _ = a.1 := hab
  le_antisymm a b hab hba := by
    have hcomm := commeas_of_mem 𝕜 H S hS a b
    have hop : (a.1 : H →L[𝕜] H) = b.1 := by
      calc (a.1 : H →L[𝕜] H) = (a.1 : H →L[𝕜] H) * b.1 := hab.symm
        _ = (b.1 : H →L[𝕜] H) * a.1 := hcomm
        _ = b.1 := hba
    exact Subtype.ext (Subtype.ext hop)
  inf a b :=
    ⟨(projectorStructure 𝕜 H).meet a.1 b.1 (commeas_of_mem 𝕜 H S hS a b),
      MemClosure.meet _ a.2 b.2⟩
  inf_le_left a b := by
    have hcomm := commeas_of_mem 𝕜 H S hS a b
    have ha := idem_of_mem 𝕜 H S a
    change ((a.1 : H →L[𝕜] H) * b.1) * a.1 = (a.1 : H →L[𝕜] H) * b.1
    calc ((a.1 : H →L[𝕜] H) * b.1) * a.1
        = (a.1 : H →L[𝕜] H) * ((b.1 : H →L[𝕜] H) * a.1) := by rw [mul_assoc]
      _ = (a.1 : H →L[𝕜] H) * ((a.1 : H →L[𝕜] H) * b.1) := by rw [← hcomm]
      _ = ((a.1 : H →L[𝕜] H) * a.1) * b.1 := by rw [← mul_assoc]
      _ = (a.1 : H →L[𝕜] H) * b.1 := by rw [ha]
  inf_le_right a b := by
    have hb := idem_of_mem 𝕜 H S b
    change ((a.1 : H →L[𝕜] H) * b.1) * b.1 = (a.1 : H →L[𝕜] H) * b.1
    calc ((a.1 : H →L[𝕜] H) * b.1) * b.1
        = (a.1 : H →L[𝕜] H) * ((b.1 : H →L[𝕜] H) * b.1) := by rw [mul_assoc]
      _ = (a.1 : H →L[𝕜] H) * b.1 := by rw [hb]
  le_inf a b c hab hac := by
    change (a.1 : H →L[𝕜] H) * ((b.1 : H →L[𝕜] H) * c.1) = a.1
    calc (a.1 : H →L[𝕜] H) * ((b.1 : H →L[𝕜] H) * c.1)
        = ((a.1 : H →L[𝕜] H) * b.1) * c.1 := by rw [← mul_assoc]
      _ = (a.1 : H →L[𝕜] H) * c.1 := by rw [hab]
      _ = a.1 := hac
@[instance_reducible]
private def closureLattice (𝕜 : Type) [RCLike 𝕜] (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (S : Set (Projector 𝕜 H))
    (hS : S.Pairwise (projectorStructure 𝕜 H).commeas) :
    Lattice ↥(closureSet 𝕜 H S) where
  __ := closureSemilatticeInf 𝕜 H S hS
  sup a b :=
    ⟨(projectorStructure 𝕜 H).join a.1 b.1 (commeas_of_mem 𝕜 H S hS a b),
      MemClosure.join _ a.2 b.2⟩
  le_sup_left a b := by
    have ha := idem_of_mem 𝕜 H S a
    change (a.1 : H →L[𝕜] H) * ((a.1 : H →L[𝕜] H) + b.1 - (a.1 : H →L[𝕜] H) * b.1) = a.1
    calc (a.1 : H →L[𝕜] H) * ((a.1 : H →L[𝕜] H) + b.1 - (a.1 : H →L[𝕜] H) * b.1)
        = (a.1 : H →L[𝕜] H) * ((a.1 : H →L[𝕜] H) + b.1)
            - (a.1 : H →L[𝕜] H) * ((a.1 : H →L[𝕜] H) * b.1) := by rw [mul_sub]
      _ = ((a.1 : H →L[𝕜] H) * a.1 + (a.1 : H →L[𝕜] H) * b.1)
            - (a.1 : H →L[𝕜] H) * ((a.1 : H →L[𝕜] H) * b.1) := by rw [mul_add]
      _ = (a.1 + (a.1 : H →L[𝕜] H) * b.1)
            - (a.1 : H →L[𝕜] H) * ((a.1 : H →L[𝕜] H) * b.1) := by rw [ha]
      _ = (a.1 + (a.1 : H →L[𝕜] H) * b.1)
            - ((a.1 : H →L[𝕜] H) * a.1) * b.1 := by rw [← mul_assoc]
      _ = (a.1 + (a.1 : H →L[𝕜] H) * b.1) - (a.1 : H →L[𝕜] H) * b.1 := by rw [ha]
      _ = a.1 := by rw [add_sub_cancel_right]
  le_sup_right a b := by
    have hcomm := commeas_of_mem 𝕜 H S hS a b
    have hb := idem_of_mem 𝕜 H S b
    change (b.1 : H →L[𝕜] H) * ((a.1 : H →L[𝕜] H) + b.1 - (a.1 : H →L[𝕜] H) * b.1) = b.1
    calc (b.1 : H →L[𝕜] H) * ((a.1 : H →L[𝕜] H) + b.1 - (a.1 : H →L[𝕜] H) * b.1)
        = (b.1 : H →L[𝕜] H) * ((a.1 : H →L[𝕜] H) + b.1)
            - (b.1 : H →L[𝕜] H) * ((a.1 : H →L[𝕜] H) * b.1) := by rw [mul_sub]
      _ = ((b.1 : H →L[𝕜] H) * a.1 + (b.1 : H →L[𝕜] H) * b.1)
            - (b.1 : H →L[𝕜] H) * ((a.1 : H →L[𝕜] H) * b.1) := by rw [mul_add]
      _ = ((b.1 : H →L[𝕜] H) * a.1 + b.1)
            - (b.1 : H →L[𝕜] H) * ((a.1 : H →L[𝕜] H) * b.1) := by rw [hb]
      _ = ((b.1 : H →L[𝕜] H) * a.1 + b.1)
            - ((b.1 : H →L[𝕜] H) * a.1) * b.1 := by rw [← mul_assoc]
      _ = ((a.1 : H →L[𝕜] H) * b.1 + b.1)
            - ((a.1 : H →L[𝕜] H) * b.1) * b.1 := by rw [← hcomm]
      _ = ((a.1 : H →L[𝕜] H) * b.1 + b.1)
            - (a.1 : H →L[𝕜] H) * ((b.1 : H →L[𝕜] H) * b.1) := by rw [mul_assoc]
      _ = ((a.1 : H →L[𝕜] H) * b.1 + b.1) - (a.1 : H →L[𝕜] H) * b.1 := by rw [hb]
      _ = b.1 := by rw [add_sub_cancel_left]
  sup_le a b c hac hbc := by
    change ((a.1 : H →L[𝕜] H) + b.1 - (a.1 : H →L[𝕜] H) * b.1) * c.1
      = (a.1 : H →L[𝕜] H) + b.1 - (a.1 : H →L[𝕜] H) * b.1
    calc ((a.1 : H →L[𝕜] H) + b.1 - (a.1 : H →L[𝕜] H) * b.1) * c.1
        = ((a.1 : H →L[𝕜] H) + b.1) * c.1 - ((a.1 : H →L[𝕜] H) * b.1) * c.1 := by
          rw [sub_mul]
      _ = ((a.1 : H →L[𝕜] H) * c.1 + (b.1 : H →L[𝕜] H) * c.1)
            - ((a.1 : H →L[𝕜] H) * b.1) * c.1 := by rw [add_mul]
      _ = (a.1 + b.1) - ((a.1 : H →L[𝕜] H) * b.1) * c.1 := by rw [hac, hbc]
      _ = (a.1 + b.1) - (a.1 : H →L[𝕜] H) * ((b.1 : H →L[𝕜] H) * c.1) := by
          rw [mul_assoc]
      _ = (a.1 + b.1) - (a.1 : H →L[𝕜] H) * b.1 := by rw [hbc]
private theorem projector_isPBA_aux (𝕜 : Type) [RCLike 𝕜] (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (S : Set (Projector 𝕜 H)) (hS : S.Pairwise (projectorStructure 𝕜 H).commeas) :
    ∃ T : Set (Projector 𝕜 H), S ⊆ T ∧ (projectorStructure 𝕜 H).zero ∈ T ∧
      (projectorStructure 𝕜 H).one ∈ T ∧
      T.Pairwise (projectorStructure 𝕜 H).commeas ∧
      (projectorStructure 𝕜 H).FormsBooleanAlgebraOn T := by
  refine ⟨closureSet 𝕜 H S, ?hsub, ?hzero, ?hone, ?hpair, ?hba⟩
  · intro E hE
    exact MemClosure.of_mem hE
  · exact MemClosure.zero
  · exact MemClosure.one
  · intro E hE F hF _
    exact memClosure_commeas 𝕜 H S hS hE hF
  · let := closureLattice 𝕜 H S hS
    let : OrderTop ↥(closureSet 𝕜 H S) :=
      { top := ⟨(projectorStructure 𝕜 H).one, MemClosure.one⟩
        le_top := fun a => by
          change (a.1 : H →L[𝕜] H) * 1 = a.1
          exact mul_one _ }
    let : OrderBot ↥(closureSet 𝕜 H S) :=
      { bot := ⟨(projectorStructure 𝕜 H).zero, MemClosure.zero⟩
        bot_le := fun a => by
          change (0 : H →L[𝕜] H) * a.1 = 0
          exact zero_mul _ }
    let : BoundedOrder ↥(closureSet 𝕜 H S) := ⟨⟩
    let := DistribLattice.ofInfSupLe (fun a b c => by
      have ha := idem_of_mem 𝕜 H S a
      have hab := commeas_of_mem 𝕜 H S hS a b
      have hop : (a.1 : H →L[𝕜] H) * ((b.1 : H →L[𝕜] H) + c.1 - (b.1 : H →L[𝕜] H) * c.1)
          = (a.1 : H →L[𝕜] H) * b.1 + (a.1 : H →L[𝕜] H) * c.1
            - ((a.1 : H →L[𝕜] H) * b.1) * ((a.1 : H →L[𝕜] H) * c.1) :=
        CommHelpers.op_distrib _ ha hab
      have heq : a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := Subtype.ext (Subtype.ext hop)
      exact Eq.le heq)
    have : ComplementedLattice ↥(closureSet 𝕜 H S) := ⟨fun a => by
      refine ⟨⟨(projectorStructure 𝕜 H).neg a.1, MemClosure.neg a.2⟩, ?_⟩
      have ha := idem_of_mem 𝕜 H S a
      have hinf : a ⊓ ⟨(projectorStructure 𝕜 H).neg a.1, MemClosure.neg a.2⟩
          = (⊥ : ↥(closureSet 𝕜 H S)) := by
        apply Subtype.ext
        apply Subtype.ext
        change (a.1 : H →L[𝕜] H) * (1 - a.1) = 0
        exact (a.1.2.isIdempotentElem).mul_one_sub_self
      have hsup : a ⊔ ⟨(projectorStructure 𝕜 H).neg a.1, MemClosure.neg a.2⟩
          = (⊤ : ↥(closureSet 𝕜 H S)) := by
        apply Subtype.ext
        apply Subtype.ext
        change (a.1 : H →L[𝕜] H) + (1 - a.1) - (a.1 : H →L[𝕜] H) * (1 - a.1) = 1
        exact CommHelpers.op_join_one_sub _ ha
      exact IsCompl.of_eq hinf hsup⟩
    let B : BooleanAlgebra ↥(closureSet 𝕜 H S) :=
      DistribLattice.booleanAlgebraOfComplemented ↥(closureSet 𝕜 H S)
    refine ⟨B, ?hbot, ?htop, ?hcompl, ?hsup, ?hinf⟩
    · rfl
    · rfl
    · intro a
      have ha := idem_of_mem 𝕜 H S a
      have hcompl_self : IsCompl a ⟨(projectorStructure 𝕜 H).neg a.1, MemClosure.neg a.2⟩ :=
        IsCompl.of_eq (by
          apply Subtype.ext
          apply Subtype.ext
          change (a.1 : H →L[𝕜] H) * (1 - a.1) = 0
          exact (a.1.2.isIdempotentElem).mul_one_sub_self) (by
          apply Subtype.ext
          apply Subtype.ext
          change (a.1 : H →L[𝕜] H) + (1 - a.1) - (a.1 : H →L[𝕜] H) * (1 - a.1) = 1
          exact CommHelpers.op_join_one_sub _ ha)
      have hcompl_choose : IsCompl a (aᶜ : ↥(closureSet 𝕜 H S)) :=
        Classical.choose_spec (ComplementedLattice.exists_isCompl a)
      have heq : (aᶜ : ↥(closureSet 𝕜 H S))
          = ⟨(projectorStructure 𝕜 H).neg a.1, MemClosure.neg a.2⟩ :=
        hcompl_choose.right_unique hcompl_self
      calc ((aᶜ : ↥(closureSet 𝕜 H S)) : Projector 𝕜 H)
          = (projectorStructure 𝕜 H).neg a.1 := by rw [heq]
        _ = (projectorStructure 𝕜 H).neg a.1 := rfl
    · intro a b h
      rfl
    · intro a b h
      rfl
private theorem projector_isPBA (𝕜 : Type) [RCLike 𝕜] (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    (projectorStructure 𝕜 H).IsPartialBooleanAlgebra :=
  ⟨fun _ => rfl, fun _ _ h => h.symm,
    fun S hS => projector_isPBA_aux 𝕜 H S hS⟩
/-- **Projector algebras are partial Boolean algebras.** Let $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$. For every nonzero $\mathbb{K}$-Hilbert space $\mathcal{H}$, finite-dimensional
($\mathcal{H} = \mathbb{K}^d$, $d \ge 1$) or not, the orthogonal projections on $\mathcal{H}$
with $0$, $I$, commutation as commeasurability, $\neg E = I - E$, $E \vee F = E + F - EF$ and
$E \wedge F = EF$ form a partial Boolean algebra: every member of
$\mathbf{P}(\mathbb{K}^{<\omega})$ (`projectorClassFinDim`) and of $\mathbf{P}(\mathbb{K}^\infty)$
(`projectorClass`) is a partial Boolean algebra. The scalars range over `RCLike` fields, that is
$\mathbb{R}$ and $\mathbb{C}$.

Source: A. Dawar and N. Shah, Complexity of satisfiability in Kochen–Specker partial Boolean
algebras, 41st Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2026), LIPIcs 380,
37:1–37:25, 2026, doi:10.4230/LIPIcs.LICS.2026.37; arXiv:2602.24164v1, Definitions 2.1 and 5.1. -/
public theorem projectorClass_isPartialBooleanAlgebra (𝕜 : Type) [RCLike 𝕜] :
    (∀ X ∈ projectorClassFinDim 𝕜, X.2.IsPartialBooleanAlgebra) ∧
    (∀ X ∈ projectorClass.{u} 𝕜, X.2.IsPartialBooleanAlgebra) := by
  constructor
  · intro X hX
    obtain ⟨d, _, rfl⟩ := hX
    exact projector_isPBA 𝕜 _
  · intro X hX
    obtain ⟨H, _, _, _, _, rfl⟩ := hX
    exact projector_isPBA 𝕜 H

end MathlibExt.QuantumInformation.ProjectorSatisfiabilityProjectorClassIsPartialBooleanAlgebra
