/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.MixedComplex.Homotopy.Quotient
import MathlibExt.Algebra.Homology.MixedComplex.Homotopy.Coordinates
import MathlibExt.Algebra.Homology.MixedComplex.Homotopy.Operators
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# A signed mixed homotopy with a noninvertible forward chain map

Every term is the integer module Z × Z. The chain differential alternates
between the two coordinate projections; B alternates between N and -N,
where N sends the first coordinate to the second.

The homotopy from the identity to the degree-zero second-coordinate projection
has two genuinely nonzero opposite-sign composites with B. The forward map
is zero in positive chain degrees, but the stored mixed homotopy makes it an
equivalence. The ordinary and cyclic degree-zero classes used below are nonzero.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MathlibExtTest.SignedMixedHomotopy

local notation "V" => ModuleCat.of ℤ (ℤ × ℤ)
local notation "Z" => ModuleCat.of ℤ ℤ
local notation "c" => ComplexShape.down ℕ

@[implicit_reducible]
def P : V ⟶ V :=
  ModuleCat.ofHom ((LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ))

@[implicit_reducible]
def Q : V ⟶ V :=
  ModuleCat.ofHom ((LinearMap.inr ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ))

@[implicit_reducible]
def N : V ⟶ V :=
  ModuleCat.ofHom ((LinearMap.inr ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ))

theorem P_sq : P ≫ P = P := by ext x <;> rfl
theorem Q_sq : Q ≫ Q = Q := by ext x <;> rfl
theorem P_Q : P ≫ Q = 0 := by ext x <;> rfl
theorem Q_P : Q ≫ P = 0 := by ext x <;> rfl
theorem P_N : P ≫ N = N := by ext x <;> rfl
theorem Q_N : Q ≫ N = 0 := by ext x <;> rfl
theorem N_P : N ≫ P = 0 := by ext x <;> rfl
theorem N_Q : N ≫ Q = N := by ext x <;> rfl
theorem N_sq : N ≫ N = 0 := by ext x <;> rfl

theorem P_add_Q : P + Q = 𝟙 V := by
  ext x
  rcases x with ⟨a, b⟩
  simp [P, Q]

theorem Q_add_P : Q + P = 𝟙 V := by rw [add_comm, P_add_Q]

@[implicit_reducible]
def b (n : ℕ) : V ⟶ V := if n % 2 = 0 then P else Q

@[implicit_reducible]
def mixedB (n : ℕ) : V ⟶ V := if n % 2 = 0 then N else -N

theorem b_sq (n : ℕ) : b (n + 1) ≫ b n = 0 := by
  by_cases hn : n % 2 = 0
  · have hn' : (n + 1) % 2 ≠ 0 := by omega
    simp only [b, if_pos hn, if_neg hn', Q_P]
  · have hn' : (n + 1) % 2 = 0 := by omega
    simp only [b, if_neg hn, if_pos hn', P_Q]

@[implicit_reducible]
def chain : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of (fun _ => V) b b_sq

theorem chain_d_succ (n : ℕ) : chain.d (n + 1) n = b n := by
  simp only [chain, ChainComplex.of_d]

@[implicit_reducible]
def model : MixedComplex (ModuleCat ℤ) where
  underlying := chain
  B := mixedB
  B_sq n := by
    dsimp only [mixedB]
    split_ifs <;> simp [Preadditive.neg_comp, Preadditive.comp_neg, N_sq]
  B_b_zero := by
    rw [chain_d_succ]
    exact N_P
  anticomm n := by
    rw [chain_d_succ, chain_d_succ]
    by_cases hn : n % 2 = 0
    · have hn' : (n + 1) % 2 ≠ 0 := by omega
      simp only [mixedB, b, if_pos hn, if_neg hn',
        Preadditive.neg_comp, N_Q, P_N, neg_add_cancel]
    · have hn' : (n + 1) % 2 = 0 := by omega
      simp only [mixedB, b, if_neg hn, if_pos hn',
        Preadditive.comp_neg, N_P, Q_N, neg_zero, add_zero]

@[implicit_reducible]
def rhoF (n : ℕ) : V ⟶ V := if n = 0 then Q else 0

@[implicit_reducible]
def rhoChain : chain ⟶ chain :=
  ChainComplex.ofHom rhoF (fun n => by
    change rhoF (n + 1) ≫ b n = b n ≫ rhoF n
    cases n with
    | zero => simpa only [rhoF, b, if_pos, if_neg, Nat.one_ne_zero,
        zero_comp] using P_Q.symm
    | succ n => simp only [rhoF, Nat.succ_ne_zero, if_neg,
        zero_comp, comp_zero])

@[implicit_reducible]
def rho : model ⟶ model where
  underlying := rhoChain
  comm_B' n := by
    change rhoF n ≫ mixedB n = mixedB n ≫ rhoF (n + 1)
    cases n with
    | zero => simpa only [rhoF, mixedB, if_pos, if_neg, Nat.one_ne_zero,
        comp_zero] using Q_N
    | succ n => simp only [rhoF, Nat.succ_ne_zero, if_neg, zero_comp, comp_zero]

@[implicit_reducible]
def family (i j : ℕ) : chain.X i ⟶ chain.X j :=
  if i + 1 = j then b i else 0

theorem family_next (i : ℕ) : family i (i + 1) = b i := by
  simp only [family, if_pos rfl]

@[implicit_reducible]
def chainHomotopy : _root_.Homotopy (𝟙 chain) rhoChain where
  hom := family
  zero i j hij := by
    change ¬ i + 1 = j at hij
    simp only [family, if_neg hij]
  comm n := by
    cases n with
    | zero =>
      rw [dNext_eq_zero family 0 (by decide),
        prevD_eq family (show c.Rel 1 0 from rfl),
        family_next, chain_d_succ]
      change (𝟙 V : V ⟶ V) = 0 + P ≫ P + Q
      rw [zero_add, P_sq, P_add_Q]
    | succ n =>
      rw [dNext_eq family (show c.Rel (n + 1) n from rfl),
        prevD_eq family (show c.Rel (n + 2) (n + 1) from rfl),
        chain_d_succ, chain_d_succ, family_next, family_next]
      change (𝟙 V : V ⟶ V) = b n ≫ b n + b (n + 1) ≫ b (n + 1) + 0
      by_cases hn : n % 2 = 0
      · have hn' : (n + 1) % 2 ≠ 0 := by omega
        simp only [b, if_pos hn, if_neg hn', P_sq, Q_sq, P_add_Q, add_zero]
      · have hn' : (n + 1) % 2 = 0 := by omega
        simp only [b, if_neg hn, if_pos hn', P_sq, Q_sq, Q_add_P, add_zero]

@[implicit_reducible]
def mixedHomotopy : MixedComplex.Homotopy (𝟙 model) rho where
  underlying := chainHomotopy
  anticomm n := by
    change family n (n + 1) ≫ mixedB (n + 1) +
      mixedB n ≫ family (n + 1) (n + 2) = 0
    rw [family_next, family_next]
    by_cases hn : n % 2 = 0
    · have hn' : (n + 1) % 2 ≠ 0 := by omega
      simp only [b, mixedB, if_pos hn, if_neg hn',
        Preadditive.comp_neg, P_N, N_Q, neg_add_cancel]
    · have hn' : (n + 1) % 2 = 0 := by omega
      simp only [b, mixedB, if_neg hn, if_pos hn',
        Preadditive.neg_comp, Q_N, N_P, neg_zero, add_zero]

@[implicit_reducible]
def equivalence : MixedComplex.HomotopyEquiv model model where
  hom := rho
  inv := 𝟙 model
  homotopyHomInvId :=
    (MixedComplex.Homotopy.ofEq (Category.comp_id rho)).trans mixedHomotopy.symm
  homotopyInvHomId :=
    (MixedComplex.Homotopy.ofEq (Category.id_comp rho)).trans mixedHomotopy.symm

def up : Z ⟶ V := ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ)
def down : V ⟶ Z := ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)

theorem up_down : up ≫ down = 𝟙 Z := by ext x <;> rfl
theorem P_down : P ≫ down = 0 := by ext x <;> rfl

def ordinaryClass : Z ⟶ chain.homology 0 :=
  chain.liftCycles up 0 (c.next_eq_self' 0 (by intro k; change ¬ (k + 1 = 0); omega))
      (by rw [chain.shape 0 0 (by decide), comp_zero]) ≫ chain.homologyπ 0

def ordinaryRead : chain.homology 0 ⟶ Z :=
  chain.homologyι 0 ≫ chain.descOpcycles down 1 (c.prev_eq' (by rfl))
    (by rw [chain_d_succ]; exact P_down)

theorem ordinaryClass_read : ordinaryClass ≫ ordinaryRead = 𝟙 Z := by
  simp only [ordinaryClass, ordinaryRead, Category.assoc,
    HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.p_descOpcycles,
    HomologicalComplex.liftCycles_i_assoc, up_down]

theorem ordinaryClass_ne_zero : ordinaryClass ≠ 0 := by
  intro hz
  have h : (𝟙 Z : Z ⟶ Z) = 0 := by
    rw [← ordinaryClass_read, hz, zero_comp]
  have hv := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) h
  norm_num at hv

def cyclicClass : Z ⟶ model.connesTotal.homology 0 :=
  ordinaryClass ≫ model.connesSBIPresentation.I 0

theorem cyclicClass_ne_zero : cyclicClass ≠ 0 := by
  haveI := CategoryTheory.ConnesSBIPresentation.isIso_I_zero model.connesSBIPresentation
  intro hz
  apply ordinaryClass_ne_zero
  apply (cancel_mono (model.connesSBIPresentation.I 0)).1
  simpa only [cyclicClass, zero_comp] using hz

theorem rhoChain_ne_zero : rhoChain ≠ 0 := by
  intro hz
  have hv := congrArg (fun f : chain ⟶ chain => (f.f 0).hom (0, 1)) hz
  norm_num [rhoChain, rhoF, Q] at hv

theorem rho_positive_component_zero : rho.underlying.f 1 = (0 : V ⟶ V) :=
  rfl

theorem rho_positive_component_not_isIso : ¬ IsIso (rho.underlying.f 1) := by
  intro hi
  haveI := hi
  have hz : (𝟙 V : V ⟶ V) = 0 := by
    rw [← IsIso.inv_hom_id (rho.underlying.f 1),
      rho_positive_component_zero, comp_zero]
  have hv := congrArg (fun f : V ⟶ V => f.hom (1, 0)) hz
  norm_num at hv

example : (model.B 0).hom (1, 0) = (0, 1) := rfl
example : (mixedHomotopy.underlying.hom 0 1).hom (1, 0) = (1, 0) := rfl

example : ((mixedHomotopy.underlying.hom 0 1) ≫ model.B 1).hom (1, 0) = (0, -1) := by
  norm_num [mixedHomotopy, chainHomotopy, family, model, b, mixedB, P, N]

example : (model.B 0 ≫ mixedHomotopy.underlying.hom 1 2).hom (1, 0) = (0, 1) :=
  rfl

example : ((mixedHomotopy.underlying.hom 0 1) ≫ model.B 1 -
    model.B 0 ≫ mixedHomotopy.underlying.hom 1 2).hom (1, 0) ≠ 0 := by
  norm_num [mixedHomotopy, chainHomotopy, family, model, b, mixedB, P, Q, N]

example : (ChainComplex.mixedColumnIso chain 1 0 1 rfl).inv ≫
      (ChainComplex.mixedColumnMapHomotopy chainHomotopy 1).hom 1 2 ≫
        (ChainComplex.mixedColumnIso chain 1 1 2 rfl).hom = -P := by
  rw [ChainComplex.mixedColumnMapHomotopy_coordinates chainHomotopy 1 0 1 1 2 rfl rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    pow_one, Units.neg_smul, one_smul]
  rfl

example : model.connesSummandι 1 0 1 2 rfl rfl ≫
      mixedHomotopy.connesTotal.hom 2 3 =
    P ≫ model.connesSummandι 1 1 2 3 rfl rfl := by
  simpa only [mixedHomotopy, chainHomotopy, family, b] using
    mixedHomotopy.connesSummandι_hom 1 0 1 2 rfl rfl

def firstBasis : Z ⟶ V := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)

theorem firstBasis_ne_zero : firstBasis ≠ 0 := by
  intro hz
  have hv := congrArg (fun f : Z ⟶ V => f.hom (1 : ℤ)) hz
  norm_num [firstBasis] at hv

theorem actualConnesHomotopy_value :
    firstBasis ≫ model.connesSummandι 1 0 1 2 rfl rfl ≫
        mixedHomotopy.connesTotal.hom 2 3 ≫ model.connesSummandπ 1 1 2 3 rfl =
      firstBasis := by
  rw [mixedHomotopy.connesSummandι_hom_assoc 1 0 1 2 rfl rfl]
  rw [model.connesSummandι_π, Category.comp_id]
  rfl

example : mixedHomotopy.connesTotal.hom 2 3 ≠ 0 := by
  intro hz
  have hv := actualConnesHomotopy_value
  rw [hz, comp_zero, zero_comp, comp_zero] at hv
  exact firstBasis_ne_zero hv.symm

example : ¬ IsIso (rho.underlying.f 1) := rho_positive_component_not_isIso

example : (MixedComplex.connesTotalFunctor (C := ModuleCat ℤ)).map rho ≠ 0 :=
  MixedComplex.connesTotalMap_ne_zero rho rhoChain_ne_zero

example : IsIso ((MixedComplex.connesHomologyFunctor (C := ModuleCat ℤ) 0).map rho) := by
  exact (equivalence.connesHomologyIso 0).isIso_hom

example : (MixedComplex.connesSBIDiagramFunctor (C := ModuleCat ℤ)).map rho =
    𝟙 ((MixedComplex.connesSBIDiagramFunctor (C := ModuleCat ℤ)).obj model) :=
  mixedHomotopy.sbiMap_eq.symm.trans
    ((MixedComplex.connesSBIDiagramFunctor (C := ModuleCat ℤ)).map_id model)

example : cyclicClass ≠ 0 := cyclicClass_ne_zero

example : (equivalence.toHomologyIso 0).hom ≫ model.homologyB 0 =
    model.homologyB 0 ≫ (equivalence.toHomologyIso 1).hom :=
  equivalence.homologyOperator_hom 0

example : cyclicClass ≫ (equivalence.connesHomologyIso 0).hom = cyclicClass := by
  have hr : (MixedComplex.connesHomologyFunctor (C := ModuleCat ℤ) 0).map rho = 𝟙 _ :=
    (mixedHomotopy.connesHomologyMap_eq 0).symm.trans
      ((MixedComplex.connesHomologyFunctor (C := ModuleCat ℤ) 0).map_id model)
  rw [MixedComplex.HomotopyEquiv.connesHomologyIso_hom, hr, Category.comp_id]

example : (MixedComplex.homotopyQuotient (ModuleCat ℤ)).map rho =
    (MixedComplex.homotopyQuotient (ModuleCat ℤ)).map (𝟙 model) :=
  ((MixedComplex.homotopyQuotient_map_eq_iff (ModuleCat ℤ) _ _).2
    ⟨mixedHomotopy.symm⟩)

end MathlibExtTest.SignedMixedHomotopy
