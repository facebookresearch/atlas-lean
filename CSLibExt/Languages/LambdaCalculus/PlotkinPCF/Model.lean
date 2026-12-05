/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.PlotkinPCF.Syntax
public import MathlibExt.Order.OmegaCompletePartialOrder.ContinuousHom
public import Mathlib.Order.Category.OmegaCompletePartialOrder

/-!
# PCF with the parallel conditional: the standard model

The standard model of `L_PA` (Plotkin, *LCF considered as a programming language*, Sections 2
and 4): the ground types denote the flat domains `D_o = {⊥, tt, ff}` and `D_ι = {⊥, 0, 1, …}`,
here `Part Bool` and `Part ℕ`, and `D_{σ → τ}` is the domain of ω-continuous maps from `D_σ` to
`D_τ`, ordered pointwise (see below for this notion of continuity). The constants denote:

- `tt`, `ff` and `k_n` their values;
- `(+1)` the successor, `(-1)` the predecessor, undefined at `0`, and `Z` the zero test, all
  strict;
- `⊃_σ p x y`: `x` if `p = tt`, `y` if `p = ff`, `⊥` if `p = ⊥`;
- `:⊃_σ p x y`: `x` if `p = tt`, `y` if `p = ff`, `x` if `p = ⊥` and `x = y`, and `⊥` if
  `p = ⊥` and `x ≠ y`;
- `Y_σ` the least-fixed-point operator `ContinuousHom.lfp`.

Domains are ω-complete partial orders and continuity is Mathlib's ω-Scott continuity: a map is
continuous when it is monotone and preserves the suprema of ω-chains, and `D_{σ → τ}` consists of
such maps. Plotkin defines complete partial orders and continuous functions with directed sets
instead; this file does not show that the two notions give the same function spaces. A map from
a flat domain is ω-continuous as soon as it is monotone, since every ω-chain of a flat domain is
eventually constant (`flat_ωScottContinuous`); the conditionals are ω-continuous curried maps of
three arguments by this criterion applied to each argument. `Tm.denote` is the denotation
`𝒜_PA[[M]]` of a term, an ω-continuous map from environments to the domain of its type.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.PlotkinPCF

open scoped CslibStlc
open OmegaCompletePartialOrder

/-! ### Flat domains -/

section Flat

variable {α β : Type*}

/-- In a flat domain, an element below another is `⊥` or equal to it. -/
theorem Part.eq_none_or_eq_of_le {x y : Part α} (h : x ≤ y) : x = Part.none ∨ x = y := by
  rcases Part.eq_none_or_eq_some x with rfl | ⟨a, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Part.eq_some_iff.mpr (h a (Part.mem_some a))).symm

/-- A map out of a flat domain is monotone as soon as its value at `⊥` lies below all values. -/
theorem Part.monotone_of_none_le [Preorder β] {f : Part α → β} (h : ∀ x, f Part.none ≤ f x) :
    Monotone f := by
  intro x y hxy
  rcases Part.eq_none_or_eq_of_le hxy with rfl | rfl
  · exact h y
  · exact le_rfl

/-- **Chains in a flat domain are eventually constant.** Every ω-chain of `Part α` equals its
supremum from some index on. -/
theorem Part.exists_forall_eq_ωSup (c : Chain (Part α)) : ∃ N, ∀ n ≥ N, c n = ωSup c := by
  classical
  by_cases h : ∃ a, Part.some a ∈ c
  · obtain ⟨a, i, hi⟩ := h
    refine ⟨i, fun n hn => ?_⟩
    change c n = Part.ωSup c
    rw [Part.ωSup_eq_some ⟨i, hi⟩]
    exact Part.eq_some_iff.mpr (c.monotone hn a (hi ▸ Part.mem_some a))
  · refine ⟨0, fun n _ => ?_⟩
    change c n = Part.ωSup c
    rw [Part.ωSup_eq_none h]
    rcases Part.eq_none_or_eq_some (c n) with hn | ⟨a, hn⟩
    · exact hn
    · exact absurd ⟨a, n, hn.symm⟩ h

/-- **Monotone maps out of a flat domain are ω-continuous**: they preserve suprema of ω-chains. -/
theorem flat_ωScottContinuous [OmegaCompletePartialOrder β] {f : Part α → β} (hf : Monotone f) :
    ωScottContinuous f := by
  refine ωScottContinuous.of_monotone_map_ωSup ⟨hf, fun c => ?_⟩
  obtain ⟨N, hN⟩ := Part.exists_forall_eq_ωSup c
  apply le_antisymm
  · rw [← hN N le_rfl]
    exact le_ωSup (c.map ⟨f, hf⟩) N
  · refine ωSup_le _ _ fun n => ?_
    change f (c n) ≤ f (ωSup c)
    rw [← hN (max n N) (le_max_right _ _)]
    exact hf (c.monotone (le_max_left _ _))

/-- **Monotone unary maps of flat domains**, as ω-continuous maps. -/
noncomputable def flat₁ (f : Part α → Part β) (hf : Monotone f) : Part α →𝒄 Part β :=
  ContinuousHom.ofFun f (flat_ωScottContinuous hf)

variable {γ δ : Type*}

/-- **Curried maps of three flat arguments**, as ω-continuous maps: a map that is monotone in
each argument. -/
noncomputable def flat₃ (f : Part α → Part β → Part γ → Part δ)
    (h₁ : ∀ y z, Monotone (f · y z)) (h₂ : ∀ x z, Monotone (f x · z))
    (h₃ : ∀ x y, Monotone (f x y ·)) : Part α →𝒄 (Part β →𝒄 (Part γ →𝒄 Part δ)) :=
  ContinuousHom.ofFun
    (fun x => ContinuousHom.ofFun
      (fun y => ContinuousHom.ofFun (f x y) (flat_ωScottContinuous (h₃ x y)))
      (ContinuousHom.ωScottContinuous_of_apply fun z => flat_ωScottContinuous (h₂ x z)))
    (ContinuousHom.ωScottContinuous_of_apply fun y =>
      ContinuousHom.ωScottContinuous_of_apply fun z => flat_ωScottContinuous (h₁ y z))

theorem flat₃_apply (f : Part α → Part β → Part γ → Part δ) (h₁ h₂ h₃) (x y z) :
    flat₃ f h₁ h₂ h₃ x y z = f x y z :=
  rfl

end Flat

/-! ### The conditionals -/

section Conditionals

variable {α : Type*}

/-- **The sequential conditional of the standard model.** `condFun p x y` is `x` if `p = tt`, `y`
if `p = ff`, and `⊥` if `p = ⊥`. (Plotkin, *LCF considered as a programming language*,
Section 2.) -/
def condFun (p : Part Bool) (x y : Part α) : Part α := p.bind fun b => if b then x else y

open Classical in
/-- **The parallel conditional of the standard model.** `pcondFun p x y` is `x` if `p = tt`, `y`
if `p = ff`, `x` if `p = ⊥` and `x = y`, and `⊥` if `p = ⊥` and `x ≠ y`. (Plotkin, *LCF considered
as a programming language*, Section 4.) -/
noncomputable def pcondFun (p : Part Bool) (x y : Part α) : Part α :=
  if p = Part.some true then x else if p = Part.some false then y else if x = y then x else
    Part.none

theorem condFun_none (x y : Part α) : condFun Part.none x y = Part.none := by
  simp [condFun]

theorem condFun_tt (x y : Part α) : condFun (Part.some true) x y = x := by
  simp [condFun]

theorem condFun_ff (x y : Part α) : condFun (Part.some false) x y = y := by
  simp [condFun]

theorem pcondFun_tt (x y : Part α) : pcondFun (Part.some true) x y = x := by
  simp [pcondFun]

theorem pcondFun_ff (x y : Part α) : pcondFun (Part.some false) x y = y := by
  simp [pcondFun]

theorem pcondFun_none_of_eq (x : Part α) : pcondFun Part.none x x = x := by
  simp [pcondFun]

theorem pcondFun_none_of_ne {x y : Part α} (h : x ≠ y) : pcondFun Part.none x y = Part.none := by
  simp [pcondFun, h]

/-- The values of a conditional at `p = tt`, `p = ff` and `p = ⊥` cover all cases. -/
theorem Part.bool_cases (p : Part Bool) :
    p = Part.none ∨ p = Part.some true ∨ p = Part.some false := by
  rcases Part.eq_none_or_eq_some p with h | ⟨b, rfl⟩
  · exact Or.inl h
  · cases b <;> simp

theorem condFun_monotone₁ (y z : Part α) : Monotone (condFun · y z) :=
  Part.monotone_of_none_le fun x => by rw [condFun_none]; exact bot_le

theorem condFun_monotone₂ (x : Part Bool) (z : Part α) : Monotone (condFun x · z) := by
  refine Part.monotone_of_none_le fun y => ?_
  rcases Part.bool_cases x with rfl | rfl | rfl
  · simp [condFun_none]
  · rw [condFun_tt, condFun_tt]; exact bot_le
  · rw [condFun_ff, condFun_ff]

theorem condFun_monotone₃ (x : Part Bool) (y : Part α) : Monotone (condFun x y ·) := by
  refine Part.monotone_of_none_le fun z => ?_
  rcases Part.bool_cases x with rfl | rfl | rfl
  · simp [condFun_none]
  · rw [condFun_tt, condFun_tt]
  · rw [condFun_ff, condFun_ff]; exact bot_le

theorem pcondFun_monotone₁ (y z : Part α) : Monotone (pcondFun · y z) := by
  refine Part.monotone_of_none_le fun x => ?_
  by_cases hyz : y = z
  · subst hyz
    rcases Part.bool_cases x with rfl | rfl | rfl
    · exact le_rfl
    · rw [pcondFun_none_of_eq, pcondFun_tt]
    · rw [pcondFun_none_of_eq, pcondFun_ff]
  · rw [pcondFun_none_of_ne hyz]; exact bot_le

theorem pcondFun_monotone₂ (x : Part Bool) (z : Part α) : Monotone (pcondFun x · z) := by
  refine Part.monotone_of_none_le fun y => ?_
  rcases Part.bool_cases x with rfl | rfl | rfl
  · by_cases hz : Part.none = z
    · subst hz
      rw [pcondFun_none_of_eq]; exact bot_le
    · rw [pcondFun_none_of_ne hz]; exact bot_le
  · rw [pcondFun_tt]; exact bot_le
  · rw [pcondFun_ff, pcondFun_ff]

theorem pcondFun_monotone₃ (x : Part Bool) (y : Part α) : Monotone (pcondFun x y ·) := by
  refine Part.monotone_of_none_le fun z => ?_
  rcases Part.bool_cases x with rfl | rfl | rfl
  · by_cases hy : y = Part.none
    · subst hy
      rw [pcondFun_none_of_eq]; exact bot_le
    · rw [pcondFun_none_of_ne hy]; exact bot_le
  · rw [pcondFun_tt, pcondFun_tt]
  · rw [pcondFun_ff]; exact bot_le

end Conditionals

/-! ### Domains and denotations -/

/-- **Values of a ground type**: `Bool` for `o` and `ℕ` for `ι`. -/
abbrev Ground.carrier : Ground → Type
  | .o => Bool
  | .ι => ℕ

/-- **Domains of the standard model.** A ground type `σ` denotes the flat domain `Part σ.carrier`
(`{⊥, tt, ff}` for `o` and `{⊥, 0, 1, …}` for `ι`), and `A → B` denotes the ω-complete partial
order of ω-continuous maps from the domain of `A` to the domain of `B`, ordered pointwise.
(Plotkin, *LCF considered as a programming language*, Section 2, with ω-chains in place of
directed sets.) -/
@[reducible] noncomputable def Ty.dom : Ty → ωCPO.{0}
  | .base σ => ωCPO.of (Part σ.carrier)
  | .arr A B => ωCPO.of (Ty.dom A →𝒄 Ty.dom B)

/-- **Least elements of the domains.** -/
@[instance_reducible] noncomputable def Ty.orderBot : (A : Ty) → OrderBot (Ty.dom A)
  | .base σ => inferInstanceAs (OrderBot (Part σ.carrier))
  | .arr A B => @ContinuousHom.instOrderBot (Ty.dom A) (Ty.dom B) _ _ (Ty.orderBot B)

noncomputable instance (A : Ty) : OrderBot (Ty.dom A) := Ty.orderBot A

/-- **Environments.** The domain of environments for a context: the one-point domain for the
empty context, and pairs of an environment and a value of the newest variable otherwise. -/
@[reducible] noncomputable def Env : List Ty → ωCPO.{0}
  | [] => ωCPO.of PUnit
  | A :: Γ => ωCPO.of (Env Γ × Ty.dom A)

/-- **Variable lookup** in an environment, an ω-continuous map. -/
noncomputable def Env.lookup : {Γ : List Ty} → {A : Ty} → Var Γ A → (Env Γ →𝒄 Ty.dom A)
  | _ :: _, _, .zero => ContinuousHom.ofFun Prod.snd
  | _ :: _, _, .succ x => (Env.lookup x).comp (ContinuousHom.ofFun Prod.fst)

/-- **Predecessor of the standard model**: `n - 1` for `n ≥ 1`, and `⊥` at `⊥` and `0`. -/
def predFun (x : Part ℕ) : Part ℕ := x.bind fun n => if n = 0 then Part.none else Part.some (n - 1)

/-- **Zero test of the standard model**: `tt` at `0`, `ff` at `n > 0`, and `⊥` at `⊥`. -/
def isZeroFun (x : Part ℕ) : Part Bool := x.map fun n => decide (n = 0)

theorem predFun_monotone : Monotone predFun :=
  Part.monotone_of_none_le fun _ => by simp only [predFun, Part.bind_none]; exact bot_le

theorem isZeroFun_monotone : Monotone isZeroFun :=
  Part.monotone_of_none_le fun _ => by simp only [isZeroFun, Part.map_none]; exact bot_le

theorem succFun_monotone : Monotone (Part.map Nat.succ) :=
  Part.monotone_of_none_le fun _ => by simp only [Part.map_none]; exact bot_le

namespace Tm

/-- **The standard interpretation of PCF with the parallel conditional.** The denotation `𝒜_PA[[M]]`
of a term `M` of type `A` in a context `Γ` is an ω-continuous map from environments to the domain of
`A`: variables are looked up, abstraction is currying and application is application; `tt`, `ff`
and `k_n` denote their values, `(+1)`, `(-1)` and `Z` the strict successor, predecessor (undefined
at `0`) and zero test, `⊃_σ` the sequential conditional `condFun`, `:⊃_σ` the parallel
conditional `pcondFun`, and `Y_A` the least-fixed-point operator. (Plotkin, *LCF considered as a
programming language*, Sections 2 and 4.) -/
noncomputable def denote : {Γ : List Ty} → {A : Ty} → Tm Γ A → (Env Γ →𝒄 Ty.dom A)
  | _, _, .var x => Env.lookup x
  | _, _, .lam body => ContinuousHom.curry (denote body)
  | _, _, .app f a => ContinuousHom.ofFun (fun η => denote f η (denote a η))
      (ContinuousHom.ωScottContinuous_apply (denote f).ωScottContinuous
        (denote a).ωScottContinuous)
  | _, _, .tt => ContinuousHom.const (Part.some true)
  | _, _, .ff => ContinuousHom.const (Part.some false)
  | _, _, .num n => ContinuousHom.const (Part.some n)
  | _, _, .succ => ContinuousHom.const (flat₁ (Part.map Nat.succ) succFun_monotone)
  | _, _, .pred => ContinuousHom.const (flat₁ predFun predFun_monotone)
  | _, _, .isZero => ContinuousHom.const (flat₁ isZeroFun isZeroFun_monotone)
  | _, _, .cond σ => ContinuousHom.const
      (flat₃ (condFun (α := σ.carrier)) condFun_monotone₁ condFun_monotone₂ condFun_monotone₃)
  | _, _, .pcond σ => ContinuousHom.const
      (flat₃ (pcondFun (α := σ.carrier)) pcondFun_monotone₁ pcondFun_monotone₂
        pcondFun_monotone₃)
  | _, _, .fix _ => ContinuousHom.const ContinuousHom.lfpHom

variable {Γ : List Ty} {A B : Ty} (η : Env Γ)

theorem denote_app (f : Tm Γ (A ⇒ B)) (a : Tm Γ A) :
    denote (.app f a) η = denote f η (denote a η) := rfl

theorem denote_lam (body : Tm (A :: Γ) B) (a : Ty.dom A) :
    denote (.lam body) η a = denote body ((η, a) : Env (A :: Γ)) := rfl

theorem denote_pcond (σ : Ground) (p : Part Bool) (x y : Part σ.carrier) :
    denote (.pcond σ) η p x y = pcondFun p x y := rfl

theorem denote_cond (σ : Ground) (p : Part Bool) (x y : Part σ.carrier) :
    denote (.cond σ) η p x y = condFun p x y := rfl

theorem denote_fix (f : Ty.dom (A ⇒ A)) : denote (.fix A) η f = ContinuousHom.lfp f := rfl

/-! ### Definable functions -/

/-- `Ω` denotes `⊥`. -/
theorem denote_omega (A : Ty) : denote (omega A) η = ⊥ := by
  refine le_antisymm ?_ bot_le
  exact ContinuousHom.lfp_le _ le_rfl

theorem denote_parallelOr (p q : Part Bool) :
    denote parallelOr η p q = pcondFun p (Part.some true) q := rfl

theorem denote_sequentialOr (p q : Part Bool) :
    denote sequentialOr η p q = condFun p (Part.some true) q := rfl

/-- **Sequential and parallel or differ in the model**: at `(⊥, tt)` sequential or is `⊥`, while
parallel or is `tt`. -/
theorem denote_sequentialOr_bot_tt :
    denote sequentialOr η Part.none (Part.some true) = Part.none ∧
      denote parallelOr η Part.none (Part.some true) = Part.some true := by
  rw [denote_sequentialOr, denote_parallelOr, condFun_none]
  exact ⟨rfl, pcondFun_none_of_eq _⟩

open Classical in
/-- **Parallel or is the parallel disjunction of the standard model**: `V p q = tt` when `p = tt`
or `q = tt`, `V ff ff = ff`, and `V p q = ⊥` otherwise, that is when one argument is `⊥` and the
other is not `tt`. -/
theorem denote_parallelOr_eq (p q : Part Bool) :
    denote parallelOr η p q =
      if p = Part.some true ∨ q = Part.some true then Part.some true
      else if p = Part.some false ∧ q = Part.some false then Part.some false else Part.none := by
  rw [denote_parallelOr]
  rcases Part.bool_cases p with rfl | rfl | rfl <;>
    rcases Part.bool_cases q with rfl | rfl | rfl <;> simp [pcondFun]

/-- **The sequential conditional is definable**: `λp a b. :⊃ p (:⊃ p a Ω) (:⊃ p Ω b)` has the
denotation of `⊃_σ`. (Plotkin, *LCF considered as a programming language*, Section 4.) -/
theorem denote_condOfPcond (σ : Ground) : denote (condOfPcond σ) η = denote (.cond σ) η := by
  refine ContinuousHom.ext _ _ fun p => ContinuousHom.ext _ _ fun x => ContinuousHom.ext _ _
    fun y => ?_
  change pcondFun p (pcondFun p x (denote (omega (.base σ)) _))
    (pcondFun p (denote (omega (.base σ)) _) y) = condFun p x y
  rw [denote_omega]
  change pcondFun p (pcondFun p x Part.none) (pcondFun p Part.none y) = condFun p x y
  rcases Part.bool_cases p with rfl | rfl | rfl
  · rw [condFun_none]
    by_cases hx : x = Part.none
    · subst hx
      by_cases hy : Part.none = y
      · subst hy; simp [pcondFun]
      · rw [pcondFun_none_of_eq, pcondFun_none_of_ne hy, pcondFun_none_of_eq]
    · rw [pcondFun_none_of_ne hx]
      by_cases hy : Part.none = y
      · subst hy; simp [pcondFun]
      · rw [pcondFun_none_of_ne hy, pcondFun_none_of_eq]
  · simp [pcondFun_tt, condFun_tt]
  · simp [pcondFun_ff, condFun_ff]

end Tm

end Cslib.Languages.LambdaCalculus.PlotkinPCF
