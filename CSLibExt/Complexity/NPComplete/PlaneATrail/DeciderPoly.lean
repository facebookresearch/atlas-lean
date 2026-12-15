/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlaneATrail.Decider
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListPoly
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Canon
import Mathlib.Tactic.Linarith

/-!
# The explicit decider is polynomially realized

Every function in `PlaneATrail/Decider.lean` is a composition of polynomially realized steps:
arithmetic, list quantifiers, indexing, relaxation closures driven by lists of the right length,
and folds. Loops whose length is a number of the instance (vertices, darts) are driven by lists
of that length built from the rotation list, under the structural guard `n ≤ R.length` where
needed.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

namespace PlaneTurningCostInstance

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.PolyFun
open Cslib.Complexity.PolynomialEncoding.NatArith MetaMathlibExt.ReachClosure
open MetaMathlibExt.BitstringEncoding

variable (i : PlaneTurningCostInstance)

/-! ### Arithmetic -/

theorem polyFun_mod2 : PolyFun (fun n : ℕ => n % 2) :=
  (ite polyFun_odd (const 1) (const 0)).congr fun n => by
    by_cases h : n % 2 = 1 <;> simp [h]
    omega

theorem polyFun_div4 : PolyFun (fun n : ℕ => n / 4) :=
  (polyFun_half.comp polyFun_half).congr fun n => by show n / 2 / 2 = n / 4; omega

theorem polyFun_mul4 : PolyFun (fun n : ℕ => 4 * n) :=
  (polyFun_double.comp polyFun_double).congr fun n => by show 2 * (2 * n) = 4 * n; omega

theorem polyFun_mod4 : PolyFun (fun n : ℕ => n % 4) :=
  ((pair (polyFun_half.comp (polyFun_mod2.comp polyFun_double)) polyFun_mod2).comp
    polyFun_add).congr fun n => by change 2 * (n / 2 % 2) + n % 2 = n % 4; omega

theorem polyFun_addConst (t : ℕ) : PolyFun (fun n : ℕ => n + t) :=
  ((pair id' (const t)).comp polyFun_add).congr fun _ => rfl

/- `x % L` for `x ≤ L + 1`, without division. -/
def modSmall (x L : ℕ) : ℕ :=
  if L = 0 then x else if x < L then x else if x = L then 0 else if L = 1 then 0 else 1

theorem modSmall_eq {x L : ℕ} (h : x ≤ L + 1) : modSmall x L = x % L := by
  unfold modSmall
  split_ifs with h0 h1 h2 h3
  · subst h0; simp
  · exact (Nat.mod_eq_of_lt h1).symm
  · subst h2; simp
  · subst h3; omega
  · have : x = L + 1 := by omega
    subst this
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem polyFun_modSmall : PolyFun (fun p : ℕ × ℕ => modSmall p.1 p.2) := by
  have hL0 : PolyFun (fun p : ℕ × ℕ => decide (p.2 = 0)) :=
    ((pair snd (const 0)).comp polyFun_eq).congr fun p => rfl
  have hlt : PolyFun (fun p : ℕ × ℕ => decide (p.1 < p.2)) := polyFun_lt
  have heq : PolyFun (fun p : ℕ × ℕ => decide (p.1 = p.2)) := polyFun_eq
  have hL1 : PolyFun (fun p : ℕ × ℕ => decide (p.2 = 1)) :=
    ((pair snd (const 1)).comp polyFun_eq).congr fun p => rfl
  exact (ite hL0 fst (ite hlt fst (ite heq (const 0) (ite hL1 (const 0) (const 1))))).congr
    fun p => by simp [modSmall]

/-! ### Accessors -/

theorem pN : PolyFun (fun i : PlaneTurningCostInstance => i.1.1) := fst.comp fst
theorem pE : PolyFun (fun i : PlaneTurningCostInstance => i.1.2.1) := fst.comp (snd.comp fst)
theorem pC : PolyFun (fun i : PlaneTurningCostInstance => i.1.2.2.1) :=
  fst.comp (snd.comp (snd.comp fst))
theorem pA : PolyFun (fun i : PlaneTurningCostInstance => i.1.2.2.2.1) :=
  fst.comp (snd.comp (snd.comp (snd.comp fst)))
theorem pB : PolyFun (fun i : PlaneTurningCostInstance => i.1.2.2.2.2) :=
  fst.comp (snd.comp (snd.comp (snd.comp snd)))
theorem pR : PolyFun (fun i : PlaneTurningCostInstance => i.2) := snd

/- Lifting a function of the instance to a function of the instance and an argument. -/
theorem onI {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : PlaneTurningCostInstance → β} (hf : PolyFun f) :
    PolyFun (fun p : PlaneTurningCostInstance × α => f p.1) := fst.comp hf

theorem pRotation : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.rotation p.2) :=
  ((pair (onI pR) snd).comp (getD [])).congr fun _ => rfl

theorem pEdge : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.edge p.2) :=
  ((pair (onI pE) snd).comp (getD (0, 0))).congr fun _ => rfl

/- Substituting computed arguments. -/
theorem appI {α β γ' : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ'] {f : PlaneTurningCostInstance × β → γ'} (hf : PolyFun f)
    {g : PlaneTurningCostInstance × α → β} (hg : PolyFun g) :
    PolyFun (fun p : PlaneTurningCostInstance × α => f (p.1, g p)) :=
  (pair fst hg).comp hf

theorem pOther : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ => p.1.other p.2.1 p.2.2) := by
  have he : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ => p.1.edge p.2.2) :=
    appI pEdge (snd.comp snd)
  have hc : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ =>
      decide ((p.1.edge p.2.2).1 = p.2.1)) :=
    ((pair (he.comp fst) (snd.comp fst)).comp polyFun_eq).congr fun p => rfl
  exact (ite hc (he.comp snd) (he.comp fst)).congr fun p => by simp [other]

theorem pEdgeOf : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.edgeOf p.2) := by
  have hr : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.rotation (p.2 / 4)) :=
    appI pRotation (snd.comp polyFun_div4)
  exact ((pair hr (snd.comp polyFun_mod4)).comp (getD 0)).congr fun p => rfl

theorem pAlphaN : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.alphaN p.2) := by
  have hv : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.2 / 4) := snd.comp polyFun_div4
  have hw : PolyFun (fun p : PlaneTurningCostInstance × ℕ =>
      p.1.other (p.2 / 4) (p.1.edgeOf p.2)) :=
    appI pOther (pair hv pEdgeOf)
  have hr : PolyFun (fun p : PlaneTurningCostInstance × ℕ =>
      (p.1.rotation (p.1.other (p.2 / 4) (p.1.edgeOf p.2))).idxOf (p.1.edgeOf p.2)) :=
    (pair (appI pRotation hw) pEdgeOf).comp idxOf
  exact ((pair (hw.comp polyFun_mul4) hr).comp polyFun_add).congr fun p => rfl

theorem pTurnN (t : ℕ) : PolyFun (fun d : ℕ => turnN t d) :=
  ((pair (polyFun_div4.comp polyFun_mul4)
    ((polyFun_mod4.comp (polyFun_addConst t)).comp polyFun_mod4)).comp polyFun_add).congr
    fun _ => rfl

theorem pPsiInvN : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.psiInvN p.2) :=
  (pAlphaN.comp (pTurnN 3)).congr fun _ => rfl

/-! ### The colouring -/

/- A Boolean list of length `4 * min n R.length`. -/
def drv4 : List Bool :=
  prefixFlags i.1.1 i.2 ++ prefixFlags i.1.1 i.2 ++ prefixFlags i.1.1 i.2 ++ prefixFlags i.1.1 i.2

theorem length_drv4 : i.drv4.length = 4 * min i.1.1 i.2.length := by
  simp only [drv4, List.length_append, length_prefixFlags]; omega

theorem pDrv4 : PolyFun (fun i : PlaneTurningCostInstance => i.drv4) := by
  have h := (pair pN pR).comp prefixFlagsP
  exact ((pair ((pair ((pair h h).comp append) h).comp append) h).comp append).congr
    fun i => rfl

theorem pColourFlags : PolyFun (fun i : PlaneTurningCostInstance => i.colourFlags) := by
  have hq : PolyFun (fun q : PlaneTurningCostInstance × ℕ × List Bool =>
      (q.1.predsH q.2.1).any fun d => q.2.2.getD d false) := by
    have h1 : PolyFun (fun q : PlaneTurningCostInstance × ℕ × List Bool =>
        q.2.2.getD (q.1.psiInvN q.2.1) false) :=
      (pair (snd.comp snd) ((pair fst (snd.comp fst)).comp pPsiInvN)).comp (getD false)
    have h2 : PolyFun (fun q : PlaneTurningCostInstance × ℕ × List Bool =>
        q.2.2.getD (turnN 2 q.2.1) false) :=
      (pair (snd.comp snd) ((snd.comp fst).comp (pTurnN 2))).comp (getD false)
    exact (ite h1 (const true) h2).congr fun q => by
      simp only [predsH, List.any_cons, List.any_nil, Bool.or_false]
      cases q.2.2.getD (q.1.psiInvN q.2.1) false <;> simp
  have h := (pair id' (pair pDrv4 (const 0))).comp (closureCtx hq)
  exact h.congr fun i => by simp only [length_drv4]; rfl

theorem pColN : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.colN p.2) :=
  ((pair (onI pColourFlags) snd).comp (getD false)).congr fun _ => rfl

theorem pBlackLowN : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.blackLowN p.2) := by
  have h4 : PolyFun (fun p : PlaneTurningCostInstance × ℕ => 4 * p.2) := snd.comp polyFun_mul4
  exact (ite (appI pColN h4) h4 (h4.comp (polyFun_addConst 1))).congr fun p => rfl

theorem pWlN : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.wlN p.2) :=
  (ite (appI pColN (snd.comp polyFun_mul4)) (const 1) (const 0)).congr fun _ => rfl

/-! ### Pair costs -/

theorem find_eq_foldl {α β : Type} (P : α → Bool) (g : α → β) (d : β) : ∀ l : List α,
    l.foldl (fun s c => if s.1 then s else if P c then (true, g c) else s) (false, d) =
      match l.find? P with
      | some c => (true, g c)
      | none => (false, d)
  | [] => rfl
  | x :: l => by
    have hstay : ∀ (l : List α) (y : β),
        l.foldl (fun s c => if s.1 then s else if P c then (true, g c) else s) (true, y) =
          (true, y) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons z l ih => intro y; rw [List.foldl_cons]; exact ih y
    rw [List.foldl_cons, List.find?_cons]
    by_cases hx : P x
    · simp only [Bool.false_eq_true, ite_false, hx, ite_true]
      exact hstay l (g x)
    · simp only [Bool.false_eq_true, ite_false, hx]
      exact find_eq_foldl P g d l

/- The test for the cost entry of the transition pair `{e, f}` at `v`. -/
def costEntryP (t : ℕ × ℕ × ℕ) (c : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (c.1 = t.1) && ((decide (c.2.1 = t.2.1) && decide (c.2.2.1 = t.2.2)) ||
    (decide (c.2.1 = t.2.2) && decide (c.2.2.1 = t.2.1)))

theorem pCostEntryP : PolyFun (fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) =>
    costEntryP q.1 q.2) := by
  have e1 : PolyFun (fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) => decide (q.2.1 = q.1.1)) :=
    ((pair (snd.comp fst) (fst.comp fst)).comp polyFun_eq).congr fun q => rfl
  have e2 : PolyFun (fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) => decide (q.2.2.1 = q.1.2.1)) :=
    ((pair (snd.comp (snd.comp fst)) (fst.comp (snd.comp fst))).comp polyFun_eq).congr
      fun q => rfl
  have e3 : PolyFun (fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) => decide (q.2.2.2.1 = q.1.2.2)) :=
    ((pair (snd.comp (snd.comp (snd.comp fst))) (fst.comp (snd.comp snd))).comp
      polyFun_eq).congr fun q => rfl
  have e4 : PolyFun (fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) => decide (q.2.2.1 = q.1.2.2)) :=
    ((pair (snd.comp (snd.comp fst)) (fst.comp (snd.comp snd))).comp polyFun_eq).congr
      fun q => rfl
  have e5 : PolyFun (fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) => decide (q.2.2.2.1 = q.1.2.1)) :=
    ((pair (snd.comp (snd.comp (snd.comp fst))) (fst.comp (snd.comp fst))).comp
      polyFun_eq).congr fun q => rfl
  exact (ite e1 (ite e2 (ite e3 (const true) (ite e4 e5 (const false)))
    (ite e4 e5 (const false))) (const false)).congr fun q => by
      unfold costEntryP
      cases decide (q.2.1 = q.1.1) <;> cases decide (q.2.2.1 = q.1.2.1) <;>
        cases decide (q.2.2.2.1 = q.1.2.2) <;> cases decide (q.2.2.1 = q.1.2.2) <;>
        cases decide (q.2.2.2.1 = q.1.2.1) <;> rfl

theorem pairCostF_eq (v e f : ℕ) : i.pairCostF v e f =
    (i.1.2.2.1.foldl (fun s c => if s.1 then s else
      if costEntryP (v, e, f) c then (true, (c.2.2.2.1, c.2.2.2.2)) else s) (false, (0, 1))).2 := by
  rw [find_eq_foldl]
  unfold pairCostF
  have : (fun c : ℕ × ℕ × ℕ × ℕ × ℕ => decide (c.1 = v ∧ (c.2.1 = e ∧ c.2.2.1 = f ∨
      c.2.1 = f ∧ c.2.2.1 = e))) = costEntryP (v, e, f) := by
    funext c; unfold costEntryP; simp [Bool.decide_and, Bool.decide_or]
  rw [this]
  split
  · next c h => rw [h]
  · next h => rw [h]

theorem pPairCostF :
    PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ × ℕ =>
        p.1.pairCostF p.2.1 p.2.2.1 p.2.2.2) := by
  have hP : PolyFun (fun q : ((ℕ × ℕ × ℕ) × (Bool × (ℕ × ℕ))) × (ℕ × ℕ × ℕ × ℕ × ℕ) =>
      costEntryP q.1.1 q.2) := (pair (fst.comp fst) snd).comp pCostEntryP
  have hs : PolyFun (fun q : ((ℕ × ℕ × ℕ) × (Bool × (ℕ × ℕ))) × (ℕ × ℕ × ℕ × ℕ × ℕ) => q.1.2) :=
    fst.comp snd
  have hval : PolyFun (fun q : ((ℕ × ℕ × ℕ) × (Bool × (ℕ × ℕ))) × (ℕ × ℕ × ℕ × ℕ × ℕ) =>
      (true, (q.2.2.2.2.1, q.2.2.2.2.2))) :=
    pair (const true) (snd.comp (snd.comp (snd.comp snd)))
  have hstep : PolyFun (fun q : ((ℕ × ℕ × ℕ) × (Bool × (ℕ × ℕ))) × (ℕ × ℕ × ℕ × ℕ × ℕ) =>
      if q.1.2.1 then q.1.2 else if costEntryP q.1.1 q.2 then (true, (q.2.2.2.2.1, q.2.2.2.2.2))
        else q.1.2) :=
    ite (hs.comp fst) hs (ite hP hval hs)
  have h := foldlCtx hstep 0 fun t s c => by
    dsimp only
    split_ifs
    · omega
    · have h1 := length_snd_le c
      have h2 := length_snd_le c.2
      have h3 := length_snd_le c.2.2
      have h4 : (bitEncode (true, (c.2.2.2.1, c.2.2.2.2))).length =
          3 + (bitEncode (c.2.2.2.1, c.2.2.2.2)).length := by
        rw [length_bitEncode_pair, length_bitEncode_bool]
      have h5 : (bitEncode s).length ≥ 3 := by
          rw [length_bitEncode_pair, length_bitEncode_bool]; omega
      rw [h4]
      simp only [Prod.mk.eta] at h3 ⊢
      omega
    · omega
  have h' := (pair (snd) (pair (const (false, ((0 : ℕ), (1 : ℕ)))) (onI pC))).comp h
  exact (h'.comp snd).congr fun p => by
    simp only
    rw [pairCostF_eq]

/-! ### Vertex costs and the weight order -/

theorem pAddF : PolyFun (fun p : (ℕ × ℕ) × (ℕ × ℕ) => addF p.1 p.2) := by
  have m1 : PolyFun (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1 * p.2.2) :=
    (pair (fst.comp fst) (snd.comp snd)).comp polyFun_mul
  have m2 : PolyFun (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1 * p.1.2) :=
    (pair (snd.comp fst) (fst.comp snd)).comp polyFun_mul
  have m3 : PolyFun (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2 * p.2.2) :=
    (pair (fst.comp snd) (snd.comp snd)).comp polyFun_mul
  exact (pair ((pair m1 m2).comp polyFun_add) m3).congr fun p => rfl

theorem pLtF : PolyFun (fun p : (ℕ × ℕ) × (ℕ × ℕ) => ltF p.1 p.2) := by
  have m1 : PolyFun (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1 * p.2.2) :=
    (pair (fst.comp fst) (snd.comp snd)).comp polyFun_mul
  have m2 : PolyFun (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1 * p.1.2) :=
    (pair (snd.comp fst) (fst.comp snd)).comp polyFun_mul
  exact ((pair m1 m2).comp polyFun_lt).congr fun p => rfl

theorem pRotE : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ => p.1.rotE p.2.1 p.2.2) :=
  ((pair (appI pRotation (snd.comp fst)) (snd.comp (snd.comp polyFun_mod4))).comp (getD 0)).congr
    fun _ => rfl

/- The pair cost at `v` of the transition pair of rotation positions `wl + s` and `wl + t`. -/
theorem pPairAt (s t : ℕ) : PolyFun (fun p : PlaneTurningCostInstance × ℕ =>
    p.1.pairCostF p.2 (p.1.rotE p.2 (p.1.wlN p.2 + s)) (p.1.rotE p.2 (p.1.wlN p.2 + t))) := by
  have hw : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.wlN p.2) := pWlN
  have hs : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.rotE p.2 (p.1.wlN p.2 + s)) :=
    appI pRotE (pair snd (hw.comp (polyFun_addConst s)))
  have ht : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.rotE p.2 (p.1.wlN p.2 + t)) :=
    appI pRotE (pair snd (hw.comp (polyFun_addConst t)))
  exact ((pair fst (pair snd (pair hs ht))).comp pPairCostF).congr fun p => rfl

theorem pCostInF : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.costInF p.2) :=
  ((pair (pPairAt 0 1) (pPairAt 2 3)).comp pAddF).congr fun p => by
    simp only [Nat.add_zero]; rfl

theorem pCostOutF : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.costOutF p.2) :=
  ((pair (pPairAt 0 3) (pPairAt 2 1)).comp pAddF).congr fun p => by
    simp only [Nat.add_zero]; rfl

theorem bool_ite_or (a b c : Bool) :
    (if a = true then true else if b = true then false else c) = (a || (!b && c)) := by
  cases a <;> cases b <;> rfl

theorem pKeyLt : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ => p.1.keyLt p.2.1 p.2.2) := by
  have ciu : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ => p.1.costInF p.2.1) :=
    ((pair fst (snd.comp fst)).comp pCostInF).congr fun p => rfl
  have civ : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ => p.1.costInF p.2.2) :=
    ((pair fst (snd.comp snd)).comp pCostInF).congr fun p => rfl
  have cou : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ => p.1.costOutF p.2.1) :=
    ((pair fst (snd.comp fst)).comp pCostOutF).congr fun p => rfl
  have cov : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ => p.1.costOutF p.2.2) :=
    ((pair fst (snd.comp snd)).comp pCostOutF).congr fun p => rfl
  have hA : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ =>
      addF (p.1.costInF p.2.1) (p.1.costOutF p.2.2)) := (pair ciu cov).comp pAddF
  have hB : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ =>
      addF (p.1.costInF p.2.2) (p.1.costOutF p.2.1)) := (pair civ cou).comp pAddF
  have hAB : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ =>
      ltF (addF (p.1.costInF p.2.1) (p.1.costOutF p.2.2))
        (addF (p.1.costInF p.2.2) (p.1.costOutF p.2.1))) := (pair hA hB).comp pLtF
  have hBA : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ =>
      ltF (addF (p.1.costInF p.2.2) (p.1.costOutF p.2.1))
        (addF (p.1.costInF p.2.1) (p.1.costOutF p.2.2))) := (pair hB hA).comp pLtF
  have hlt : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ => decide (p.2.1 < p.2.2)) :=
    snd.comp polyFun_lt
  exact (ite hAB (const true) (ite hBA (const false) hlt)).congr fun p =>
    bool_ite_or _ _ _

theorem pInTB : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ => p.1.inTB p.2.1 p.2.2) := by
  have hq : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ => p.2.2 / 4) :=
    snd.comp (snd.comp polyFun_div4)
  have hb : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ => p.1.blackLowN (p.2.2 / 4)) :=
    ((pair fst hq).comp pBlackLowN).congr fun p => rfl
  have he : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ =>
      decide (p.2.2 = p.1.blackLowN (p.2.2 / 4))) :=
    ((pair (snd.comp snd) hb).comp polyFun_eq).congr fun p => rfl
  have hk : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ => p.1.keyLt (p.2.2 / 4) p.2.1) :=
    ((pair fst (pair hq (snd.comp fst))).comp pKeyLt).congr fun p => rfl
  exact (ite he hk (const false)).congr fun p => by
    unfold inTB
    generalize decide (p.2.2 = p.1.blackLowN (p.2.2 / 4)) = a
    cases a <;> rfl

theorem pInKruskal : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.inKruskal p.2) := by
  have hq : PolyFun (fun q : (PlaneTurningCostInstance × ℕ) × ℕ × List Bool =>
      (q.1.1.predsT q.1.2 q.2.1).any fun d => q.2.2.getD d false) := by
    have hI : PolyFun (fun q : (PlaneTurningCostInstance × ℕ) × ℕ × List Bool => q.1.1) :=
      fst.comp fst
    have hv : PolyFun (fun q : (PlaneTurningCostInstance × ℕ) × ℕ × List Bool => q.1.2) :=
      fst.comp snd
    have he : PolyFun (fun q : (PlaneTurningCostInstance × ℕ) × ℕ × List Bool => q.2.1) :=
      snd.comp fst
    have hfl : PolyFun (fun q : (PlaneTurningCostInstance × ℕ) × ℕ × List Bool => q.2.2) :=
      snd.comp snd
    have h2 : PolyFun (fun q : (PlaneTurningCostInstance × ℕ) × ℕ × List Bool => turnN 2 q.2.1) :=
      he.comp (pTurnN 2)
    have g1 : PolyFun (fun q : (PlaneTurningCostInstance × ℕ) × ℕ × List Bool =>
        q.2.2.getD (q.1.1.psiInvN q.2.1) false) :=
      (pair hfl ((pair hI he).comp pPsiInvN)).comp (getD false)
    have g2 : PolyFun (fun q : (PlaneTurningCostInstance × ℕ) × ℕ × List Bool =>
        q.2.2.getD (turnN 2 q.2.1) false) := (pair hfl h2).comp (getD false)
    have t1 : PolyFun (fun q : (PlaneTurningCostInstance × ℕ) × ℕ × List Bool =>
        q.1.1.inTB q.1.2 q.2.1) := (pair hI (pair hv he)).comp pInTB
    have t2 : PolyFun (fun q : (PlaneTurningCostInstance × ℕ) × ℕ × List Bool =>
        q.1.1.inTB q.1.2 (turnN 2 q.2.1)) := (pair hI (pair hv h2)).comp pInTB
    exact (ite g1 (const true) (ite t1 g2 (ite t2 g2 (const false)))).congr fun q => by
      unfold predsT
      simp only [List.cons_append, List.nil_append, List.any_cons]
      generalize q.2.2.getD (q.1.1.psiInvN q.2.1) false = a
      generalize q.1.1.inTB q.1.2 q.2.1 = c
      generalize q.1.1.inTB q.1.2 (turnN 2 q.2.1) = d
      cases a <;> cases c <;> cases d <;> simp
  have hb : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.blackLowN p.2) := pBlackLowN
  have hcl := (pair id' (pair (onI pDrv4) hb)).comp
    (closureCtx (preds := fun c : PlaneTurningCostInstance × ℕ => c.1.predsT c.2) hq)
  have hg : PolyFun (fun p : PlaneTurningCostInstance × ℕ =>
      (closure p.1.drv4.length (p.1.predsT p.2) (p.1.blackLowN p.2)).getD
        (turnN 2 (p.1.blackLowN p.2)) false) :=
    (pair hcl (hb.comp (pTurnN 2))).comp (getD false)
  exact (ite hg (const false) (const true)).congr fun p => by
    unfold inKruskal
    rw [← length_drv4]
    generalize (closure p.1.drv4.length (p.1.predsT p.2) (p.1.blackLowN p.2)).getD
      (turnN 2 (p.1.blackLowN p.2)) false = a
    cases a <;> rfl

/-! ### The tree cost -/

theorem one_le_length_enc : 1 ≤ (bitEncode i).length := by
  rw [length_bitEncode_pair]; omega

theorem length_enc_C_le : (bitEncode i.1.2.2.1).length ≤ (bitEncode i).length := by
  have h1 := length_fst_le i
  have h2 := length_snd_le i.1
  have h3 := length_snd_le i.1.2
  have h4 := length_fst_le i.1.2.2
  omega

theorem pairCostF_size (v e f : ℕ) :
    (i.pairCostF v e f).1.size ≤ (bitEncode i).length ∧
      (i.pairCostF v e f).2.size ≤ (bitEncode i).length := by
  have h1 := i.one_le_length_enc
  unfold pairCostF
  split
  · rename_i c hc
    have hm := List.mem_of_find?_eq_some hc
    have h2 := length_bitEncode_le_of_mem hm
    have h3 := i.length_enc_C_le
    have h4 := length_snd_le c
    have h5 := length_snd_le c.2
    have h6 := length_snd_le c.2.2
    have h7 := length_fst_le c.2.2.2
    have h8 := length_snd_le c.2.2.2
    rw [length_bitEncode_nat] at h7 h8
    dsimp only
    exact ⟨by omega, by omega⟩
  · simp only [Nat.size_zero, Nat.size_one]; omega

theorem length_addF_le {S : ℕ} {x y : ℕ × ℕ} (hx1 : x.1.size ≤ S) (hx2 : x.2.size ≤ S)
    (hy1 : y.1.size ≤ S) (hy2 : y.2.size ≤ S) : (bitEncode (addF x y)).length ≤ 10 * S + 3 := by
  unfold addF
  rw [length_bitEncode_pair, length_bitEncode_nat, length_bitEncode_nat]
  have a1 := size_add_le (x.1 * y.2) (y.1 * x.2)
  have a2 := size_mul_le x.1 y.2
  have a3 := size_mul_le y.1 x.2
  have a4 := size_mul_le x.2 y.2
  omega

/- The cost of a vertex: the in-cost for Kruskal vertices, the out-cost otherwise. -/
def cv (v : ℕ) : ℕ × ℕ := if i.inKruskal v then i.costInF v else i.costOutF v

theorem length_cv_le (v : ℕ) : (bitEncode (i.cv v)).length ≤ 10 * (bitEncode i).length + 3 := by
  unfold cv costInF costOutF
  split <;> apply length_addF_le <;>
    first
    | exact (i.pairCostF_size _ _ _).1
    | exact (i.pairCostF_size _ _ _).2

theorem pCv : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.cv p.2) :=
  (ite pInKruskal pCostInF pCostOutF).congr fun _ => rfl

/- The vertex costs, in vertex order. -/
def costList : List (ℕ × ℕ) := (prefixFlags i.1.1 i.2).mapIdx fun v _ => i.cv v

theorem costList_eq : i.costList = i.verts.map i.cv := by
  unfold costList verts
  apply List.ext_getElem
  · simp [length_prefixFlags]
  · intro j h1 h2
    simp

theorem pCostList : PolyFun (fun i : PlaneTurningCostInstance => i.costList) := by
  have hf : PolyFun (fun q : PlaneTurningCostInstance × ℕ × Bool => q.1.cv q.2.1) :=
    ((pair fst (snd.comp fst)).comp pCv).congr fun q => rfl
  have h := mapIdxPad hf (padK 20) 7 fun t e x => by
    have h1 := t.length_cv_le e
    rw [length_padK]
    dsimp only
    omega
  exact ((pair id' ((pair pN pR).comp prefixFlagsP)).comp h).congr fun i => rfl

theorem foldl_addF_snd : ∀ (l : List (ℕ × ℕ)) (s : ℕ × ℕ),
    (l.foldl addF s).2 = s.2 * (l.map Prod.snd).prod
  | [], s => by simp
  | x :: l, s => by
    rw [List.foldl_cons, foldl_addF_snd l, List.map_cons, List.prod_cons]
    simp only [addF]; ring

theorem size_prod_le : ∀ l : List (ℕ × ℕ),
    (l.map Prod.snd).prod.size ≤ (bitEncode l).length + 1
  | [] => by simp
  | x :: l => by
    rw [List.map_cons, List.prod_cons, length_bitEncode_list_cons]
    have h1 := size_mul_le x.2 (l.map Prod.snd).prod
    have h2 := size_prod_le l
    have h3 := length_snd_le x
    rw [length_bitEncode_nat] at h3
    omega

theorem pFoldAddF : PolyFun (fun l : List (ℕ × ℕ) => l.foldl addF (0, 1)) := by
  have hstep : PolyFun (fun q : (Raw × (ℕ × ℕ)) × (ℕ × ℕ) => addF q.1.2 q.2) :=
    (pair (fst.comp snd) snd).comp pAddF
  have h := foldlClamp 4 hstep
  have hin : PolyFun (fun l : List (ℕ × ℕ) =>
      ((⟨(List.replicate 7 (bitEncode l)).flatten⟩ : Raw), ((0 : ℕ), (1 : ℕ)), l)) :=
    pair (padK 7) (pair (const _) id')
  refine (hin.comp h).congr fun l => ?_
  simp only
  rw [foldl_clampStep]
  intro k x hx s' hs' _
  obtain ⟨N, D⟩ := s'
  have hD : D.size ≤ (bitEncode l).length + 1 := by
    have := congrArg Prod.snd hs'
    simp only at this
    rw [foldl_addF_snd, one_mul] at this
    rw [this]
    have := size_prod_le (l.take k)
    have := length_bitEncode_take l k
    omega
  have hx1 := length_bitEncode_le_of_mem hx
  have hn := length_fst_le x
  have hd := length_snd_le x
  rw [length_bitEncode_nat] at hn hd
  rw [length_padK]
  simp only [addF, length_bitEncode_pair, length_bitEncode_nat]
  have a1 := size_add_le (N * x.2) (x.1 * D)
  have a2 := size_mul_le N x.2
  have a3 := size_mul_le x.1 D
  have a4 := size_mul_le D x.2
  omega

theorem treeCostF_eq : i.treeCostF = i.costList.foldl addF (0, 1) := by
  rw [costList_eq, List.foldl_map]; rfl

theorem pCostCheck : PolyFun (fun i : PlaneTurningCostInstance => i.costCheck) := by
  have hT : PolyFun (fun i : PlaneTurningCostInstance => i.treeCostF) :=
    (pCostList.comp pFoldAddF).congr fun i => i.treeCostF_eq.symm
  have h1 : PolyFun (fun i : PlaneTurningCostInstance => i.treeCostF.1 * i.1.2.2.2.2) :=
    (pair (hT.comp fst) pB).comp polyFun_mul
  have h2 : PolyFun (fun i : PlaneTurningCostInstance => i.1.2.2.2.1 * i.treeCostF.2) :=
    (pair pA (hT.comp snd)).comp polyFun_mul
  exact ((pair h1 h2).comp polyFun_le).congr fun i => rfl

/-! ### Structural checks -/

theorem pAnd {α : Type} [BitstringEncoding α] {f g : α → Bool} (hf : PolyFun f) (hg : PolyFun g) :
    PolyFun (fun x => f x && g x) :=
  (ite hf hg (const false)).congr fun x => by cases f x <;> rfl

theorem pNot {α : Type} [BitstringEncoding α] {f : α → Bool} (hf : PolyFun f) :
    PolyFun (fun x => !f x) :=
  (ite hf (const false) (const true)).congr fun x => by cases f x <;> rfl

theorem pMin : PolyFun (fun p : ℕ × ℕ => min p.1 p.2) :=
  (ite polyFun_le fst snd).congr fun p => by
    by_cases h : p.1 ≤ p.2 <;> simp [h, min_def]

theorem pMax : PolyFun (fun p : ℕ × ℕ => max p.1 p.2) :=
  (ite polyFun_le snd fst).congr fun p => by
    by_cases h : p.1 ≤ p.2 <;> simp [h, max_def]

/- The sorted key of a cost entry. -/
def keyC (c : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (c.1, min c.2.1 c.2.2.1, max c.2.1 c.2.2.1)

theorem pKeyEq : PolyFun (fun q : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) =>
    decide (keyC q.2.1 = keyC q.2.2)) := by
  have hk1 : PolyFun (fun c : ℕ × ℕ × ℕ × ℕ × ℕ => min c.2.1 c.2.2.1) :=
    (pair (snd.comp fst) (snd.comp (snd.comp fst))).comp pMin
  have hk2 : PolyFun (fun c : ℕ × ℕ × ℕ × ℕ × ℕ => max c.2.1 c.2.2.1) :=
    (pair (snd.comp fst) (snd.comp (snd.comp fst))).comp pMax
  have e0 : PolyFun (fun q : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) =>
      decide (q.2.1.1 = q.2.2.1)) :=
    (pair (snd.comp (fst.comp fst)) (snd.comp (snd.comp fst))).comp polyFun_eq
  have e1 : PolyFun (fun q : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) =>
      decide (min q.2.1.2.1 q.2.1.2.2.1 = min q.2.2.2.1 q.2.2.2.2.1)) :=
    (pair (snd.comp (fst.comp hk1)) (snd.comp (snd.comp hk1))).comp polyFun_eq
  have e2 : PolyFun (fun q : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) =>
      decide (max q.2.1.2.1 q.2.1.2.2.1 = max q.2.2.2.1 q.2.2.2.2.1)) :=
    (pair (snd.comp (fst.comp hk2)) (snd.comp (snd.comp hk2))).comp polyFun_eq
  exact (pAnd e0 (pAnd e1 e2)).congr fun q => by
    unfold keyC
    simp only [Prod.mk.injEq, Bool.decide_and]

theorem pWfCheck : PolyFun (fun i : PlaneTurningCostInstance => i.wfCheck) := by
  -- edges
  have hP1 : PolyFun (fun q : ℕ × (ℕ × ℕ) =>
      decide (q.2.1 < q.1 ∧ q.2.2 < q.1 ∧ q.2.1 ≠ q.2.2)) := by
    have a : PolyFun (fun q : ℕ × (ℕ × ℕ) => decide (q.2.1 < q.1)) :=
      (pair (snd.comp fst) fst).comp polyFun_lt
    have b : PolyFun (fun q : ℕ × (ℕ × ℕ) => decide (q.2.2 < q.1)) :=
      (pair (snd.comp snd) fst).comp polyFun_lt
    have c : PolyFun (fun q : ℕ × (ℕ × ℕ) => !decide (q.2.1 = q.2.2)) := pNot (snd.comp polyFun_eq)
    exact (pAnd a (pAnd b c)).congr fun q => by simp [Bool.decide_and]
  have h1 := (pair pN pE).comp (allCtx hP1)
  -- keys
  have hR : PolyFun (fun q : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) =>
      !decide (keyC q.2.1 = keyC q.2.2)) := pNot pKeyEq
  have h2 := (pair (const 0) pC).comp (pairwiseCtx hR)
  -- positive denominators
  have hP3 : PolyFun (fun q : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) => decide (0 < q.2.2.2.2.2)) :=
    (pair (const 0) (snd.comp (snd.comp (snd.comp (snd.comp snd))))).comp polyFun_lt
  have h3 := (pair (const 0) pC).comp (allCtx hP3)
  have h4 : PolyFun (fun i : PlaneTurningCostInstance => decide (0 < i.1.2.2.2.2)) :=
    (pair (const 0) pB).comp polyFun_lt
  refine (pAnd (pAnd (pAnd h1 h2) h3) h4).congr fun i => ?_
  unfold wfCheck
  congr 3
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  change _ ↔ List.Pairwise (· ≠ ·) _
  rw [List.pairwise_map]
  simp only [Bool.not_eq_true', keyC]
  refine ⟨fun h => h.imp ?_, fun h => h.imp ?_⟩ <;> intro a b hab <;> simpa using hab

theorem pEndpoint : PolyFun (fun p : (PlaneTurningCostInstance × ℕ) × ℕ =>
    decide ((p.1.1.edge p.2).1 = p.1.2 ∨ (p.1.1.edge p.2).2 = p.1.2)) := by
  have he : PolyFun (fun p : (PlaneTurningCostInstance × ℕ) × ℕ => p.1.1.edge p.2) :=
    (pair (fst.comp fst) snd).comp pEdge
  have a : PolyFun (fun p : (PlaneTurningCostInstance × ℕ) × ℕ =>
      decide ((p.1.1.edge p.2).1 = p.1.2)) :=
    (pair (he.comp fst) (fst.comp snd)).comp polyFun_eq
  have b : PolyFun (fun p : (PlaneTurningCostInstance × ℕ) × ℕ =>
      decide ((p.1.1.edge p.2).2 = p.1.2)) :=
    (pair (he.comp snd) (fst.comp snd)).comp polyFun_eq
  exact (ite a (const true) b).congr fun p => by
    by_cases h1 : (p.1.1.edge p.2).1 = p.1.2 <;> simp [h1]

theorem pRotCheckAt : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.rotCheckAt p.2) := by
  have hrot : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.rotation p.2) := pRotation
  -- no repeated entry
  have hR : PolyFun (fun q : ℕ × ℕ × ℕ => !decide (q.2.1 = q.2.2)) := pNot (snd.comp polyFun_eq)
  have h1 : PolyFun (fun p : PlaneTurningCostInstance × ℕ => decide (p.1.rotation p.2).Nodup) :=
    ((pair (const 0) hrot).comp (pairwiseCtx hR)).congr fun p => by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]; rfl
  -- every entry is an incident edge
  have hP2 : PolyFun (fun q : (PlaneTurningCostInstance × ℕ) × ℕ =>
      decide (q.2 < q.1.1.1.2.1.length
          ∧ ((q.1.1.edge q.2).1 = q.1.2 ∨ (q.1.1.edge q.2).2 = q.1.2))) := by
    have a : PolyFun (fun q : (PlaneTurningCostInstance × ℕ) × ℕ =>
        decide (q.2 < q.1.1.1.2.1.length)) :=
      (pair snd (fst.comp (fst.comp (pE.comp length)))).comp polyFun_lt
    exact (pAnd a pEndpoint).congr fun q => by simp only [Bool.decide_and]
  have h2 := (pair id' hrot).comp (allCtx hP2)
  -- every incident edge is an entry
  have hP3 : PolyFun (fun q : (PlaneTurningCostInstance × ℕ) × ℕ =>
      !decide ((q.1.1.edge q.2).1 = q.1.2 ∨ (q.1.1.edge q.2).2 = q.1.2) ||
        decide (q.2 ∈ q.1.1.rotation q.1.2)) := by
    have hm : PolyFun (fun q : (PlaneTurningCostInstance × ℕ) × ℕ =>
        decide (q.2 ∈ q.1.1.rotation q.1.2)) := by
      have hx : PolyFun (fun r : ℕ × ℕ => decide (r.2 = r.1)) :=
        ((pair snd fst).comp polyFun_eq).congr fun r => rfl
      exact ((pair snd (fst.comp hrot)).comp (anyCtx hx)).congr fun q => by
        change (q.1.1.rotation q.1.2).any (fun x => decide (x = q.2)) =
          decide (q.2 ∈ q.1.1.rotation q.1.2)
        rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
        simp
    exact (ite pEndpoint hm (const true)).congr fun q => by
      cases decide ((q.1.1.edge q.2).1 = q.1.2 ∨ (q.1.1.edge q.2).2 = q.1.2) <;> rfl
  have h3 := (pair id' (fst.comp pE)).comp (allIdx hP3)
  exact (pAnd (pAnd h1 h2) h3).congr fun p => rfl

/-! ### Connectivity -/

theorem predsV_any (w : ℕ) (g : ℕ → Bool) :
    (i.predsV w).any g = i.1.2.1.any fun p => if p.1 = w then g p.2 else if p.2 = w then g p.1
      else false := by
  unfold predsV
  rw [List.any_flatten, List.any_map]
  congr 1
  funext p
  by_cases h1 : p.1 = w <;> by_cases h2 : p.2 = w <;> simp [h1, h2]

/- The connectivity check with the number of rounds driven by the rotation list. -/
def connCheck' : Bool :=
  (closure (prefixFlags i.1.1 i.2).length i.predsV 0).all id && decide (0 < i.1.1)

theorem connCheck'_eq (h : i.1.1 ≤ i.2.length) : i.connCheck' = i.connCheck := by
  unfold connCheck' connCheck
  rw [length_prefixFlags, min_eq_left h]

theorem pConnCheck' : PolyFun (fun i : PlaneTurningCostInstance => i.connCheck') := by
  have hq : PolyFun (fun q : PlaneTurningCostInstance × ℕ × List Bool =>
      (q.1.predsV q.2.1).any fun d => q.2.2.getD d false) := by
    have hP : PolyFun (fun r : (ℕ × List Bool) × (ℕ × ℕ) =>
        if r.2.1 = r.1.1 then r.1.2.getD r.2.2 false else if r.2.2 = r.1.1 then
          r.1.2.getD r.2.1 false else false) := by
      have e1 : PolyFun (fun r : (ℕ × List Bool) × (ℕ × ℕ) => decide (r.2.1 = r.1.1)) :=
        (pair (snd.comp fst) (fst.comp fst)).comp polyFun_eq
      have e2 : PolyFun (fun r : (ℕ × List Bool) × (ℕ × ℕ) => decide (r.2.2 = r.1.1)) :=
        (pair (snd.comp snd) (fst.comp fst)).comp polyFun_eq
      have g1 : PolyFun (fun r : (ℕ × List Bool) × (ℕ × ℕ) => r.1.2.getD r.2.2 false) :=
        (pair (fst.comp snd) (snd.comp snd)).comp (getD false)
      have g2 : PolyFun (fun r : (ℕ × List Bool) × (ℕ × ℕ) => r.1.2.getD r.2.1 false) :=
        (pair (fst.comp snd) (snd.comp fst)).comp (getD false)
      exact (ite e1 g1 (ite e2 g2 (const false))).congr fun r => by
        by_cases h1 : r.2.1 = r.1.1 <;> by_cases h2 : r.2.2 = r.1.1 <;> simp [h1, h2]
    have h := (pair (pair (snd.comp fst) (snd.comp snd)) (fst.comp pE)).comp (anyCtx hP)
    exact h.congr fun q => by rw [predsV_any]
  have hcl := (pair id' (pair ((pair pN pR).comp prefixFlagsP) (const 0))).comp
    (closureCtx (preds := fun c : PlaneTurningCostInstance => c.predsV) hq)
  have hall : PolyFun (fun l : List Bool => l.all id) :=
    ((pair (const 0) id').comp (allCtx (P := fun q : ℕ × Bool => q.2) snd)).congr fun l => rfl
  have hpos : PolyFun (fun i : PlaneTurningCostInstance => decide (0 < i.1.1)) :=
    (pair (const 0) pN).comp polyFun_lt
  exact (pAnd (hcl.comp hall) hpos).congr fun i => rfl

/-! ### Faces -/

theorem pNext : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ => p.1.next p.2.1 p.2.2) := by
  have hr : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ => p.1.rotation p.2.1) :=
    (pair fst (snd.comp fst)).comp pRotation
  have hx : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ =>
      (p.1.rotation p.2.1).idxOf p.2.2 + 1) :=
    ((pair hr (snd.comp snd)).comp idxOf).comp (polyFun_addConst 1)
  have hj : PolyFun (fun p : PlaneTurningCostInstance × ℕ × ℕ =>
      modSmall ((p.1.rotation p.2.1).idxOf p.2.2 + 1) (p.1.rotation p.2.1).length) :=
    (pair hx (hr.comp length)).comp polyFun_modSmall
  exact ((pair hr hj).comp (getD 0)).congr fun p => by
    change (p.1.rotation p.2.1).getD (modSmall _ _) 0 = _
    rw [modSmall_eq (by have := List.idxOf_le_length (a := p.2.2) (l := p.1.rotation p.2.1); omega)]
    rfl

/- The opposite dart, without truncated subtraction. -/
def dPrime (d : ℕ) : ℕ := if d % 2 = 0 then d + 1 else 2 * (d / 2)

theorem faceStep_eq (d : ℕ) : i.faceStep d =
    2 * i.next (i.tail (dPrime d)) (dPrime d / 2) +
      if (i.edge (i.next (i.tail (dPrime d)) (dPrime d / 2))).1
          = i.tail (dPrime d) then 0 else 1 := by
  have : (if d % 2 = 0 then d + 1 else d - 1) = dPrime d := by
    unfold dPrime; split <;> omega
  unfold faceStep
  simp only [this]

theorem pDPrime : PolyFun dPrime := by
  have h0 : PolyFun (fun d : ℕ => decide (d % 2 = 0)) :=
    ((pair polyFun_mod2 (const 0)).comp polyFun_eq).congr fun d => rfl
  exact (ite h0 (polyFun_addConst 1) (polyFun_half.comp polyFun_double)).congr fun d => by
    unfold dPrime; by_cases h : d % 2 = 0 <;> simp [h]

theorem pTail : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.tail p.2) := by
  have h0 : PolyFun (fun p : PlaneTurningCostInstance × ℕ => decide (p.2 % 2 = 0)) :=
    ((pair (snd.comp polyFun_mod2) (const 0)).comp polyFun_eq).congr fun p => rfl
  have he : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.edge (p.2 / 2)) :=
    (pair fst (snd.comp polyFun_half)).comp pEdge
  exact (ite h0 (he.comp fst) (he.comp snd)).congr fun p => by
    unfold tail; by_cases h : p.2 % 2 = 0 <;> simp [h]

theorem pFaceStep : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.faceStep p.2) := by
  have hd : PolyFun (fun p : PlaneTurningCostInstance × ℕ => dPrime p.2) := snd.comp pDPrime
  have hv : PolyFun (fun p : PlaneTurningCostInstance × ℕ => p.1.tail (dPrime p.2)) :=
    (pair fst hd).comp pTail
  have hk : PolyFun (fun p : PlaneTurningCostInstance × ℕ =>
      p.1.next (p.1.tail (dPrime p.2)) (dPrime p.2 / 2)) :=
    (pair fst (pair hv (hd.comp polyFun_half))).comp pNext
  have hc : PolyFun (fun p : PlaneTurningCostInstance × ℕ =>
      decide ((p.1.edge (p.1.next (p.1.tail (dPrime p.2)) (dPrime p.2 / 2))).1 =
        p.1.tail (dPrime p.2))) :=
    (pair (((pair fst hk).comp pEdge).comp fst) hv).comp polyFun_eq
  exact ((pair (hk.comp polyFun_double) (ite hc (const 0) (const 1))).comp polyFun_add).congr
    fun p => by rw [faceStep_eq]; simp only [decide_eq_true_eq]

theorem getD_mem_or {α : Type} (l : List α) (j : ℕ) (d : α) : l.getD j d ∈ l ∨ l.getD j d = d := by
  by_cases h : j < l.length
  · left; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
  · right; exact List.getD_eq_default _ _ (by omega)

theorem size_next_le (v k : ℕ) : (i.next v k).size ≤ (bitEncode i).length := by
  unfold next
  rcases getD_mem_or (i.rotation v) (((i.rotation v).idxOf k + 1) % (i.rotation v).length) 0
    with h | h
  · have h1 := length_bitEncode_le_of_mem h
    rw [length_bitEncode_nat] at h1
    have h2 : (bitEncode (i.rotation v)).length ≤ (bitEncode i).length := by
      unfold rotation
      rcases getD_mem_or i.2 v [] with h3 | h3
      · have := length_bitEncode_le_of_mem h3
        have := length_snd_le i
        omega
      · rw [h3]; simp [bitEncode_list_nil]
    omega
  · rw [h]; simp

theorem size_faceStep_le (d : ℕ) : (i.faceStep d).size ≤ (bitEncode i).length + 4 := by
  rw [faceStep_eq]
  have h1 := i.size_next_le (i.tail (dPrime d)) (dPrime d / 2)
  have h2 := size_add_le (2 * i.next (i.tail (dPrime d)) (dPrime d / 2))
    (if (i.edge (i.next (i.tail (dPrime d)) (dPrime d / 2))).1 = i.tail (dPrime d) then 0 else 1)
  have h3 := size_mul_le 2 (i.next (i.tail (dPrime d)) (dPrime d / 2))
  have h4 : (if (i.edge (i.next (i.tail (dPrime d)) (dPrime d / 2))).1 = i.tail (dPrime d)
      then 0 else 1 : ℕ).size ≤ 1 := by split <;> simp
  have h5 : (2 : ℕ).size = 2 := by decide
  omega

theorem iter_eq_foldl {α : Type} (f : ℕ → ℕ) (d : ℕ) : ∀ (L : List α) (j : ℕ) (s : Bool),
    (L.foldl (fun q _ => (f q.1, q.2 && decide (d ≤ q.1))) (f^[j] d, s)).2 =
      (s && (List.range' j L.length).all fun n => decide (d ≤ f^[n] d))
  | [], j, s => by simp
  | x :: L, j, s => by
    rw [List.foldl_cons]
    simp only
    rw [← Function.iterate_succ_apply' f j d, iter_eq_foldl f d L (j + 1), List.length_cons,
      List.range'_succ]
    simp [Bool.and_assoc]

/- The faces count with both loops driven by the doubled edge list. -/
def facesCount' : ℕ :=
  ((List.range (i.1.2.1 ++ i.1.2.1).length).filter fun d =>
    ((i.1.2.1 ++ i.1.2.1).foldl (fun q _ => (i.faceStep q.1, q.2 && decide (d ≤ q.1)))
      (d, true)).2).length

theorem facesCount'_eq : i.facesCount' = i.facesCount := by
  unfold facesCount' facesCount
  have hl : (i.1.2.1 ++ i.1.2.1).length = 2 * i.1.2.1.length := by simp; omega
  congr 1
  rw [hl]
  congr 1
  funext d
  have := iter_eq_foldl i.faceStep d (i.1.2.1 ++ i.1.2.1) 0 true
  simp only [Function.iterate_zero, id, Bool.true_and] at this
  rw [this, hl, List.range_eq_range']

theorem pFacesCount' : PolyFun (fun i : PlaneTurningCostInstance => i.facesCount') := by
  have hstep : PolyFun (fun q : ((PlaneTurningCostInstance × ℕ) × (ℕ × Bool)) × (ℕ × ℕ) =>
      (q.1.1.1.faceStep q.1.2.1, q.1.2.2 && decide (q.1.1.2 ≤ q.1.2.1))) := by
    have hf : PolyFun (fun q : ((PlaneTurningCostInstance × ℕ) × (ℕ × Bool)) × (ℕ × ℕ) =>
        q.1.1.1.faceStep q.1.2.1) :=
      (pair (fst.comp (fst.comp fst)) (fst.comp (snd.comp fst))).comp pFaceStep
    have hle : PolyFun (fun q : ((PlaneTurningCostInstance × ℕ) × (ℕ × Bool)) × (ℕ × ℕ) =>
        decide (q.1.1.2 ≤ q.1.2.1)) :=
      (pair (fst.comp (fst.comp snd)) (fst.comp (snd.comp fst))).comp polyFun_le
    exact pair hf (pAnd (fst.comp (snd.comp snd)) hle)
  have h := foldlCtx hstep 8 fun t s x => by
    obtain ⟨c, b⟩ := s
    obtain ⟨t1, t2⟩ := t
    dsimp only
    simp only [length_bitEncode_pair, length_bitEncode_nat, length_bitEncode_bool]
    have := t1.size_faceStep_le c
    omega
  have hin : PolyFun (fun p : PlaneTurningCostInstance × ℕ =>
      ((p.1.1.2.1 ++ p.1.1.2.1).foldl (fun q _ => (p.1.faceStep q.1, q.2 && decide (p.2 ≤ q.1)))
        (p.2, true)).2) :=
    ((pair id' (pair (pair snd (const true)) ((pair (fst.comp pE) (fst.comp pE)).comp append))).comp
      h |>.comp snd).congr fun p => rfl
  have hE2 : PolyFun (fun i : PlaneTurningCostInstance => i.1.2.1 ++ i.1.2.1) :=
    (pair pE pE).comp append
  exact ((pair id' hE2).comp (countIdx hin)).congr fun i => rfl

/-! ### The decider -/

/- The structural check with every loop driven by a list of the instance. -/
def structCheck' : Bool :=
  i.wfCheck && decide (i.1.1 ≤ i.2.length) &&
    (List.range (prefixFlags i.1.1 i.2).length).all
      (fun v => decide ((i.rotation v).length = 4) && i.rotCheckAt v) &&
    decide (0 < i.1.2.1.length) && i.connCheck'
        && decide (i.1.1 + i.facesCount' = i.1.2.1.length + 2)

theorem structCheck'_eq : i.structCheck' = i.structCheck := by
  unfold structCheck' structCheck
  by_cases h : i.1.1 ≤ i.2.length
  · rw [length_prefixFlags, i.connCheck'_eq h, i.facesCount'_eq]
    rfl
  · simp [h]

theorem pStructCheck' : PolyFun (fun i : PlaneTurningCostInstance => i.structCheck') := by
  have h1 : PolyFun (fun i : PlaneTurningCostInstance => decide (i.1.1 ≤ i.2.length)) :=
    (pair pN (pR.comp length)).comp polyFun_le
  have hP : PolyFun (fun p : PlaneTurningCostInstance × ℕ =>
      decide ((p.1.rotation p.2).length = 4) && p.1.rotCheckAt p.2) :=
    pAnd ((pair (pRotation.comp length) (const 4)).comp polyFun_eq) pRotCheckAt
  have h2 := (pair id' ((pair pN pR).comp prefixFlagsP)).comp (allIdx hP)
  have h3 : PolyFun (fun i : PlaneTurningCostInstance => decide (0 < i.1.2.1.length)) :=
    (pair (const 0) (pE.comp length)).comp polyFun_lt
  have h4 : PolyFun (fun i : PlaneTurningCostInstance =>
      decide (i.1.1 + i.facesCount' = i.1.2.1.length + 2)) :=
    (pair ((pair pN pFacesCount').comp polyFun_add)
        ((pE.comp length).comp (polyFun_addConst 2))).comp
      polyFun_eq
  exact (pAnd (pAnd (pAnd (pAnd (pAnd pWfCheck h1) h2) h3) pConnCheck') h4).congr fun i => rfl

theorem pDecider : PolyFun (fun i : PlaneTurningCostInstance => i.decider) :=
  (pAnd pStructCheck' pCostCheck).congr fun i => by
    show (i.structCheck' && i.costCheck) = i.decider
    rw [structCheck'_eq]; rfl

end PlaneTurningCostInstance

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
