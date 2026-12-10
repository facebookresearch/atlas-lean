/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.TQBF.ReducePoly

/-!
# The reduction to TQBF equals its explicit form

`reduce_eq`: `Machine.reduce c b x` is the canonical encoding of `Explicit.reduceN c b x`, the
formula with natural-number indices of `CSLibExt.Complexity.TQBF.ReducePoly`. The prefix, the
initial and acceptance clauses and the level clauses are rewritten directly; the step formula is
rewritten wire by wire, the gates of the step circuit with their inputs numbered by the block
positions and wire codes.
-/

@[expose] public section

namespace Cslib.Complexity.TQBF.Machine.Explicit

open Cslib.Turing.MultiTapeTM Cslib.Complexity.TQBF.Reach
open MetaMathlibExt MetaMathlibExt.BitstringEncoding Cslib.Logic.LegacyPL

theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem flatMap_finRange {X : Type*} (n : ℕ) (F : ℕ → List X) :
    (List.finRange n).flatMap (fun j : Fin n => F j.val) = (List.range n).flatMap F := by
  rw [← map_val_finRange, List.flatMap_map]

theorem map_finRange {X : Type*} (n : ℕ) (F : ℕ → X) :
    (List.finRange n).map (fun j : Fin n => F j.val) = (List.range n).map F := by
  rw [← map_val_finRange, List.map_map]
  rfl

theorem flatMap_cells {X : Type*} (K D : ℕ) (G : ℕ → ℕ → Bool → List X) :
    (List.finRange K).flatMap (fun i : Fin K =>
        (List.finRange D).flatMap (fun u : Fin D => G i u false ++ G i u true)) =
      (List.finRange K).flatMap (fun i : Fin K =>
        (List.range D).flatMap (fun u => G i u false ++ G i u true)) := by
  apply List.flatMap_congr
  intro i _
  exact flatMap_finRange D (fun u => G i u false ++ G i u true)

theorem range'_zero (n : ℕ) : List.range' 0 n = List.range n := List.range_eq_range'.symm

variable {k : ℕ} (c : Code k) (b : Bounds)

/-! ### The prefix -/

theorem qPrefix_eq (n : ℕ) :
    qPrefix (WN c b n) (IN b n) (GN c b n) =
      prefixN c b n (List.range (WN c b n)) (List.range (2 * WN c b n)) (List.range (IN b n))
        (List.range (GN c b n)) := by
  unfold qPrefix prefixN lvlsPref auxBase
  simp only [Nat.sub_zero, range'_zero]
  congr 1
  · simp [exBlock, range'_zero]
  · congr 1
    · apply List.flatMap_congr
      intro r _
      simp [lvlPref, exBlock, List.range'_eq_map_range, Function.comp_def, sLoc]
    · simp only [exBlock, List.range'_eq_map_range, List.map_map, Function.comp_def]
      rfl

/-! ### The level clauses -/

theorem lvlsMat_eq (n : ℕ) :
    lvlsMat (WN c b n) (IN b n) 0 = lvlN c b n (List.range (WN c b n)) (List.range (IN b n)) := by
  simp only [lvlsMat, lvlN, Nat.sub_zero, range'_zero]
  apply List.flatMap_congr
  intro r _
  unfold lvlMat
  rw [← flatMap_finRange]
  apply List.flatMap_congr
  intro j _
  cases r with
  | zero => simp [xLoc, yLoc, zLoc, wLoc, mLoc, sLoc]
  | succ r => simp [xLoc, yLoc, zLoc, wLoc, mLoc, sLoc]


/-! ### Initial and acceptance clauses -/

section Fixed

variable (x : List Bool)

/-- The parameters of the step circuit on `x`. -/
local notation "𝒫" => prmOf c b x

theorem P_W : (𝒫).W = WN c b x.length := rfl

theorem P_G : (𝒫).G = GN c b x.length := rfl

theorem levels_eq : b.levels x.length = IN b x.length := rfl

theorem P_N : (𝒫).N = c.stateBound := rfl

theorem P_m : (𝒫).m = x.length + 2 := rfl

theorem tape_cell_nil (z : ℤ) : Code.Tape.cell (([], []) : Code.Tape) z = none := by
  rcases z with z | z <;> rfl

theorem encF_init (j : Fin (𝒫).W) :
    (𝒫).encF Code.Config.init j = (decide ((j : ℕ) = 0) || decide ((j : ℕ) = c.stateBound + 1)) := by
  have hN := P_N c b x
  have hm := P_m c b x
  by_cases h : ∃ bt : (𝒫).B, bt.idx = j
  · obtain ⟨bt, rfl⟩ := h
    rw [Prm.encF_idx]
    show _ = (decide (bt.code = 0) || decide (bt.code = c.stateBound + 1))
    have fin : ∀ (P A B : Prop) [Decidable P] [Decidable A] [Decidable B], (P ↔ A ∨ B) →
        decide P = (decide A || decide B) := by
      intro P A B _ _ _ h
      rw [Bool.eq_iff_iff]
      simp [h]
    cases bt with
    | st q =>
      have hq := q.isLt
      simp only [Prm.enc, Code.Config.init, Option.some.injEq, Bit.code]
      exact fin _ _ _ (by omega)
    | ip p =>
      have hi : (Code.Config.init : Code.Config (𝒫).k).inputPos = 1 := rfl
      simp only [Prm.enc, Bit.code, hN, hi]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Bool.or_eq_true]
      have := Code.zero_lt_stateBound c
      omega
    | cell i u bb =>
      simp only [Prm.enc, Code.Config.init, Bit.code, hN, hm, tape_cell_nil]
      rw [decide_eq_false (by omega), decide_eq_false (by omega)]
      cases bb <;> rfl
    | ow =>
      simp only [Prm.enc, Code.Config.init, Bit.code, hN, hm]
      rw [decide_eq_false (by omega), decide_eq_false (by omega)]
      rfl
    | ov =>
      simp only [Prm.enc, Code.Config.init, Bit.code, hN, hm]
      rw [decide_eq_false (by omega), decide_eq_false (by omega)]
      rfl
  · have h0 : (j : ℕ) ≠ 0 := by
      intro h0
      exact h ⟨.st ⟨0, Code.zero_lt_stateBound c⟩, Fin.ext (by simp [Bit.idx, Bit.code, h0])⟩
    have h1 : (j : ℕ) ≠ c.stateBound + 1 := by
      intro h1
      exact h ⟨.ip ⟨1, by rw [hm]; omega⟩, Fin.ext (by simp [Bit.idx, Bit.code, h1, hN])⟩
    unfold Prm.encF
    simp [h, h0, h1]

theorem initCNF_eq :
    initCNF (𝒫).W ((𝒫).encF Code.Config.init) = initN c (List.range (WN c b x.length)) := by
  unfold initCNF initN
  rw [← map_finRange]
  apply List.map_congr_left
  intro j _
  rw [encF_init]

theorem acc_eq :
    relabel ((𝒫).W + ·) [[(((Bit.ov : (𝒫).B).idx : ℕ), true)]] =
      [[(WN c b x.length + (c.stateBound + mN x.length + 1), true)]] := rfl

/-! ### The wires of the step circuit -/

/-- The depth of the step formula. -/
local notation "ℐ" => b.levels x.length

/-- The numbering of the inputs of the step circuit. -/
local notation "μ" => Sum.elim (xLoc (Prm.W (prmOf c b x)) (b.levels x.length))
  (Prm.aloc (prmOf c b x) (b.levels x.length))

theorem levels_pos : b.levels x.length = (IN b x.length - 1) + 1 := by
  unfold Bounds.levels IN; omega

theorem xLoc_eq (j : Fin (𝒫).W) : xLoc (𝒫).W ℐ j = xBN c b x.length + j := by
  rw [levels_pos b x]
  rfl

theorem yLoc_eq (j : Fin (𝒫).W) : yLoc (𝒫).W ℐ j = yBN c b x.length + j := by
  rw [levels_pos b x]
  simp only [yLoc, wLoc, yBN, xBN, lvlBase, P_W]
  omega

theorem mu_inl (bt : (𝒫).B) : μ (Sum.inl bt.idx) = xBN c b x.length + bt.code := by
  simp only [Sum.elim_inl, xLoc_eq]
  rfl

theorem mu_inr (a : (𝒫).Nm') : μ (Sum.inr a) = auxN c b x.length + a.code := rfl

theorem defClauses_map (y : ℕ) (g : Gate (𝒫).Wire) :
    defClauses y (g.map μ) = defC y g.1 (g.2.map fun l => (μ l.1, l.2)) := by
  rw [defC_eq]; rfl

theorem symIs_eq (p : ℕ) (a : Option Bool) :
    decide (Code.Config.inputSym x p = a) = symIs x p a := by
  unfold Code.Config.inputSym symIs
  by_cases hp : p = 0
  · cases a <;> simp [hp]
  · rw [ite_eq_right hp]
    by_cases hl : p - 1 < x.length
    · rw [List.getElem?_eq_getElem hl]
      cases a with
      | none => simp [hp]; omega
      | some bb =>
        rw [List.getD_eq_getElem _ _ hl]
        simp only [hp, decide_false, Bool.not_false, show p ≤ x.length by omega, decide_true,
          Bool.true_and, Option.some.injEq]
        cases x[p - 1] <;> cases bb <;> rfl
    · rw [List.getElem?_eq_none (by omega)]
      cases a with
      | none => simp; omega
      | some bb => simp [hp]; omega

theorem w_inS (a : Option Bool) :
    defClauses ((𝒫).aloc ℐ (.inS a)) (((𝒫).gate (.inS a)).map μ) =
      clInS c b x.length x (List.range (mN x.length)) a := by
  rw [defClauses_map]
  unfold clInS
  congr 1
  simp only [Prm.gate, List.map_map, Function.comp_def]
  rw [← map_val_finRange, List.filter_map, List.map_map]
  apply congrArg₂ List.map
  · funext p
    exact Prod.ext (mu_inl c b x (.ip p)) rfl
  · apply List.filter_congr
    intro p _
    exact symIs_eq x p a

theorem readLits_map (i : Fin (𝒫).k) (w : Option Bool) :
    ((𝒫).readLits i w).map (fun l => (μ l.1, l.2)) = readN c b x.length i w := by
  cases w <;> rfl

theorem w_sit (t : Fin (𝒫).E) :
    defClauses ((𝒫).aloc ℐ (.sit t)) (((𝒫).gate (.sit t)).map μ) = clSit c b x.length t := by
  rw [defClauses_map]
  unfold clSit
  simp only [Prm.gate]
  split <;> split
  · congr 1
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_flatMap, readLits_map]
    rfl
  · rename_i h1 h2; exact absurd h1 h2
  · rename_i h1 h2; exact absurd h2 h1
  · rfl

theorem w_sig (s : Sig (𝒫).k) :
    defClauses ((𝒫).aloc ℐ (.sig s)) (((𝒫).gate (.sig s)).map μ) = clSig c b x.length s := by
  rw [defClauses_map]
  unfold clSig
  simp only [Prm.gate, List.map_map, Function.comp_def]
  rfl

theorem w_keep (i : Fin (𝒫).k) (bb : Bool) :
    defClauses ((𝒫).aloc ℐ (.keep i bb)) (((𝒫).gate (.keep i bb)).map μ) =
      clKeep c b x.length i bb := by
  rw [defClauses_map]; rfl

theorem w_hc (i : Fin (𝒫).k) (bb : Bool) :
    defClauses ((𝒫).aloc ℐ (.hc i bb)) (((𝒫).gate (.hc i bb)).map μ) =
      clHc c b x.length i bb := by
  cases bb <;> (rw [defClauses_map]; rfl)

theorem w_aL (p : Fin (𝒫).m) :
    defClauses ((𝒫).aloc ℐ (.aL p)) (((𝒫).gate (.aL p)).map μ) = clAL c b x.length p := by
  rw [defClauses_map]; rfl

theorem w_aR (p : Fin (𝒫).m) :
    defClauses ((𝒫).aloc ℐ (.aR p)) (((𝒫).gate (.aR p)).map μ) = clAR c b x.length p := by
  rw [defClauses_map]; rfl

theorem w_aS (p : Fin (𝒫).m) :
    defClauses ((𝒫).aloc ℐ (.aS p)) (((𝒫).gate (.aS p)).map μ) = clAS c b x.length p := by
  rw [defClauses_map]; rfl

theorem oldL_map (i : Fin (𝒫).k) (v : Fin (𝒫).D) (bb : Bool) :
    (μ ((𝒫).oldL i v bb).1, ((𝒫).oldL i v bb).2) = oldN c b x.length i v bb := by
  unfold Prm.oldL oldN
  by_cases h : (v : ℕ) = (𝒫).R
  · rw [ite_eq_left h]
    have : (v : ℕ) = RN b x.length := h
    simp only [this, decide_true, Bool.cond_true]
    rfl
  · rw [ite_eq_right h]
    have : ¬ (v : ℕ) = RN b x.length := h
    simp only [this, decide_false, Bool.cond_false]
    rfl

theorem w_cL (i : Fin (𝒫).k) (u : Fin (𝒫).D) (bb : Bool) :
    defClauses ((𝒫).aloc ℐ (.cL i u bb)) (((𝒫).gate (.cL i u bb)).map μ) =
      clCL c b x.length i u bb := by
  rw [defClauses_map]
  unfold clCL
  simp only [Prm.gate]
  split
  · rename_i h
    rw [show decide ((u : ℕ) = 0) = true from decide_eq_true h]
    rfl
  · rename_i h
    rw [show decide ((u : ℕ) = 0) = false from decide_eq_false h]
    simp only [List.map_cons, List.map_nil, oldL_map]
    rfl

theorem w_cR (i : Fin (𝒫).k) (u : Fin (𝒫).D) (bb : Bool) :
    defClauses ((𝒫).aloc ℐ (.cR i u bb)) (((𝒫).gate (.cR i u bb)).map μ) =
      clCR c b x.length i u bb := by
  rw [defClauses_map]
  unfold clCR
  simp only [Prm.gate]
  split
  · rename_i h
    have h' : (u : ℕ) + 1 = DN b x.length := h
    rw [show decide ((u : ℕ) + 1 = DN b x.length) = true from decide_eq_true h']
    rfl
  · rename_i h
    have h' : ¬ ((u : ℕ) + 1 = DN b x.length) := h
    rw [show decide ((u : ℕ) + 1 = DN b x.length) = false from decide_eq_false h']
    simp only [List.map_cons, List.map_nil, oldL_map]
    rfl

theorem w_cS (i : Fin (𝒫).k) (u : Fin (𝒫).D) (bb : Bool) :
    defClauses ((𝒫).aloc ℐ (.cS i u bb)) (((𝒫).gate (.cS i u bb)).map μ) =
      clCS c b x.length i u bb := by
  rw [defClauses_map]
  unfold clCS
  simp only [Prm.gate, List.map_cons, List.map_nil, oldL_map]
  rfl

theorem w_oK : defClauses ((𝒫).aloc ℐ .oK) (((𝒫).gate .oK).map μ) = clOK c b x.length := by
  rw [defClauses_map]; rfl

theorem w_oN : defClauses ((𝒫).aloc ℐ .oN) (((𝒫).gate .oN).map μ) = clON c b x.length := by
  rw [defClauses_map]; rfl

theorem wires_eq :
    (allNm (𝒫).E (𝒫).m (𝒫).k (𝒫).D).flatMap
        (fun a => defClauses ((𝒫).aloc ℐ a) (((𝒫).gate a).map μ)) =
      wInS c b x.length x (List.range (mN x.length)) ++ (wSit c b x.length ++
        (wSig c b x.length ++ (wKeepHc c b x.length ++ (wA c b x.length (List.range (mN x.length))
          ++ (wCells c b x.length (List.range (DN b x.length)) ++
            (clOK c b x.length ++ clON c b x.length)))))) := by
  simp only [allNm, cellNm, bools, List.flatMap_append, List.flatMap_map, List.flatMap_assoc,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    w_inS, w_sit, w_sig, w_keep, w_hc, w_aL, w_aR, w_aS, w_cL, w_cR, w_cS, w_oK, w_oN]
  simp only [flatMap_finRange (F := fun p => clAL c b x.length p),
    flatMap_finRange (F := fun p => clAR c b x.length p),
    flatMap_finRange (F := fun p => clAS c b x.length p),
    flatMap_cells (G := clCL c b x.length), flatMap_cells (G := clCR c b x.length),
    flatMap_cells (G := clCS c b x.length)]
  simp only [wInS, wSit, wSig, wKeepHc, wA, wCells, List.append_assoc]
  rfl

end Fixed

end Cslib.Complexity.TQBF.Machine.Explicit
