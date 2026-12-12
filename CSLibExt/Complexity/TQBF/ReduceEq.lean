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

private theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private theorem flatMap_finRange {X : Type*} (n : ℕ) (F : ℕ → List X) :
    (List.finRange n).flatMap (fun j : Fin n => F j.val) = (List.range n).flatMap F := by
  rw [← map_val_finRange, List.flatMap_map]

private theorem map_finRange {X : Type*} (n : ℕ) (F : ℕ → X) :
    (List.finRange n).map (fun j : Fin n => F j.val) = (List.range n).map F := by
  rw [← map_val_finRange, List.map_map]
  rfl

private theorem flatMap_cells {X : Type*} (K D : ℕ) (G : ℕ → ℕ → Bool → List X) :
    (List.finRange K).flatMap (fun i : Fin K =>
        (List.finRange D).flatMap (fun u : Fin D => G i u false ++ G i u true)) =
      (List.finRange K).flatMap (fun i : Fin K =>
        (List.range D).flatMap (fun u => G i u false ++ G i u true)) := by
  apply List.flatMap_congr
  intro i _
  exact flatMap_finRange D (fun u => G i u false ++ G i u true)

private theorem flatMap_pairs (t D : ℕ) :
    (List.range D).flatMap (fun u => [t + 2 * u, t + 2 * u + 1]) = List.range' t (2 * D) := by
  induction D with
  | zero => rfl
  | succ D ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, show 2 * (D + 1) = 2 * D + 2 by ring, ← List.range'_append_1]
    rfl

private theorem flatMap_cellCodes (s K D : ℕ) :
    (List.range K).flatMap (fun i => (List.range D).flatMap
      (fun u => [s + 2 * (i * D + u), s + 2 * (i * D + u) + 1])) =
      List.range' s (2 * (K * D)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have : (List.range D).flatMap (fun u => [s + 2 * (K * D + u), s + 2 * (K * D + u) + 1]) =
        (List.range D).flatMap (fun u => [(s + 2 * (K * D)) + 2 * u,
          (s + 2 * (K * D)) + 2 * u + 1]) := by
      apply List.flatMap_congr
      intro u _
      congr 1 <;> [skip; congr 1] <;> ring
    rw [this, flatMap_pairs, List.range'_append_1]
    congr 1
    ring

private theorem range'_zero (n : ℕ) : List.range' 0 n = List.range n := List.range_eq_range'.symm

variable {k : ℕ} (c : Code k) (b : Bounds)

/-! ### The prefix -/

private theorem qPrefix_eq (n : ℕ) :
    qPrefix (WN c b n) (b.levels n) (GN c b n) =
      prefixN c b n (List.range (WN c b n)) (List.range (2 * WN c b n)) (List.range (b.levels n))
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

private theorem lvlsMat_eq (n : ℕ) :
    lvlsMat (WN c b n) (b.levels n) 0 = lvlN c b n (List.range (WN c b n)) (List.range (b.levels n))
        := by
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

private theorem P_W : (𝒫).width = WN c b x.length := rfl

private theorem P_G : (𝒫).codes = GN c b x.length := rfl

private theorem P_N : (𝒫).states = c.stateBound := rfl

private theorem P_m : (𝒫).positions = x.length + 2 := rfl

private theorem tape_cell_nil (z : ℤ) : Code.Tape.cell (([], []) : Code.Tape) z = none := by
  rcases z with z | z <;> rfl

private theorem encF_init (j : Fin (𝒫).width) :
    (𝒫).encF Code.Config.init j =
      (decide ((j : ℕ) = 0) || decide ((j : ℕ) = c.stateBound + 1)) := by
  have hN := P_N c b x
  have hm := P_m c b x
  by_cases h : ∃ bt : (𝒫).BlockBit, bt.idx = j
  · obtain ⟨bt, rfl⟩ := h
    rw [Prm.encF_idx]
    change _ = (decide (bt.code = 0) || decide (bt.code = c.stateBound + 1))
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
      have hi : (Code.Config.init : Code.Config (𝒫).tapes).inputPos = 1 := rfl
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

private theorem initCNF_eq :
    initCNF (𝒫).width ((𝒫).encF Code.Config.init) = initN c (List.range (WN c b x.length)) := by
  unfold initCNF initN
  rw [← map_finRange]
  apply List.map_congr_left
  intro j _
  rw [encF_init]

private theorem acc_eq :
    relabel ((𝒫).width + ·) [[(((Bit.ov : (𝒫).BlockBit).idx : ℕ), true)]] =
      [[(WN c b x.length + (c.stateBound + mN x.length + 1), true)]] := rfl

/-! ### The wires of the step circuit -/

/-- The depth of the step formula. -/
local notation "ℐ" => b.levels x.length

/-- The numbering of the inputs of the step circuit. -/
local notation "μ" => Sum.elim (xLoc (Prm.width (prmOf c b x)) (b.levels x.length))
  (Prm.aloc (prmOf c b x) (b.levels x.length))

private theorem levels_pos : b.levels x.length = (b.levels x.length - 1) + 1 := by
  unfold Bounds.levels; omega

private theorem xLoc_eq (j : Fin (𝒫).width) : xLoc (𝒫).width ℐ j = xBN c b x.length + j := by
  rw [levels_pos b x]
  rfl

private theorem yLoc_eq (j : Fin (𝒫).width) : yLoc (𝒫).width ℐ j = yBN c b x.length + j := by
  rw [levels_pos b x]
  simp only [yLoc, wLoc, yBN, xBN, lvlBase, P_W]
  omega

private theorem mu_inl (bt : (𝒫).BlockBit) : μ (Sum.inl bt.idx) = xBN c b x.length + bt.code := by
  simp only [Sum.elim_inl, xLoc_eq]
  rfl

private theorem mu_inr (a : (𝒫).Nm') : μ (Sum.inr a) = auxN c b x.length + a.code := rfl

private theorem defClauses_map (y : ℕ) (g : Gate (𝒫).Wire) :
    defClauses y (g.map μ) = defC y g.1 (g.2.map fun l => (μ l.1, l.2)) := by
  rw [defC_eq]; rfl

private theorem symIs_eq (p : ℕ) (a : Option Bool) :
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

private theorem w_inS (a : Option Bool) :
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

private theorem readLits_map (i : Fin (𝒫).tapes) (w : Option Bool) :
    ((𝒫).readLits i w).map (fun l => (μ l.1, l.2)) = readN c b x.length i w := by
  cases w <;> rfl

private theorem w_sit (t : Fin (𝒫).entries) :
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

private theorem w_sig (s : Sig (𝒫).tapes) :
    defClauses ((𝒫).aloc ℐ (.sig s)) (((𝒫).gate (.sig s)).map μ) = clSig c b x.length s := by
  rw [defClauses_map]
  unfold clSig
  simp only [Prm.gate, List.map_map, Function.comp_def]
  rfl

private theorem w_keep (i : Fin (𝒫).tapes) (bb : Bool) :
    defClauses ((𝒫).aloc ℐ (.keep i bb)) (((𝒫).gate (.keep i bb)).map μ) =
      clKeep c b x.length i bb := by
  rw [defClauses_map]; rfl

private theorem w_hc (i : Fin (𝒫).tapes) (bb : Bool) :
    defClauses ((𝒫).aloc ℐ (.hc i bb)) (((𝒫).gate (.hc i bb)).map μ) =
      clHc c b x.length i bb := by
  cases bb <;> (rw [defClauses_map]; rfl)

private theorem w_aL (p : Fin (𝒫).positions) :
    defClauses ((𝒫).aloc ℐ (.aL p)) (((𝒫).gate (.aL p)).map μ) = clAL c b x.length p := by
  rw [defClauses_map]; rfl

private theorem w_aR (p : Fin (𝒫).positions) :
    defClauses ((𝒫).aloc ℐ (.aR p)) (((𝒫).gate (.aR p)).map μ) = clAR c b x.length p := by
  rw [defClauses_map]; rfl

private theorem w_aS (p : Fin (𝒫).positions) :
    defClauses ((𝒫).aloc ℐ (.aS p)) (((𝒫).gate (.aS p)).map μ) = clAS c b x.length p := by
  rw [defClauses_map]; rfl

private theorem oldL_map (i : Fin (𝒫).tapes) (v : Fin (𝒫).window) (bb : Bool) :
    (μ ((𝒫).oldL i v bb).1, ((𝒫).oldL i v bb).2) = oldN c b x.length i v bb := by
  unfold Prm.oldL oldN
  by_cases h : (v : ℕ) = (𝒫).radius
  · rw [ite_eq_left h]
    have : (v : ℕ) = (2 * b.space x.length) := h
    simp only [this, decide_true, Bool.cond_true]
    rfl
  · rw [ite_eq_right h]
    have : ¬ (v : ℕ) = (2 * b.space x.length) := h
    simp only [this, decide_false, Bool.cond_false]
    rfl

private theorem w_cL (i : Fin (𝒫).tapes) (u : Fin (𝒫).window) (bb : Bool) :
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

private theorem w_cR (i : Fin (𝒫).tapes) (u : Fin (𝒫).window) (bb : Bool) :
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

private theorem w_cS (i : Fin (𝒫).tapes) (u : Fin (𝒫).window) (bb : Bool) :
    defClauses ((𝒫).aloc ℐ (.cS i u bb)) (((𝒫).gate (.cS i u bb)).map μ) =
      clCS c b x.length i u bb := by
  rw [defClauses_map]
  unfold clCS
  simp only [Prm.gate, List.map_cons, List.map_nil, oldL_map]
  rfl

private theorem w_oK : defClauses ((𝒫).aloc ℐ .oK) (((𝒫).gate .oK).map μ) = clOK c b x.length := by
  rw [defClauses_map]; rfl

private theorem w_oN : defClauses ((𝒫).aloc ℐ .oN) (((𝒫).gate .oN).map μ) = clON c b x.length := by
  rw [defClauses_map]; rfl

private theorem wires_eq :
    (allNm (𝒫).entries (𝒫).positions (𝒫).tapes (𝒫).window).flatMap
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

/-! ### The output gates of the step circuit -/

private theorem outG_idx (bt : (𝒫).BlockBit) : (𝒫).outG bt.idx = (𝒫).outGate bt := by
  have h : ∃ b' : (𝒫).BlockBit, b'.idx = bt.idx := ⟨bt, rfl⟩
  simp only [Prm.outG, h, ↓reduceDIte]
  rw [Bit.idx_injective h.choose_spec]

private theorem yLoc_idx (bt : (𝒫).BlockBit) : yLoc (𝒫).width ℐ bt.idx = yBN c b x.length + bt.code
    := by
  rw [yLoc_eq]; rfl

private theorem o_st (q : Fin (𝒫).states) :
    defClauses (yLoc (𝒫).width ℐ (Bit.st q).idx) (((𝒫).outG (Bit.st q).idx).map μ) =
      outSt c b x.length q := by
  rw [outG_idx, yLoc_idx, defClauses_map]
  unfold outSt
  simp only [Prm.outGate, List.map_map, Function.comp_def]
  rfl

private theorem moveN_zero (n q : ℕ) : moveN n q 0 = Code.Config.moveInput n q 0 := rfl

private theorem moveN_two (n q : ℕ) : moveN n q 2 = Code.Config.moveInput n q 2 := by
  unfold moveN Code.Config.moveInput
  by_cases h : q + 1 < n + 1
  · simp [h]; omega
  · simp [h]; omega

private theorem o_ip (p : Fin (𝒫).positions) :
    defClauses (yLoc (𝒫).width ℐ (Bit.ip p).idx) (((𝒫).outG (Bit.ip p).idx).map μ) =
      outIp c b x.length (List.range (mN x.length)) p := by
  rw [outG_idx, yLoc_idx, defClauses_map]
  unfold outIp
  simp only [Prm.outGate, List.map_flatMap]
  congr 1
  rw [← flatMap_finRange]
  apply List.flatMap_congr
  intro q _
  unfold ipLits
  rw [moveN_zero, moveN_two]
  simp only [List.map_append]
  have e1 : ∀ (P : Prop) [Decidable P] (l : (𝒫).Wire × Bool) (l' : ℕ × Bool),
      (μ l.1, l.2) = l' →
      (if P then [l] else []).map (fun l => (μ l.1, l.2)) = cond (decide P) [l'] [] := by
    intro P _ l l' h
    by_cases hP : P <;> simp [hP, h]
  rw [e1 _ _ _ rfl, e1 _ _ _ rfl, e1 _ _ _ rfl]
  rfl

private theorem o_cell (i : Fin (𝒫).tapes) (u : Fin (𝒫).window) (bb : Bool) :
    defClauses (yLoc (𝒫).width ℐ (Bit.cell i u bb).idx) (((𝒫).outG (Bit.cell i u bb).idx).map μ) =
      outCell c b x.length i u bb := by
  rw [outG_idx, yLoc_idx, defClauses_map]; rfl

private theorem o_ow : defClauses (yLoc (𝒫).width ℐ (Bit.ow : (𝒫).BlockBit).idx)
    (((𝒫).outG (Bit.ow : (𝒫).BlockBit).idx).map μ) = outOw c b x.length := by
  rw [outG_idx, yLoc_idx, defClauses_map]; rfl

private theorem o_ov : defClauses (yLoc (𝒫).width ℐ (Bit.ov : (𝒫).BlockBit).idx)
    (((𝒫).outG (Bit.ov : (𝒫).BlockBit).idx).map μ) = outOv c b x.length := by
  rw [outG_idx, yLoc_idx, defClauses_map]; rfl

/-- The bits of a block, in increasing position. -/
private def allBits : List (𝒫).BlockBit :=
  (List.finRange (𝒫).states).map .st ++ ((List.finRange (𝒫).positions).map .ip ++ ([.ow, .ov] ++
    (List.finRange (𝒫).tapes).flatMap fun i =>
      (List.finRange (𝒫).window).flatMap fun u => [.cell i u false, .cell i u true]))

private theorem finRange_W : List.finRange (𝒫).width = (allBits c b x).map Bit.idx := by
  apply List.map_injective_iff.mpr Fin.val_injective
  rw [map_val_finRange, List.map_map]
  simp only [allBits, List.map_append, List.map_map, List.map_cons, List.map_nil,
    List.map_flatMap, Function.comp_def, Bit.idx, Bit.code, Bool.toNat_false, Bool.toNat_true,
    Nat.add_zero]
  rw [show (fun q : Fin (𝒫).states => (q : ℕ)) = fun q : Fin (𝒫).states => id (q : ℕ) from rfl,
    map_finRange, map_finRange, List.map_id]
  rw [show (List.finRange (𝒫).tapes).flatMap (fun i : Fin (𝒫).tapes => (List.finRange
      (𝒫).window).flatMap
      fun u : Fin (𝒫).window => [(𝒫).states + (𝒫).positions + 2 + 2 * ((i : ℕ) * (𝒫).window + u),
        (𝒫).states + (𝒫).positions + 2 + 2 * ((i : ℕ) * (𝒫).window + u) + 1]) =
      List.range' ((𝒫).states + (𝒫).positions + 2) (2 * ((𝒫).tapes * (𝒫).window)) by
    rw [← flatMap_cellCodes, ← flatMap_finRange]
    apply List.flatMap_congr
    intro i _
    exact flatMap_finRange (𝒫).window (fun u => [(𝒫).states + (𝒫).positions + 2 + 2 * ((i : ℕ) *
        (𝒫).window + u),
      (𝒫).states + (𝒫).positions + 2 + 2 * ((i : ℕ) * (𝒫).window + u) + 1])]
  rw [show [(𝒫).states + (𝒫).positions, (𝒫).states + (𝒫).positions + 1] = List.range' ((𝒫).states +
      (𝒫).positions) 2 from rfl,
    show (List.range (𝒫).positions).map (fun p => (𝒫).states + p) = List.range' (𝒫).states
        (𝒫).positions from
      List.range'_eq_map_range.symm, List.range_eq_range', List.range_eq_range',
    List.range'_append_1, List.range'_append_1]
  have h := @List.range'_append_1 0 (𝒫).states ((𝒫).positions + (2 + 2 * ((𝒫).tapes * (𝒫).window)))
  rw [Nat.zero_add] at h
  rw [h]
  congr 1
  simp only [Prm.width, bitW]
  omega

private theorem outs_eq :
    (List.finRange (𝒫).width).flatMap
        (fun j => defClauses (yLoc (𝒫).width ℐ j) (((𝒫).outG j).map μ)) =
      oSt c b x.length ++ oRest c b x.length (List.range (mN x.length))
        (List.range (DN b x.length)) := by
  rw [finRange_W, List.flatMap_map]
  simp only [allBits, List.flatMap_append, List.flatMap_map, List.flatMap_assoc,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, o_st, o_ip, o_cell, o_ow, o_ov]
  simp only [flatMap_finRange (F := fun p => outIp c b x.length (List.range (mN x.length)) p),
    flatMap_cells (G := outCell c b x.length), oSt, oRest, List.append_assoc]
  rfl

private theorem stepCNF_eq :
    (𝒫).stepCNF ℐ = stepN c b x.length x (List.range (mN x.length))
      (List.range (DN b x.length)) := by
  unfold Prm.stepCNF Circuit.cnf
  rw [show (𝒫).circ.gate = (𝒫).gate from rfl, wires_eq, outs_eq]
  unfold stepN
  simp only [List.append_assoc]

end Fixed

/-- **The reduction is its explicit form.** For every $x$,
`reduce c b x = bitEncode (reduceN c b x)`. -/
theorem reduce_eq (x : List Bool) : Machine.reduce c b x = bitEncode (reduceN c b x) := by
  unfold Machine.reduce reduceN
  congr 2
  · exact qPrefix_eq c b x.length
  · unfold qMatrix matrixN
    rw [initCNF_eq, acc_eq,
      show lvlsMat (prmOf c b x).width (b.levels x.length) 0 = _ from lvlsMat_eq c b x.length,
      stepCNF_eq]

end Cslib.Complexity.TQBF.Machine.Explicit
