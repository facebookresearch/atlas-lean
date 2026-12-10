/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.TQBF.EvalQBF
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Ring

/-!
# The Stockmeyer-Meyer reachability formula

Fix a block width `W`, a number of levels `I` and a step function
`F : (Fin W → Bool) → (Fin W → Bool)` given by a quantified CNF formula `step` over two blocks of
`W` variables (the current block `X` and the next block `Y`) and `G` auxiliary existential
variables. This file builds the quantified formula

`∃ X₀ Y₀. X₀ = a₀ ∧ acc(Y₀) ∧ φ_I(X₀, Y₀)`,

where `φ_0(X, Y)` is `Y = F(X)` and

`φ_{i+1}(X, Y) = ∃ M ∀ s ∃ Z W'. (Z = (s ? M : X)) ∧ (W' = (s ? Y : M)) ∧ φ_i(Z, W')`,

in prenex form with a CNF matrix (`qPrefix`, `qMatrix`), so that `φ_i(X, Y)` holds
iff `Y = F^[2^i](X)` (`evalQBF_levels`) and the whole formula holds iff `F^[2^I](a₀)` satisfies the
acceptance formula `acc` (`evalQBF_qPrefix`). Its variables are numbered in quantifier order, so
the prefix quantifies `0, …, numVars - 1` in order (`map_snd_qPrefix`), and `tqbfDec` accepts its
encoding iff `F^[2^I](a₀)` satisfies `acc` (`tqbfDec_encode_iff`).

Variable layout: the top blocks `X₀ = 0, …, W - 1` and `Y₀ = W, …, 2W - 1`; level `r < I`
occupies `3W + 1` variables from `lvlBase W r = 2W + r(3W + 1)`: the block `M`, the universal
variable `s`, then the blocks `Z` and `W'`, which are the current and next blocks of the level
below;
the auxiliary variables of `step` follow, from `auxBase W I = lvlBase W I`.

Source: L. J. Stockmeyer and A. R. Meyer, "Word problems requiring exponential time", STOC 1973,
1-9; S. Arora and B. Barak, Computational Complexity: A Modern Approach, 2009, Theorem 4.13;
M. Sipser, Introduction to the Theory of Computation, 3rd ed., 2013, Theorem 8.9.
-/

@[expose] public section

namespace Cslib.Complexity.TQBF.Reach

open MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete Cslib.Logic.LegacyPL

/-! ### Blocks of existential quantifiers -/

/-- **An existential block.** The quantifier prefix $\exists a \exists (a+1) \cdots
\exists (a+n-1)$: the list of the pairs $(\mathrm{true}, v)$ for $v = a, \dots, a + n - 1$. -/
def exBlock (a n : ℕ) : List (Bool × ℕ) := (List.range' a n).map fun v => (true, v)

private theorem evalQBF_exBlock (a n : ℕ) (rest : List (Bool × ℕ)) (φ : CNF) (σ : ℕ → Bool) :
    EvalQBF (exBlock a n ++ rest) φ σ ↔
      ∃ τ : ℕ → Bool, (∀ u, ¬ (a ≤ u ∧ u < a + n) → τ u = σ u) ∧ EvalQBF rest φ τ := by
  rw [exBlock, evalQBF_exists_append]
  simp only [List.mem_range'_1]

private theorem map_snd_exBlock (a n : ℕ) : (exBlock a n).map Prod.snd = List.range' a n := by
  simp [exBlock]

private theorem mem_exBlock {a n : ℕ} {p : Bool × ℕ} (h : p ∈ exBlock a n) : a ≤ p.2 ∧ p.2 < a + n
    := by
  simp only [exBlock, List.mem_map, List.mem_range'_1] at h
  obtain ⟨v, hv, rfl⟩ := h
  exact hv

variable (W : ℕ)

/-- **Overwriting a block of an assignment.** For an assignment $\sigma$, a start $a$ and a block
value $v : \{0, \dots, W - 1\} \to \mathrm{Bool}$, the assignment sending $a + j$ to $v(j)$ for
$j < W$ and every other variable $u$ to $\sigma(u)$. -/
private def setBlk (σ : ℕ → Bool) (a : ℕ) (v : Fin W → Bool) : ℕ → Bool := fun u =>
  if h : a ≤ u ∧ u < a + W then v ⟨u - a, by omega⟩ else σ u

private theorem setBlk_add (σ : ℕ → Bool) (a : ℕ) (v : Fin W → Bool) (j : Fin W) :
    setBlk W σ a v (a + j) = v j := by
  have h : a ≤ a + j ∧ a + j < a + W := ⟨by omega, by omega⟩
  simp only [setBlk, h, and_self, ↓reduceDIte]
  congr 1
  ext
  simp

private theorem setBlk_of_not_mem (σ : ℕ → Bool) (a : ℕ) (v : Fin W → Bool) {u : ℕ}
    (h : ¬ (a ≤ u ∧ u < a + W)) : setBlk W σ a v u = σ u := by
  simp only [setBlk, h, ↓reduceDIte]

/-- **Extending a block value to all variables.** For $v : \{0, \dots, W - 1\} \to \mathrm{Bool}$,
the assignment sending $j < W$ to $v(j)$ and every $j \ge W$ to false. -/
def blkExt (v : Fin W → Bool) (j : ℕ) : Bool := if h : j < W then v ⟨j, h⟩ else false

/-! ### Variable layout -/

/-- **Start of a level.** Level $r$ starts at variable $2W + r(3W + 1)$. -/
def lvlBase (r : ℕ) : ℕ := 2 * W + r * (3 * W + 1)

private theorem lvlBase_zero : lvlBase W 0 = 2 * W := by simp [lvlBase]

private theorem lvlBase_succ (r : ℕ) : lvlBase W (r + 1) = lvlBase W r + (3 * W + 1) := by
  unfold lvlBase
  ring

private theorem lvlBase_mono {r r' : ℕ} (h : r ≤ r') : lvlBase W r ≤ lvlBase W r' := by
  unfold lvlBase
  have := Nat.mul_le_mul_right (3 * W + 1) h
  omega

/-- **The midpoint block of a level.** Variable $j < W$ of the block $M$ of level $r$ is
$\mathrm{lvlBase}(r) + j$. -/
def mLoc (r : ℕ) (j : Fin W) : ℕ := lvlBase W r + j

/-- **The universal variable of a level.** The universal variable of level $r$ is
$\mathrm{lvlBase}(r) + W$. -/
def sLoc (r : ℕ) : ℕ := lvlBase W r + W

/-- **The lower current block of a level.** Variable $j < W$ of the block $Z$ of level $r$ is
$\mathrm{lvlBase}(r) + W + 1 + j$. -/
def zLoc (r : ℕ) (j : Fin W) : ℕ := lvlBase W r + W + 1 + j

/-- **The lower next block of a level.** Variable $j < W$ of the block $W'$ of level $r$ is
$\mathrm{lvlBase}(r) + 2W + 1 + j$. -/
def wLoc (r : ℕ) (j : Fin W) : ℕ := lvlBase W r + 2 * W + 1 + j

/-- **The current block at depth $r$.** At depth $0$ it is the top block $X_0$, variable $j$ being
$j$; at depth $r + 1$ it is the block $Z$ of level $r$. -/
def xLoc : ℕ → Fin W → ℕ
  | 0, j => j
  | r + 1, j => zLoc W r j

/-- **The next block at depth $r$.** At depth $0$ it is the top block $Y_0$, variable $j$ being
$W + j$; at depth $r + 1$ it is the block $W'$ of level $r$. -/
def yLoc : ℕ → Fin W → ℕ
  | 0, j => W + j
  | r + 1, j => wLoc W r j

theorem xLoc_lt (r : ℕ) (j : Fin W) : xLoc W r j < lvlBase W r := by
  have hj := j.isLt
  cases r with
  | zero => simp only [xLoc, lvlBase_zero]; omega
  | succ r => simp only [xLoc, zLoc, lvlBase_succ]; omega

theorem yLoc_lt (r : ℕ) (j : Fin W) : yLoc W r j < lvlBase W r := by
  have hj := j.isLt
  cases r with
  | zero => simp only [yLoc, lvlBase_zero]; omega
  | succ r => simp only [yLoc, wLoc, lvlBase_succ]; omega

/-! ### Clauses -/

/-- **Multiplexer clauses.** The CNF formula expressing $z \leftrightarrow (s \mathbin{?} a_1 :
a_0)$: the clauses $\neg s \vee \neg a_1 \vee z$, $\neg s \vee a_1 \vee \neg z$,
$s \vee \neg a_0 \vee z$ and $s \vee a_0 \vee \neg z$. -/
def muxClauses (z s a₁ a₀ : ℕ) : CNF :=
  [[(s, false), (a₁, false), (z, true)], [(s, false), (a₁, true), (z, false)],
    [(s, true), (a₀, false), (z, true)], [(s, true), (a₀, true), (z, false)]]

theorem satisfies_muxClauses (σ : ℕ → Bool) (z s a₁ a₀ : ℕ) :
    CNF.Satisfies σ (muxClauses z s a₁ a₀) ↔ σ z = if σ s then σ a₁ else σ a₀ := by
  simp only [muxClauses, CNF.satisfies_cons, CNFClause.satisfies_cons, CNFLiteral.satisfies_def,
    CNFClause.satisfies_nil, CNF.satisfies_nil, or_false, and_true]
  cases σ s <;> cases σ a₁ <;> cases σ a₀ <;> cases σ z <;> simp

private theorem mem_muxClauses {z s a₁ a₀ : ℕ} {c : CNFClause} (hc : c ∈ muxClauses z s a₁ a₀)
    {l : ℕ × Bool} (hl : l ∈ c) : l.1 = z ∨ l.1 = s ∨ l.1 = a₁ ∨ l.1 = a₀ := by
  simp only [muxClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl | rfl <;> simp

/-- **Clauses of a level.** For every $j < W$, the multiplexer clauses of
$Z_j \leftrightarrow (s \mathbin{?} M_j : X_j)$ and
$W'_j \leftrightarrow (s \mathbin{?} Y_j : M_j)$,
where $M, s, Z, W'$ are the blocks of level $r$ and $X, Y$ the current and next blocks at depth
$r$. -/
def lvlMat (r : ℕ) : CNF :=
  (List.finRange W).flatMap fun j =>
    muxClauses (zLoc W r j) (sLoc W r) (mLoc W r j) (xLoc W r j) ++
      muxClauses (wLoc W r j) (sLoc W r) (yLoc W r j) (mLoc W r j)

private theorem satisfies_lvlMat (σ : ℕ → Bool) (r : ℕ) :
    CNF.Satisfies σ (lvlMat W r) ↔ ∀ j : Fin W,
      σ (zLoc W r j) = (if σ (sLoc W r) then σ (mLoc W r j) else σ (xLoc W r j)) ∧
        σ (wLoc W r j) = (if σ (sLoc W r) then σ (yLoc W r j) else σ (mLoc W r j)) := by
  rw [lvlMat, satisfies_flatMap]
  simp only [CNF.satisfies_append, satisfies_muxClauses, List.mem_finRange, true_implies]

private theorem lt_of_mem_lvlMat {r : ℕ} {c : CNFClause} (hc : c ∈ lvlMat W r) {l : ℕ × Bool}
    (hl : l ∈ c) : l.1 < lvlBase W (r + 1) := by
  simp only [lvlMat, List.mem_flatMap, List.mem_append] at hc
  obtain ⟨j, -, hc⟩ := hc
  have hx := xLoc_lt W r j
  have hy := yLoc_lt W r j
  have hb := lvlBase_succ W r
  have hj := j.isLt
  rcases hc with hc | hc <;> rcases mem_muxClauses hc hl with h | h | h | h <;> rw [h] <;>
    (try simp only [zLoc, wLoc, sLoc, mLoc]) <;> omega

/-! ### Prefix and matrix -/

/-- **The quantifiers of a level.** For level $r$: $\exists M$ (the variables
$\mathrm{lvlBase}(r), \dots, \mathrm{lvlBase}(r) + W - 1$), then $\forall s$, then $\exists Z W'$
(the next $2W$ variables). -/
def lvlPref (r : ℕ) : List (Bool × ℕ) :=
  exBlock (lvlBase W r) W ++ (false, sLoc W r) :: exBlock (lvlBase W r + W + 1) (2 * W)

private theorem map_snd_lvlPref (r : ℕ) :
    (lvlPref W r).map Prod.snd = List.range' (lvlBase W r) (3 * W + 1) := by
  simp only [lvlPref, List.map_append, List.map_cons, map_snd_exBlock, sLoc]
  rw [show 3 * W + 1 = W + (2 * W + 1) by ring, ← List.range'_append_1, List.range'_succ]

private theorem mem_lvlPref {r : ℕ} {p : Bool × ℕ} (h : p ∈ lvlPref W r) :
    lvlBase W r ≤ p.2 ∧ p.2 < lvlBase W (r + 1) := by
  have hb := lvlBase_succ W r
  simp only [lvlPref, List.mem_append, List.mem_cons] at h
  rcases h with h | rfl | h
  · have := mem_exBlock h
    omega
  · simp only [sLoc]
    omega
  · have := mem_exBlock h
    omega

variable (I G : ℕ)

/-- **The quantifiers of the levels from $r$ on.** The concatenation of the quantifiers of the
levels $r, r + 1, \dots, I - 1$. -/
def lvlsPref (r : ℕ) : List (Bool × ℕ) := (List.range' r (I - r)).flatMap (lvlPref W)

/-- **The clauses of the levels from $r$ on.** The concatenation of the clauses of the levels
$r, r + 1, \dots, I - 1$. -/
def lvlsMat (r : ℕ) : CNF := (List.range' r (I - r)).flatMap (lvlMat W)

private theorem lvlsPref_self : lvlsPref W I I = [] := by simp [lvlsPref]

private theorem lvlsMat_self : lvlsMat W I I = [] := by simp [lvlsMat]

private theorem lvlsPref_eq_cons {r : ℕ} (h : r < I) :
    lvlsPref W I r = lvlPref W r ++ lvlsPref W I (r + 1) := by
  rw [lvlsPref, lvlsPref, show I - r = (I - (r + 1)) + 1 by omega, List.range'_succ,
    List.flatMap_cons]

private theorem lvlsMat_eq_cons {r : ℕ} (h : r < I) :
    lvlsMat W I r = lvlMat W r ++ lvlsMat W I (r + 1) := by
  rw [lvlsMat, lvlsMat, show I - r = (I - (r + 1)) + 1 by omega, List.range'_succ,
    List.flatMap_cons]

private theorem mem_lvlsPref {r : ℕ} {p : Bool × ℕ} (h : p ∈ lvlsPref W I r) :
    lvlBase W r ≤ p.2 ∧ p.2 < lvlBase W I := by
  simp only [lvlsPref, List.mem_flatMap, List.mem_range'_1] at h
  obtain ⟨r', hr', hp⟩ := h
  have := mem_lvlPref W hp
  have h1 := lvlBase_mono W (show r ≤ r' by omega)
  have h2 := lvlBase_mono W (show r' + 1 ≤ I by omega)
  omega

private theorem lt_of_mem_lvlsMat {r : ℕ} {c : CNFClause} (hc : c ∈ lvlsMat W I r) {l : ℕ × Bool}
    (hl : l ∈ c) : l.1 < lvlBase W I := by
  simp only [lvlsMat, List.mem_flatMap, List.mem_range'_1] at hc
  obtain ⟨r', hr', hc⟩ := hc
  have := lt_of_mem_lvlMat W hc hl
  have h2 := lvlBase_mono W (show r' + 1 ≤ I by omega)
  omega

private theorem map_snd_lvlsPref :
    ∀ t r, r + t = I → (lvlsPref W I r).map Prod.snd = List.range' (lvlBase W r) (t * (3 * W + 1))
  | 0, r, h => by simp [lvlsPref, show I - r = 0 by omega]
  | t + 1, r, h => by
    rw [lvlsPref_eq_cons W I (by omega), List.map_append, map_snd_lvlPref,
      map_snd_lvlsPref t (r + 1) (by omega), lvlBase_succ,
      show (t + 1) * (3 * W + 1) = (3 * W + 1) + t * (3 * W + 1) by ring, List.range'_append_1]

/-- **First auxiliary variable.** The auxiliary variables of the step formula start at
$\mathrm{lvlBase}(I) = 2W + I(3W + 1)$. -/
def auxBase : ℕ := lvlBase W I

/-- **Number of variables.** The reachability formula has $2W + I(3W + 1) + G$ variables. -/
def numVars : ℕ := auxBase W I + G

/-- **The quantifier prefix of the reachability formula.** $\exists X_0 Y_0$ (the variables
$0, \dots, 2W - 1$), then the quantifiers of the levels $0, \dots, I - 1$, then $\exists$ over the
$G$ auxiliary variables from $\mathrm{auxBase}$. -/
def qPrefix : List (Bool × ℕ) := exBlock 0 (2 * W) ++ (lvlsPref W I 0 ++ exBlock (auxBase W I) G)

theorem map_snd_qPrefix : (qPrefix W I G).map Prod.snd = List.range (numVars W I G) := by
  simp only [qPrefix, List.map_append, map_snd_exBlock, map_snd_lvlsPref W I I 0 (by omega)]
  have e1 : List.range' 0 (2 * W) ++ List.range' (2 * W) (I * (3 * W + 1)) =
      List.range' 0 (2 * W + I * (3 * W + 1)) := by
    simpa using List.range'_append_1 (s := 0) (m := 2 * W) (n := I * (3 * W + 1))
  have e2 : List.range' 0 (2 * W + I * (3 * W + 1)) ++ List.range' (2 * W + I * (3 * W + 1)) G =
      List.range' 0 (2 * W + I * (3 * W + 1) + G) := by
    simpa using List.range'_append_1 (s := 0) (m := 2 * W + I * (3 * W + 1)) (n := G)
  rw [lvlBase_zero, show auxBase W I = 2 * W + I * (3 * W + 1) from rfl, ← List.append_assoc, e1,
    e2, List.range_eq_range', numVars, show auxBase W I = 2 * W + I * (3 * W + 1) from rfl]

theorem length_qPrefix : (qPrefix W I G).length = numVars W I G := by
  rw [← List.length_map (f := Prod.snd), map_snd_qPrefix, List.length_range]

/-- **Initial clauses.** The unit clauses $X_0 = a_0$: the clause $(j, a_0(j))$ for every
$j < W$. -/
def initCNF (a₀ : Fin W → Bool) : CNF := (List.finRange W).map fun j : Fin W => [((j : ℕ), a₀ j)]

/-- **The matrix of the reachability formula.** The initial clauses $X_0 = a_0$, the acceptance
formula with every variable $v$ renamed to $W + v$ (a formula on $Y_0$), the clauses of the levels
$0, \dots, I - 1$, and the step formula. -/
def qMatrix (a₀ : Fin W → Bool) (acc step : CNF) : CNF :=
  (initCNF W a₀ ++ relabel (W + ·) acc) ++ (lvlsMat W I 0 ++ step)

/-! ### Semantics -/

section Semantics

private theorem lvl_inner (r : ℕ) (Gf : (Fin W → Bool) → Fin W → Bool) (τ₂ : ℕ → Bool) :
    (∃ τ₃ : ℕ → Bool,
      (∀ u, ¬ (lvlBase W r + W + 1 ≤ u ∧ u < lvlBase W r + W + 1 + 2 * W) → τ₃ u = τ₂ u) ∧
        CNF.Satisfies τ₃ (lvlMat W r) ∧
        (fun j => τ₃ (wLoc W r j)) = Gf (fun j => τ₃ (zLoc W r j))) ↔
      (fun j => if τ₂ (sLoc W r) then τ₂ (yLoc W r j) else τ₂ (mLoc W r j)) =
        Gf (fun j => if τ₂ (sLoc W r) then τ₂ (mLoc W r j) else τ₂ (xLoc W r j)) := by
  have hx := xLoc_lt W r
  have hy := yLoc_lt W r
  have outS : ¬ (lvlBase W r + W + 1 ≤ sLoc W r ∧ sLoc W r < lvlBase W r + W + 1 + 2 * W) := by
    simp only [sLoc]; omega
  have outM : ∀ j : Fin W,
      ¬ (lvlBase W r + W + 1 ≤ mLoc W r j ∧ mLoc W r j < lvlBase W r + W + 1 + 2 * W) := by
    intro j; have := j.isLt; simp only [mLoc]; omega
  have outX : ∀ j : Fin W,
      ¬ (lvlBase W r + W + 1 ≤ xLoc W r j ∧ xLoc W r j < lvlBase W r + W + 1 + 2 * W) := by
    intro j; have := hx j; omega
  have outY : ∀ j : Fin W,
      ¬ (lvlBase W r + W + 1 ≤ yLoc W r j ∧ yLoc W r j < lvlBase W r + W + 1 + 2 * W) := by
    intro j; have := hy j; omega
  constructor
  · rintro ⟨τ₃, hτ, hmat, heq⟩
    rw [satisfies_lvlMat] at hmat
    have hz : (fun j => τ₃ (zLoc W r j)) =
        fun j => if τ₂ (sLoc W r) then τ₂ (mLoc W r j) else τ₂ (xLoc W r j) := by
      funext j
      rw [(hmat j).1, hτ _ outS, hτ _ (outM j), hτ _ (outX j)]
    have hw : (fun j => τ₃ (wLoc W r j)) =
        fun j => if τ₂ (sLoc W r) then τ₂ (yLoc W r j) else τ₂ (mLoc W r j) := by
      funext j
      rw [(hmat j).2, hτ _ outS, hτ _ (outM j), hτ _ (outY j)]
    rw [← hz, ← hw]
    exact heq
  · intro heq
    let Zv : Fin W → Bool := fun j => if τ₂ (sLoc W r) then τ₂ (mLoc W r j) else τ₂ (xLoc W r j)
    let Wv : Fin W → Bool := fun j => if τ₂ (sLoc W r) then τ₂ (yLoc W r j) else τ₂ (mLoc W r j)
    let τ₃ := setBlk W (setBlk W τ₂ (lvlBase W r + W + 1) Zv) (lvlBase W r + W + 1 + W) Wv
    have hout : ∀ u, ¬ (lvlBase W r + W + 1 ≤ u ∧ u < lvlBase W r + W + 1 + 2 * W) →
        τ₃ u = τ₂ u := by
      intro u hu
      simp only [τ₃]
      rw [setBlk_of_not_mem W _ _ _ (by omega), setBlk_of_not_mem W _ _ _ (by omega)]
    have hz : ∀ j, τ₃ (zLoc W r j) = Zv j := by
      intro j
      have := j.isLt
      simp only [τ₃, zLoc]
      rw [setBlk_of_not_mem W _ _ _ (by omega), setBlk_add]
    have hw : ∀ j, τ₃ (wLoc W r j) = Wv j := by
      intro j
      simp only [τ₃, show wLoc W r j = lvlBase W r + W + 1 + W + j by simp only [wLoc]; omega]
      rw [setBlk_add]
    refine ⟨τ₃, hout, ?_, ?_⟩
    · rw [satisfies_lvlMat]
      intro j
      rw [hz, hw, hout _ outS, hout _ (outM j), hout _ (outX j), hout _ (outY j)]
      exact ⟨rfl, rfl⟩
    · rw [show (fun j => τ₃ (wLoc W r j)) = Wv from funext hw,
        show (fun j => τ₃ (zLoc W r j)) = Zv from funext hz]
      exact heq

private theorem lvl_mid (r : ℕ) (Gf : (Fin W → Bool) → Fin W → Bool) (σ : ℕ → Bool) :
    (∃ τ₁ : ℕ → Bool, (∀ u, ¬ (lvlBase W r ≤ u ∧ u < lvlBase W r + W) → τ₁ u = σ u) ∧
      ((fun j => τ₁ (yLoc W r j)) = Gf (fun j => τ₁ (mLoc W r j)) ∧
        (fun j => τ₁ (mLoc W r j)) = Gf (fun j => τ₁ (xLoc W r j)))) ↔
      (fun j => σ (yLoc W r j)) = Gf (Gf (fun j => σ (xLoc W r j))) := by
  have outX : ∀ j : Fin W, ¬ (lvlBase W r ≤ xLoc W r j ∧ xLoc W r j < lvlBase W r + W) := by
    intro j; have := xLoc_lt W r j; omega
  have outY : ∀ j : Fin W, ¬ (lvlBase W r ≤ yLoc W r j ∧ yLoc W r j < lvlBase W r + W) := by
    intro j; have := yLoc_lt W r j; omega
  constructor
  · rintro ⟨τ₁, hτ, h₁, h₂⟩
    have ex : (fun j => τ₁ (xLoc W r j)) = fun j => σ (xLoc W r j) :=
      funext fun j => hτ _ (outX j)
    have ey : (fun j => τ₁ (yLoc W r j)) = fun j => σ (yLoc W r j) :=
      funext fun j => hτ _ (outY j)
    rw [← ex, ← ey, h₁, h₂]
  · intro h
    let τ₁ := setBlk W σ (lvlBase W r) (Gf fun j => σ (xLoc W r j))
    have hout : ∀ u, ¬ (lvlBase W r ≤ u ∧ u < lvlBase W r + W) → τ₁ u = σ u :=
      fun u hu => setBlk_of_not_mem W _ _ _ hu
    have hm : (fun j => τ₁ (mLoc W r j)) = Gf fun j => σ (xLoc W r j) :=
      funext fun j => setBlk_add W _ _ _ j
    have ex : (fun j => τ₁ (xLoc W r j)) = fun j => σ (xLoc W r j) :=
      funext fun j => hout _ (outX j)
    have ey : (fun j => τ₁ (yLoc W r j)) = fun j => σ (yLoc W r j) :=
      funext fun j => hout _ (outY j)
    refine ⟨τ₁, hout, ?_, ?_⟩
    · rw [ey, hm]
      exact h
    · rw [hm, ex]

/-- **One level of the reachability formula.** If the quantified formula with prefix $Q$ and matrix
$\psi$ holds exactly when the lower next block $W'$ of level $r$ is $F^k$ of the lower current block
$Z$, and $Q$ quantifies only variables from $\mathrm{lvlBase}(r + 1)$ on, then the formula with the
quantifiers and clauses of level $r$ added in front holds exactly when the next block $Y$ at depth
$r$ is $F^k(F^k(X))$ for the current block $X$ at depth $r$. -/
theorem evalQBF_level (F : (Fin W → Bool) → Fin W → Bool) (k r : ℕ)
    (inner : List (Bool × ℕ)) (innerMat : CNF)
    (hinner : ∀ p ∈ inner, lvlBase W (r + 1) ≤ p.2)
    (IH : ∀ σ, EvalQBF inner innerMat σ ↔
      (fun j => σ (wLoc W r j)) = F^[k] (fun j => σ (zLoc W r j)))
    (σ : ℕ → Bool) :
    EvalQBF (lvlPref W r ++ inner) (lvlMat W r ++ innerMat) σ ↔
      (fun j => σ (yLoc W r j)) = F^[k] (F^[k] (fun j => σ (xLoc W r j))) := by
  have hfr : ∀ p ∈ inner, ∀ c ∈ lvlMat W r, ∀ l ∈ c, l.1 ≠ p.2 := by
    intro p hp c hc l hl
    have := lt_of_mem_lvlMat W hc hl
    have := hinner p hp
    omega
  have key : ∀ τ₁ : ℕ → Bool,
      EvalQBF ((false, sLoc W r) :: exBlock (lvlBase W r + W + 1) (2 * W) ++ inner)
        (lvlMat W r ++ innerMat) τ₁ ↔
      ((fun j => τ₁ (yLoc W r j)) = F^[k] (fun j => τ₁ (mLoc W r j)) ∧
        (fun j => τ₁ (mLoc W r j)) = F^[k] (fun j => τ₁ (xLoc W r j))) := by
    intro τ₁
    rw [List.cons_append, evalQBF_cons_false, evalQBF_exBlock, evalQBF_exBlock]
    simp only [evalQBF_append_frame inner innerMat hfr, IH]
    rw [lvl_inner, lvl_inner]
    have hsm : ∀ (b : Bool) (j : Fin W),
        Function.update τ₁ (sLoc W r) b (mLoc W r j) = τ₁ (mLoc W r j) := by
      intro b j
      exact Function.update_of_ne (by have := j.isLt; simp only [mLoc, sLoc]; omega) _ _
    have hsx : ∀ (b : Bool) (j : Fin W),
        Function.update τ₁ (sLoc W r) b (xLoc W r j) = τ₁ (xLoc W r j) := by
      intro b j
      exact Function.update_of_ne (by have := xLoc_lt W r j; simp only [sLoc]; omega) _ _
    have hsy : ∀ (b : Bool) (j : Fin W),
        Function.update τ₁ (sLoc W r) b (yLoc W r j) = τ₁ (yLoc W r j) := by
      intro b j
      exact Function.update_of_ne (by have := yLoc_lt W r j; simp only [sLoc]; omega) _ _
    simp only [Function.update_self, hsm, hsx, hsy, ↓reduceIte, Bool.false_eq_true]
  rw [lvlPref, List.append_assoc, evalQBF_exBlock]
  simp only [key]
  exact lvl_mid W r (F^[k]) σ

/-- **The levels of the reachability formula.** Suppose the step formula, with its auxiliary
variables quantified existentially, holds exactly when the next block at depth $I$ is $F$ of the
current block at depth $I$. Then for $r + t = I$, the formula made of the levels $r, \dots, I - 1$
and the step formula holds exactly when the next block at depth $r$ is $F^{2^t}$ of the current
block at depth $r$. -/
theorem evalQBF_levels (F : (Fin W → Bool) → Fin W → Bool) (step : CNF)
    (hstep : ∀ σ, EvalQBF (exBlock (auxBase W I) G) step σ ↔
      (fun j => σ (yLoc W I j)) = F (fun j => σ (xLoc W I j))) :
    ∀ t r, r + t = I → ∀ σ,
      EvalQBF (lvlsPref W I r ++ exBlock (auxBase W I) G) (lvlsMat W I r ++ step) σ ↔
        (fun j => σ (yLoc W r j)) = F^[2 ^ t] (fun j => σ (xLoc W r j))
  | 0, r, h, σ => by
    obtain rfl : r = I := by omega
    rw [lvlsPref_self, lvlsMat_self, List.nil_append, List.nil_append, hstep, pow_zero,
      Function.iterate_one]
  | t + 1, r, h, σ => by
    rw [lvlsPref_eq_cons W I (by omega), lvlsMat_eq_cons W I (by omega), List.append_assoc,
      List.append_assoc]
    have hinner : ∀ p ∈ lvlsPref W I (r + 1) ++ exBlock (auxBase W I) G,
        lvlBase W (r + 1) ≤ p.2 := by
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact (mem_lvlsPref W I hp).1
      · have := mem_exBlock hp
        have := lvlBase_mono W (show r + 1 ≤ I by omega)
        simp only [auxBase] at *
        omega
    rw [evalQBF_level W F (2 ^ t) r _ _ hinner (fun τ => evalQBF_levels F step hstep t (r + 1)
      (by omega) τ), pow_succ, mul_two, Function.iterate_add_apply]

/-- **The reachability formula.** Let the acceptance formula `acc` mention only variables below
$W$, and let the step formula, with its $G$ auxiliary variables quantified existentially, hold
exactly when the next block at depth $I$ is $F$ of the current block at depth $I$. Then for every
assignment $\sigma$, the reachability formula holds under $\sigma$ iff $F^{2^I}(a_0)$, extended by
false, satisfies `acc`. -/
theorem evalQBF_qPrefix (F : (Fin W → Bool) → Fin W → Bool) (a₀ : Fin W → Bool)
    (acc step : CNF) (hacc : ∀ c ∈ acc, ∀ l ∈ c, l.1 < W)
    (hstep : ∀ σ, EvalQBF (exBlock (auxBase W I) G) step σ ↔
      (fun j => σ (yLoc W I j)) = F (fun j => σ (xLoc W I j)))
    (σ : ℕ → Bool) :
    EvalQBF (qPrefix W I G) (qMatrix W I a₀ acc step) σ ↔
      CNF.Satisfies (blkExt W (F^[2 ^ I] a₀)) acc := by
  have hfr : ∀ p ∈ lvlsPref W I 0 ++ exBlock (auxBase W I) G,
      ∀ c ∈ initCNF W a₀ ++ relabel (W + ·) acc, ∀ l ∈ c, l.1 ≠ p.2 := by
    intro p hp c hc l hl
    have hp2 : 2 * W ≤ p.2 := by
      rcases List.mem_append.1 hp with hp | hp
      · have := (mem_lvlsPref W I hp).1
        rw [lvlBase_zero] at this
        exact this
      · have := mem_exBlock hp
        have := lvlBase_mono W (Nat.zero_le I)
        simp only [auxBase, lvlBase_zero] at *
        omega
    rcases List.mem_append.1 hc with hc | hc
    · simp only [initCNF, List.mem_map] at hc
      obtain ⟨j, -, rfl⟩ := hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl
      have := j.isLt
      simp only
      omega
    · obtain ⟨c', hc', l', hl', rfl⟩ := mem_relabel hc hl
      have := hacc c' hc' l' hl'
      simp only
      omega
  rw [qPrefix, evalQBF_exBlock, qMatrix]
  simp only [evalQBF_append_frame _ _ hfr, evalQBF_levels W I G F step hstep I 0 (by omega),
    CNF.satisfies_append, satisfies_relabel]
  have hinit : ∀ τ : ℕ → Bool, CNF.Satisfies τ (initCNF W a₀) ↔
      (fun j => τ (xLoc W 0 j)) = a₀ := by
    intro τ
    rw [initCNF, CNF.satisfies_def, List.forall_mem_map, funext_iff]
    simp only [List.mem_finRange, true_implies, CNFClause.satisfies_cons,
      CNFLiteral.satisfies_def, CNFClause.satisfies_nil, or_false, xLoc]
  have hacc' : ∀ τ : ℕ → Bool, CNF.Satisfies (τ ∘ (W + ·)) acc ↔
      CNF.Satisfies (blkExt W fun j => τ (yLoc W 0 j)) acc := by
    intro τ
    refine satisfies_congr_iff fun c hc l hl => ?_
    have := hacc c hc l hl
    simp only [Function.comp, blkExt, this, ↓reduceDIte, yLoc]
  simp only [hinit, hacc']
  constructor
  · rintro ⟨τ, -, ⟨hx, hs⟩, hy⟩
    rw [hy, hx] at hs
    exact hs
  · intro hs
    let τ := setBlk W (setBlk W σ 0 a₀) W (F^[2 ^ I] a₀)
    have hx : (fun j => τ (xLoc W 0 j)) = a₀ := by
      funext j
      have := j.isLt
      simp only [τ, xLoc]
      rw [setBlk_of_not_mem W _ _ _ (by omega)]
      simpa using setBlk_add W σ 0 a₀ j
    have hy : (fun j => τ (yLoc W 0 j)) = F^[2 ^ I] a₀ := by
      funext j
      simp only [τ, yLoc]
      rw [setBlk_add]
    refine ⟨τ, fun u hu => ?_, ⟨hx, ?_⟩, ?_⟩
    · simp only [τ]
      rw [setBlk_of_not_mem W _ _ _ (by omega), setBlk_of_not_mem W _ _ _ (by omega)]
    · rw [hy]
      exact hs
    · rw [hy, hx]

end Semantics

/-! ### The TQBF instance -/

theorem lt_numVars_of_mem_qMatrix {a₀ : Fin W → Bool} {acc step : CNF}
    (hacc : ∀ c ∈ acc, ∀ l ∈ c, l.1 < W) (hstepv : ∀ c ∈ step, ∀ l ∈ c, l.1 < numVars W I G)
    {c : CNFClause} (hc : c ∈ qMatrix W I a₀ acc step) {l : ℕ × Bool} (hl : l ∈ c) :
    l.1 < numVars W I G := by
  have h0 : 2 * W ≤ numVars W I G := by
    have := lvlBase_mono W (Nat.zero_le I)
    simp only [numVars, auxBase, lvlBase_zero] at *
    omega
  simp only [qMatrix, List.mem_append] at hc
  rcases hc with (hc | hc) | hc | hc
  · simp only [initCNF, List.mem_map] at hc
    obtain ⟨j, -, rfl⟩ := hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    have := j.isLt
    simp only
    omega
  · obtain ⟨c', hc', l', hl', rfl⟩ := mem_relabel hc hl
    have := hacc c' hc' l' hl'
    simp only
    omega
  · have := lt_of_mem_lvlsMat W I hc hl
    simp only [numVars, auxBase] at *
    omega
  · exact hstepv c hc l hl

/-- **TQBF accepts the reachability formula exactly when the iterate is accepted.** Under the
hypotheses of `evalQBF_qPrefix`, and if every variable of the step formula is below
$\mathrm{numVars}$, the TQBF decision problem accepts the canonical encoding of the pair (prefix,
matrix) of the reachability formula iff $F^{2^I}(a_0)$, extended by false, satisfies `acc`. -/
theorem tqbfDec_encode_iff (F : (Fin W → Bool) → Fin W → Bool) (a₀ : Fin W → Bool)
    (acc step : CNF) (hacc : ∀ c ∈ acc, ∀ l ∈ c, l.1 < W)
    (hstepv : ∀ c ∈ step, ∀ l ∈ c, l.1 < numVars W I G)
    (hstep : ∀ σ, EvalQBF (exBlock (auxBase W I) G) step σ ↔
      (fun j => σ (yLoc W I j)) = F (fun j => σ (xLoc W I j))) :
    tqbfDec (MetaMathlibExt.BitstringEncoding.bitEncode (qPrefix W I G, qMatrix W I a₀ acc step))
        = true ↔ CNF.Satisfies (blkExt W (F^[2 ^ I] a₀)) acc := by
  simp only [tqbfDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode, decide_eq_true_iff]
  rw [length_qPrefix, map_snd_qPrefix, evalQBF_qPrefix W I G F a₀ acc step hacc hstep]
  exact ⟨fun h => h.2.2, fun h => ⟨List.Perm.refl _,
    fun c hc l hl => lt_numVars_of_mem_qMatrix W I G hacc hstepv hc hl, h⟩⟩

end Cslib.Complexity.TQBF.Reach
