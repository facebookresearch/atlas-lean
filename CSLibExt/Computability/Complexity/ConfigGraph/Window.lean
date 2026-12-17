/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

/-!
# Windowed configurations of a space-bounded nondeterministic machine

For a nondeterministic multi-tape machine `M` over the Boolean alphabet, an input `x` and a window
radius `S`, a *window configuration* records the control state, the input head, the contents of
the work-tape cells in the window `[-S, S]`, the positions of the work heads inside the window, and
the *class* of the output written so far (empty, exactly `[true]`, or anything else). Outputs only
grow, so the class of the output after a step is a function of the class before the step and of the
emitted symbol.

The window configurations form a finite type with a one-step relation `WStep` that mirrors
`Turing.MultiTapeNTM.Step` while the work heads stay in the window (a step moving a work head out
of the window has no counterpart). If `M` decides `L` in space `s` and `s |x| ≤ S`, every
computation path of `M` on `x` keeps every work head strictly inside the window, so nothing is lost:
`x ∈ L` if and only if an accepting window configuration is reachable from the initial one
(`mem_iff_reach`). This is the configuration graph used in the proofs of Savitch's theorem and of
the Immerman–Szelepcsényi theorem ([Sipser2013], Section 8.1 and Theorem 8.27;
[AroraBarak09], Section 4.3).

## Main definitions and results

- `Cslib.Complexity.ConfigGraph.WCfg`: window configurations, a `Fintype`.
- `Cslib.Complexity.ConfigGraph.WStep`: the one-step relation on window configurations.
- `Cslib.Complexity.ConfigGraph.winit`, `Cslib.Complexity.ConfigGraph.WAcc`: the initial window
  configuration and acceptance.
- `Cslib.Complexity.ConfigGraph.mem_iff_reach`: membership is reachability of acceptance.
- `Cslib.Complexity.ConfigGraph.reach_head_lt`: reachable heads lie strictly inside the window.
- `Cslib.Complexity.ConfigGraph.card_wcfg_le`: the number of window configurations.

## References

* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Complexity.ConfigGraph

open _root_.Turing Cslib.Complexity.Classes

/-- **Output classes.** The class of a written output: `empty` for the empty output, `one` for the
one-element output $[\mathrm{true}]$, and `other` for every other output. -/
inductive OutCls where
  | empty
  | one
  | other
  deriving DecidableEq

namespace OutCls

/-- **Output classes as a finite type.** `OutCls` is equivalent to `Fin 3`. -/
def equivFin3 : OutCls ≃ Fin 3 where
  toFun
    | .empty => 0
    | .one => 1
    | .other => 2
  invFun i := if i.val = 0 then .empty else if i.val = 1 then .one else .other
  left_inv c := by cases c <;> rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

/-- **Finitely many output classes.** -/
instance instFintypeOutCls : Fintype OutCls := Fintype.ofEquiv _ equivFin3.symm

/-- **The class of an output.** `ofList [] = empty`, `ofList [true] = one`, and `ofList l = other`
for every other list $l$. -/
def ofList : List Bool → OutCls
  | [] => .empty
  | [true] => .one
  | _ => .other

/-- **Class after emitting a symbol.** `push c none = c`, `push empty (some true) = one`, and
`push c (some b) = other` in every other case. -/
def push : OutCls → Option Bool → OutCls
  | c, none => c
  | .empty, some true => .one
  | _, some _ => .other

/-- **The class is updatable.** The class of $l$ followed by the optional symbol $o$ is the class
of $l$ updated by $o$. -/
theorem ofList_append (l : List Bool) (o : Option Bool) :
    ofList (l ++ o.toList) = (ofList l).push o := by
  rcases o with _ | b
  · simp only [Option.toList_none, List.append_nil]
    cases ofList l <;> rfl
  · rcases l with _ | ⟨a, _ | ⟨a', l⟩⟩
    · cases b <;> rfl
    · cases a <;> cases b <;> rfl
    · cases a <;> cases a' <;> cases b <;> rfl

/-- **The class `one`.** `ofList l = one` if and only if $l = [\mathrm{true}]$. -/
theorem ofList_eq_one {l : List Bool} : ofList l = .one ↔ l = [true] := by
  rcases l with _ | ⟨a, _ | ⟨a', l⟩⟩
  · simp [ofList]
  · cases a <;> simp [ofList]
  · cases a <;> simp [ofList]

end OutCls

variable {k : ℕ} {State : Type}

/-- **Window configurations.** For $k$ work tapes, states `State`, an input length $n$ and a window
radius $S$: a control state (`none` when halted), an input head position in `Fin (n + 2)`, for each
work tape the contents of the $2S + 1$ cells of the window (cell $j$ stands for the tape position
$j - S$), for each work tape the cell of its head, and the class of the output. -/
@[ext]
structure WCfg (k : ℕ) (State : Type) (n S : ℕ) where
  /-- the control state, or `none` when halted -/
  state : Option State
  /-- the input head position, shifted by one as in `Turing.Cfg` -/
  pos : Fin (n + 2)
  /-- the contents of the window cells; cell $j$ is the tape position $j - S$ -/
  tape : Fin k → Fin (2 * S + 1) → Option Bool
  /-- the cell of each work head -/
  head : Fin k → Fin (2 * S + 1)
  /-- the class of the output written so far -/
  cls : OutCls

namespace WCfg

variable {n S : ℕ}

/-- **Window configurations as a product.** `WCfg k State n S` is equivalent to the product of the
types of its fields. -/
def equivProd : WCfg k State n S ≃ Option State × Fin (n + 2) ×
    (Fin k → Fin (2 * S + 1) → Option Bool) × (Fin k → Fin (2 * S + 1)) × OutCls where
  toFun c := (c.state, c.pos, c.tape, c.head, c.cls)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Decidable equality of window configurations**, classically: no decidable equality on
`State` is assumed. -/
noncomputable instance instDecidableEqWCfg : DecidableEq (WCfg k State n S) := Classical.decEq _

/-- **Finitely many window configurations** for a finite state type. -/
instance instFintypeWCfg [Fintype State] : Fintype (WCfg k State n S) :=
  Fintype.ofEquiv _ equivProd.symm

end WCfg

/-- **The input symbol at a position.** For the input $x$ and a position $p$ of the input head
(shifted by one), `inSym x p` is `none` for $p = 0$ and $x_{p-1}$ (if it exists, `none` otherwise)
for $p \ge 1$; this is `Turing.Cfg.inputSymbol` at an input head position $p \le |x| + 1$. -/
def inSym (x : List Bool) (p : ℕ) : Option Bool := if p = 0 then none else x[p - 1]?

/-- **Writing a window cell.** `wwrite w t j` is $t$ for `w = none` and $t$ with cell $j$ replaced
by $b$ for `w = some b`. -/
def wwrite {m : ℕ} (w : Option (Option Bool)) (t : Fin m → Option Bool) (j : Fin m) :
    Fin m → Option Bool :=
  match w with
  | none => t
  | some b => Function.update t j b

/-- **One step of window configurations.** A halted window configuration $u$ steps only to itself.
A running one, in state $q$, steps to $v$ when some action $a$ with
`M.Tr q (inSym x u.pos) (symbols under the work heads) a` takes $u$ to $v$: the state of $v$ is that
of $a$, the input head moves as in `Turing.moveInputPos`, each work tape is written as $a$ says at
its head, each work head moves by the movement of $a$ and stays in the window, and the output class
is updated by the symbol $a$ emits. -/
def WStep {S : ℕ} (M : MultiTapeNTM k Bool State) (x : List Bool)
    (u v : WCfg k State x.length S) : Prop :=
  match u.state with
  | none => v = u
  | some q => ∃ a : Action k Bool State,
      M.Tr q (inSym x u.pos) (fun i => u.tape i (u.head i)) a ∧ v.state = a.state ∧
      v.pos = moveInputPos u.pos a.inputTape ∧
      (∀ i, v.tape i = wwrite (a.workTapes i).1 (u.tape i) (u.head i)) ∧
      (∀ i, ((v.head i : ℕ) : ℤ) = ((u.head i : ℕ) : ℤ) + ((a.workTapes i).2 : ℤ)) ∧
      v.cls = u.cls.push a.output

/-- **Deciding a step**, classically: the transition relation `M.Tr` is an arbitrary relation.
The routines state their results as `decide (WStep M x c c')` with this instance, so importers
that compare with them use it too. -/
noncomputable instance instDecidableRelWStep {S : ℕ} (M : MultiTapeNTM k Bool State)
    (x : List Bool) : DecidableRel (WStep (S := S) M x) :=
  Classical.decRel _

/-- **The initial window configuration.** State $q_0$, input head at position $1$, blank window
cells, every work head in the middle cell $S$ (tape position $0$) and empty output. -/
def winit (M : MultiTapeNTM k Bool State) (x : List Bool) (S : ℕ) : WCfg k State x.length S :=
  ⟨some M.q₀, 1, fun _ _ => none, fun _ => ⟨S, by omega⟩, .empty⟩

/-- **Accepting window configurations.** A window configuration accepts when it is halted and its
output is $[\mathrm{true}]$, that is, of class `one`. -/
def WAcc {n S : ℕ} (v : WCfg k State n S) : Prop := v.state = none ∧ v.cls = .one

/-- **Deciding acceptance**, classically: no decidable equality on `State` is assumed. The
acceptance routine states its result as `decide (WAcc c)` with this instance. -/
noncomputable instance instDecidablePredWAcc {n S : ℕ} :
    DecidablePred (WAcc (k := k) (State := State) (n := n) (S := S)) :=
  Classical.decPred _

/-! ### Simulation of the machine by window configurations -/

section Simulation

variable {M : MultiTapeNTM k Bool State} {x : List Bool} {S : ℕ}

/-- **Window cell of a tape position.** `toCell S z` is the cell $z + S$, clamped to the window. -/
def toCell (S : ℕ) (z : ℤ) : Fin (2 * S + 1) := ⟨min (z + S).toNat (2 * S), by omega⟩

private theorem toCell_val {z : ℤ} (h : z.natAbs ≤ S) : (((toCell S z : ℕ)) : ℤ) = z + S := by
  unfold toCell
  simp only
  omega

/-- **The window configuration of a configuration.** It keeps the state, the input head and the
output class, the work-tape cells at positions $-S, \dots, S$ (cells outside the window are
dropped), and the work-head positions shifted by $S$ and clamped to the window (`toCell`). -/
def absCfg (S : ℕ) (c : Cfg k Bool State x) : WCfg k State x.length S :=
  ⟨c.state, c.inputPos, fun i j => c.workTapes i (((j : ℕ) : ℤ) - S),
    fun i => toCell S (c.workTapePos i), OutCls.ofList c.output⟩

/-- **Heads in the window.** Every work head of $c$ is at a position $z$ with $|z| \le S$. -/
def InWin (S : ℕ) (c : Cfg k Bool State x) : Prop := ∀ i, (c.workTapePos i).natAbs ≤ S

private theorem inSym_eq (c : Cfg k Bool State x) : inSym x c.inputPos.val = c.inputSymbol := by
  have hlt := c.inputPos.isLt
  rcases Nat.lt_or_ge c.inputPos.val 1 with h | h
  · rw [inputSymbol_eq_none_of_boundary (Or.inl (by omega))]
    simp [inSym, show c.inputPos.val = 0 by omega]
  · rcases Nat.lt_or_ge c.inputPos.val (x.length + 1) with h' | h'
    · rw [inputSymbolInner (c.inputPos.val - 1) (by omega) (by omega)]
      simp only [inSym, show c.inputPos.val ≠ 0 by omega, ↓reduceIte]
      exact List.getElem?_eq_getElem (by omega)
    · rw [inputSymbol_eq_none_of_boundary (Or.inr (by omega))]
      simp only [inSym, show c.inputPos.val ≠ 0 by omega, ↓reduceIte]
      exact List.getElem?_eq_none (by omega)

private theorem abs_syms {c : Cfg k Bool State x} (hc : InWin S c) :
    (fun i => (absCfg S c).tape i ((absCfg S c).head i)) = c.workTapeSymbols := by
  funext i
  change c.workTapes i (((toCell S (c.workTapePos i) : ℕ) : ℤ) - S) =
    c.workTapes i (c.workTapePos i)
  rw [toCell_val (hc i)]
  simp

private theorem abs_apply_tape {c : Cfg k Bool State x} (hc : InWin S c) (a : Action k Bool State)
    (i : Fin k) :
    (absCfg S (a.apply c)).tape i =
      wwrite (a.workTapes i).1 ((absCfg S c).tape i) ((absCfg S c).head i) := by
  funext j
  rcases hw : (a.workTapes i).1 with _ | b
  · simp [absCfg, Action.apply, wwrite, hw]
  · simp only [absCfg, Action.apply, wwrite, hw, Function.update_apply]
    have hv := toCell_val (hc i)
    have hiff : (((j : ℕ) : ℤ) - S = c.workTapePos i) ↔ (j = toCell S (c.workTapePos i)) :=
      ⟨fun h => Fin.ext (by omega), fun h => by rw [h]; omega⟩
    simp only [hiff]

/-- **Steps of a halted window configuration.** A halted $u$ steps only to itself. -/
theorem wstep_none {u v : WCfg k State x.length S} (h : u.state = none) :
    WStep M x u v ↔ v = u := by
  simp only [WStep, h]

/-- **Steps of a running window configuration.** `WStep` unfolded for a configuration in state
$q$. -/
theorem wstep_some {u v : WCfg k State x.length S} {q : State} (h : u.state = some q) :
    WStep M x u v ↔ ∃ a : Action k Bool State,
      M.Tr q (inSym x u.pos) (fun i => u.tape i (u.head i)) a ∧ v.state = a.state ∧
      v.pos = moveInputPos u.pos a.inputTape ∧
      (∀ i, v.tape i = wwrite (a.workTapes i).1 (u.tape i) (u.head i)) ∧
      (∀ i, ((v.head i : ℕ) : ℤ) = ((u.head i : ℕ) : ℤ) + ((a.workTapes i).2 : ℤ)) ∧
      v.cls = u.cls.push a.output := by
  simp only [WStep, h]

private theorem wstep_of_step {c c' : Cfg k Bool State x} (hc : InWin S c) (hc' : InWin S c')
    (h : M.Step c c') : WStep M x (absCfg S c) (absCfg S c') := by
  rcases hq : c.state with _ | q
  · have e := (MultiTapeNTM.step_of_halt (show c.Halted from hq)).mp h
    rw [e]
    exact (wstep_none (show (absCfg S c).state = none from hq)).mpr rfl
  · simp only [MultiTapeNTM.Step, hq] at h
    obtain ⟨a, hTr, rfl⟩ := h
    refine (wstep_some (show (absCfg S c).state = some q from hq)).mpr
      ⟨a, ?_, rfl, rfl, fun i => abs_apply_tape hc a i, fun i => ?_, ?_⟩
    · have e1 : inSym x (absCfg S c).pos = c.inputSymbol := inSym_eq c
      rw [e1, abs_syms hc]
      exact hTr
    · have h1 := toCell_val (hc' i)
      have h2 := toCell_val (hc i)
      have h3 : (a.apply c).workTapePos i = c.workTapePos i + ((a.workTapes i).2 : ℤ) := rfl
      change (((toCell S ((a.apply c).workTapePos i) : ℕ)) : ℤ) =
        (((toCell S (c.workTapePos i) : ℕ)) : ℤ) + ((a.workTapes i).2 : ℤ)
      omega
    · change OutCls.ofList (c.output ++ a.output.toList) = (OutCls.ofList c.output).push a.output
      exact OutCls.ofList_append _ _

private theorem exists_step_of_wstep {c : Cfg k Bool State x} (hc : InWin S c)
    {v : WCfg k State x.length S} (h : WStep M x (absCfg S c) v) :
    ∃ c', M.Step c c' ∧ (InWin S c' → absCfg S c' = v) := by
  rcases hq : c.state with _ | q
  · rw [wstep_none (show (absCfg S c).state = none from hq)] at h
    subst h
    exact ⟨c, (MultiTapeNTM.step_of_halt (show c.Halted from hq)).mpr rfl, fun _ => rfl⟩
  · rw [wstep_some (show (absCfg S c).state = some q from hq)] at h
    obtain ⟨a, hTr, hs, hp, ht, hh, hcl⟩ := h
    refine ⟨a.apply c, ?_, fun hc' => ?_⟩
    · simp only [MultiTapeNTM.Step, hq]
      refine ⟨a, ?_, rfl⟩
      have e1 : inSym x (absCfg S c).pos = c.inputSymbol := inSym_eq c
      rw [e1, abs_syms hc] at hTr
      exact hTr
    · refine WCfg.ext hs.symm hp.symm ?_ ?_ ?_
      · funext i
        rw [abs_apply_tape hc, ht i]
      · funext i
        apply Fin.ext
        have h1 := toCell_val (hc' i)
        have h2 := toCell_val (hc i)
        have h3 : (a.apply c).workTapePos i = c.workTapePos i + ((a.workTapes i).2 : ℤ) := rfl
        have h4 : ((v.head i : ℕ) : ℤ) =
            (((toCell S (c.workTapePos i) : ℕ)) : ℤ) + ((a.workTapes i).2 : ℤ) := hh i
        change ((toCell S ((a.apply c).workTapePos i) : ℕ)) = (v.head i : ℕ)
        omega
      · change OutCls.ofList (c.output ++ a.output.toList) = v.cls
        rw [OutCls.ofList_append, hcl]
        rfl

private theorem step_pos_le {c c' : Cfg k Bool State x} (h : M.Step c c') (i : Fin k) :
    |c'.workTapePos i - c.workTapePos i| ≤ 1 := by
  unfold MultiTapeNTM.Step at h
  split at h
  · subst h
    simp
  · obtain ⟨a, -, rfl⟩ := h
    exact workTapePos_apply_le a c i

private theorem visited_Icc (p : M.RunPath x) (i : Fin k) :
    ∀ c ∈ p, Finset.Icc (min (p.head.workTapePos i) (c.workTapePos i))
      (max (p.head.workTapePos i) (c.workTapePos i)) ⊆ p.visitedByTapeHead i := by
  induction p using RelSeries.inductionOn' with
  | singleton c₀ =>
    rintro c ⟨j, rfl⟩ z hz
    rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
    refine ⟨c₀, ⟨0, rfl⟩, ?_⟩
    have : (RelSeries.singleton _ c₀ : M.RunPath x).head = c₀ := rfl
    simp only [Finset.mem_Icc] at hz
    change c₀.workTapePos i = z
    have e : (RelSeries.singleton (M.stepRel x) c₀) j = c₀ := rfl
    rw [this, e] at hz
    omega
  | snoc p c' hc' ih =>
    intro c hc
    rw [RelSeries.head_snoc, MultiTapeNTM.RunPath.visitedByTapeHead_snoc _ _ hc']
    rcases RelSeries.mem_snoc.mp hc with hc | rfl
    · exact (ih c hc).trans (Finset.subset_insert _ _)
    · have h1 := ih p.last (RelSeries.last_mem p)
      have hd := abs_le.mp (step_pos_le hc' i)
      intro z hz
      rw [Finset.mem_insert]
      by_cases hz' : z = c.workTapePos i
      · exact Or.inl hz'
      · right
        apply h1
        simp only [Finset.mem_Icc] at hz ⊢
        omega

private theorem natAbs_lt_space (p : M.ComputationPath x) {c : Cfg k Bool State x}
    (hc : c ∈ p.toRunPath) (i : Fin k) : (c.workTapePos i).natAbs < p.space := by
  have h1 := visited_Icc p.toRunPath i c hc
  have hhead : p.toRunPath.head.workTapePos i = 0 := by
    rw [p.head_eq]
    rfl
  rw [hhead] at h1
  have h2 := Finset.card_le_card h1
  rw [Int.card_Icc] at h2
  have h4 : MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath i ≤
      MultiTapeNTM.RunPath.space p.toRunPath :=
    Finset.single_le_sum (f := fun j => MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h5 : p.space = MultiTapeNTM.RunPath.space p.toRunPath := rfl
  unfold MultiTapeNTM.RunPath.spaceUsedByTape at h4
  omega

private theorem inWin_of_path {s : ℕ → ℕ} {L : Set (List Bool)} (hM : NTMDecidesInSpace M s L)
    (hS : s x.length ≤ S) (p : M.ComputationPath x) {c : Cfg k Bool State x}
    (hc : c ∈ p.toRunPath) (i : Fin k) : (c.workTapePos i).natAbs < S :=
  lt_of_lt_of_le (natAbs_lt_space p hc i) ((hM.1 x p).trans hS)

private theorem reach_of_path (p : M.RunPath x) (hp : ∀ c ∈ p, InWin S c) :
    Relation.ReflTransGen (WStep M x) (absCfg S p.head) (absCfg S p.last) := by
  induction p using RelSeries.inductionOn' with
  | singleton c₀ => exact .refl
  | snoc p c' hc' ih =>
    rw [RelSeries.head_snoc, RelSeries.last_snoc]
    exact (ih fun c hc => hp c (RelSeries.mem_snoc.mpr (Or.inl hc))).tail
      (wstep_of_step (hp _ (RelSeries.mem_snoc.mpr (Or.inl (RelSeries.last_mem p))))
        (hp c' (RelSeries.mem_snoc.mpr (Or.inr rfl))) hc')

private theorem abs_init : absCfg S (M.initCfg x) = winit M x S := by
  refine WCfg.ext rfl rfl rfl (funext fun i => Fin.ext ?_) rfl
  change min ((0 : ℤ) + S).toNat (2 * S) = S
  omega

private theorem exists_path_of_reach {s : ℕ → ℕ} {L : Set (List Bool)}
    (hM : NTMDecidesInSpace M s L)
    (hS : s x.length ≤ S) {v : WCfg k State x.length S}
    (hv : Relation.ReflTransGen (WStep M x) (winit M x S) v) :
    ∃ p : M.ComputationPath x, absCfg S p.last = v := by
  induction hv with
  | refl => exact ⟨⟨RelSeries.singleton _ (M.initCfg x), rfl⟩, abs_init⟩
  | tail _ hst ih =>
    obtain ⟨p, rfl⟩ := ih
    obtain ⟨c', hstep, habs⟩ := exists_step_of_wstep
      (fun i => (inWin_of_path hM hS p (RelSeries.last_mem _) i).le) hst
    let p' : M.ComputationPath x :=
      ⟨p.toRunPath.snoc c' hstep, by rw [RelSeries.head_snoc]; exact p.head_eq⟩
    have hl : p'.toRunPath.last = c' := RelSeries.last_snoc p.toRunPath c' hstep
    refine ⟨p', ?_⟩
    rw [hl]
    exact habs fun i => (inWin_of_path hM hS p' (hl ▸ RelSeries.last_mem _) i).le

end Simulation

/-- **Membership is reachability of acceptance.** If $M$ decides $L$ in space $s$ and
$s(|x|) \le S$, then $x \in L$ if and only if an accepting window configuration of radius $S$ is
reachable from the initial one by `WStep`. -/
theorem mem_iff_reach {M : MultiTapeNTM k Bool State} {s : ℕ → ℕ} {L : Set (List Bool)}
    (hM : NTMDecidesInSpace M s L) {x : List Bool} {S : ℕ} (hS : s x.length ≤ S) :
    x ∈ L ↔ ∃ v, Relation.ReflTransGen (WStep M x) (winit M x S) v ∧ WAcc v := by
  rw [hM.2 x]
  constructor
  · rintro ⟨p, hh, ho⟩
    refine ⟨absCfg S p.last, ?_, hh, ?_⟩
    · have := reach_of_path (S := S) p.toRunPath
        (fun c hc i => (inWin_of_path hM hS p hc i).le)
      rwa [p.head_eq, abs_init] at this
    · change OutCls.ofList p.last.output = .one
      rw [ho]
      rfl
  · rintro ⟨v, hv, hs, hc⟩
    obtain ⟨p, rfl⟩ := exists_path_of_reach hM hS hv
    exact ⟨p, hs, OutCls.ofList_eq_one.mp hc⟩

/-- **Reachable heads lie strictly inside the window.** If $M$ decides $L$ in space $s$ and
$s(|x|) \le S$, then in every window configuration $v$ reachable from the initial one every work
head sits strictly inside the window: $|j - S| < S$ for its cell $j$. -/
theorem reach_head_lt {M : MultiTapeNTM k Bool State} {s : ℕ → ℕ} {L : Set (List Bool)}
    (hM : NTMDecidesInSpace M s L) {x : List Bool} {S : ℕ} (hS : s x.length ≤ S)
    {v : WCfg k State x.length S} (hv : Relation.ReflTransGen (WStep M x) (winit M x S) v)
    (i : Fin k) : ((((v.head i : ℕ) : ℤ) - S).natAbs) < S := by
  obtain ⟨p, rfl⟩ := exists_path_of_reach hM hS hv
  have h1 := inWin_of_path hM hS p (RelSeries.last_mem _) i
  have h2 := toCell_val (S := S) h1.le
  change ((((toCell S (p.last.workTapePos i) : ℕ) : ℤ) - S).natAbs) < S
  omega

/-- **The base of the configuration count.** `cardC k State = 3 ^ (3k + 1) * (|State| + 1)`. -/
def cardC (k : ℕ) (State : Type) [Fintype State] : ℕ := 3 ^ (3 * k + 1) * (Fintype.card State + 1)

/-- **Number of window configurations.** There are at most $(n + 2) \cdot C^{S + 1}$ window
configurations of radius $S$ for an input of length $n$, where $C$ = `cardC k State` depends only
on the machine. -/
theorem card_wcfg_le [Fintype State] (n S : ℕ) :
    Fintype.card (WCfg k State n S) ≤ (n + 2) * cardC k State ^ (S + 1) := by
  have hO : Fintype.card OutCls = 3 := by
    rw [Fintype.card_congr OutCls.equivFin3, Fintype.card_fin]
  have hc : Fintype.card (WCfg k State n S) = (Fintype.card State + 1) * ((n + 2) *
      ((3 ^ (2 * S + 1)) ^ k * ((2 * S + 1) ^ k * 3))) := by
    rw [Fintype.card_congr WCfg.equivProd]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
      Fintype.card_bool, hO, Nat.reduceAdd]
  have h3 : ∀ S : ℕ, 2 * S + 1 ≤ 3 ^ S := by
    intro S
    induction S with
    | zero => simp
    | succ S ih => rw [pow_succ]; omega
  have hle : (2 * S + 1) ^ k ≤ (3 ^ S) ^ k := Nat.pow_le_pow_left (h3 S) k
  rw [hc]
  calc (Fintype.card State + 1) * ((n + 2) * ((3 ^ (2 * S + 1)) ^ k * ((2 * S + 1) ^ k * 3)))
      ≤ (Fintype.card State + 1) * ((n + 2) * ((3 ^ (2 * S + 1)) ^ k * ((3 ^ S) ^ k * 3))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ hle)))
    _ = (n + 2) * ((Fintype.card State + 1) * 3 ^ ((2 * S + 1) * k + S * k + 1)) := by
        ring
    _ ≤ (n + 2) * ((Fintype.card State + 1) ^ (S + 1) * 3 ^ ((3 * k + 1) * (S + 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_self_pow (by omega) _)
          (Nat.pow_le_pow_right (by norm_num) (by nlinarith)))
    _ = (n + 2) * cardC k State ^ (S + 1) := by
        unfold cardC
        rw [mul_pow, ← pow_mul]
        ring

end Cslib.Complexity.ConfigGraph
