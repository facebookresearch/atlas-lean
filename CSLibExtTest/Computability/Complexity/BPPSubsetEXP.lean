/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.BPPSubsetEXP
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fintype

/-!
# Tests for `Cslib.Complexity.Classes.bpp_subset_exp`

We verify `bpp_subset_exp : BPP ⊆ EXP` with:
1. A positive nonzero test showing that the constant-`true` decision problem lies in `BPP`
   (via an explicit polynomial-time `FinTM2` verifier) and therefore in `EXP`, with nonzero
   witness `constTrue [true] = true`.
2. A genuine negative boundary test showing that dropping the `IsPolyTime R` hypothesis from
   `BPP` breaks the inclusion: `EXP` is countable (every `L ∈ EXP` is uniquely determined by a
   `MultiTapeTM k Bool (Fin n)`), whereas `DecisionProblem` is uncountable, so there exists
   `L ∉ EXP` satisfying the exact same polynomial-length $2/3$–$1/3$ counting condition with
   $p = 0$ and uncomputable verifier $R(x, r) = L(x)$.
-/

namespace Cslib.Complexity.Classes.Test

open _root_.Turing Cslib.Turing MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory

/-! ### Positive nonzero test -/

/-- The constant-`true` decision problem. -/
@[expose] public def constTrue : DecisionProblem := fun _ => true

/-- A 1-label `FinTM2` that empties stack `0`, pushes `true` onto stack `1`, and halts. -/
private def constTrueTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstance
  m _ :=
    .pop (0 : Fin 2) (fun _ opt => opt)
      (.branch (fun opt => opt.isSome)
        (.goto fun _ => ())
        (.push (1 : Fin 2) (fun _ => true) .halt))

private def constTrueStk (l : List Bool) : ∀ _ : Fin 2, List Bool :=
  fun k => if k = 0 then l else []

private lemma constTrueTM_eval (l : List Bool) (v : Option Bool) :
    Nat.iterate (Option.bind · (TM2.step constTrueTM.m)) (l.length + 1)
      (some ⟨some (), v, constTrueStk l⟩) =
      some (haltList constTrueTM [true]) := by
  induction l generalizing v with
  | nil =>
    change Option.bind (some ⟨some (), v, constTrueStk []⟩) (TM2.step constTrueTM.m) =
      some (haltList constTrueTM [true])
    simp only [Option.bind_some, TM2.step, constTrueTM, TM2.stepAux, constTrueStk, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false]
    congr 1
    unfold haltList
    congr 1
    funext k
    rcases k with ⟨k, hklt⟩
    interval_cases k <;> rfl
  | cons b t ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hstep : Option.bind (some ⟨some (), v, constTrueStk (b :: t)⟩)
        (TM2.step constTrueTM.m) =
        some ⟨some (), some b, constTrueStk t⟩ := by
      simp only [Option.bind_some, TM2.step, constTrueTM, TM2.stepAux, constTrueStk, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons]
      congr 2
      funext k
      have h' : k = (0 : Fin 2) ∨ k = (1 : Fin 2) := by
        rcases k with ⟨k, hklt⟩
        interval_cases k
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases h' with rfl | rfl <;> rfl
    rw [hstep]
    exact ih (some b)

private noncomputable def constTrueVerifier :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode
      (fun _ : List Bool × List Bool => true) where
  tm := constTrueTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun a := by
    let enc := (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode a
    refine ⟨⟨enc.length + 1, ?_⟩, ?_⟩
    · have hinit : initList constTrueTM (enc.map (Equiv.refl Bool).invFun) =
          ⟨some (), none, constTrueStk enc⟩ := by
        unfold initList
        congr 1
        funext k
        rcases k with ⟨k, hklt⟩
        interval_cases k
        · change (if h : (0 : Fin 2) = 0 then enc.map id else []) = enc
          simp
        · rfl
      have hev := constTrueTM_eval enc none
      rw [← hinit] at hev
      exact hev
    · simp only [enc, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, le_refl]

/-- Positive nonzero test: `constTrue ∈ BPP`, hence `constTrue ∈ EXP`, with `constTrue [true]`. -/
public theorem constTrue_mem_exp_and_nonzero :
    constTrue ∈ EXP ∧ constTrue [true] = true := by
  refine ⟨bpp_subset_exp ?_, rfl⟩
  refine ⟨0, fun _ => true, ⟨constTrueVerifier⟩, fun x => ?_⟩
  constructor
  · intro _
    have hset : {r : Fin ((0 : Polynomial ℕ).eval x.length) → Bool | true = true} = Set.univ := by
      ext r; simp
    rw [hset, Set.ncard_univ]
    simp
  · intro h
    simp [constTrue] at h

/-! ### Genuine negative boundary test: dropping `IsPolyTime R` breaks `BPP ⊆ EXP` -/

private def relabelAction {k : ℕ} {S₁ S₂ : Type} (e : S₁ ≃ S₂)
    (a : Action k Bool S₁) : Action k Bool S₂ where
  inputTape := a.inputTape
  workTapes := a.workTapes
  output := a.output
  state := a.state.map e

private def relabelCfg {k : ℕ} {S₁ S₂ : Type} (e : S₁ ≃ S₂) {input : List Bool}
    (c : Cfg k Bool S₁ input) : Cfg k Bool S₂ input where
  state := c.state.map e
  inputPos := c.inputPos
  workTapes := c.workTapes
  workTapePos := c.workTapePos
  output := c.output

private noncomputable def relabelTM {k : ℕ} {S₁ S₂ : Type} (e : S₁ ≃ S₂)
    (tm : MultiTapeTM k Bool S₁) : MultiTapeTM k Bool S₂ :=
  MultiTapeTM.ofTr (e tm.q₀) fun s i w =>
    relabelAction e ((tm.deterministic (e.symm s) i w).choose)

private lemma eq_ofTr {k : ℕ} {S : Type} (tm : MultiTapeTM k Bool S) :
    tm = MultiTapeTM.ofTr tm.q₀ (fun s i w => (tm.deterministic s i w).choose) := by
  cases tm with
  | mk ntm det =>
    cases ntm with
    | mk q₀ tr =>
      dsimp only [MultiTapeTM.ofTr]
      congr 2
      funext s i w a
      exact propext
        ⟨fun h => ((det s i w).choose_spec.2 a h).symm,
         fun h => h ▸ (det s i w).choose_spec.1⟩

private lemma relabelTM_step {k : ℕ} {S₁ S₂ : Type} (e : S₁ ≃ S₂)
    (tm : MultiTapeTM k Bool S₁) {input : List Bool} (c : Cfg k Bool S₁ input) :
    (relabelTM e tm).step (relabelCfg e c) = relabelCfg e (tm.step c) := by
  have h1 := MultiTapeTM.step_ofTr (e tm.q₀)
    (fun s i w => relabelAction e ((tm.deterministic (e.symm s) i w).choose)) (relabelCfg e c)
  have h2 : tm.step c =
      MultiTapeTM.stepWith (fun s i w => (tm.deterministic s i w).choose) c := by
    conv_lhs => rw [eq_ofTr tm]
    exact MultiTapeTM.step_ofTr tm.q₀ (fun s i w => (tm.deterministic s i w).choose) c
  rw [relabelTM, h1, h2]
  cases hs : c.state with
  | none =>
    simp [MultiTapeTM.stepWith, relabelCfg, hs]
  | some q =>
    have his : (relabelCfg e c).inputSymbol = c.inputSymbol := rfl
    have hws : (relabelCfg e c).workTapeSymbols = c.workTapeSymbols := rfl
    simp only [MultiTapeTM.stepWith, relabelCfg, hs, Option.map_some, Equiv.symm_apply_apply]
    change (relabelAction e ((tm.deterministic q (relabelCfg e c).inputSymbol
      (relabelCfg e c).workTapeSymbols).choose)).apply (relabelCfg e c) =
      relabelCfg e (((tm.deterministic q c.inputSymbol c.workTapeSymbols).choose).apply c)
    rw [his, hws]
    rfl

private lemma relabelTM_runFrom {k : ℕ} {S₁ S₂ : Type} (e : S₁ ≃ S₂)
    (tm : MultiTapeTM k Bool S₁) {input : List Bool} :
    ∀ (n : ℕ) (c : Cfg k Bool S₁ input),
      (relabelTM e tm).runFrom (relabelCfg e c) n = relabelCfg e (tm.runFrom c n) := by
  intro n
  induction n with
  | zero => intro c; rfl
  | succ n ih =>
    intro c
    simp only [MultiTapeTM.runFrom_succ, ih, relabelTM_step]

private lemma relabelTM_computes {k : ℕ} {S₁ S₂ : Type} (e : S₁ ≃ S₂)
    (tm : MultiTapeTM k Bool S₁) {input out : List Bool}
    (h : tm.Computes input out) : (relabelTM e tm).Computes input out := by
  obtain ⟨t, hhalted, hout⟩ := h
  have hinit : (relabelTM e tm).initCfg input = relabelCfg e (tm.initCfg input) := rfl
  refine ⟨t, ?_, ?_⟩
  · rw [hinit, relabelTM_runFrom]
    simpa [Cfg.Halted, relabelCfg] using hhalted
  · rw [hinit, relabelTM_runFrom]
    simpa [relabelCfg] using hout

private lemma finite_multiTapeTM (k n : ℕ) : Finite (MultiTapeTM k Bool (Fin n)) := by
  classical
  have : Finite (Action k Bool (Fin n)) := by
    refine Finite.of_injective
      (fun a : Action k Bool (Fin n) => (a.inputTape, a.workTapes, a.output, a.state)) ?_
    intro a b h
    cases a; cases b
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  refine Finite.of_injective
    (fun tm : MultiTapeTM k Bool (Fin n) =>
      (tm.q₀, fun s i w => (tm.deterministic s i w).choose)) ?_
  intro a b h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hq, htr⟩ := h
  cases a with
  | mk ntma da =>
    cases b with
    | mk ntmb db =>
      cases ntma with
      | mk qa tra =>
        cases ntmb with
        | mk qb trb =>
          dsimp only at hq htr
          subst hq
          congr 2
          funext s i w act
          have ha : tra s i w act ↔ act = (da s i w).choose :=
            ⟨fun hx => (da s i w).choose_spec.2 act hx,
             fun hx => hx ▸ (da s i w).choose_spec.1⟩
          have hb : trb s i w act ↔ act = (db s i w).choose :=
            ⟨fun hx => (db s i w).choose_spec.2 act hx,
             fun hx => hx ▸ (db s i w).choose_spec.1⟩
          have heq := congrFun (congrFun (congrFun htr s) i) w
          exact propext (ha.trans (heq ▸ hb.symm))

private lemma countable_exp : Set.Countable EXP := by
  let Code := Σ k : ℕ, Σ n : ℕ, MultiTapeTM k Bool (Fin n)
  have : Countable Code := by
    have : ∀ k n, Countable (MultiTapeTM k Bool (Fin n)) := fun k n =>
      let _ := finite_multiTapeTM k n
      Finite.to_countable
    infer_instance
  have hex : ∀ x : EXP, ∃ (k n : ℕ) (tm : MultiTapeTM k Bool (Fin n)),
      MultiTapeTM.Decides tm (langOf x.1) := by
    rintro ⟨L, D, hDT⟩
    obtain ⟨_, _, k, State, hFin, tm, hdec, _, _, _⟩ :=
      MultiTapeTM.mem_DTIME_iff.mp hDT
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin State
    exact ⟨k, n, relabelTM e tm, fun w => relabelTM_computes e tm (hdec w)⟩
  let f : EXP → Code := fun x =>
    ⟨(hex x).choose, (hex x).choose_spec.choose, (hex x).choose_spec.choose_spec.choose⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩ hEq
    have h₁ : MultiTapeTM.Decides (f ⟨L₁, hL₁⟩).2.2 (langOf L₁) :=
      (hex ⟨L₁, hL₁⟩).choose_spec.choose_spec.choose_spec
    have h₂ : MultiTapeTM.Decides (f ⟨L₂, hL₂⟩).2.2 (langOf L₂) :=
      (hex ⟨L₂, hL₂⟩).choose_spec.choose_spec.choose_spec
    rw [hEq] at h₁
    apply Subtype.ext
    funext w
    dsimp only
    have huniq := MultiTapeTM.computes_unique (h₁ w) (h₂ w)
    have hind : MultiTapeTM.indicator (langOf L₁) w = MultiTapeTM.indicator (langOf L₂) w :=
      (List.cons.inj huniq).1
    by_cases hw₁ : L₁ w = true <;> by_cases hw₂ : L₂ w = true
    · rw [hw₁, hw₂]
    · simp only [Bool.not_eq_true] at hw₂
      have hm₁ : w ∈ langOf L₁ := by simp [langOf, hw₁]
      have hm₂ : w ∉ langOf L₂ := by simp [langOf, hw₂]
      simp [MultiTapeTM.indicator, hm₁, hm₂] at hind
    · simp only [Bool.not_eq_true] at hw₁
      have hm₁ : w ∉ langOf L₁ := by simp [langOf, hw₁]
      have hm₂ : w ∈ langOf L₂ := by simp [langOf, hw₂]
      simp [MultiTapeTM.indicator, hm₁, hm₂] at hind
    · simp only [Bool.not_eq_true] at hw₁ hw₂
      rw [hw₁, hw₂]
  have : Countable EXP := Function.Injective.countable hf_inj
  exact Set.to_countable EXP

/-- Genuine negative boundary test: dropping `IsPolyTime R` from `BPP` makes the inclusion in
`EXP` fail. There exists a language `L ∉ EXP` that still satisfies the exact polynomial-length
$2/3$–$1/3$ counting condition (with $p = 0$ and $R(x, r) = L(x)$). -/
public theorem exists_not_mem_exp_when_polytime_dropped :
    ∃ L : DecisionProblem,
      (∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
        ∀ x,
          (L x = true →
            3 * Set.ncard {r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true} ≥
              2 * 2 ^ (p.eval x.length)) ∧
          (L x = false →
            3 * Set.ncard {r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true} ≤
              2 ^ (p.eval x.length))) ∧
      L ∉ EXP := by
  have hex : ∃ L : DecisionProblem, L ∉ EXP := by
    by_contra hall
    push Not at hall
    have hcnt : Countable DecisionProblem := by
      have huniv : EXP = Set.univ := Set.eq_univ_of_forall hall
      have hcu : Set.Countable (Set.univ : Set DecisionProblem) := huniv ▸ countable_exp
      exact Set.countable_univ_iff.mp hcu
    have hsurj : Function.Surjective (fun (L : DecisionProblem) (n : ℕ) =>
        L (List.replicate n false)) := by
      intro g
      refine ⟨fun w => g w.length, ?_⟩
      funext n
      simp
    have hcntNat : Countable (ℕ → Bool) := hsurj.countable
    obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
    let diag : ℕ → Bool := fun n => !(e n n)
    obtain ⟨k, hk⟩ := he diag
    have hcontra := congrFun hk k
    cases hek : e k k <;> simp [diag, hek] at hcontra
  obtain ⟨L, hL⟩ := hex
  refine ⟨L, ⟨0, fun p => L p.1, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩, hL⟩
  · have hset : {r : Fin ((0 : Polynomial ℕ).eval x.length) → Bool | L x = true} = Set.univ := by
      ext r; simp [hx]
    rw [hset, Set.ncard_univ]
    simp
  · have hset : {r : Fin ((0 : Polynomial ℕ).eval x.length) → Bool | L x = true} = ∅ := by
      ext r; simp [hx]
    rw [hset, Set.ncard_empty]
    simp

end Cslib.Complexity.Classes.Test
