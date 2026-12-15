/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsMarkerEmitOutput
public import MathlibExt.Computability.TuringMachine.StackEmbedding
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackProgramHost

/-!
# The unit-marker reduction on the stack machine, part 4: the whole run

The input reader of part 1 leaves the failure exit on every input that `markerReduce` sends to
the fixed rejecting word, and a failure exit says nothing about the stacks. The whole machine
therefore runs the reader and the emitter on renamed stacks, embedded along `some` in a store
with one more stack, `none`, for the answer. The stack embedding keeps `none` untouched on every
run, including a failing one, so the answer can be written there afterwards.

The construction and its proof are derived here.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker.Emit

open MetaMathlibExt BitstringEncoding Computability Function
open Turing MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StackProgram
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

/-! ### Running a program on renamed stacks -/

section Embed

variable {K K' : Type} [DecidableEq K] [DecidableEq K'] {α : Type}

/-- **The stack embedding of Boolean stacks along an injective renaming.**

Source: derived here. -/
def boolEmb (e : K → K') (he : Injective e) :
    SEmb (fun _ : K => Bool) (fun _ : K' => Bool) :=
  ⟨e, he, fun _ => Equiv.refl Bool⟩

omit [DecidableEq K] [DecidableEq K'] in
private theorem mapS_injective (e : K → K') (he : Injective e) {L : Type} :
    Injective (mapS (σ := Bool) (boolEmb e he) (id : L → L)) := by
  intro q₁
  induction q₁ with
  | push k f q ih =>
    intro q₂ h
    cases q₂ with
    | push k₂ f₂ q₂ =>
      simp only [mapS, boolEmb, TM2.Stmt.push.injEq] at h
      obtain ⟨hk, hf, hq⟩ := h
      have hk' := he hk
      subst hk'
      simp only [heq_eq_eq] at hf
      rw [ih hq]
      congr
    | _ => simp [mapS] at h
  | peek k f q ih =>
    intro q₂ h
    cases q₂ with
    | peek k₂ f₂ q₂ =>
      simp only [mapS, boolEmb, TM2.Stmt.peek.injEq] at h
      obtain ⟨hk, hf, hq⟩ := h
      have hk' := he hk
      subst hk'
      simp only [heq_eq_eq] at hf
      rw [ih hq]
      congr
      funext s o
      have := congrFun (congrFun hf s) o
      simpa using this
    | _ => simp [mapS] at h
  | pop k f q ih =>
    intro q₂ h
    cases q₂ with
    | pop k₂ f₂ q₂ =>
      simp only [mapS, boolEmb, TM2.Stmt.pop.injEq] at h
      obtain ⟨hk, hf, hq⟩ := h
      have hk' := he hk
      subst hk'
      simp only [heq_eq_eq] at hf
      rw [ih hq]
      congr
      funext s o
      have := congrFun (congrFun hf s) o
      simpa using this
    | _ => simp [mapS] at h
  | load a q ih =>
    intro q₂ h
    cases q₂ with
    | load a₂ q₂ =>
      simp only [mapS, TM2.Stmt.load.injEq] at h
      rw [h.1, ih h.2]
    | _ => simp [mapS] at h
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro q h
    cases q with
    | branch f' q₁' q₂' =>
      simp only [mapS, TM2.Stmt.branch.injEq] at h
      rw [h.1, ih₁ h.2.1, ih₂ h.2.2]
    | _ => simp [mapS] at h
  | goto f =>
    intro q h
    cases q with
    | goto f' =>
      simp only [mapS, TM2.Stmt.goto.injEq] at h
      congr
    | _ => simp [mapS] at h
  | halt =>
    intro q h
    cases q with
    | halt => rfl
    | _ => simp [mapS] at h

/-- **A program on renamed stacks.** Every stack operation of `p` acts on the image of its stack
under the injective renaming `e`.

Source: derived here. -/
def embedCode (e : K → K') (he : Injective e) (p : Code (fun _ : K => Bool) α) :
    Code (fun _ : K' => Bool) α where
  Lab := p.Lab
  start := p.start
  prog pc ret l := mapS (boolEmb e he) id (p.prog pc ret l)

/-- **Runs on renamed stacks keep the other stacks.** A bounded run of `p` gives a bounded run
of `p` on renamed stacks from any store that holds the same words on the image of `e`; at the
end the image holds the stacks of the original run and every other stack is unchanged.

Source: derived here. -/
theorem embedCode_runs (e : K → K') (he : Injective e) (p : Code (fun _ : K => Bool) α)
    {B : ℕ} {S : Stores (fun _ : K => Bool)} {P : α → Stores (fun _ : K => Bool) → Prop}
    (h : p.Runs B S P) (S' : Stores (fun _ : K' => Bool)) (hS : ∀ k, S' (e k) = S k) :
    (embedCode e he p).Runs B S' fun a T' => ∃ T, P a T ∧ (∀ k, T' (e k) = T k) ∧
      ∀ k', (∀ k, e k ≠ k') → T' k' = S' k' := by
  classical
  intro L M' pc ret hm' v
  let M : L → TM2.Stmt (fun _ : K => Bool) L Bool := fun x =>
    if hx : ∃ l, pc l = x then p.prog pc ret hx.choose else .halt
  have hm : ∀ l, M (pc l) = p.prog pc ret l := by
    intro l
    have hx : ∃ l', pc l' = pc l := ⟨l, rfl⟩
    simp only [M, dite_eq_left hx]
    apply mapS_injective e he
    have h₁ := hm' hx.choose
    have h₂ := hm' l
    rw [hx.choose_spec] at h₁
    exact h₁.symm.trans h₂
  have hE : Embeds (boolEmb e he) id M M' := by
    intro x
    by_cases hx : ∃ l, pc l = x
    · left
      have h₁ := hm' hx.choose
      rw [hx.choose_spec] at h₁
      simp only [M, dite_eq_left hx, id]
      exact h₁
    · right
      simp only [M, dite_eq_right hx]
  obtain ⟨a, T, w, hr, hP⟩ := h L M pc ret hm v
  obtain ⟨T', hr', hA, hF⟩ := runLe_embed (E := boolEmb e he) id hE hr
    (S' := S') (fun k => by simpa [boolEmb] using hS k)
  refine ⟨a, T', w, hr', T, hP, fun k => by simpa [boolEmb] using hA k, ?_⟩
  intro k' hk'
  exact hF k' hk'

end Embed

/-! ### Catching the failure exit -/

section Catch

variable {K : Type} [DecidableEq K] {Γ : K → Type} {α β : Type}

/-- **Turn the failure exit into a result.** `catchFail p` returns `some a` where `p` returns
`a`, and `none` where `p` takes its failure exit.

Source: derived here. -/
def catchFail (p : Partial Γ α) : Partial Γ (Option α) where
  Lab := p.Lab
  start := p.start
  prog pc ret := p.prog pc fun o => ret (some o)

theorem catchFail_runs (p : Partial Γ α) {B : ℕ} {S : Stores Γ}
    {P : Option α → Stores Γ → Prop} (h : p.Runs B S P) :
    (catchFail p).Runs B S fun r T => ∃ o, r = some o ∧ P o T := by
  intro L m pc ret hm v
  obtain ⟨a, T, w, hr, hP⟩ := h L m pc (fun o => ret (some o)) hm v
  exact ⟨some a, T, w, hr, a, rfl, hP⟩

/-- **Sequencing with a relational prefix.**

Source: derived here. -/
theorem bind_runs_rel [Fintype α] {p : Partial Γ α} {q : α → Partial Γ β} {B C : ℕ}
    {S : Stores Γ} {P : Option α → Stores Γ → Prop} {Q : Option β → Stores Γ → Prop}
    (h₁ : p.Runs B S P) (h₂ : ∀ a T, P (some a) T → (q a).Runs C T Q)
    (h₃ : ∀ T, P none T → Q none T) : (bind p q).Runs (B + C) S Q := by
  intro L m pc ret hm v
  obtain ⟨_ | a, T, w, h, hP⟩ := h₁ L m (fun i => pc (.inl i))
    (fun o => o.elim (ret none) (fun a => pc (.inr ⟨a, (q a).start⟩))) (fun l => hm (.inl l)) v
  · exact ⟨none, T, w, h.mono (by omega), h₃ T hP⟩
  obtain ⟨b, U, w', h', hQ⟩ := h₂ a T hP L m (fun i => pc (.inr ⟨_, i⟩)) ret
    (fun l => hm (.inr ⟨_, l⟩)) w
  exact ⟨b, U, w', h.trans h', hQ⟩

end Catch


/-! ### The answers of the reader -/

open MetaMathlibExt.Complexity.NPComplete Cslib.Complexity.PolynomialEncoding.StackWords

/-- **The exit of the reader** on the input `x`, as the reader's run theorem states it.

Source: derived here. -/
def readOut (x : List Bool) : Option (Bool × Stores (fun _ : K => Bool)) :=
  match bitDecode (α := ExactCoverBy3Sets.ExactCoverBy3SetsInstance) x with
  | none => none
  | some i => if markerRowCheck i = true ∧ i.1 ≤ i.2.length then
      some (decide (i.1 = 0), inputStore i.1 i.2) else none

theorem readInput_run' (x : List Bool) :
    Works readInput (inputBound x.length) (inputInit x) (readOut x) :=
  readInput_run x

/-- **The reader's exits give the marker reduction's answers.** The failure exit means the
fixed rejecting word, the exit `true` the fixed accepting word, and the exit `false` the
positive output `outWord (3q) rows q` of an accepted `(q, rows)` with `0 < q ≤ m`.

Source: derived here. -/
theorem readInput_answer (x : List Bool) (o : Option (Bool × Stores (fun _ : K => Bool)))
    (h : readOut x = o) :
    (o = none → markerReduce x = markerNo) ∧
    (∀ T, o = some (true, T) → markerReduce x = markerYes) ∧
    (∀ T, o = some (false, T) → ∃ q rows, bitDecode (α :=
        ExactCoverBy3Sets.ExactCoverBy3SetsInstance)
      x = some (q, rows) ∧ markerRowCheck (q, rows) = true ∧ q ≤ rows.length ∧ q ≠ 0 ∧
      T = inputStore q rows ∧ markerReduce x = outWord (3 * q) rows q) := by
  unfold readOut at h
  cases hd : bitDecode (α := ExactCoverBy3Sets.ExactCoverBy3SetsInstance) x with
  | none =>
    rw [hd] at h
    simp only at h
    subst h
    refine ⟨?_, ?_, ?_⟩
    · intro _; simp [markerReduce, hd]
    · intro T h; cases h
    · intro T h; cases h
  | some i =>
    rw [hd] at h
    simp only at h
    by_cases hc : markerRowCheck i = true ∧ i.1 ≤ i.2.length
    · rw [ite_eq_left hc] at h
      subst h
      refine ⟨?_, ?_, ?_⟩
      · intro h; cases h
      · intro T h
        simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at h
        simp only [markerReduce, hd, markerReduceDecoded, dite_eq_left hc.1, ite_eq_left h.1]
      · intro T h
        simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_false_iff_not] at h
        refine ⟨i.1, i.2, rfl, hc.1, hc.2, h.1, h.2.symm, ?_⟩
        simp only [markerReduce, hd, markerReduceDecoded, dite_eq_left hc.1, ite_eq_right h.1,
          ite_eq_left hc.2]
        exact markerInput_bitEncode i _
    · rw [ite_eq_right hc] at h
      subst h
      refine ⟨?_, ?_, ?_⟩
      · intro _
        simp only [markerReduce, hd, markerReduceDecoded]
        by_cases h1 : markerRowCheck i = true
        · rw [dite_eq_left h1]
          have h2 : ¬i.1 ≤ i.2.length := fun h2 => hc ⟨h1, h2⟩
          rw [ite_eq_right (by omega), ite_eq_right h2]
        · rw [dite_eq_right h1]
      · intro T h; cases h
      · intro T h; cases h


/-! ### Size bounds -/

theorem natFrames_length_le (c : ℕ) : ∀ l : List ℕ, (∀ e ∈ l, e ≤ c) →
    (natFrames l).length ≤ l.length * (2 * c + 1) := by
  intro l
  induction l with
  | nil => intro _; simp [natFrames]
  | cons e l ih =>
    intro h
    rw [natFrames_cons, List.length_append, length_delimit, List.length_cons]
    have h1 := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    have h2 : (encodeNat e).length ≤ c := (length_encodeNat_le e).trans (h e (by simp))
    nlinarith

/-- **The size parameter of the emitter** for inputs of length `N`.

Source: derived here. -/
def sizeZ (N : ℕ) : ℕ := 30 * (N + 1) ^ 2

/-- **The output-length bound** for inputs of length `N`, from the checked word-length bound.

Source: derived here. -/
def sizeW (N : ℕ) : ℕ := 200000 * (N + 1) ^ 2

/-- **A step bound of the threshold field**, uniform in `q ≤ m ≤ N`.

Source: derived here. -/
def thresholdBoundU (N tl : ℕ) : ℕ :=
  2 * N + 2 + (2 * N + 2 + ((N + 1) * 4 + (12 * (2 * N + 2) + 1 +
    (2 * (2 * N + 2) + 1 + ((12 * N + 1) * (2 * (12 * N) + 4) + (tl + 1 + (N + 1)))))))

theorem thresholdBound_le {q m N tl : ℕ} (hqm : q ≤ m) (hm : m ≤ N) :
    thresholdBound q m tl ≤ thresholdBoundU N tl := by
  unfold thresholdBound thresholdBoundU
  have h1 : (12 * m + 1) * (2 * (12 * m) + 4) ≤ (12 * N + 1) * (2 * (12 * N) + 4) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (q + 1) * 4 ≤ (N + 1) * 4 := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **The emitter's step bound** for inputs of length `N`.

Source: derived here. -/
def emitTime (N : ℕ) : ℕ :=
  labelsABound N N (sizeZ N) + labelsBBound N (sizeZ N) (sizeW N) (sizeW N) + (sizeZ N + 1) +
    treeBound (sizeW N) (sizeW N) (3 * N) N (sizeZ N) +
    treeBound (sizeW N) (sizeW N) (3 * N) N (sizeZ N) + 1 + thresholdBoundU N (sizeZ N)

theorem emitBound_le {q m Z lw tw₀ tw₁ lb N : ℕ} (hqm : q ≤ m) (hm : m ≤ N) (hZ : Z ≤ sizeZ N)
    (hlw : lw ≤ sizeW N) (htw₀ : tw₀ ≤ sizeW N) (htw₁ : tw₁ ≤ sizeW N) (hlb : lb ≤ sizeW N) :
    emitBound q m Z lw tw₀ tw₁ lb ≤ emitTime N := by
  unfold emitBound emitTime
  have hA : labelsABound q m Z ≤ labelsABound N N (sizeZ N) := by
    unfold labelsABound; gcongr <;> omega
  have hB : labelsBBound m Z lb lw ≤ labelsBBound N (sizeZ N) (sizeW N) (sizeW N) := by
    unfold labelsBBound blockLabelBound entryBound; gcongr
  have hT₀ : treeBound lw tw₀ (3 * q) m Z ≤ treeBound (sizeW N) (sizeW N) (3 * N) N (sizeZ N) := by
    unfold treeBound; gcongr <;> omega
  have hT₁ : treeBound lw tw₁ (3 * q) m Z ≤ treeBound (sizeW N) (sizeW N) (3 * N) N (sizeZ N) := by
    unfold treeBound; gcongr <;> omega
  have hTh : thresholdBound q m Z ≤ thresholdBoundU N (sizeZ N) :=
    (thresholdBound_le hqm hm).trans (by unfold thresholdBoundU; omega)
  omega


/-! ### The whole machine -/

/-- **The marker machine.** Run the reader on the stacks `some k`. On its failure exit write the
fixed rejecting word on the answer stack `none`; on `true` the fixed accepting word; on `false`
run the emitter on the stacks `some k` and move its reversed output to `none`.

Source: derived here. -/
noncomputable def markerProg : Program (Option K) Unit :=
  bind (catchFail (embedCode some (Option.some_injective K) readInput)) fun r =>
    match r with
    | none => pushWord none markerNo
    | some true => pushWord none markerYes
    | some false => bind (embedCode some (Option.some_injective K) emitPos) fun _ =>
        move (some kAO) none

/-- **The step bound of the marker machine** on inputs of length `N`.

Source: derived here. -/
def markerTime (N : ℕ) : ℕ := inputBound N + (emitTime N + (sizeW N + 2))

theorem pushWord_runs_answer (w : List Bool) (T : Store (Option K)) (hT : T none = [])
    (C : ℕ) (hC : 1 ≤ C) : (pushWord (none : Option K) w).Runs C T (fun _ S => S none = w) := by
  have h := pushWord_run (none : Option K) w T
  refine (h.mono hC).weaken le_rfl ?_
  intro a S hS
  cases a with
  | none => cases hS
  | some u =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hS
    rw [hS.2]
    simp [hT]

/-- **The marker machine computes the marker reduction within its step bound.**

Source: derived here. -/
theorem markerProg_runs (x : List Bool) :
    markerProg.Runs (markerTime x.length) (update (fun _ => []) (some kX) x)
      (fun _ S => S none = markerReduce x) := by
  set S' : Store (Option K) := update (fun _ => []) (some kX) x with hS'
  have hS : ∀ k, S' (some k) = inputInit x k := by
    intro k
    by_cases hk : k = kX
    · subst hk; simp [S', inputInit]
    · simp [S', inputInit, hk]
  have hnone : S' none = [] := by simp [S']
  have hR := readInput_run' x
  have hE := embedCode_runs some (Option.some_injective K) readInput hR S' hS
  have hC := catchFail_runs _ hE
  have hans := readInput_answer x _ rfl
  refine (bind_runs_rel (C := emitTime x.length + (sizeW x.length + 2)) hC ?_ ?_).weaken
    (by unfold markerTime; omega) (fun _ _ h => h)
  · intro r T' hP
    obtain ⟨o, hro, T, hT, hag, hfr⟩ := hP
    obtain rfl := Option.some.inj hro
    have hT'none : T' none = [] := by rw [hfr none (fun k => by simp), hnone]
    rcases r with _ | ⟨_ | _⟩
    · have hout : readOut x = none := by simpa using hT.symm
      have := hans.1 hout
      rw [this]
      exact pushWord_runs_answer markerNo T' hT'none _ (by omega)
    · -- the exit `false`: the positive output
      obtain ⟨q, rows, hdec, hrc, hqm, hq0, hTeq, hmr⟩ := hans.2.2 T (by simpa using hT.symm)
      have hw := (markerRowCheck_iff (q, rows)).mp hrc
      have hm : rows.length ≤ x.length := decoded_snd_list_length_le hdec
      have hrows : ∀ r ∈ rows, r.length = 3 ∧ ∀ e ∈ r, e ≤ 3 * q := fun r hr =>
        ⟨(hw r hr).1, fun e he => le_of_lt ((hw r hr).2.2 e he)⟩
      set N := x.length with hN
      have hu : 1 ≤ N + 1 := by omega
      have hZnum : 2 + 7 * (3 * q) + 23 * rows.length ≤ sizeZ N := by
        unfold sizeZ; nlinarith
      have hZnum' : rows.length + 1 + 4 * (3 * q) + 4 ≤ sizeZ N := by
        unfold sizeZ; nlinarith
      have hflat : rows.flatten.length = 3 * rows.length := by
        have : ∀ rs : List (List ℕ), (∀ r ∈ rs, r.length = 3) → rs.flatten.length = 3 * rs.length
            := by
          intro rs
          induction rs with
          | nil => intro _; rfl
          | cons r rs ih =>
            intro h
            simp only [List.flatten_cons, List.length_append, List.length_cons]
            rw [(h r (by simp)), ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))]
            ring
        exact this rows (fun r hr => (hw r hr).1)
      have hTZ : (natFrames rows.flatten).length ≤ sizeZ N := by
        have h1 := natFrames_length_le (3 * q) rows.flatten (fun e he => by
          obtain ⟨r, hr, her⟩ := List.mem_flatten.mp he
          exact (hrows r hr).2 e her)
        rw [hflat] at h1
        refine h1.trans ?_
        have : rows.length * (2 * (3 * q) + 1) ≤ N * (6 * N + 1) :=
          Nat.mul_le_mul hm (by omega)
        unfold sizeZ
        nlinarith
      have hE2 := emitPos_run q (sizeZ N) rows hrows hqm (by unfold sizeZ; nlinarith) hTZ
        ((length_encodeNat_le _).trans hZnum) ((length_encodeNat_le _).trans hZnum')
      have hag' : ∀ k, T' (some k) = inputStore q rows k := fun k => by rw [hag k, hTeq]
      have hE3 := embedCode_runs some (Option.some_injective K) emitPos hE2 T' hag'
      -- the word-length bound of the checked generator
      have hout_len : (outWord (3 * q) rows q).length ≤ sizeW N := by
        have h1 := markerInput_word_length (ExactCoverBy3Sets.tripleAt (q, rows) hw) hqm
        rw [markerInput_bitEncode (q, rows) hw] at h1
        simp only at h1
        refine h1.trans ?_
        unfold sizeW
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      set L := labelSeq (3 * q) rows with hL
      have htw₀ : (treeWord L (edgeSeq false (3 * q) rows.length)).length ≤
          (outWord (3 * q) rows q).length := by
        simp only [outWord, List.length_append, length_delimit, ← hL]; omega
      have htw₁ : (treeWord L (edgeSeq true (3 * q) rows.length)).length ≤
          (outWord (3 * q) rows q).length := by
        simp only [outWord, List.length_append, length_delimit, ← hL]; omega
      have hlw : (natFrames L).length ≤ (treeWord L (edgeSeq false (3 * q) rows.length)).length :=
          by
        simp only [treeWord, List.length_append, length_delimit]; omega
      have hlb : (natFrames (blockLabels rows.length 0 rows)).length ≤ (natFrames L).length := by
        rw [hL, labelSeq, natFrames_append, natFrames_append]
        simp only [List.length_append]; omega
      have hEB := emitBound_le (N := N) hqm hm (le_refl _) (hlw.trans (htw₀.trans hout_len))
        (htw₀.trans hout_len) (htw₁.trans hout_len)
        (hlb.trans (hlw.trans (htw₀.trans hout_len)))
      have hstep : (Partial.bind (embedCode some (Option.some_injective K) emitPos)
          fun _ => move (some kAO) none).Runs
          (emitBound q rows.length (sizeZ N) (natFrames L).length
            (treeWord L (edgeSeq false (3 * q) rows.length)).length
            (treeWord L (edgeSeq true (3 * q) rows.length)).length
            (natFrames (blockLabels rows.length 0 rows)).length + (sizeW N + 1)) T'
          (fun _ S => S none = markerReduce x) := by
        refine bind_runs_rel hE3 ?_ ?_
        · intro u T'' hP
          obtain ⟨Tf, hTf, hag2, hfr2⟩ := hP
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hTf
          have hTf' := hTf.2
          have hmv := move_run (some kAO) (none : Option K) (by simp) T''
          have hAO : T'' (some kAO) = (outWord (3 * q) rows q).reverse := by
            rw [hag2, hTf']; simp
          have hnn : T'' none = [] := by rw [hfr2 none (fun k => by simp), hT'none]
          refine (hmv.mono (show (T'' (some kAO)).length + 1 ≤ sizeW N + 1 by
            rw [hAO, List.length_reverse]; omega)).weaken le_rfl ?_
          intro a S hS
          cases a with
          | none => cases hS
          | some v =>
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hS
            rw [hS.2, hmr]
            simp [setTwo, hAO, hnn]
        · intro T'' hP
          obtain ⟨Tf, hTf, _⟩ := hP
          cases hTf
      exact hstep.weaken (by omega) (fun _ _ h => h)
    · -- the exit `true`: the fixed accepting word
      have := hans.2.1 T (by simpa using hT.symm)
      rw [this]
      exact pushWord_runs_answer markerYes T' hT'none _ (by omega)
  · intro T hP
    obtain ⟨o, ho, _⟩ := hP
    cases ho


/-- **The step bound of the marker machine is polynomial.**

Source: derived here. -/
theorem markerTime_le (N : ℕ) : markerTime N ≤ 100000000 * (N + 1) ^ 5 := by
  unfold markerTime inputBound emitTime labelsABound labelsBBound blockLabelBound entryBound
    treeBound thresholdBoundU sizeZ sizeW
  ring_nf
  omega

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker.Emit

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker

open Emit Cslib.Complexity.PolynomialEncoding Polynomial

/-- **The marker reduction is polynomial-time.** The exact map `markerReduce` from exact-cover
words to RF words is computed by an actual bounded finite-control stack machine: the reader
checks the input with the row count as the physical bound on `q`, and the emitter writes the
labels, the two edge lists and the threshold of the positive output, or one of the two fixed
words.

Source: derived here. -/
theorem isPolyTime_markerReduce : MetaMathlibExt.ComplexityTheory.IsPolyTime markerReduce := by
  classical
  refine StackProgram.isPolyTime_of_runs markerProg (Finset.univ : Finset (Option K)).toList
    (Finset.nodup_toList _) (fun k => Finset.mem_toList.mpr (Finset.mem_univ k)) (some kX) none
    (C 100000000 * (X + 1) ^ 5) markerReduce ?_
  intro x
  refine (markerProg_runs x).weaken ?_ (fun _ _ h => h)
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
  exact markerTime_le x.length

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker
