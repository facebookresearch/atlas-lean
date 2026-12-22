/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.CounterMachines
public import CSLibExt.Computability.Decidability.TM0Halting

/-!
# Binary single-tape simulation by counter machines

`Cslib.ThreeCounterSimulationWanted.atBoundary` specifies the register contents at a simulation
boundary. `Cslib.ThreeCounterSimulationWanted.represents` relates these boundaries to binary tapes.
`Cslib.ThreeCounterSimulationWanted.binarySimulation` specifies transition and halting preservation.

## Main results

- `Cslib.ThreeCounterSimulationWanted.threeCounterSimulation_wanted`: binary tape simulation
  by three counters with explicit successors and by four registers with ordinary fall-through.

## References

- M. L. Minsky, "Recursive unsolvability of Post's problem of 'Tag' and other topics
  in theory of Turing machines", Annals of Mathematics 74(3), 437–455 (1961),
  https://doi.org/10.2307/1970290.
- M. L. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall (1967),
  Chapters 11 and 14.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.ThreeCounterSimulationWanted

open Decidability Turing MetaMathlibExt.TM2Recursive

/-- **Counter state at a simulation boundary.** `atBoundary pc q b L R s` holds when the counter
state `s` has program counter `pc q b`, register 0 holds `L`, register 1 holds `R`, and every
register from 2 on holds 0. -/
def atBoundary {Q : Type*} (pc : Q → Bool → ℕ) (q : Q) (b : Bool) (L R : ℕ)
    (s : CounterState) : Prop :=
  s.pc = pc q b ∧ s.regs 0 = L ∧ s.regs 1 = R ∧ ∀ r, 2 ≤ r → s.regs r = 0

/-- **Counter state representing a single-tape configuration.** `represents pc c s` holds when
there are bit lists `l` and `r` whose blank-padded tapes are the left and right halves of the tape
of `c`, and `atBoundary pc q b (bitsVal l) (bitsVal r) s` holds for the state `q` and the scanned
bit `b` of `c`; `bitsVal` reads a bit list least significant bit first. -/
def represents {Q : Type*} (pc : Q → Bool → ℕ) (c : TM0.Cfg Bool Q)
    (s : CounterState) : Prop :=
  ∃ l r : List Bool, c.Tape.left = ListBlank.mk l ∧ c.Tape.right = ListBlank.mk r ∧
    atBoundary pc c.q c.Tape.head (bitsVal l) (bitsVal r) s

/-- **Binary simulation of a single-tape machine by a counter machine.** For a single-tape machine
`M` over bits, a counter step function `step`, a halting predicate `halted` and a map `pc` from
states and scanned bits to program counters, `binarySimulation M step halted pc` holds when:
1. `pc` is injective on pairs `(q, b)`;
2. a counter state at the boundary for `(q, b)` (`atBoundary`) is halted exactly when `M q b` has
   no action;
3. whenever `M` steps from `c` to `c'` and `s` represents `c` (`represents`), some positive number
   `t` of counter steps takes `s` to a state representing `c'`, and none of `step^[i] s` for
   `i < t` is halted;
4. whenever `s` represents `c`, the run of `M` from `c` halts exactly when some iterate of `step`
   from `s` is halted;
5. `M` halts on an input `l` exactly when some counter state at the boundary for the default
   state, the first bit of `l` (false if `l` is empty), left value 0 and right value
   `bitsVal l.tail` has a halted iterate;
6. if `M q b` writes `b'` and goes to `q₁`, and `M q₁ b'` moves in direction `d` and goes to `q'`,
   then from every state at the boundary for `(q, b)` with values `L` and `R`, some positive
   number of steps reaches the boundary for `q'` with, for a left move, the scanned bit
   `L % 2 = 1`, the values `L / 2` and `2 R + b'`, and, for a right move, the scanned bit
   `R % 2 = 1`, the values `2 L + b'` and `R / 2`, where `b'` counts as 1 when true and 0
   otherwise. -/
def binarySimulation {Q : Type*} [Inhabited Q] (M : TM0.Machine Bool Q)
    (step : CounterState → CounterState) (halted : CounterState → Prop)
    (pc : Q → Bool → ℕ) : Prop :=
  Function.Injective (Function.uncurry pc) ∧
  (∀ q b L R s, atBoundary pc q b L R s → (halted s ↔ M q b = none)) ∧
  (∀ c c' s, TM0.step M c = some c' → represents pc c s →
    ∃ t : ℕ, 0 < t ∧ represents pc c' (step^[t] s) ∧
      ∀ i < t, ¬halted (step^[i] s)) ∧
  (∀ c s, represents pc c s →
    ((StateTransition.eval (TM0.step M) c).Dom ↔ ∃ t : ℕ, halted (step^[t] s))) ∧
  (∀ l : List Bool, TM0HaltsOn M l ↔
    ∃ (s : CounterState) (t : ℕ),
      atBoundary pc default l.headI 0 (bitsVal l.tail) s ∧ halted (step^[t] s)) ∧
  (∀ (q q₁ q' : Q) (b b' : Bool) (L R : ℕ) (d : Dir) (s : CounterState),
    M q b = some (q₁, .write b') → M q₁ b' = some (q', .move d) →
    atBoundary pc q b L R s →
    ∃ t : ℕ, 0 < t ∧
      match d with
      | .left => atBoundary pc q' (decide (L % 2 = 1)) (L / 2)
          (2 * R + cond b' 1 0) (step^[t] s)
      | .right => atBoundary pc q' (decide (R % 2 = 1))
          (2 * L + cond b' 1 0) (R / 2) (step^[t] s))

private noncomputable def control (Q : Type*) [Fintype Q] [Inhabited Q] (M : TM0.Machine Bool Q)
    (q : Q) (b : Bool) : ℕ :=
  let i := (Fintype.equivFin (Q × Bool)) (q, b)
  match M q b with
  | none => 19 * Fintype.card (Q × Bool) + i.val
  | some _ => 19 * i.val

private def moveBlock (v w : ℕ) (b : Bool) (tf tt o : ℕ) : List (CounterInstr × ℕ) :=
  [(.jz w (o + 4), o + 1), (.dec w, o + 2),
       (.inc 2, o + 3), (.inc 2, o),
       (.jz 2 (o + 7), o + 5), (.dec 2, o + 6), (.inc w, o + 4),
       ((if b then .inc w else .jz 2 (o + 8)), o + 8),
       (.jz v (o + 13), o + 9), (.dec v, o + 10),
       (.jz v (o + 16), o + 11), (.dec v, o + 12), (.inc 2, o + 8),
       (.jz 2 (tf), o + 14), (.dec 2, o + 15), (.inc v, o + 13),
       (.jz 2 (tt), o + 17), (.dec 2, o + 18), (.inc v, o + 16)]

private def block {Q : Type*} [Inhabited Q] (M : TM0.Machine Bool Q) (pc : Q → Bool → ℕ)
    (qb : Q × Bool) (o : ℕ) : List (CounterInstr × ℕ) :=
  match M qb.1 qb.2 with
  | none => List.replicate 19 (.jz 2 (pc qb.1 qb.2), pc qb.1 qb.2)
  | some (q', .write b') =>
      List.replicate 19 (.jz 2 (pc q' b'), pc q' b')
  | some (q', .move d) =>
      let v := match d with | .left => 0 | .right => 1
      let w := match d with | .left => 1 | .right => 0
      moveBlock v w qb.2 (pc q' false) (pc q' true) o

private noncomputable def threeProgram (Q : Type*) [Fintype Q] [Inhabited Q]
    (M : TM0.Machine Bool Q) : List (CounterInstr × ℕ) :=
  (List.ofFn fun i : Fin (Fintype.card (Q × Bool)) ↦
    block M (control Q M) ((Fintype.equivFin (Q × Bool)).symm i) (19 * i.val)).flatten

private def threeStep (p : List (CounterInstr × ℕ)) (s : CounterState) : CounterState :=
  match p[s.pc]? with
  | none => s
  | some (instr, next) =>
      { regs := (counterStep [instr] { s with pc := 0 }).regs,
        pc := match instr with
          | .jz r target => if s.regs r = 0 then target else next
          | _ => next }

private def fourProgram (p : List (CounterInstr × ℕ)) : List CounterInstr :=
  (p.map fun (instr, next) ↦
    [match instr with
      | .inc r => .inc r
      | .dec r => .dec r
      | .jz r target => .jz r (2 * target),
     .jz 3 (2 * next)]).flatten

private theorem block_registers {Q : Type*} [Inhabited Q] (M : TM0.Machine Bool Q)
    (pc : Q → Bool → ℕ) (qb : Q × Bool) (o : ℕ) :
    ∀ instr ∈ block M pc qb o, match instr.1 with
      | .inc r | .dec r | .jz r _ => r < 3 := by
  unfold block
  split
  · simp
  · simp
  · rename_i q' d h
    cases d <;> cases qb.2 <;> simp [moveBlock]

private theorem threeProgram_registers (Q : Type*) [Fintype Q] [Inhabited Q]
    (M : TM0.Machine Bool Q) :
    ∀ instr ∈ threeProgram Q M, match instr.1 with
      | .inc r | .dec r | .jz r _ => r < 3 := by
  intro instr hin
  simp only [threeProgram, List.mem_flatten, List.mem_ofFn] at hin
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hin
  exact block_registers M (control Q M) _ _ instr hi

private theorem fourProgram_registers (p : List (CounterInstr × ℕ))
    (hp : ∀ instr ∈ p, match instr.1 with
      | .inc r | .dec r | .jz r _ => r < 3) :
    ∀ instr ∈ fourProgram p, match instr with
      | .inc r | .dec r => r < 3
      | .jz r _ => r < 4 := by
  intro instr hin
  simp only [fourProgram, List.mem_flatten, List.mem_map] at hin
  obtain ⟨_, ⟨⟨ins, next⟩, hmem, rfl⟩, hi⟩ := hin
  have h := hp (ins, next) hmem
  cases ins <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;>
    rcases hi with rfl | rfl <;> simp_all; omega

private theorem threeStep_spec (p : List (CounterInstr × ℕ)) :
    ∀ s, match p[s.pc]? with
      | none => threeStep p s = s
      | some (instr, next) =>
          (threeStep p s).regs = (counterStep [instr] { s with pc := 0 }).regs ∧
          (threeStep p s).pc = match instr with
            | .jz r target => if s.regs r = 0 then target else next
            | _ => next := by
  intro s
  cases h : p[s.pc]? with
  | none => simp [threeStep, h]
  | some a => rcases a with ⟨instr, next⟩; simp [threeStep, h]

private theorem block_length {Q : Type*} [Inhabited Q] (M : TM0.Machine Bool Q)
    (pc : Q → Bool → ℕ) (qb : Q × Bool) (o : ℕ) : (block M pc qb o).length = 19 := by
  unfold block
  split
  · simp
  · simp
  · simp [moveBlock]

private theorem threeProgram_length (Q : Type*) [Fintype Q] [Inhabited Q]
    (M : TM0.Machine Bool Q) : (threeProgram Q M).length = 19 * Fintype.card (Q × Bool) := by
  simp only [threeProgram, List.length_flatten, List.map_ofFn, Function.comp_def, block_length]
  simp [Nat.mul_comm]

private theorem fourProgram_length (p : List (CounterInstr × ℕ)) :
    (fourProgram p).length = 2 * p.length := by
  induction p with
  | nil => simp [fourProgram]
  | cons a p ih =>
      rcases a with ⟨instr, next⟩
      simp only [fourProgram, List.map_cons, List.flatten_cons, List.length_append,
        List.length_cons, List.length_nil] at ih ⊢
      omega

private theorem control_injective (Q : Type*) [Fintype Q] [Inhabited Q]
    (M : TM0.Machine Bool Q) : Function.Injective (Function.uncurry (control Q M)) := by
  rintro ⟨q, b⟩ ⟨q', b'⟩ h
  have hi := ((Fintype.equivFin (Q × Bool)) (q, b)).isLt
  have hi' := ((Fintype.equivFin (Q × Bool)) (q', b')).isLt
  apply (Fintype.equivFin (Q × Bool)).injective
  apply Fin.ext
  cases hq : M q b <;> cases hq' : M q' b' <;>
    simp only [Function.uncurry, control, hq, hq'] at h <;> omega

private theorem boundary_halted (Q : Type*) [Fintype Q] [Inhabited Q]
    (M : TM0.Machine Bool Q) (q : Q) (b : Bool) (L R : ℕ) (s : CounterState)
    (hs : atBoundary (control Q M) q b L R s) :
    (threeProgram Q M).length ≤ s.pc ↔ M q b = none := by
  rw [hs.1, threeProgram_length]
  have hi := ((Fintype.equivFin (Q × Bool)) (q, b)).isLt
  cases h : M q b with
  | none => simp [control, h]
  | some a => simp only [control, h, Option.some_ne_none, iff_false, not_le]; omega

private theorem fourProgram_get_even (p : List (CounterInstr × ℕ)) (n : ℕ) :
    (fourProgram p)[2 * n]? = p[n]?.map (fun a ↦ match a.1 with
      | .inc r => .inc r
      | .dec r => .dec r
      | .jz r target => .jz r (2 * target)) := by
  induction p generalizing n with
  | nil => simp [fourProgram]
  | cons a p ih =>
      rcases a with ⟨instr, next⟩
      cases n with
      | zero => simp [fourProgram]
      | succ n => simpa [fourProgram, Nat.mul_succ, Nat.add_assoc] using ih n

private theorem fourProgram_get_odd (p : List (CounterInstr × ℕ)) (n : ℕ) :
    (fourProgram p)[2 * n + 1]? = p[n]?.map (fun a ↦ .jz 3 (2 * a.2)) := by
  induction p generalizing n with
  | nil => simp [fourProgram]
  | cons a p ih =>
      rcases a with ⟨instr, next⟩
      cases n with
      | zero => simp [fourProgram]
      | succ n => simpa [fourProgram, Nat.mul_succ, Nat.add_assoc] using ih n

private theorem flattened_get {α : Type*} (chunks : List (List α)) (B : ℕ)
    (h : ∀ l ∈ chunks, l.length = B) (n i : ℕ) (hi : i < B) :
    chunks.flatten[B * n + i]? = chunks[n]?.bind (fun l ↦ l[i]?) := by
  induction chunks generalizing n with
  | nil => simp
  | cons l chunks ih =>
      have hl : l.length = B := h l (by simp)
      have ht : ∀ k ∈ chunks, k.length = B := fun k hk ↦ h k (by simp [hk])
      cases n with
      | zero =>
          simp only [Nat.mul_zero, Nat.zero_add, List.flatten_cons,
            List.getElem?_cons_zero, Option.bind_some]
          exact List.getElem?_append_left (by omega)
      | succ n =>
          simp only [List.flatten_cons, List.getElem?_cons_succ]
          rw [List.getElem?_append_right (by rw [hl, Nat.mul_succ]; omega)]
          have hidx : B * (n + 1) + i - l.length = B * n + i := by
            rw [hl, Nat.mul_succ]; omega
          rw [hidx]
          exact ih ht n

private theorem threeProgram_get (Q : Type*) [Fintype Q] [Inhabited Q]
    (M : TM0.Machine Bool Q) (j : Fin (Fintype.card (Q × Bool))) (i : Fin 19) :
    (threeProgram Q M)[19 * j.val + i.val]? =
      (block M (control Q M) ((Fintype.equivFin (Q × Bool)).symm j) (19 * j.val))[i.val]? := by
  have h := flattened_get
    (List.ofFn fun k : Fin (Fintype.card (Q × Bool)) ↦
      block M (control Q M) ((Fintype.equivFin (Q × Bool)).symm k) (19 * k.val))
    19 (by simp only [List.mem_ofFn]; rintro _ ⟨k, rfl⟩; exact block_length _ _ _ _)
    j.val i.val i.isLt
  have hj : j.val < Fintype.card Q * 2 := by simpa using j.isLt
  simpa [threeProgram, List.getElem?_ofFn, hj] using h

private theorem threeStep_write (Q : Type*) [Fintype Q] [Inhabited Q]
    (M : TM0.Machine Bool Q) (q q' : Q) (b b' : Bool) (L R : ℕ) (s : CounterState)
    (hM : M q b = some (q', .write b')) (hs : atBoundary (control Q M) q b L R s) :
    threeStep (threeProgram Q M) s = { s with pc := control Q M q' b' } := by
  have hi := threeProgram_get Q M ((Fintype.equivFin (Q × Bool)) (q, b)) ⟨0, by decide⟩
  have hpc : s.pc = 19 * ((Fintype.equivFin (Q × Bool)) (q, b)).val := by
    simpa [control, hM] using hs.1
  have hlookup : (threeProgram Q M)[s.pc]? =
      some (.jz 2 (control Q M q' b'), control Q M q' b') := by
    simpa [hpc, block, hM] using hi
  have hz := hs.2.2.2 2 (by decide)
  simp [threeStep, hlookup, counterStep, hz]

private theorem write_simulated (Q : Type*) [Fintype Q] [Inhabited Q]
    (M : TM0.Machine Bool Q) (c c' : TM0.Cfg Bool Q) (s : CounterState) (q' : Q) (b' : Bool)
    (hM : M c.q c.Tape.head = some (q', .write b')) (hc : TM0.step M c = some c')
    (hs : represents (control Q M) c s) :
    ∃ t : ℕ, 0 < t ∧ represents (control Q M) c'
      ((threeStep (threeProgram Q M))^[t] s) ∧
      ∀ i < t, ¬((threeProgram Q M).length ≤
        ((threeStep (threeProgram Q M))^[i] s).pc) := by
  obtain ⟨l, r, hl, hr, hb⟩ := hs
  have hc' : c' = ⟨q', c.Tape.write b'⟩ := by
    simpa [TM0.step, hM] using hc.symm
  subst c'
  refine ⟨1, by decide, ?_, ?_⟩
  · simp only [Function.iterate_one, threeStep_write Q M _ _ _ _ _ _ _ hM hb]
    refine ⟨l, r, ?_, ?_, ?_⟩
    · exact hl
    · exact hr
    · exact ⟨rfl, hb.2⟩
  · intro i hi
    have hi0 : i = 0 := by omega
    subst i
    simp only [Function.iterate_zero, id_eq]
    rw [boundary_halted Q M _ _ _ _ _ hb]
    simp [hM]

private def liftState (s : CounterState) : CounterState := { s with pc := 2 * s.pc }

private theorem fourStep_simulates (p : List (CounterInstr × ℕ))
    (hp : ∀ instr ∈ p, match instr.1 with
      | .inc r | .dec r | .jz r _ => r < 3)
    (s : CounterState) (hpc : s.pc < p.length) (hz : s.regs 3 = 0) :
    ∃ t : ℕ, 0 < t ∧
      (counterStep (fourProgram p))^[t] (liftState s) = liftState (threeStep p s) ∧
      ∀ i < t, ¬((fourProgram p).length ≤
        ((counterStep (fourProgram p))^[i] (liftState s)).pc) := by
  cases h : p[s.pc]? with
  | none => simp only [List.getElem?_eq_none_iff] at h; omega
  | some a =>
      rcases a with ⟨instr, next⟩
      have heven := fourProgram_get_even p s.pc
      have hodd := fourProgram_get_odd p s.pc
      rw [h] at heven hodd
      simp only [Option.map_some] at heven hodd
      have hr := hp (instr, next) (List.mem_of_getElem? h)
      cases instr with
      | inc r =>
          have hne : (3 : ℕ) ≠ r := by simp only at hr; omega
          refine ⟨2, by decide, ?_, ?_⟩
          · simp [Function.iterate_succ_apply, counterStep, liftState, threeStep,
              heven, hodd, h, hz, hne]
          · intro i hi
            have hi' : i = 0 ∨ i = 1 := by omega
            rcases hi' with rfl | rfl <;>
              simp [liftState, counterStep, heven, fourProgram_length] <;> omega
      | dec r =>
          have hne : (3 : ℕ) ≠ r := by simp only at hr; omega
          refine ⟨2, by decide, ?_, ?_⟩
          · simp [Function.iterate_succ_apply, counterStep, liftState, threeStep,
              heven, hodd, h, hz, hne]
          · intro i hi
            have hi' : i = 0 ∨ i = 1 := by omega
            rcases hi' with rfl | rfl <;>
              simp [liftState, counterStep, heven, fourProgram_length] <;> omega
      | jz r target =>
          by_cases hr0 : s.regs r = 0
          · refine ⟨1, by decide, ?_, ?_⟩
            · simp [counterStep, liftState, threeStep, heven, h, hr0]
            · intro i hi
              have hi0 : i = 0 := by omega
              subst i
              simp [liftState, fourProgram_length]
              omega
          · refine ⟨2, by decide, ?_, ?_⟩
            · simp [Function.iterate_succ_apply, counterStep, liftState, threeStep,
                heven, hodd, h, hz, hr0]
            · intro i hi
              have hi' : i = 0 ∨ i = 1 := by omega
              rcases hi' with rfl | rfl <;>
                simp [liftState, counterStep, heven, hr0, fourProgram_length] <;> omega

private theorem halting_of_steps {Q : Type*} [Inhabited Q] (M : TM0.Machine Bool Q)
    (step : CounterState → CounterState) (halted : CounterState → Prop) (pc : Q → Bool → ℕ)
    (hb : ∀ q b L R s, atBoundary pc q b L R s → (halted s ↔ M q b = none))
    (ht : ∀ c c' s, TM0.step M c = some c' → represents pc c s →
      ∃ t : ℕ, 0 < t ∧ represents pc c' (step^[t] s) ∧
        ∀ i < t, ¬halted (step^[i] s)) :
    ∀ c s, represents pc c s →
      ((StateTransition.eval (TM0.step M) c).Dom ↔ ∃ t : ℕ, halted (step^[t] s)) := by
  have forward : ∀ n (c d : TM0.Cfg Bool Q) (s : CounterState),
      (flip bind (TM0.step M))^[n] (some c) = some d →
      TM0.step M d = none → represents pc c s → ∃ t : ℕ, halted (step^[t] s) := by
    intro n
    induction n with
    | zero =>
        intro c d s h hd hs
        have hcd : c = d := Option.some.inj h
        subst d
        obtain ⟨l, r, _, _, hs⟩ := hs
        refine ⟨0, (hb _ _ _ _ _ hs).mpr ?_⟩
        simpa [TM0.step] using hd
    | succ n ih =>
        intro c d s h hd hs
        rw [Function.iterate_succ_apply] at h
        change (flip bind (TM0.step M))^[n] (TM0.step M c) = some d at h
        cases hc : TM0.step M c with
        | none =>
            rw [hc, iterate_none_eq] at h
            cases h
        | some c' =>
            rw [hc] at h
            obtain ⟨m, _, hm, _⟩ := ht c c' s hc hs
            obtain ⟨t, hh⟩ := ih c' d (step^[m] s) h hd hm
            refine ⟨t + m, ?_⟩
            simpa only [Function.iterate_add_apply] using hh
  have backward : ∀ t (c : TM0.Cfg Bool Q) (s : CounterState),
      represents pc c s → halted (step^[t] s) → (StateTransition.eval (TM0.step M) c).Dom := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
        intro c s hs hh
        rw [dom_eval_iff_exists_iterate]
        cases hc : TM0.step M c with
        | none => exact ⟨0, c, rfl, hc⟩
        | some c' =>
            obtain ⟨m, hmpos, hm, hearly⟩ := ht c c' s hc hs
            have hmt : m ≤ t := by
              by_contra h
              exact hearly t (by omega) hh
            have hh' : halted (step^[t - m] (step^[m] s)) := by
              rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hmt]
            have heval := ih (t - m) (by omega) c' (step^[m] s) hm hh'
            obtain ⟨n, d, hn, hd⟩ := dom_eval_iff_exists_iterate.mp heval
            refine ⟨n + 1, d, ?_, hd⟩
            rw [Function.iterate_succ_apply]
            change (flip bind (TM0.step M))^[n] (TM0.step M c) = some d
            rw [hc]
            exact hn
  intro c s hs
  constructor
  · intro h
    obtain ⟨n, d, hn, hd⟩ := dom_eval_iff_exists_iterate.mp h
    exact forward n c d s hn hd hs
  · rintro ⟨t, hh⟩
    exact backward t c s hs hh

private theorem initial_represents {Q : Type*} [Inhabited Q] (pc : Q → Bool → ℕ)
    (l : List Bool) (s : CounterState)
    (hs : atBoundary pc default l.headI 0 (bitsVal l.tail) s) :
    represents pc (TM0.init l) s := by
  refine ⟨[], l.tail, rfl, ?_, ?_⟩
  · simp [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', ListBlank.tail_mk]
  · simpa [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', ListBlank.head_mk, bitsVal] using hs

private theorem inputs_of_halting {Q : Type*} [Inhabited Q] (M : TM0.Machine Bool Q)
    (step : CounterState → CounterState) (halted : CounterState → Prop) (pc : Q → Bool → ℕ)
    (he : ∀ c s, represents pc c s →
      ((StateTransition.eval (TM0.step M) c).Dom ↔ ∃ t : ℕ, halted (step^[t] s))) :
    ∀ l : List Bool, TM0HaltsOn M l ↔
      ∃ (s : CounterState) (t : ℕ),
        atBoundary pc default l.headI 0 (bitsVal l.tail) s ∧ halted (step^[t] s) := by
  intro l
  constructor
  · intro h
    change (StateTransition.eval (TM0.step M) (TM0.init l)).Dom at h
    let s : CounterState :=
      ⟨pc default l.headI, fun i ↦ if i = 1 then bitsVal l.tail else 0⟩
    have hs : atBoundary pc default l.headI 0 (bitsVal l.tail) s := by
      refine ⟨rfl, rfl, rfl, ?_⟩
      intro i hi
      change (if i = 1 then bitsVal l.tail else 0) = 0
      have hne : i ≠ 1 := by omega
      simp [hne]
    obtain ⟨t, ht⟩ := (he _ s (initial_represents pc l s hs)).mp h
    exact ⟨s, t, hs, ht⟩
  · rintro ⟨s, t, hs, ht⟩
    change (StateTransition.eval (TM0.step M) (TM0.init l)).Dom
    exact (he _ s (initial_represents pc l s hs)).mpr ⟨t, ht⟩

private theorem threeStep_preserves_jump_register (p : List (CounterInstr × ℕ))
    (hp : ∀ instr ∈ p, match instr.1 with
      | .inc r | .dec r | .jz r _ => r < 3) (s : CounterState) :
    (threeStep p s).regs 3 = s.regs 3 := by
  cases h : p[s.pc]? with
  | none => simp [threeStep, h]
  | some a =>
      rcases a with ⟨instr, next⟩
      have hr := hp (instr, next) (List.mem_of_getElem? h)
      cases instr with
      | inc r =>
          have hne : (3 : ℕ) ≠ r := by simp only at hr; omega
          simp [threeStep, h, counterStep, hne]
      | dec r =>
          have hne : (3 : ℕ) ≠ r := by simp only at hr; omega
          simp [threeStep, h, counterStep, hne]
      | jz r target => simp [threeStep, h, counterStep]

private theorem threeIterate_preserves_jump_register (p : List (CounterInstr × ℕ))
    (hp : ∀ instr ∈ p, match instr.1 with
      | .inc r | .dec r | .jz r _ => r < 3) (s : CounterState) (n : ℕ) :
    ((threeStep p)^[n] s).regs 3 = s.regs 3 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', threeStep_preserves_jump_register p hp, ih]

private theorem lift_trace (p : List (CounterInstr × ℕ))
    (hp : ∀ instr ∈ p, match instr.1 with
      | .inc r | .dec r | .jz r _ => r < 3) (s : CounterState) (hz : s.regs 3 = 0) :
    ∀ n, (∀ i < n, ((threeStep p)^[i] s).pc < p.length) →
      ∃ t : ℕ, n ≤ t ∧
        (counterStep (fourProgram p))^[t] (liftState s) = liftState ((threeStep p)^[n] s) ∧
        ∀ i < t, ¬((fourProgram p).length ≤
          ((counterStep (fourProgram p))^[i] (liftState s)).pc) := by
  intro n
  induction n with
  | zero => exact fun _ ↦ ⟨0, le_refl 0, rfl, fun i hi ↦ False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
      intro hn
      obtain ⟨t, hnt, he, ht⟩ := ih (fun i hi ↦ hn i (by omega))
      have hz' : ((threeStep p)^[n] s).regs 3 = 0 :=
        (threeIterate_preserves_jump_register p hp s n).trans hz
      obtain ⟨u, hu, heu, htu⟩ :=
        fourStep_simulates p hp ((threeStep p)^[n] s) (hn n (by omega)) hz'
      refine ⟨u + t, by omega, ?_, ?_⟩
      · rw [Function.iterate_add_apply, he, heu, Function.iterate_succ_apply']
      · intro i hi
        by_cases hit : i < t
        · exact ht i hit
        · have hie : i = (i - t) + t := by omega
          rw [hie, Function.iterate_add_apply, he]
          exact htu (i - t) (by omega)

private theorem boundary_lift {Q : Type*} (pc : Q → Bool → ℕ) (q : Q) (b : Bool)
    (L R : ℕ) (s : CounterState) (hs : atBoundary pc q b L R s) :
    atBoundary (fun q b ↦ 2 * pc q b) q b L R (liftState s) := by
  refine ⟨?_, hs.2⟩
  change 2 * s.pc = 2 * pc q b
  rw [hs.1]

private theorem represents_lift {Q : Type*} (pc : Q → Bool → ℕ)
    (c : TM0.Cfg Bool Q) (s : CounterState) (hs : represents pc c s) :
    represents (fun q b ↦ 2 * pc q b) c (liftState s) := by
  obtain ⟨l, r, hl, hr, hb⟩ := hs
  exact ⟨l, r, hl, hr, boundary_lift pc _ _ _ _ s hb⟩

private theorem four_transitions {Q : Type*} [Inhabited Q] (M : TM0.Machine Bool Q)
    (p : List (CounterInstr × ℕ)) (pc : Q → Bool → ℕ)
    (hp : ∀ instr ∈ p, match instr.1 with
      | .inc r | .dec r | .jz r _ => r < 3)
    (ht : ∀ c c' s, TM0.step M c = some c' → represents pc c s →
      ∃ t : ℕ, 0 < t ∧ represents pc c' ((threeStep p)^[t] s) ∧
        ∀ i < t, ¬(p.length ≤ ((threeStep p)^[i] s).pc)) :
    ∀ c c' s, TM0.step M c = some c' → represents (fun q b ↦ 2 * pc q b) c s →
      ∃ t : ℕ, 0 < t ∧ represents (fun q b ↦ 2 * pc q b) c'
        ((counterStep (fourProgram p))^[t] s) ∧
        ∀ i < t, ¬((fourProgram p).length ≤ ((counterStep (fourProgram p))^[i] s).pc) := by
  intro c c' s hc hs
  obtain ⟨l, r, hl, hr, hb⟩ := hs
  let s' : CounterState := { s with pc := pc c.q c.Tape.head }
  have hs' : represents pc c s' := ⟨l, r, hl, hr, rfl, hb.2⟩
  have hz : s'.regs 3 = 0 := hb.2.2.2 3 (by decide)
  have he : liftState s' = s := by
    have hpc := hb.1
    cases s
    dsimp [liftState, s'] at hpc ⊢
    congr 1
    exact hpc.symm
  obtain ⟨n, hn, hs'', hne⟩ := ht c c' s' hc hs'
  obtain ⟨t, hnt, het, hte⟩ := lift_trace p hp s' hz n (fun i hi ↦ by
    have h := hne i hi
    omega)
  rw [he] at het hte
  exact ⟨t, by omega, het.symm ▸ represents_lift pc c' _ hs'', hte⟩

private theorem four_boundary_halted (Q : Type*) [Fintype Q] [Inhabited Q]
    (M : TM0.Machine Bool Q) :
    ∀ q b L R s, atBoundary (fun q b ↦ 2 * control Q M q b) q b L R s →
      ((fourProgram (threeProgram Q M)).length ≤ s.pc ↔ M q b = none) := by
  intro q b L R s hs
  have h3 : atBoundary (control Q M) q b L R { s with pc := control Q M q b } :=
    ⟨rfl, hs.2⟩
  have hh := boundary_halted Q M q b L R _ h3
  change (threeProgram Q M).length ≤ control Q M q b ↔ M q b = none at hh
  rw [fourProgram_length, hs.1]
  change 2 * (threeProgram Q M).length ≤ 2 * control Q M q b ↔ M q b = none
  constructor
  · intro h
    apply hh.mp
    omega
  · intro h
    have hh' := hh.mpr h
    omega

private theorem bitsVal_cons (b : Bool) (l : List Bool) :
    bitsVal (b :: l) = 2 * bitsVal l + cond b 1 0 := rfl

private theorem bitsVal_blanks (l : List Bool) (n : ℕ) :
    bitsVal (l ++ List.replicate n false) = bitsVal l := by
  induction l with
  | nil =>
      induction n with
      | zero => rfl
      | succ n ih =>
          simp only [List.nil_append] at ih
          simp only [List.nil_append, List.replicate_succ, bitsVal_cons,
            Bool.cond_false, Nat.add_zero, ih]
          rfl
  | cons b l ih =>
      change 2 * bitsVal (l ++ List.replicate n false) + cond b 1 0 =
        2 * bitsVal l + cond b 1 0
      rw [ih]

private theorem bitsVal_equal {l r : List Bool} (h : ListBlank.mk l = ListBlank.mk r) :
    bitsVal l = bitsVal r := by
  have hr : BlankRel l r := Quotient.exact h
  rcases hr with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact (bitsVal_blanks l n).symm
  · exact bitsVal_blanks r n

private theorem bitsVal_head (l : List Bool) : decide (bitsVal l % 2 = 1) = l.headI := by
  cases l with
  | nil => rfl
  | cons b l => cases b <;> simp [bitsVal_cons, Nat.add_mod]

private theorem bitsVal_tail (l : List Bool) : bitsVal l.tail = bitsVal l / 2 := by
  cases l with
  | nil => rfl
  | cons b l =>
      change bitsVal l = (2 * bitsVal l + cond b 1 0) / 2
      cases b <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

private theorem encoded_head (n : ℕ) : (Computability.encodeNat n).headI = decide (n % 2 = 1) := by
  rw [← bitsVal_head, bitsVal_encodeNat]

private theorem encoded_tail (n : ℕ) : bitsVal (Computability.encodeNat n).tail = n / 2 := by
  rw [bitsVal_tail, bitsVal_encodeNat]

private theorem boundary_of_represents {Q : Type*} (pc : Q → Bool → ℕ)
    (c : TM0.Cfg Bool Q) (s : CounterState) (l r : List Bool)
    (hs : represents pc c s) (hl : c.Tape.left = ListBlank.mk l)
    (hr : c.Tape.right = ListBlank.mk r) :
    atBoundary pc c.q c.Tape.head (bitsVal l) (bitsVal r) s := by
  obtain ⟨l', r', hl', hr', hb⟩ := hs
  have hL := bitsVal_equal (hl'.symm.trans hl)
  have hR := bitsVal_equal (hr'.symm.trans hr)
  simpa only [hL, hR] using hb

private theorem composed_of_steps {Q : Type*} [Inhabited Q] (M : TM0.Machine Bool Q)
    (step : CounterState → CounterState) (halted : CounterState → Prop) (pc : Q → Bool → ℕ)
    (ht : ∀ c c' s, TM0.step M c = some c' → represents pc c s →
      ∃ t : ℕ, 0 < t ∧ represents pc c' (step^[t] s) ∧
        ∀ i < t, ¬halted (step^[i] s)) :
    ∀ (q q₁ q' : Q) (b b' : Bool) (L R : ℕ) (d : Dir) (s : CounterState),
      M q b = some (q₁, .write b') → M q₁ b' = some (q', .move d) →
      atBoundary pc q b L R s →
      ∃ t : ℕ, 0 < t ∧
        match d with
        | .left => atBoundary pc q' (decide (L % 2 = 1)) (L / 2)
            (2 * R + cond b' 1 0) (step^[t] s)
        | .right => atBoundary pc q' (decide (R % 2 = 1))
            (2 * L + cond b' 1 0) (R / 2) (step^[t] s) := by
  intro q q₁ q' b b' L R d s hw hm hs
  let c : TM0.Cfg Bool Q :=
    ⟨q, ⟨b, ListBlank.mk (Computability.encodeNat L), ListBlank.mk (Computability.encodeNat R)⟩⟩
  let c₁ : TM0.Cfg Bool Q := ⟨q₁, c.Tape.write b'⟩
  let c₂ : TM0.Cfg Bool Q := ⟨q', c₁.Tape.move d⟩
  have hc : represents pc c s := by
    refine ⟨Computability.encodeNat L, Computability.encodeNat R, rfl, rfl, ?_⟩
    simpa only [bitsVal_encodeNat] using hs
  have hc₁ : TM0.step M c = some c₁ := by simp [TM0.step, c, c₁, hw]
  have hc₂ : TM0.step M c₁ = some c₂ := by simp [TM0.step, c₁, c₂, Tape.write, hm]
  obtain ⟨m, hmpos, hms, _⟩ := ht c c₁ s hc₁ hc
  obtain ⟨n, hnpos, hns, _⟩ := ht c₁ c₂ (step^[m] s) hc₂ hms
  refine ⟨n + m, by omega, ?_⟩
  rw [Function.iterate_add_apply]
  cases d with
  | left =>
      have hf := boundary_of_represents pc c₂ _
        (Computability.encodeNat L).tail (b' :: Computability.encodeNat R) hns (by rfl) (by rfl)
      simpa [c₂, c₁, c, Tape.move, Tape.write, bitsVal_cons, bitsVal_encodeNat,
        encoded_head, encoded_tail] using hf
  | right =>
      have hf := boundary_of_represents pc c₂ _
        (b' :: Computability.encodeNat L) (Computability.encodeNat R).tail hns (by rfl) (by rfl)
      simpa [c₂, c₁, c, Tape.move, Tape.write, bitsVal_cons, bitsVal_encodeNat,
        encoded_head, encoded_tail] using hf

private def tapeRegs (v w V W K : ℕ) : ℕ → ℕ :=
  fun r ↦ if r = v then V else if r = w then W else if r = 2 then K else 0

private def tapeState (o v w V W K : ℕ) : CounterState := ⟨o, tapeRegs v w V W K⟩

private theorem tapeRegs_v (v w V W K : ℕ) : tapeRegs v w V W K v = V := by
  simp [tapeRegs]

private theorem tapeRegs_w (v w V W K : ℕ) (hvw : v ≠ w) :
    tapeRegs v w V W K w = W := by simp [tapeRegs, Ne.symm hvw]

private theorem tapeRegs_scratch (v w V W K : ℕ) (hv : v < 2) (hw : w < 2) :
    tapeRegs v w V W K 2 = K := by
  have hv2 : (2 : ℕ) ≠ v := by omega
  have hw2 : (2 : ℕ) ≠ w := by omega
  simp [tapeRegs, hv2, hw2]

private theorem tapeRegs_update_v (v w V W K V' : ℕ) :
    Function.update (tapeRegs v w V W K) v V' = tapeRegs v w V' W K := by
  funext r
  by_cases h : r = v <;> simp [tapeRegs, h]

private theorem tapeRegs_update_w (v w V W K W' : ℕ) (hvw : v ≠ w) :
    Function.update (tapeRegs v w V W K) w W' = tapeRegs v w V W' K := by
  funext r
  by_cases h : r = w <;> by_cases h' : r = v <;> simp_all [tapeRegs]

private theorem tapeRegs_update_scratch (v w V W K K' : ℕ) (hv : v < 2) (hw : w < 2) :
    Function.update (tapeRegs v w V W K) 2 K' = tapeRegs v w V W K' := by
  funext r
  have hv2 : v ≠ 2 := by omega
  have hw2 : w ≠ 2 := by omega
  by_cases h : r = 2 <;> by_cases h' : r = v <;> by_cases h'' : r = w <;>
    simp_all [tapeRegs]

private def macroRun (p : List (CounterInstr × ℕ)) (s s' : CounterState) : Prop :=
  ∃ t : ℕ, 0 < t ∧ (threeStep p)^[t] s = s' ∧
    ∀ i < t, ((threeStep p)^[i] s).pc < p.length

private theorem macroRun_one (p : List (CounterInstr × ℕ)) (s s' : CounterState)
    (a : CounterInstr × ℕ) (h : p[s.pc]? = some a) (he : threeStep p s = s') :
    macroRun p s s' := by
  refine ⟨1, by decide, he, ?_⟩
  intro i hi
  have hi0 : i = 0 := by omega
  subst i
  simp only [Function.iterate_zero, id_eq]
  by_contra hn
  have hn' : p[s.pc]? = none := List.getElem?_eq_none_iff.mpr (by omega)
  rw [h] at hn'
  cases hn'

private theorem macroRun_trans (p : List (CounterInstr × ℕ)) (s s' s'' : CounterState)
    (h : macroRun p s s') (h' : macroRun p s' s'') : macroRun p s s'' := by
  obtain ⟨t, ht, he, hne⟩ := h
  obtain ⟨u, hu, he', hne'⟩ := h'
  refine ⟨u + t, by omega, ?_, ?_⟩
  · rw [Function.iterate_add_apply, he, he']
  · intro i hi
    by_cases hit : i < t
    · exact hne i hit
    · have hie : i = (i - t) + t := by omega
      rw [hie, Function.iterate_add_apply, he]
      exact hne' (i - t) (by omega)

private theorem collect_doubles (p : List (CounterInstr × ℕ)) (o v w : ℕ)
    (b : Bool) (tf tt : ℕ) (hv : v < 2) (hw : w < 2) (hvw : v ≠ w)
    (hp : ∀ i < 19, p[o + i]? = (moveBlock v w b tf tt o)[i]?) (V n K : ℕ) :
    macroRun p (tapeState o v w V n K) (tapeState (o + 4) v w V 0 (K + 2 * n)) := by
  have h0 : p[o]? = some (.jz w (o + 4), o + 1) := by
    simpa [moveBlock] using hp 0 (by decide)
  have h1 : p[o + 1]? = some (.dec w, o + 2) := by
    simpa [moveBlock] using hp 1 (by decide)
  have h2 : p[o + 2]? = some (.inc 2, o + 3) := by
    simpa [moveBlock] using hp 2 (by decide)
  have h3 : p[o + 3]? = some (.inc 2, o) := by
    simpa [moveBlock] using hp 3 (by decide)
  have hW : ∀ V W K, tapeRegs v w V W K w = W := fun _ _ _ ↦ tapeRegs_w _ _ _ _ _ hvw
  have hK : ∀ V W K, tapeRegs v w V W K 2 = K := fun _ _ _ ↦ tapeRegs_scratch _ _ _ _ _ hv hw
  have hUW : ∀ V W K W', Function.update (tapeRegs v w V W K) w W' =
      tapeRegs v w V W' K := fun _ _ _ _ ↦ tapeRegs_update_w _ _ _ _ _ _ hvw
  have hUK : ∀ V W K K', Function.update (tapeRegs v w V W K) 2 K' =
      tapeRegs v w V W K' := fun _ _ _ _ ↦ tapeRegs_update_scratch _ _ _ _ _ _ hv hw
  induction n generalizing K with
  | zero =>
      simp only [Nat.mul_zero, Nat.add_zero]
      exact macroRun_one p _ _ _ h0 (by simp [threeStep, tapeState, h0, counterStep, hW])
  | succ n ih =>
      have ha : macroRun p (tapeState o v w V (n + 1) K)
          (tapeState (o + 1) v w V (n + 1) K) :=
        macroRun_one p _ _ _ h0 (by simp [threeStep, tapeState, h0, counterStep, hW])
      have hb : macroRun p (tapeState (o + 1) v w V (n + 1) K)
          (tapeState (o + 2) v w V n K) :=
        macroRun_one p _ _ _ h1 (by simp [threeStep, tapeState, h1, counterStep, hW, hUW])
      have hc : macroRun p (tapeState (o + 2) v w V n K)
          (tapeState (o + 3) v w V n (K + 1)) :=
        macroRun_one p _ _ _ h2 (by simp [threeStep, tapeState, h2, counterStep, hK, hUK])
      have hd : macroRun p (tapeState (o + 3) v w V n (K + 1))
          (tapeState o v w V n (K + 2)) :=
        macroRun_one p _ _ _ h3 (by simp [threeStep, tapeState, h3, counterStep, hK, hUK,
          Nat.add_assoc])
      have he := ih (K + 2)
      have hh := macroRun_trans p _ _ _ ha (macroRun_trans p _ _ _ hb
        (macroRun_trans p _ _ _ hc (macroRun_trans p _ _ _ hd he)))
      simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm 2] using hh

private theorem restore_double (p : List (CounterInstr × ℕ)) (o v w : ℕ)
    (b : Bool) (tf tt : ℕ) (hv : v < 2) (hw : w < 2) (hvw : v ≠ w)
    (hp : ∀ i < 19, p[o + i]? = (moveBlock v w b tf tt o)[i]?) (V W n : ℕ) :
    macroRun p (tapeState (o + 4) v w V W n) (tapeState (o + 7) v w V (W + n) 0) := by
  have h4 : p[o + 4]? = some (.jz 2 (o + 7), o + 5) := by
    simpa [moveBlock] using hp 4 (by decide)
  have h5 : p[o + 5]? = some (.dec 2, o + 6) := by
    simpa [moveBlock] using hp 5 (by decide)
  have h6 : p[o + 6]? = some (.inc w, o + 4) := by
    simpa [moveBlock] using hp 6 (by decide)
  have hW : ∀ V W K, tapeRegs v w V W K w = W := fun _ _ _ ↦ tapeRegs_w _ _ _ _ _ hvw
  have hK : ∀ V W K, tapeRegs v w V W K 2 = K := fun _ _ _ ↦ tapeRegs_scratch _ _ _ _ _ hv hw
  have hUW : ∀ V W K W', Function.update (tapeRegs v w V W K) w W' =
      tapeRegs v w V W' K := fun _ _ _ _ ↦ tapeRegs_update_w _ _ _ _ _ _ hvw
  have hUK : ∀ V W K K', Function.update (tapeRegs v w V W K) 2 K' =
      tapeRegs v w V W K' := fun _ _ _ _ ↦ tapeRegs_update_scratch _ _ _ _ _ _ hv hw
  induction n generalizing W with
  | zero =>
      simp only [Nat.add_zero]
      exact macroRun_one p _ _ _ h4 (by simp [threeStep, tapeState, h4, counterStep, hK])
  | succ n ih =>
      have ha : macroRun p (tapeState (o + 4) v w V W (n + 1))
          (tapeState (o + 5) v w V W (n + 1)) :=
        macroRun_one p _ _ _ h4 (by simp [threeStep, tapeState, h4, counterStep, hK])
      have hb : macroRun p (tapeState (o + 5) v w V W (n + 1))
          (tapeState (o + 6) v w V W n) :=
        macroRun_one p _ _ _ h5 (by simp [threeStep, tapeState, h5, counterStep, hK, hUK])
      have hc : macroRun p (tapeState (o + 6) v w V W n)
          (tapeState (o + 4) v w V (W + 1) n) :=
        macroRun_one p _ _ _ h6 (by simp [threeStep, tapeState, h6, counterStep, hW, hUW])
      have hh := macroRun_trans p _ _ _ ha
        (macroRun_trans p _ _ _ hb (macroRun_trans p _ _ _ hc (ih (W + 1))))
      simpa [Nat.add_assoc, Nat.add_comm 1] using hh

private theorem add_scanned (p : List (CounterInstr × ℕ)) (o v w : ℕ)
    (b : Bool) (tf tt : ℕ) (hv : v < 2) (hw : w < 2) (hvw : v ≠ w)
    (hp : ∀ i < 19, p[o + i]? = (moveBlock v w b tf tt o)[i]?) (V W : ℕ) :
    macroRun p (tapeState (o + 7) v w V W 0)
      (tapeState (o + 8) v w V (W + cond b 1 0) 0) := by
  cases b with
  | false =>
      have h7 : p[o + 7]? = some (.jz 2 (o + 8), o + 8) := by
        simpa [moveBlock] using hp 7 (by decide)
      have hK := tapeRegs_scratch v w V W 0 hv hw
      exact macroRun_one p _ _ _ h7 (by simp [threeStep, tapeState, h7, counterStep, hK])
  | true =>
      have h7 : p[o + 7]? = some (.inc w, o + 8) := by
        simpa [moveBlock] using hp 7 (by decide)
      have hW := tapeRegs_w v w V W 0 hvw
      have hUW := tapeRegs_update_w v w V W 0 (W + 1) hvw
      exact macroRun_one p _ _ _ h7 (by simp [threeStep, tapeState, h7, counterStep, hW, hUW])

private theorem restore_quotient (p : List (CounterInstr × ℕ)) (o v w : ℕ)
    (b : Bool) (tf tt : ℕ) (hv : v < 2) (hw : w < 2)
    (hp : ∀ i < 19, p[o + i]? = (moveBlock v w b tf tt o)[i]?)
    (odd : Prop) [Decidable odd] (V W n : ℕ) :
    macroRun p (tapeState (o + if odd then 16 else 13) v w V W n)
      (tapeState (if odd then tt else tf) v w (V + n) W 0) := by
  let a := if odd then 16 else 13
  have h0 : p[o + a]? = some (.jz 2 (if odd then tt else tf), o + a + 1) := by
    by_cases h : odd
    · simpa [moveBlock, a, h, Nat.add_assoc] using hp 16 (by decide)
    · simpa [moveBlock, a, h, Nat.add_assoc] using hp 13 (by decide)
  have h1 : p[o + a + 1]? = some (.dec 2, o + a + 2) := by
    by_cases h : odd
    · simpa [moveBlock, a, h, Nat.add_assoc] using hp 17 (by decide)
    · simpa [moveBlock, a, h, Nat.add_assoc] using hp 14 (by decide)
  have h2 : p[o + a + 2]? = some (.inc v, o + a) := by
    by_cases h : odd
    · simpa [moveBlock, a, h, Nat.add_assoc] using hp 18 (by decide)
    · simpa [moveBlock, a, h, Nat.add_assoc] using hp 15 (by decide)
  have hV : ∀ V W K, tapeRegs v w V W K v = V := fun _ _ _ ↦ tapeRegs_v _ _ _ _ _
  have hK : ∀ V W K, tapeRegs v w V W K 2 = K := fun _ _ _ ↦ tapeRegs_scratch _ _ _ _ _ hv hw
  have hUV : ∀ V W K V', Function.update (tapeRegs v w V W K) v V' =
      tapeRegs v w V' W K := fun _ _ _ _ ↦ tapeRegs_update_v _ _ _ _ _ _
  have hUK : ∀ V W K K', Function.update (tapeRegs v w V W K) 2 K' =
      tapeRegs v w V W K' := fun _ _ _ _ ↦ tapeRegs_update_scratch _ _ _ _ _ _ hv hw
  change macroRun p (tapeState (o + a) v w V W n)
    (tapeState (if odd then tt else tf) v w (V + n) W 0)
  induction n generalizing V with
  | zero =>
      simp only [Nat.add_zero]
      exact macroRun_one p _ _ _ h0 (by simp [threeStep, tapeState, h0, counterStep, hK])
  | succ n ih =>
      have ha : macroRun p (tapeState (o + a) v w V W (n + 1))
          (tapeState (o + a + 1) v w V W (n + 1)) :=
        macroRun_one p _ _ _ h0 (by simp [threeStep, tapeState, h0, counterStep, hK])
      have hb : macroRun p (tapeState (o + a + 1) v w V W (n + 1))
          (tapeState (o + a + 2) v w V W n) :=
        macroRun_one p _ _ _ h1 (by simp [threeStep, tapeState, h1, counterStep, hK, hUK])
      have hc : macroRun p (tapeState (o + a + 2) v w V W n)
          (tapeState (o + a) v w (V + 1) W n) :=
        macroRun_one p _ _ _ h2 (by simp [threeStep, tapeState, h2, counterStep, hV, hUV])
      have hh := macroRun_trans p _ _ _ ha
        (macroRun_trans p _ _ _ hb (macroRun_trans p _ _ _ hc (ih (V + 1))))
      simpa [Nat.add_assoc, Nat.add_comm 1] using hh

private theorem collect_halves (p : List (CounterInstr × ℕ)) (o v w : ℕ)
    (b : Bool) (tf tt : ℕ) (hv : v < 2) (hw : w < 2)
    (hp : ∀ i < 19, p[o + i]? = (moveBlock v w b tf tt o)[i]?) (n W K : ℕ) :
    macroRun p (tapeState (o + 8) v w n W K)
      (tapeState (if n % 2 = 1 then o + 16 else o + 13) v w 0 W (K + n / 2)) := by
  have h8 : p[o + 8]? = some (.jz v (o + 13), o + 9) := by
    simpa [moveBlock] using hp 8 (by decide)
  have h9 : p[o + 9]? = some (.dec v, o + 10) := by
    simpa [moveBlock] using hp 9 (by decide)
  have h10 : p[o + 10]? = some (.jz v (o + 16), o + 11) := by
    simpa [moveBlock] using hp 10 (by decide)
  have h11 : p[o + 11]? = some (.dec v, o + 12) := by
    simpa [moveBlock] using hp 11 (by decide)
  have h12 : p[o + 12]? = some (.inc 2, o + 8) := by
    simpa [moveBlock] using hp 12 (by decide)
  have hV : ∀ V W K, tapeRegs v w V W K v = V := fun _ _ _ ↦ tapeRegs_v _ _ _ _ _
  have hK : ∀ V W K, tapeRegs v w V W K 2 = K := fun _ _ _ ↦ tapeRegs_scratch _ _ _ _ _ hv hw
  have hUV : ∀ V W K V', Function.update (tapeRegs v w V W K) v V' =
      tapeRegs v w V' W K := fun _ _ _ _ ↦ tapeRegs_update_v _ _ _ _ _ _
  have hUK : ∀ V W K K', Function.update (tapeRegs v w V W K) 2 K' =
      tapeRegs v w V W K' := fun _ _ _ _ ↦ tapeRegs_update_scratch _ _ _ _ _ _ hv hw
  induction n using Nat.twoStepInduction generalizing K with
  | zero =>
      change macroRun p (tapeState (o + 8) v w 0 W K) (tapeState (o + 13) v w 0 W K)
      exact macroRun_one p _ _ _ h8 (by simp [threeStep, tapeState, h8, counterStep, hV])
  | one =>
      change macroRun p (tapeState (o + 8) v w 1 W K) (tapeState (o + 16) v w 0 W K)
      have ha : macroRun p (tapeState (o + 8) v w 1 W K)
          (tapeState (o + 9) v w 1 W K) :=
        macroRun_one p _ _ _ h8 (by simp [threeStep, tapeState, h8, counterStep, hV])
      have hb : macroRun p (tapeState (o + 9) v w 1 W K)
          (tapeState (o + 10) v w 0 W K) :=
        macroRun_one p _ _ _ h9 (by simp [threeStep, tapeState, h9, counterStep, hV, hUV])
      have hc : macroRun p (tapeState (o + 10) v w 0 W K)
          (tapeState (o + 16) v w 0 W K) :=
        macroRun_one p _ _ _ h10 (by simp [threeStep, tapeState, h10, counterStep, hV])
      exact macroRun_trans p _ _ _ ha (macroRun_trans p _ _ _ hb hc)
  | more n ih _ =>
      have ha : macroRun p (tapeState (o + 8) v w (n + 2) W K)
          (tapeState (o + 9) v w (n + 2) W K) :=
        macroRun_one p _ _ _ h8 (by simp [threeStep, tapeState, h8, counterStep, hV])
      have hb : macroRun p (tapeState (o + 9) v w (n + 2) W K)
          (tapeState (o + 10) v w (n + 1) W K) :=
        macroRun_one p _ _ _ h9 (by simp [threeStep, tapeState, h9, counterStep, hV, hUV])
      have hc : macroRun p (tapeState (o + 10) v w (n + 1) W K)
          (tapeState (o + 11) v w (n + 1) W K) :=
        macroRun_one p _ _ _ h10 (by simp [threeStep, tapeState, h10, counterStep, hV])
      have hd : macroRun p (tapeState (o + 11) v w (n + 1) W K)
          (tapeState (o + 12) v w n W K) :=
        macroRun_one p _ _ _ h11 (by simp [threeStep, tapeState, h11, counterStep, hV, hUV])
      have he : macroRun p (tapeState (o + 12) v w n W K)
          (tapeState (o + 8) v w n W (K + 1)) :=
        macroRun_one p _ _ _ h12 (by simp [threeStep, tapeState, h12, counterStep, hK, hUK])
      have hh := macroRun_trans p _ _ _ ha (macroRun_trans p _ _ _ hb
        (macroRun_trans p _ _ _ hc (macroRun_trans p _ _ _ hd
          (macroRun_trans p _ _ _ he (ih (K + 1))))))
      have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
      simpa [hdiv, Nat.add_mod, Nat.add_assoc, Nat.add_comm 1] using hh

private theorem moveBlock_run (p : List (CounterInstr × ℕ)) (o v w : ℕ)
    (b : Bool) (tf tt : ℕ) (hv : v < 2) (hw : w < 2) (hvw : v ≠ w)
    (hp : ∀ i < 19, p[o + i]? = (moveBlock v w b tf tt o)[i]?) (V W : ℕ) :
    macroRun p (tapeState o v w V W 0)
      (tapeState (if V % 2 = 1 then tt else tf) v w (V / 2) (2 * W + cond b 1 0) 0) := by
  have h1 := collect_doubles p o v w b tf tt hv hw hvw hp V W 0
  have h2 := restore_double p o v w b tf tt hv hw hvw hp V 0 (2 * W)
  have h3 := add_scanned p o v w b tf tt hv hw hvw hp V (2 * W)
  have h4 := collect_halves p o v w b tf tt hv hw hp V (2 * W + cond b 1 0) 0
  have h5 := restore_quotient p o v w b tf tt hv hw hp (V % 2 = 1)
    0 (2 * W + cond b 1 0) (V / 2)
  simp only [Nat.zero_add] at h1 h2 h4 h5
  have he : (if V % 2 = 1 then o + 16 else o + 13) = o + if V % 2 = 1 then 16 else 13 := by
    split <;> rfl
  rw [he] at h4
  exact macroRun_trans p _ _ _ h1 (macroRun_trans p _ _ _ h2
    (macroRun_trans p _ _ _ h3 (macroRun_trans p _ _ _ h4 h5)))

private theorem tapeState_boundary {Q : Type*} (pc : Q → Bool → ℕ) (q : Q) (b : Bool)
    (L R : ℕ) :
    atBoundary pc q b L R (tapeState (pc q b) 0 1 L R 0) ∧
      atBoundary pc q b L R (tapeState (pc q b) 1 0 R L 0) := by
  constructor <;> refine ⟨rfl, rfl, rfl, ?_⟩ <;> intro i hi <;>
    have h0 : i ≠ 0 := by omega
  all_goals
    have h1 : i ≠ 1 := by omega
    simp [tapeState, tapeRegs, h0, h1]

private theorem boundary_tapeState {Q : Type*} (pc : Q → Bool → ℕ) (q : Q) (b : Bool)
    (L R : ℕ) (s : CounterState) (hs : atBoundary pc q b L R s) :
    s = tapeState (pc q b) 0 1 L R 0 ∧ s = tapeState (pc q b) 1 0 R L 0 := by
  have he : s.regs = tapeRegs 0 1 L R 0 := by
    funext i
    by_cases h0 : i = 0
    · subst i
      exact hs.2.1
    · by_cases h1 : i = 1
      · subst i
        exact hs.2.2.1
      · have h := hs.2.2.2 i (by omega)
        simpa [tapeRegs, h0, h1] using h
  have hleft : s = tapeState (pc q b) 0 1 L R 0 := by
    cases s
    simp only [tapeState, CounterState.mk.injEq]
    exact ⟨hs.1, he⟩
  refine ⟨hleft, hleft.trans ?_⟩
  unfold tapeState
  congr 1
  funext i
  by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> simp_all [tapeRegs]

private theorem threeStep_move (Q : Type*) [Fintype Q] [Inhabited Q]
    (M : TM0.Machine Bool Q) (q q' : Q) (b : Bool) (d : Dir) (L R : ℕ) (s : CounterState)
    (hM : M q b = some (q', .move d)) (hs : atBoundary (control Q M) q b L R s) :
    ∃ t : ℕ, 0 < t ∧
      (match d with
      | .left => atBoundary (control Q M) q' (decide (L % 2 = 1)) (L / 2)
          (2 * R + cond b 1 0) ((threeStep (threeProgram Q M))^[t] s)
      | .right => atBoundary (control Q M) q' (decide (R % 2 = 1))
          (2 * L + cond b 1 0) (R / 2) ((threeStep (threeProgram Q M))^[t] s)) ∧
      ∀ i < t, ¬((threeProgram Q M).length ≤ ((threeStep (threeProgram Q M))^[i] s).pc) := by
  let j := (Fintype.equivFin (Q × Bool)) (q, b)
  let o := 19 * j.val
  have hpc : control Q M q b = o := by simp [control, hM, o, j]
  cases d with
  | left =>
      have hp : ∀ i < 19, (threeProgram Q M)[o + i]? =
          (moveBlock 0 1 b (control Q M q' false) (control Q M q' true) o)[i]? := by
        intro i hi
        simpa [o, j, block, hM] using threeProgram_get Q M j ⟨i, hi⟩
      have he := (boundary_tapeState (control Q M) q b L R s hs).1
      rw [hpc] at he
      rw [he]
      obtain ⟨t, ht, het, hte⟩ := moveBlock_run (threeProgram Q M) o 0 1 b
        (control Q M q' false) (control Q M q' true) (by decide) (by decide) (by decide) hp L R
      have htarget : (if L % 2 = 1 then control Q M q' true else control Q M q' false) =
          control Q M q' (decide (L % 2 = 1)) := by
        by_cases h : L % 2 = 1 <;> simp [h]
      rw [htarget] at het
      refine ⟨t, ht, ?_, fun i hi ↦ Nat.not_le_of_gt (hte i hi)⟩
      rw [het]
      exact (tapeState_boundary (control Q M) q' _ _ _).1
  | right =>
      have hp : ∀ i < 19, (threeProgram Q M)[o + i]? =
          (moveBlock 1 0 b (control Q M q' false) (control Q M q' true) o)[i]? := by
        intro i hi
        simpa [o, j, block, hM] using threeProgram_get Q M j ⟨i, hi⟩
      have he := (boundary_tapeState (control Q M) q b L R s hs).2
      rw [hpc] at he
      rw [he]
      obtain ⟨t, ht, het, hte⟩ := moveBlock_run (threeProgram Q M) o 1 0 b
        (control Q M q' false) (control Q M q' true) (by decide) (by decide) (by decide) hp R L
      have htarget : (if R % 2 = 1 then control Q M q' true else control Q M q' false) =
          control Q M q' (decide (R % 2 = 1)) := by
        by_cases h : R % 2 = 1 <;> simp [h]
      rw [htarget] at het
      refine ⟨t, ht, ?_, fun i hi ↦ Nat.not_le_of_gt (hte i hi)⟩
      rw [het]
      exact (tapeState_boundary (control Q M) q' _ _ _).2

private theorem move_simulated (Q : Type*) [Fintype Q] [Inhabited Q]
    (M : TM0.Machine Bool Q) (c c' : TM0.Cfg Bool Q) (s : CounterState) (q' : Q) (d : Dir)
    (hM : M c.q c.Tape.head = some (q', .move d)) (hc : TM0.step M c = some c')
    (hs : represents (control Q M) c s) :
    ∃ t : ℕ, 0 < t ∧ represents (control Q M) c'
      ((threeStep (threeProgram Q M))^[t] s) ∧
      ∀ i < t, ¬((threeProgram Q M).length ≤
        ((threeStep (threeProgram Q M))^[i] s).pc) := by
  obtain ⟨l, r, hl, hr, hb⟩ := hs
  have hc' : c' = ⟨q', c.Tape.move d⟩ := by simpa [TM0.step, hM] using hc.symm
  subst c'
  obtain ⟨t, ht, hbs, hne⟩ := threeStep_move Q M c.q q' c.Tape.head d _ _ s hM hb
  refine ⟨t, ht, ?_, hne⟩
  cases d with
  | left =>
      refine ⟨l.tail, c.Tape.head :: r, ?_, ?_, ?_⟩
      · simp [Tape.move, hl]
      · simp [Tape.move, hr]
      · simpa [Tape.move, hl, bitsVal_tail, bitsVal_cons, bitsVal_head] using hbs
  | right =>
      refine ⟨c.Tape.head :: l, r.tail, ?_, ?_, ?_⟩
      · simp [Tape.move, hl]
      · simp [Tape.move, hr]
      · simpa [Tape.move, hr, bitsVal_tail, bitsVal_cons, bitsVal_head] using hbs

/-- **Binary tape simulation by three counters, with a four-register realization.**
For every deterministic binary single-tape machine with a finite inhabited state type,
there are uniform three-counter and four-register simulations of every configuration.
The blank bit is false. The left and right half-tapes are encoded least significant bit
first in registers 0 and 1; the state and scanned bit are encoded injectively in finite
control. All other registers are zero at simulation boundaries. Each Turing action takes
a positive finite number of counter steps without premature halting, and halting agrees
on every configuration and input. A write followed by a left or right move has exactly
the binary halving, doubling and parity updates in `binarySimulation`.

Mathlib's TM0 separates writing from moving. The three-counter program carries an
explicit successor label on each instruction. Its total step function is specified by
the register effects of `counterStep`, the zero-test target or explicit successor,
and sticky halting. Separate zero tests and saturating decrements implement conditional
decrement. The four-register program uses `counterStep` itself: only registers 0, 1 and
2 are writable, and register 3 stays zero for control jumps.

Sources: M. L. Minsky, "Recursive unsolvability of Post's problem of 'Tag' and other topics
in theory of Turing machines", Annals of Mathematics 74(3), 437–455 (1961),
https://doi.org/10.2307/1970290; M. L. Minsky, *Computation: Finite and Infinite Machines*,
Prentice-Hall (1967), Chapters 11 and 14. -/
public theorem threeCounterSimulation_wanted (Q : Type*) [Fintype Q] [Inhabited Q]
    (M : TM0.Machine Bool Q) :
    ∃ (three : List (CounterInstr × ℕ)) (four : List CounterInstr)
      (step₃ : CounterState → CounterState) (pc₃ pc₄ : Q → Bool → ℕ),
      (∀ instr ∈ three, match instr.1 with
        | .inc r | .dec r | .jz r _ => r < 3) ∧
      (∀ instr ∈ four, match instr with
        | .inc r | .dec r => r < 3
        | .jz r _ => r < 4) ∧
      (∀ s, match three[s.pc]? with
        | none => step₃ s = s
        | some (instr, next) =>
            (step₃ s).regs = (counterStep [instr] { s with pc := 0 }).regs ∧
            (step₃ s).pc = match instr with
              | .jz r target => if s.regs r = 0 then target else next
              | _ => next) ∧
      binarySimulation M step₃ (fun s ↦ three.length ≤ s.pc) pc₃ ∧
      binarySimulation M (counterStep four) (fun s ↦ four.length ≤ s.pc) pc₄
    := by
  let three := threeProgram Q M
  have ht : ∀ c c' s, TM0.step M c = some c' → represents (control Q M) c s →
      ∃ t : ℕ, 0 < t ∧ represents (control Q M) c' ((threeStep three)^[t] s) ∧
        ∀ i < t, ¬(three.length ≤ ((threeStep three)^[i] s).pc) := by
    intro c c' s hc hs
    cases hM : M c.q c.Tape.head with
    | none => simp [TM0.step, hM] at hc
    | some a =>
        rcases a with ⟨q', action⟩
        cases action with
        | write b' => exact write_simulated Q M c c' s q' b' hM hc hs
        | move d => exact move_simulated Q M c c' s q' d hM hc hs
  refine ⟨three, fourProgram three, threeStep three, control Q M,
    fun q b ↦ 2 * control Q M q b, threeProgram_registers Q M,
    fourProgram_registers three (threeProgram_registers Q M), threeStep_spec three, ?_, ?_⟩
  · have he := halting_of_steps M (threeStep three) (fun s ↦ three.length ≤ s.pc)
      (control Q M) (boundary_halted Q M) ht
    refine ⟨control_injective Q M, boundary_halted Q M, ht, he,
      inputs_of_halting M (threeStep three) (fun s ↦ three.length ≤ s.pc) (control Q M) he,
      composed_of_steps M (threeStep three) (fun s ↦ three.length ≤ s.pc) (control Q M) ht⟩
  · have ht4 := four_transitions M three (control Q M) (threeProgram_registers Q M) ht
    have hb4 := four_boundary_halted Q M
    have he4 := halting_of_steps M (counterStep (fourProgram three))
      (fun s ↦ (fourProgram three).length ≤ s.pc) (fun q b ↦ 2 * control Q M q b) hb4 ht4
    refine ⟨?_, hb4, ht4, he4,
      inputs_of_halting M (counterStep (fourProgram three))
        (fun s ↦ (fourProgram three).length ≤ s.pc) (fun q b ↦ 2 * control Q M q b) he4,
      composed_of_steps M (counterStep (fourProgram three))
        (fun s ↦ (fourProgram three).length ≤ s.pc) (fun q b ↦ 2 * control Q M q b) ht4⟩
    · rintro ⟨q, b⟩ ⟨q', b'⟩ h
      apply control_injective Q M
      change control Q M q b = control Q M q' b'
      change 2 * control Q M q b = 2 * control Q M q' b' at h
      omega

end Cslib.ThreeCounterSimulationWanted
