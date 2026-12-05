/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Karp.PartitionComplete
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
public import Mathlib.Data.List.GetD
public import CSLibExt.Computability.Complexity.SatLookup
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat

/-!
# CONSTRAINED PARTITION: the side-condition decider

A finite-stack machine reads a packed string of 2-bit codes (`[false, b]` a bit, `[true, false]` a
separator, `[true, true]` a mark): `n` marks, the witness bits, the bits of `a₀`, the bits of `K`,
and the keys of `S` each followed by a mark. It checks the format, that the witness has `n` bits,
that exactly one selected position is named `a₀`, and that `K` does not exceed the number of
selected positions named in `S`.

The two counts come from two embedded copies of a positional counter (`Side`): it walks over the
positions `j = 0, 1, …, n - 1`, one witness bit per position, keeps `j` in unary, materializes it
as canonical binary with the existing unary-to-binary converter (`UnaryNat.run_raw`), and looks it
up with the existing table lookup machine (`SatVerifier.Lookup.run`), which restores the table.
Each position is counted once however often it occurs in `S`.

The final comparison uses a digit comparator (`Comparator`), a copy of the private digit-zipping
comparator of `CSLibExt.Computability.Complexity.Karp.WeightedTardyJobs` (`scanDigits`,
`zipDigits`, `zipDigits_run`, `compareDigit`, `scan_compare`, `compare_run`).
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition.SideDecider

/-! ## The digit comparator -/

namespace Comparator

open MetaMathlibExt Turing Function TM2Program

section BinaryStacks

variable {K Lab : Type} [DecidableEq K]
variable {M : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool}

private abbrev DigitStep := Bool → Bool → Bool → Bool × List Bool

private def scanDigits (step : DigitStep) : ℕ → Bool → List Bool → List Bool → Bool × List Bool
  | 0, c, _, _ => (c, [])
  | n + 1, c, xs, ys =>
    if xs.isEmpty && ys.isEmpty then (c, [])
    else
      let (c', emit) := step c (xs.headD false) (ys.headD false)
      let (c'', tail) := scanDigits step n c' xs.tail ys.tail
      (c'', emit ++ tail)

private def zipDigits (a b out : K) (step : DigitStep) (self done : Lab) :
    TM2.Stmt (fun _ : K => Bool) Lab Bool :=
  let write c x y := .load (fun _ => (step c x y).1) (emit out (step c x y).2 self)
  let readB c x := .pop b (fun _ o => o.getD false) <|
    .branch id (write c x true) (write c x false)
  let start c := .peek a (fun _ o => o.isSome) <|
    .branch id
      (.pop a (fun _ o => o.getD false) <| .branch id (readB c true) (readB c false))
      (.peek b (fun _ o => o.isSome) <|
        .branch id (readB c false) (.load (fun _ => c) (.goto fun _ => done)))
  .branch id (start true) (start false)

private theorem zipDigits_run {a b out : K} {step : DigitStep} {self done : Lab}
    (hp : M self = zipDigits a b out step self done) (hab : a ≠ b)
    (hao : a ≠ out) (hbo : b ≠ out) (n : ℕ) (c : Bool) (S : K → List Bool)
    (ha : (S a).length ≤ n) (hb : (S b).length ≤ n) :
    let r := scanDigits step n c (S a) (S b)
    RunLe M (n + 1) ⟨some self, c, S⟩
      ⟨some done, r.1, update (update (update S a []) b []) out (r.2.reverse ++ S out)⟩ := by
  dsimp only
  induction n generalizing c S with
  | zero =>
    have ea : S a = [] := by simpa using ha
    have eb : S b = [] := by simpa using hb
    have he : update (update (update S a []) b []) out
        ((scanDigits step 0 c (S a) (S b)).2.reverse ++ S out) = S := by
      funext k
      simp only [Function.update_apply, scanDigits, List.reverse_nil, List.nil_append]
      split_ifs with h₁ h₂ h₃ <;> subst_vars <;> simp_all
    rw [he]
    apply Run.le (n := 1) _ le_rfl
    apply Run.single
    cases c <;> simp [hp, zipDigits, TM2.stepAux, ea, eb, scanDigits]
  | succ n ih =>
    by_cases hnil : S a = [] ∧ S b = []
    · obtain ⟨ea, eb⟩ := hnil
      have he : update (update (update S a []) b []) out
          ((scanDigits step (n + 1) c (S a) (S b)).2.reverse ++ S out) = S := by
        simp only [ea, eb, scanDigits, List.isEmpty_nil, Bool.and_self, ↓reduceIte,
          List.reverse_nil, List.nil_append]
        funext k
        simp only [Function.update_apply]
        split_ifs with h₁ h₂ h₃ <;> subst_vars <;> simp_all
      rw [he]
      apply Run.le (n := 1) _ (by omega)
      apply Run.single
      cases c <;> simp [hp, zipDigits, TM2.stepAux, ea, eb, scanDigits]
    · let headA := (S a).headD false
      let headB := (S b).headD false
      let T := update (update (update S a (S a).tail) b (S b).tail)
        out ((step c headA headB).2.reverse ++ S out)
      have hstep : Run M 1 ⟨some self, c, S⟩ ⟨some self, (step c headA headB).1, T⟩ := by
        apply Run.single
        cases ea : S a with
        | nil =>
          cases eb : S b with
          | nil => exact (hnil ⟨ea, eb⟩).elim
          | cons y ys =>
            have he : update S a [] = S := by
              calc update S a [] = update S a (S a) := congrArg (update S a) ea.symm
                _ = S := update_eq_self _ _
            cases c <;> cases y <;>
              simp [hp, zipDigits, TM2.stepAux, ea, eb, headA, headB, T, emit, stepAux_pushList,
                hab.symm, hbo.symm, he]
        | cons x xs =>
          cases eb : S b with
          | nil =>
            cases c <;> cases x <;>
              simp [hp, zipDigits, TM2.stepAux, ea, eb, headA, headB, T, emit, stepAux_pushList,
                hab.symm, hao.symm, hbo.symm]
          | cons y ys =>
            cases c <;> cases x <;> cases y <;>
              simp [hp, zipDigits, TM2.stepAux, ea, eb, headA, headB, T, emit, stepAux_pushList,
                hab.symm, hao.symm, hbo.symm]
      have hTa : T a = (S a).tail := by simp [T, hab, hao]
      have hTb : T b = (S b).tail := by simp [T, hbo]
      have h₁ : (T a).length ≤ n := by
        rw [hTa, List.length_tail]
        omega
      have h₂ : (T b).length ≤ n := by
        rw [hTb, List.length_tail]
        omega
      have hrec := ih (step c headA headB).1 T h₁ h₂
      simp only [hTa, hTb] at hrec
      have hlen : ((S a).isEmpty && (S b).isEmpty) = false := by
        cases ea : S a <;> cases eb : S b <;> simp_all
      simp only [scanDigits, hlen, Bool.false_eq_true, ↓reduceIte]
      have hr := (hstep.le le_rfl |>.trans hrec).mono (B' := n + 1 + 1) (by omega)
      convert hr using 2
      funext k
      by_cases hko : k = out
      · subst k
        simp [T, headA, headB, List.reverse_append, List.append_assoc]
      by_cases hka : k = a
      · subst k
        simp [hab, hao]
      by_cases hkb : k = b
      · subst k
        simp [hbo]
      simp [T, hko, hka, hkb]

end BinaryStacks

section CompareDigits

open Computability Cslib.Complexity.Karp

private def compareDigit (flag a b : Bool) : Bool × List Bool :=
  (if a = b then flag else a, [])

private theorem scan_compare (n : ℕ) (c : Bool) (x y : ℕ)
    (hx : (encodeNat x).length ≤ n) (hy : (encodeNat y).length ≤ n) :
    scanDigits compareDigit n c (encodeNat x) (encodeNat y) =
      (if x = y then c else decide (y < x), []) := by
  have zero_of_empty (a : ℕ) (h : encodeNat a = []) : a = 0 := by
    have hd := congrArg decodeNat h
    rw [decode_encodeNat] at hd
    exact hd
  induction n generalizing c x y with
  | zero =>
    have ex := zero_of_empty x (List.eq_nil_of_length_eq_zero (by omega))
    have ey := zero_of_empty y (List.eq_nil_of_length_eq_zero (by omega))
    subst x y
    simp [scanDigits]
  | succ n ih =>
    by_cases h : ((encodeNat x).isEmpty && (encodeNat y).isEmpty) = true
    · obtain ⟨hx', hy'⟩ := Bool.and_eq_true_iff.mp h
      have ex := zero_of_empty x (List.isEmpty_iff.mp hx')
      have ey := zero_of_empty y (List.isEmpty_iff.mp hy')
      subst x y
      rfl
    have hx' : (encodeNat (x / 2)).length ≤ n := by
      rw [← SSVerify.tail_encodeNat, List.length_tail]
      omega
    have hy' : (encodeNat (y / 2)).length ≤ n := by
      rw [← SSVerify.tail_encodeNat, List.length_tail]
      omega
    simp only [scanDigits, ite_eq_right h, compareDigit, SSVerify.tail_encodeNat,
      SSVerify.headD_encodeNat, List.nil_append]
    rw [ih _ _ _ hx' hy']
    congr 1
    rcases Nat.mod_two_eq_zero_or_one x with hx₂ | hx₂ <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy₂ | hy₂ <;>
      simp only [hx₂, hy₂, Nat.zero_ne_one, decide_false, decide_true] <;>
      split_ifs <;> simp_all <;> omega


end CompareDigits

section CompareMachine

open Computability Cslib.Complexity.Karp

variable {K Lab : Type} [DecidableEq K]
variable {M : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool}

private theorem compare_run {a b out : K} {self next : Lab}
    (hp : M self = zipDigits a b out compareDigit self next)
    (hab : a ≠ b) (hao : a ≠ out) (hbo : b ≠ out) (m n : ℕ) (S : K → List Bool)
    (ha : S a = encodeNat m) (hb : S b = encodeNat n) :
    RunLe M ((encodeNat m).length + (encodeNat n).length + 1) ⟨some self, false, S⟩
      ⟨some next, decide (n < m), update (update S a []) b []⟩ := by
  let N := (encodeNat m).length + (encodeNat n).length
  have hm : (encodeNat m).length ≤ N := Nat.le_add_right ..
  have hn : (encodeNat n).length ≤ N := Nat.le_add_left ..
  have h := zipDigits_run hp hab hao hbo N false S (ha.symm ▸ hm) (hb.symm ▸ hn)
  have hj : (if m = n then false else decide (n < m)) = decide (n < m) := by
    split_ifs with he <;> simp [he]
  rw [ha, hb, scan_compare N _ _ _ hm hn, hj] at h
  have he : update (update (update S a []) b []) out (S out) = update (update S a []) b [] := by
    conv_lhs => rw [← show update (update S a []) b [] out = S out by simp [hao.symm, hbo.symm]]
    exact update_eq_self _ _
  simpa only [List.reverse_nil, List.nil_append, he, N] using h


end CompareMachine

end Comparator

/-! ## The positional counter -/

namespace Side

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.Karp Cslib.Complexity.SatVerifier
open Cslib.Complexity.PolynomialEncoding

/-- Stacks: the witness bits still to process `P`, the current witness bit `M`, the unary
position `J` and its copy buffer `J2`, the unary count `Cnt`, and the stacks of the lookup and of
the unary-to-binary converter. -/
private inductive K
  | P | M | J | J2 | Cnt | lk (k : Lookup.K) | un (k : EmitSS.K)
  deriving DecidableEq

/-- Alphabets: the sub-machines keep theirs; the other stacks hold bits. -/
@[reducible] private def Γ : K → Type
  | .lk _ => Sym
  | .un k => EmitSS.Γ k
  | _ => Bool

/-- Labels. -/
private inductive Lab
  | head | cp1 | cp2 | un (l : UnaryNat.Lab) | mv | lk (l : Lookup.Lab) | rd | rdT | rdF | clr
  | inc | done
  deriving DecidableEq

/-- The lookup machine's stacks inside the host. -/
private def lkEmb : SEmb (fun _ : Lookup.K => Sym) Γ :=
  ⟨K.lk, fun _ _ h => K.lk.inj h, fun _ => Equiv.refl _⟩

/-- The converter's stacks inside the host. -/
private def unEmb : SEmb EmitSS.Γ Γ :=
  ⟨K.un, fun _ _ h => K.un.inj h, fun _ => Equiv.refl _⟩

/-- The converter returns to the transfer loop. -/
private def unLabel : UnaryNat.Lab → Lab
  | .done => .mv
  | l => .un l

/-- The lookup returns to the reading step. -/
private def lkLabel : Lookup.Lab → Lab
  | .done => .rd
  | l => .lk l

/-- The program. -/
private def prog : Lab → TM2.Stmt Γ Lab Bool
  | .head => .peek .P (fun _ o => o.isSome) <| .branch id
      (.pop .P (fun (_ : Bool) (o : Option Bool) => o.getD false) <|
        .push .M (fun s => s) <| .goto fun _ => .cp1)
      (.goto fun _ => .done)
  | .cp1 => .peek .J (fun _ o => o.isSome) <| .branch id
      (.pop .J (fun s _ => s) <| .push .J2 (fun _ => true) <|
        .push (.un .A) (fun _ => EmitSS.U) <| .goto fun _ => .cp1)
      (.goto fun _ => .cp2)
  | .cp2 => .peek .J2 (fun _ o => o.isSome) <| .branch id
      (.pop .J2 (fun s _ => s) <| .push .J (fun _ => true) <| .goto fun _ => .cp2)
      (.goto fun _ => .un (.emit .hv))
  | .un l => mapS unEmb unLabel (UnaryNat.prog false l)
  | .mv => moveB (Γ := Γ) (.un .O) (.lk .T) some Sym.bit .mv (.lk .init)
  | .lk l => mapS lkEmb lkLabel (Lookup.prog l)
  | .rd => .pop (.lk .V) (fun _ (o : Option Sym) => (o.bind Sym.bit?).getD false) <|
      .branch id (.goto fun _ => .rdT) (.goto fun _ => .rdF)
  | .rdT => .pop .M (fun (_ : Bool) (o : Option Bool) => o.getD false) <| .branch id
      (.push .Cnt (fun _ => true) <| .goto fun _ => .clr) (.goto fun _ => .clr)
  | .rdF => .pop .M (fun s _ => s) <| .goto fun _ => .clr
  | .clr => .peek (.lk .T) (fun _ o => o.isSome) <| .branch id
      (.pop (.lk .T) (fun s _ => s) <| .goto fun _ => .clr) (.goto fun _ => .inc)
  | .inc => .push .J (fun _ => true) <| .goto fun _ => .head
  | .done => .halt

private theorem embeds_un : Embeds unEmb unLabel (UnaryNat.prog false) prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem embeds_lk : Embeds lkEmb lkLabel Lookup.prog prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

/-! ### Single steps and small loops -/

section Steps

private theorem head_cons {v : Bool} {S : ∀ k, List (Γ k)} {b : Bool} {ws : List Bool}
    (h : S .P = b :: ws) :
    Run prog 1 ⟨some .head, v, S⟩ ⟨some .cp1, b, update (update S .P ws) .M (b :: S .M)⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

private theorem head_nil {v : Bool} {S : ∀ k, List (Γ k)}
    (h : S .P = []) : Run prog 1 ⟨some .head, v, S⟩ ⟨some .done, false, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

/-- Moving the unary position `J` to the buffer `J2`, while the converter's input `A` receives
the same count. -/
private theorem cp1_run : ∀ (m : ℕ) (v : Bool) (S : ∀ k, List (Γ k)), S .J = cnt true m →
    ∃ S' : ∀ k, List (Γ k), Run prog (m + 1) ⟨some .cp1, v, S⟩ ⟨some .cp2, false, S'⟩ ∧
      S' .J = [] ∧ S' .J2 = cnt true m ++ S .J2 ∧
      S' (.un .A) = cnt EmitSS.U m ++ S (.un .A) ∧
      ∀ k, k ≠ .J → k ≠ .J2 → k ≠ .un .A → S' k = S k := by
  intro m
  induction m with
  | zero =>
    intro v S h
    have h' : S .J = [] := h
    exact ⟨S, Run.single (by simp [prog, TM2.stepAux, h']), h', by simp, by simp,
      fun _ _ _ _ => rfl⟩
  | succ m ih =>
    intro v S h
    have h' : S .J = true :: cnt true m := h
    let S₁ := update (update (update S .J (cnt true m)) .J2 (true :: S .J2))
      (.un .A) (EmitSS.U :: S (.un .A))
    have step : TM2.step prog ⟨some .cp1, v, S⟩ = some ⟨some .cp1, true, S₁⟩ := by
      simp [TM2.step, prog, TM2.stepAux, h', S₁]
    obtain ⟨S', r, hJ, hJ2, hA, hk⟩ := ih true S₁ (by simp [S₁])
    refine ⟨S', Run.head step r, hJ, ?_, ?_, fun k h1 h2 h3 => ?_⟩
    · rw [hJ2]; simp [S₁, cnt, List.replicate_succ']
    · rw [hA]; simp [S₁, cnt, List.replicate_succ']
    · rw [hk k h1 h2 h3]; simp [S₁, h1, h2, h3]

/-- Moving the buffer `J2` back onto `J`. -/
private theorem cp2_run : ∀ (m : ℕ) (v : Bool) (S : ∀ k, List (Γ k)), S .J2 = cnt true m →
    ∃ S' : ∀ k, List (Γ k), Run prog (m + 1) ⟨some .cp2, v, S⟩
        ⟨some (.un (.emit .hv)), false, S'⟩ ∧
      S' .J2 = [] ∧ S' .J = cnt true m ++ S .J ∧ ∀ k, k ≠ .J → k ≠ .J2 → S' k = S k := by
  intro m
  induction m with
  | zero =>
    intro v S h
    have h' : S .J2 = [] := h
    exact ⟨S, Run.single (by simp [prog, TM2.stepAux, h']), h', by simp, fun _ _ _ => rfl⟩
  | succ m ih =>
    intro v S h
    have h' : S .J2 = true :: cnt true m := h
    let S₁ := update (update S .J2 (cnt true m)) .J (true :: S .J)
    have step : TM2.step prog ⟨some .cp2, v, S⟩ = some ⟨some .cp2, true, S₁⟩ := by
      simp [TM2.step, prog, TM2.stepAux, h', S₁]
    obtain ⟨S', r, hJ2, hJ, hk⟩ := ih true S₁ (by simp [S₁])
    refine ⟨S', Run.head step r, hJ2, ?_, fun k h1 h2 => ?_⟩
    · rw [hJ]; simp [S₁, cnt, List.replicate_succ']
    · rw [hk k h1 h2]; simp [S₁, h1, h2]

/-- Clearing the query block from the lookup's stack `T`. -/
private theorem clr_run : ∀ (q : List Bool) (v : Bool) (S : ∀ k, List (Γ k)),
    S (.lk .T) = (q.map Sym.bit).reverse →
    ∃ S' : ∀ k, List (Γ k), Run prog (q.length + 1) ⟨some .clr, v, S⟩ ⟨some .inc, false, S'⟩ ∧
      S' (.lk .T) = [] ∧ ∀ k, k ≠ .lk .T → S' k = S k := by
  intro q
  induction q using List.reverseRecOn with
  | nil =>
    intro v S h
    have h' : S (.lk .T) = [] := by simpa using h
    exact ⟨S, Run.single (by simp [prog, TM2.stepAux, h']), h', fun _ _ => rfl⟩
  | append_singleton q b ih =>
    intro v S h
    have h' : S (.lk .T) = Sym.bit b :: (q.map Sym.bit).reverse := by simpa using h
    let S₁ := update S (.lk .T) (q.map Sym.bit).reverse
    have step : TM2.step prog ⟨some .clr, v, S⟩ = some ⟨some .clr, true, S₁⟩ := by
      simp [TM2.step, prog, TM2.stepAux, h', S₁]
    obtain ⟨S', r, hT, hk⟩ := ih true S₁ (by simp [S₁])
    refine ⟨S', (Run.head step r).of_eq (by simp), hT, fun k h1 => ?_⟩
    rw [hk k h1]; simp [S₁, h1]

/-- Reading the lookup's answer and counting the position if it is selected. -/
private theorem rd_run (b m : Bool) (v : Bool) (S : ∀ k, List (Γ k)) (hV : S (.lk .V) = [Sym.bit b])
    (hM : S .M = [m]) :
    ∃ (v' : Bool) (S' : ∀ k, List (Γ k)), Run prog 2 ⟨some .rd, v, S⟩ ⟨some .clr, v', S'⟩ ∧
      S' (.lk .V) = [] ∧ S' .M = [] ∧
      S' .Cnt = (if b && m then [true] else []) ++ S .Cnt ∧
      ∀ k, k ≠ .lk .V → k ≠ .M → k ≠ .Cnt → S' k = S k := by
  have h₁ : Run prog 1 ⟨some .rd, v, S⟩
      ⟨some (if b then .rdT else .rdF), b, update S (.lk .V) []⟩ := by
    cases b <;> exact Run.single (by simp [prog, TM2.stepAux, hV, Sym.bit?])
  have hM' : update S (.lk .V) [] .M = [m] := by simp [hM]
  cases b <;> cases m
  · refine ⟨false, update (update S (.lk .V) []) .M [], h₁.trans
      (Run.single (by simp [prog, TM2.stepAux, hM])), by simp, by simp, by simp,
      fun k h1 h2 _ => by simp [h1, h2]⟩
  · refine ⟨false, update (update S (.lk .V) []) .M [], h₁.trans
      (Run.single (by simp [prog, TM2.stepAux, hM])), by simp, by simp, by simp,
      fun k h1 h2 _ => by simp [h1, h2]⟩
  · refine ⟨false, update (update S (.lk .V) []) .M [], h₁.trans
      (Run.single (by simp [prog, TM2.stepAux, hM])), by simp, by simp, by simp,
      fun k h1 h2 _ => by simp [h1, h2]⟩
  · refine ⟨true, update (update (update S (.lk .V) []) .M []) .Cnt (true :: S .Cnt), h₁.trans
      (Run.single (by simp [prog, TM2.stepAux, hM])), by simp, by simp, by simp,
      fun k h1 h2 h3 => by simp [h1, h2, h3]⟩

private theorem inc_run (v : Bool) (S : ∀ k, List (Γ k)) :
    Run prog 1 ⟨some .inc, v, S⟩ ⟨some .head, v, update S .J (true :: S .J)⟩ :=
  Run.single (by simp [prog, TM2.stepAux])

end Steps

/-! ### One position -/

/-- The loop invariant at `head`: witness bits `ws` remain, the position is `j`, `c` positions
have been counted, the lookup holds its table `es` and is otherwise empty, and the converter's
stacks are empty. -/
private def Inv (es : List Ent) (ws : List Bool) (j c : ℕ) (S : ∀ k, List (Γ k)) : Prop :=
  S .P = ws ∧ S .M = [] ∧ S .J = cnt true j ∧ S .J2 = [] ∧ S .Cnt = cnt true c ∧
    S (.lk .T) = [] ∧ S (.lk .B) = tblStk es ∧ S (.lk .S) = [] ∧ S (.lk .A) = [] ∧
    S (.lk .C) = [] ∧ S (.lk .V) = [] ∧ ∀ k, S (.un k) = []

/-- Steps spent on position `j`. -/
private def cost (es : List Ent) (j : ℕ) : ℕ := 720 * j + 8 * (tblStk es).length + 320

/-- Whether position `j` is counted. -/
private def hit (es : List Ent) (b : Bool) (j : ℕ) : ℕ :=
  if b && liveVal es (Computability.encodeNat j) then 1 else 0

private theorem un_frame (k' : K) (h : ∀ k, k' ≠ .un k) : ∀ k, unEmb.e k ≠ k' :=
  fun k e => h k e.symm

private theorem lk_frame (k' : K) (h : ∀ k, k' ≠ .lk k) : ∀ k, lkEmb.e k ≠ k' :=
  fun k e => h k e.symm

private theorem iter (es : List Ent) (b : Bool) (ws : List Bool) (j c : ℕ) (v : Bool)
    (S : ∀ k, List (Γ k)) (h : Inv es (b :: ws) j c S) :
    ∃ (v' : Bool) (S' : ∀ k, List (Γ k)),
      RunLe prog (cost es j) ⟨some .head, v, S⟩ ⟨some .head, v', S'⟩ ∧
      Inv es ws (j + 1) (c + hit es b j) S' := by
  obtain ⟨hP, hM, hJ, hJ2, hC, hT, hB, hS, hA, hCc, hV, hU⟩ := h
  -- take the witness bit
  have r₁ := head_cons (v := v) hP
  set S₁ := update (update S .P ws) .M (b :: S .M) with hS₁
  -- copy the position into the converter
  obtain ⟨S₂, r₂, h₂J, h₂J2, h₂A, h₂k⟩ := cp1_run j b S₁ (by simp [S₁, hJ])
  obtain ⟨S₃, r₃, h₃J2, h₃J, h₃k⟩ := cp2_run j false S₂ (by rw [h₂J2]; simp [S₁, hJ2])
  -- the converter's stacks at its start
  have h₃un : ∀ k, k ≠ .A → S₃ (.un k) = [] := by
    intro k hk
    rw [h₃k _ (by simp) (by simp), h₂k _ (by simp) (by simp) (by simpa using hk)]
    simp [S₁, hU]
  have h₃A : S₃ (.un .A) = cnt EmitSS.U j := by
    rw [h₃k _ (by simp) (by simp), h₂A]; simp [S₁, hU]
  let C : ∀ k, List (EmitSS.Γ k) := fun k => S₃ (.un k)
  have hag₃ : Agree unEmb C S₃ := fun k => (List.map_id _).symm
  obtain ⟨w₄, U₄, r₄, hO₄, hA₄, hH₄, hT₄, hX₄, hk₄⟩ := UnaryNat.run_raw j [] false C h₃A
    (h₃un _ (by decide)) (h₃un _ (by decide)) (h₃un _ (by decide)) (h₃un _ (by decide))
  obtain ⟨S₄, r₄', hag₄, hf₄⟩ := runLe_embed unLabel embeds_un r₄ hag₃
  have h₄un : ∀ k, S₄ (.un k) = U₄ k := fun k => (hag₄ k).trans (List.map_id _)
  -- move the binary name onto the lookup's query stack
  have h₄O : S₄ (.un .O) = Computability.encodeNat j := by
    rw [h₄un, hO₄, List.append_nil]
  obtain ⟨w₅, S₅, r₅, h₅O, h₅T, h₅k⟩ := moveB_run (M := prog) (self := .mv) (next := .lk .init)
    (a := .un .O) (b := .lk .T) (d := some) (g := Sym.bit) rfl (by decide)
    (Computability.encodeNat j) (Computability.encodeNat j) [] w₄ S₄ (by simpa using h₄O)
    (by simp [IsBitBlock]) (by simp [EndsBitBlock])
  -- lookup stacks before the lookup
  have h₄lk : ∀ k, S₄ (.lk k) = S (.lk k) := by
    intro k
    rw [hf₄ _ (un_frame _ (by simp)), h₃k _ (by simp) (by simp),
      h₂k _ (by simp) (by simp) (by simp)]
    simp [S₁]
  have h₅lk : ∀ k, k ≠ .T → S₅ (.lk k) = S (.lk k) := by
    intro k hk
    rw [h₅k _ (by simp) (by simpa using hk), h₄lk]
  let L : Lookup.K → List Sym := fun k => S₅ (.lk k)
  have hagL : Agree lkEmb L S₅ := fun k => (List.map_id _).symm
  obtain ⟨w₆, r₆⟩ := Lookup.run (Computability.encodeNat j) es [] rfl w₅ L
    (by simp [L, h₅T, h₄lk, hT]) (by simp [L, h₅lk .B (by decide), hB])
    (by simp [L, h₅lk .S (by decide), hS]) (by simp [L, h₅lk .A (by decide), hA])
    (by simp [L, h₅lk .C (by decide), hCc]) (by simp [L, h₅lk .V (by decide), hV])
  obtain ⟨S₆, r₆', hag₆, hf₆⟩ := runLe_embed lkLabel embeds_lk r₆ hagL
  have h₆lk : ∀ k, S₆ (.lk k) = update L .V
      [Sym.bit (liveVal es (Computability.encodeNat j))] k :=
    fun k => (hag₆ k).trans (List.map_id _)
  -- non-lookup stacks after the lookup
  have h₆o : ∀ k', (∀ k, k' ≠ .lk k) → S₆ k' = S₅ k' := fun k' h => hf₆ _ (lk_frame _ h)
  have h₆M : S₆ .M = [b] := by
    rw [h₆o _ (by simp), h₅k _ (by simp) (by simp), hf₄ _ (un_frame _ (by simp)),
      h₃k _ (by simp) (by simp), h₂k _ (by simp) (by simp) (by simp)]
    simp [S₁, hM]
  obtain ⟨w₇, S₇, r₇, h₇V, h₇M, h₇C, h₇k⟩ := rd_run (liveVal es (Computability.encodeNat j)) b w₆ S₆
    (by rw [h₆lk]; simp) h₆M
  obtain ⟨S₈, r₈, h₈T, h₈k⟩ := clr_run (Computability.encodeNat j) w₇ S₇
    (by rw [h₇k _ (by simp) (by simp) (by simp), h₆lk]; simp [L, h₅T, h₄lk, hT])
  have r₉ := inc_run false S₈
  refine ⟨false, update S₈ .J (true :: S₈ .J), ?_, ?_⟩
  · have hn := EmitSS.encodeNat_length_le j
    have t := ((((((((r₁.le le_rfl).trans (r₂.le le_rfl)).trans (r₃.le le_rfl)).trans r₄').trans
      (r₅.le le_rfl)).trans r₆').trans (r₇.le le_rfl)).trans (r₈.le le_rfl)).trans (r₉.le le_rfl)
    exact t.mono (by unfold cost; omega)
  · -- chase every stack back through the phases
    have e₈₆ : ∀ k, k ≠ .lk .T → k ≠ .lk .V → k ≠ .M → k ≠ .Cnt → S₈ k = S₆ k :=
      fun k h1 h2 h3 h4 => (h₈k k h1).trans (h₇k k h2 h3 h4)
    have e₆₃ : ∀ k, (∀ k₀, k ≠ .lk k₀) → (∀ k₀, k ≠ .un k₀) → S₆ k = S₃ k := by
      intro k h1 h2
      rw [h₆o k h1, h₅k k (fun e => h2 _ e) (fun e => h1 _ e), hf₄ _ (un_frame _ h2)]
    have e₃₁ : ∀ k, k ≠ .J → k ≠ .J2 → k ≠ .un .A → S₃ k = S₁ k :=
      fun k h1 h2 h3 => (h₃k k h1 h2).trans (h₂k k h1 h2 h3)
    have hlk : ∀ k, k ≠ .T → k ≠ .V → S₈ (.lk k) = S (.lk k) := by
      intro k h1 h2
      rw [e₈₆ _ (by simpa using h1) (by simpa using h2) (by simp) (by simp), h₆lk]
      simp [L, h2, h₅lk k h1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
      rw [e₈₆ _ (by simp) (by simp) (by simp) (by simp), e₆₃ _ (by simp) (by simp),
        e₃₁ _ (by simp) (by simp) (by simp)]
      simp [S₁]
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
      rw [h₈k _ (by simp), h₇M]
    · simp only [update_self]
      rw [e₈₆ _ (by simp) (by simp) (by simp) (by simp), e₆₃ _ (by simp) (by simp), h₃J, h₂J]
      simp [cnt, List.replicate_succ]
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
      rw [e₈₆ _ (by simp) (by simp) (by simp) (by simp), e₆₃ _ (by simp) (by simp), h₃J2]
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
      rw [h₈k _ (by simp), h₇C, e₆₃ _ (by simp) (by simp), e₃₁ _ (by simp) (by simp) (by simp)]
      simp only [S₁, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne, hC, hit,
        Bool.and_comm]
      split <;> simp [cnt, List.replicate_succ]
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]; exact h₈T
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
      rw [hlk _ (by decide) (by decide), hB]
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
      rw [hlk _ (by decide) (by decide), hS]
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
      rw [hlk _ (by decide) (by decide), hA]
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
      rw [hlk _ (by decide) (by decide), hCc]
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
      rw [h₈k _ (by simp), h₇V]
    · intro k
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
      rw [e₈₆ _ (by simp) (by simp) (by simp) (by simp), h₆o _ (by simp)]
      by_cases hO : k = .O
      · subst hO; exact h₅O
      rw [h₅k _ (by simpa using hO) (by simp), h₄un]
      by_cases hk : k = .A ∨ k = .H ∨ k = .T ∨ k = .X
      · rcases hk with rfl | rfl | rfl | rfl
        · exact hA₄
        · exact hH₄
        · exact hT₄
        · exact hX₄
      · push Not at hk
        obtain ⟨h1, h2, h3, h4⟩ := hk
        rw [hk₄ k h1 h2 h3 hO h4]
        exact h₃un k h1

/-! ### All positions -/

/-- The number of counted positions among `ws`, the first at index `j`. -/
private def countSel (es : List Ent) : List Bool → ℕ → ℕ
  | [], _ => 0
  | b :: ws, j => hit es b j + countSel es ws (j + 1)

private theorem loop (es : List Ent) :
    ∀ (ws : List Bool) (j c : ℕ) (v : Bool) (S : ∀ k, List (Γ k)),
    Inv es ws j c S →
    ∃ (v' : Bool) (S' : ∀ k, List (Γ k)),
      RunLe prog (ws.length * cost es (j + ws.length) + 1) ⟨some .head, v, S⟩
        ⟨some .done, v', S'⟩ ∧
      Inv es [] (j + ws.length) (c + countSel es ws j) S' := by
  intro ws
  induction ws with
  | nil =>
    intro j c v S h
    exact ⟨false, S, (head_nil h.1).le (by simp), by simpa [countSel] using h⟩
  | cons b ws ih =>
    intro j c v S h
    obtain ⟨v₁, S₁, r₁, h₁⟩ := iter es b ws j c v S h
    obtain ⟨v₂, S₂, r₂, h₂⟩ := ih (j + 1) (c + hit es b j) v₁ S₁ h₁
    refine ⟨v₂, S₂, (r₁.trans r₂).mono ?_, ?_⟩
    · have e : j + 1 + ws.length = j + (ws.length + 1) := by omega
      rw [e]
      have hc : cost es j ≤ cost es (j + (ws.length + 1)) := by unfold cost; omega
      simp only [List.length_cons, Nat.succ_mul]
      omega
    · have e : j + 1 + ws.length = j + (ws.length + 1) := by omega
      simpa [countSel, e, Nat.add_assoc] using h₂

/-! ### Semantics for the table of `S` -/

/-- The lookup table whose keys are the elements of `S`, each with value `true`. -/
private def keysTable (S : List ℕ) : List Ent :=
  S.map fun s => (Computability.encodeNat s, some true)

private theorem liveVal_keysTable (S : List ℕ) (j : ℕ) :
    liveVal (keysTable S) (Computability.encodeNat j) = decide (j ∈ S) := by
  induction S with
  | nil => rfl
  | cons s S ih =>
    by_cases h : s = j
    · subst h; simp [liveVal, keysTable]
    · have hn : Computability.encodeNat s ≠ Computability.encodeNat j :=
        fun e => h (encodeNat_inj.1 e)
      simpa [liveVal, keysTable, hn, Ne.symm h] using ih

private theorem countSel_keysTable (S : List ℕ) : ∀ (ws : List Bool) (j : ℕ),
    countSel (keysTable S) ws j =
      (List.range ws.length).countP fun i => ws.getD i false && decide (j + i ∈ S) := by
  intro ws
  induction ws with
  | nil => intro j; rfl
  | cons b ws ih =>
    intro j
    rw [countSel, ih, List.length_cons, List.range_succ_eq_map, List.countP_cons,
      List.countP_map, hit, liveVal_keysTable]
    have e : ∀ i, j + 1 + i = j + (i + 1) := fun i => by omega
    simp only [Function.comp_def, List.getD_cons_succ, e, List.getD_cons_zero, Nat.add_zero]
    split <;> simp_all [Nat.add_comm]

/-- **The positional side-condition counter.** Started with the witness bits `ws` (one per
position, position `0` on top), the table of `S` on the lookup's table stack, and every other
stack empty, the machine halts within `|ws| · cost + 1` steps with the count stack holding one
mark per position `i < |ws|` whose witness bit is set and with `i ∈ S`, and with the table
restored. -/
private theorem run (S : List ℕ) (ws : List Bool) (St : ∀ k, List (Γ k)) (hP : St .P = ws)
    (hB : St (.lk .B) = tblStk (keysTable S))
    (hE : ∀ k, k ≠ .P → k ≠ .lk .B → St k = []) :
    ∃ (v' : Bool) (S' : ∀ k, List (Γ k)),
      RunLe prog (ws.length * cost (keysTable S) ws.length + 1) ⟨some .head, false, St⟩
        ⟨some .done, v', S'⟩ ∧
      S' .Cnt = cnt true ((List.range ws.length).countP
        fun i => ws.getD i false && decide (i ∈ S)) ∧
      S' (.lk .B) = tblStk (keysTable S) ∧ S' .P = [] ∧ S' .J = cnt true ws.length := by
  have hInv : Inv (keysTable S) ws 0 0 St :=
    ⟨hP, hE _ (by simp) (by simp), hE _ (by simp) (by simp), hE _ (by simp) (by simp),
      hE _ (by simp) (by simp), hE _ (by simp) (by simp), hB, hE _ (by simp) (by simp),
      hE _ (by simp) (by simp), hE _ (by simp) (by simp), hE _ (by simp) (by simp),
      fun k => hE _ (by simp) (by simp)⟩
  obtain ⟨v', S', r, h⟩ := loop (keysTable S) ws 0 0 false St hInv
  refine ⟨v', S', by simpa using r, ?_, h.2.2.2.2.2.2.1, h.1, by simpa using h.2.2.1⟩
  rw [h.2.2.2.2.1, countSel_keysTable]
  simp

/-- The count for the one-key table of `a₀` is `1` exactly when `a₀` is a position and its
witness bit is set; this is the distinguished-position side condition. -/
private theorem countP_single (a₀ : ℕ) (ws : List Bool) :
    (List.range ws.length).countP (fun i => ws.getD i false && decide (i ∈ [a₀])) = 1 ↔
      a₀ < ws.length ∧ ws.getD a₀ false = true := by
  have hc : (List.range ws.length).countP (fun i => ws.getD i false && decide (i ∈ [a₀])) =
      (List.range ws.length).countP (fun i => ws.getD a₀ false && decide (i = a₀)) := by
    apply List.countP_congr
    intro i _
    by_cases h : i = a₀
    · subst h; simp
    · simp [h]
  rw [hc]
  cases hw : ws.getD a₀ false
  · simp
  · simp only [Bool.true_and, and_true]
    rw [show (List.range ws.length).countP (fun i => decide (i = a₀)) =
        (List.range ws.length).count a₀ from List.countP_congr (fun i _ => by simp)]
    by_cases ha : a₀ < ws.length
    · simp [List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 ha), ha]
    · have h0 : (List.range ws.length).count a₀ = 0 :=
        List.count_eq_zero_of_not_mem (by simpa using ha)
      simp [h0, ha]

/-! ### Arbitrary key lists -/

/-- The lookup table whose keys are the bit lists `qs`, each with value `true`. -/
private def keysOf (qs : List (List Bool)) : List Ent := qs.map fun q => (q, some true)

private theorem liveVal_keysOf (qs : List (List Bool)) (q : List Bool) :
    liveVal (keysOf qs) q = decide (q ∈ qs) := by
  induction qs with
  | nil => rfl
  | cons r qs ih =>
    by_cases h : r = q
    · subst h; simp [liveVal, keysOf]
    · simpa [liveVal, keysOf, h, Ne.symm h] using ih

private theorem countSel_keysOf (qs : List (List Bool)) : ∀ (ws : List Bool) (j : ℕ),
    countSel (keysOf qs) ws j =
      (List.range ws.length).countP fun i =>
        ws.getD i false && decide (Computability.encodeNat (j + i) ∈ qs) := by
  intro ws
  induction ws with
  | nil => intro j; rfl
  | cons b ws ih =>
    intro j
    rw [countSel, ih, List.length_cons, List.range_succ_eq_map, List.countP_cons,
      List.countP_map, hit, liveVal_keysOf]
    have e : ∀ i, j + 1 + i = j + (i + 1) := fun i => by omega
    simp only [Function.comp_def, List.getD_cons_succ, e, List.getD_cons_zero, Nat.add_zero]
    split <;> simp_all [Nat.add_comm]

/-- **The counter for an arbitrary key list.** As `run`, for the table of the bit lists `qs`;
position `i` is counted when its witness bit is set and `encodeNat i ∈ qs`. -/
private theorem run_keys (qs : List (List Bool)) (ws : List Bool) (St : ∀ k, List (Γ k))
    (hP : St .P = ws) (hB : St (.lk .B) = tblStk (keysOf qs))
    (hE : ∀ k, k ≠ .P → k ≠ .lk .B → St k = []) :
    ∃ (v' : Bool) (S' : ∀ k, List (Γ k)),
      RunLe prog (ws.length * cost (keysOf qs) ws.length + 1) ⟨some .head, false, St⟩
        ⟨some .done, v', S'⟩ ∧
      S' .Cnt = cnt true ((List.range ws.length).countP
        fun i => ws.getD i false && decide (Computability.encodeNat i ∈ qs)) := by
  have hInv : Inv (keysOf qs) ws 0 0 St :=
    ⟨hP, hE _ (by simp) (by simp), hE _ (by simp) (by simp), hE _ (by simp) (by simp),
      hE _ (by simp) (by simp), hE _ (by simp) (by simp), hB, hE _ (by simp) (by simp),
      hE _ (by simp) (by simp), hE _ (by simp) (by simp), hE _ (by simp) (by simp),
      fun k => hE _ (by simp) (by simp)⟩
  obtain ⟨v', S', r, h⟩ := loop (keysOf qs) ws 0 0 false St hInv
  refine ⟨v', S', by simpa using r, ?_⟩
  rw [h.2.2.2.2.1, countSel_keysOf]
  simp

/-- The table of `qs` has one symbol per key bit plus one marker per key. -/
private theorem tblStk_keysOf_length (qs : List (List Bool)) :
    (tblStk (keysOf qs)).length = (qs.map fun q => q.length + 1).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [tblStk, keysOf, List.map_cons, List.flatMap_cons, List.reverse_append,
      List.length_append, List.length_reverse, entToks, List.length_map, List.length_singleton,
      List.sum_cons] at ih ⊢
    rw [ih]; omega

end Side

/-! ## The side-condition decider -/

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.Karp Cslib.Complexity.SatVerifier
open Cslib.Complexity.PolynomialEncoding
open Side (keysOf)


/-- The comparator as a component on three Boolean stacks. -/
private inductive CK | a | b | o
  deriving DecidableEq

/-- Comparator labels. -/
private inductive CLab | run | done
  deriving DecidableEq

/-- The comparator program. -/
private def cprog : CLab → TM2.Stmt (fun _ : CK => Bool) CLab Bool
  | .run => Comparator.zipDigits .a .b .o Comparator.compareDigit .run .done
  | .done => .halt

/-- Reading phases: the unary length, the witness, `a₀`, `K`, and the keys (inside a key or
not). -/
private inductive Phase | N | W | A | K | S (mid : Bool)
  deriving DecidableEq

/-- Stacks: the input, the unary length, the witness buffer, the bits of `K` (as read and
reversed), the result, the comparator's output, two copies of the counter's stacks and the
converter's stacks. -/
private inductive K
  | inp | nn | wt | ka | kr | res | co
  | s1 (k : Side.K) | s2 (k : Side.K) | u (k : EmitSS.K)
  deriving DecidableEq

/-- Alphabets. -/
@[reducible] private def Γ : K → Type
  | .s1 k => Side.Γ k
  | .s2 k => Side.Γ k
  | .u k => EmitSS.Γ k
  | _ => Bool

/-- Labels. -/
private inductive Lab
  | rd (ph : Phase) | rd0 (ph : Phase) | rd1 (ph : Phase)
  | lw | mvK | s1 (l : Side.Lab) | s2 (l : Side.Lab) | chk | mvC | u (l : UnaryNat.Lab)
  | cmp0 | c (l : CLab) | fin | acc | rej | done
  deriving DecidableEq

private def s1Emb : SEmb Side.Γ Γ := ⟨K.s1, fun _ _ h => K.s1.inj h, fun _ => Equiv.refl _⟩
private def s2Emb : SEmb Side.Γ Γ := ⟨K.s2, fun _ _ h => K.s2.inj h, fun _ => Equiv.refl _⟩
private def uEmb : SEmb EmitSS.Γ Γ := ⟨K.u, fun _ _ h => K.u.inj h, fun _ => Equiv.refl _⟩

private def cKey : CK → K
  | .a => .kr
  | .b => .u .O
  | .o => .co

private def cEmb : SEmb (fun _ : CK => Bool) Γ where
  e := cKey
  inj x y h := by cases x <;> cases y <;> cases h <;> rfl
  ι k := match k with
    | .a => Equiv.refl Bool
    | .b => Equiv.refl Bool
    | .o => Equiv.refl Bool

private def s1Label : Side.Lab → Lab
  | .done => .s2 .head
  | l => .s1 l

private def s2Label : Side.Lab → Lab
  | .done => .chk
  | l => .s2 l

private def uLabel : UnaryNat.Lab → Lab
  | .done => .cmp0
  | l => .u l

private def cLabel : CLab → Lab
  | .done => .fin
  | l => .c l

/-- What to do at the end of the input. -/
private def endAct : Phase → TM2.Stmt Γ Lab Bool
  | .S false => .goto fun _ => .lw
  | _ => .goto fun _ => .rej

/-- What to do with a payload bit (held in the state). -/
private def bitAct : Phase → TM2.Stmt Γ Lab Bool
  | .N => .goto fun _ => .rej
  | .W => .push .wt (fun s => s) <| .goto fun _ => .rd .W
  | .A => .push (.s2 (.lk .B)) (fun s => Sym.bit s) <| .goto fun _ => .rd .A
  | .K => .push .ka (fun s => s) <| .goto fun _ => .rd .K
  | .S _ => .push (.s1 (.lk .B)) (fun s => Sym.bit s) <| .goto fun _ => .rd (.S true)

/-- What to do with a mark. -/
private def markAct : Phase → TM2.Stmt Γ Lab Bool
  | .N => .push .nn (fun _ => true) <| .goto fun _ => .rd .N
  | .S _ => .push (.s1 (.lk .B)) (fun _ => Sym.val true) <| .goto fun _ => .rd (.S false)
  | _ => .goto fun _ => .rej

/-- What to do with a separator. -/
private def sepAct : Phase → TM2.Stmt Γ Lab Bool
  | .N => .goto fun _ => .rd .W
  | .W => .goto fun _ => .rd .A
  | .A => .push (.s2 (.lk .B)) (fun _ => Sym.val true) <| .goto fun _ => .rd .K
  | .K => .goto fun _ => .rd (.S false)
  | .S _ => .goto fun _ => .rej

/-- The program. -/
private def prog : Lab → TM2.Stmt Γ Lab Bool
  | .rd ph => .peek .inp (fun _ o => o.isSome) <| .branch id
      (.pop .inp (fun (_ : Bool) (o : Option Bool) => o.getD false) <|
        .branch id (.goto fun _ => .rd1 ph) (.goto fun _ => .rd0 ph))
      (endAct ph)
  | .rd0 ph => .peek .inp (fun _ o => o.isSome) <| .branch id
      (.pop .inp (fun (_ : Bool) (o : Option Bool) => o.getD false) (bitAct ph))
      (.goto fun _ => .rej)
  | .rd1 ph => .peek .inp (fun _ o => o.isSome) <| .branch id
      (.pop .inp (fun (_ : Bool) (o : Option Bool) => o.getD false) <|
        .branch id (markAct ph) (sepAct ph))
      (.goto fun _ => .rej)
  | .lw => .peek .wt (fun _ o => o.isSome) <| .branch id
      (.peek .nn (fun _ o => o.isSome) <| .branch id
        (.pop .nn (fun s _ => s) <|
          .pop .wt (fun (_ : Bool) (o : Option Bool) => o.getD false) <|
          .push (.s1 .P) (fun s => s) <| .push (.s2 .P) (fun s => s) <| .goto fun _ => .lw)
        (.goto fun _ => .rej))
      (.peek .nn (fun _ o => o.isSome) <| .branch id
        (.goto fun _ => .rej) (.goto fun _ => .mvK))
  | .mvK => moveB (Γ := Γ) .ka .kr some id .mvK (.s1 .head)
  | .s1 l => mapS s1Emb s1Label (Side.prog l)
  | .s2 l => mapS s2Emb s2Label (Side.prog l)
  | .chk => .peek (.s2 .Cnt) (fun _ o => o.isSome) <| .branch id
      (.pop (.s2 .Cnt) (fun s _ => s) <| .peek (.s2 .Cnt) (fun _ o => o.isSome) <|
        .branch id (.goto fun _ => .rej) (.goto fun _ => .mvC))
      (.goto fun _ => .rej)
  | .mvC => moveB (Γ := Γ) (.s1 .Cnt) (.u .A) some (fun _ => EmitSS.U) .mvC (.u (.emit .hv))
  | .u l => mapS uEmb uLabel (UnaryNat.prog false l)
  | .cmp0 => .load (fun _ => false) <| .goto fun _ => .c .run
  | .c l => mapS cEmb cLabel (cprog l)
  | .fin => .branch id (.goto fun _ => .rej) (.goto fun _ => .acc)
  | .acc => .push .res (fun _ => true) <| .goto fun _ => .done
  | .rej => .push .res (fun _ => false) <| .goto fun _ => .done
  | .done => .halt

private theorem embeds_s1 : Embeds s1Emb s1Label Side.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem embeds_s2 : Embeds s2Emb s2Label Side.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem embeds_u : Embeds uEmb uLabel (UnaryNat.prog false) prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem embeds_c : Embeds cEmb cLabel cprog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

/-! ### Reading the packed input -/

/-- The data read so far. -/
private structure Store where
  n : ℕ
  wt : List Bool
  ab : List Bool
  ka : List Bool
  qs : List (List Bool)
  cur : List Bool

/-- The reading phases as a function: the store after reading the rest of the input, or `none`
if the format is violated. -/
private def readAll : Phase → List Bool → Store → Option Store
  | .S m, [], st => if m then none else some st
  | .N, [], _ | .W, [], _ | .A, [], _ | .K, [], _ => none
  | _, [_], _ => none
  | .N, false :: _ :: _, _ => none
  | .W, false :: b :: r, st => readAll .W r { st with wt := b :: st.wt }
  | .A, false :: b :: r, st => readAll .A r { st with ab := st.ab ++ [b] }
  | .K, false :: b :: r, st => readAll .K r { st with ka := b :: st.ka }
  | .S _, false :: b :: r, st => readAll (.S true) r { st with cur := st.cur ++ [b] }
  | .N, true :: true :: r, st => readAll .N r { st with n := st.n + 1 }
  | .S _, true :: true :: r, st =>
    readAll (.S false) r { st with qs := st.qs ++ [st.cur], cur := [] }
  | .W, true :: true :: _, _ | .A, true :: true :: _, _ | .K, true :: true :: _, _ => none
  | .N, true :: false :: r, st => readAll .W r st
  | .W, true :: false :: r, st => readAll .A r st
  | .A, true :: false :: r, st => readAll .K r st
  | .K, true :: false :: r, st => readAll (.S false) r st
  | .S _, true :: false :: _, _ => none

/-- Whether the separator after `a₀` has been read. -/
private def aDone : Phase → Bool
  | .N | .W | .A => false
  | _ => true

/-- The second table stack in a phase. -/
private def tb2 (ph : Phase) (st : Store) : List Sym :=
  if aDone ph then tblStk (keysOf [st.ab]) else (st.ab.map Sym.bit).reverse

/-- The first table stack. -/
private def tb1 (st : Store) : List Sym := (st.cur.map Sym.bit).reverse ++ tblStk (keysOf st.qs)

/-- The stacks the reading phases write. -/
private def Tracked (k : K) : Prop :=
  k = .inp ∨ k = .nn ∨ k = .wt ∨ k = .ka ∨ k = .s2 (.lk .B) ∨ k = .s1 (.lk .B)

/-- The tracked stacks hold the store. -/
private def Holds (ph : Phase) (x : List Bool) (st : Store) (S : ∀ k, List (Γ k)) : Prop :=
  S .inp = x ∧ S .nn = cnt true st.n ∧ S .wt = st.wt ∧ S .ka = st.ka ∧
    S (.s2 (.lk .B)) = tb2 ph st ∧ S (.s1 (.lk .B)) = tb1 st

private theorem readAll_cur : ∀ (x : List Bool) (ph : Phase) (st st' : Store),
    readAll ph x st = some st' → (ph ≠ .S true → st.cur = []) → st'.cur = [] := by
  intro x
  induction x using List.twoStepInduction with
  | nil =>
    intro ph st st' h hc
    cases ph with
    | S m => cases m <;> simp_all [readAll]
    | _ => simp [readAll] at h
  | singleton b => intro ph st st' h _; cases ph <;> simp [readAll] at h
  | cons_cons b₁ b₂ r ih _ =>
    intro ph st st' h hc
    cases b₁ <;> cases b₂ <;> cases ph <;> simp only [readAll, reduceCtorEq] at h <;>
      first
      | exact ih _ _ _ h (fun h' => absurd rfl h')
      | exact ih _ _ _ h (fun _ => rfl)
      | exact ih _ _ _ h (fun _ => hc (by decide))

/-- The conclusion of the reading lemma for an input `x` from phase `ph`. -/
private def ReadOK (ph : Phase) (x : List Bool) (st : Store) (v : Bool) (S : ∀ k, List (Γ k)) :
    Prop :=
  ∃ (v' : Bool) (S' : ∀ k, List (Γ k)),
    RunLe prog (x.length + 2) ⟨some (.rd ph), v, S⟩
      ⟨some (if (readAll ph x st).isSome then .lw else .rej), v', S'⟩ ∧
    (∀ k, ¬ Tracked k → S' k = S k) ∧
    ∀ st', readAll ph x st = some st' → Holds (.S false) [] st' S'

private theorem two_steps (ph : Phase) (b₁ b₂ : Bool) (r : List Bool) (v : Bool)
    (S : ∀ k, List (Γ k)) (h : S .inp = b₁ :: b₂ :: r) :
    Run prog 2 ⟨some (.rd ph), v, S⟩
      (TM2.stepAux (if b₁ then .branch id (markAct ph) (sepAct ph) else bitAct ph) b₂
        (update S .inp r)) := by
  have h₁ : TM2.step prog ⟨some (.rd ph), v, S⟩ =
      some ⟨some (if b₁ then .rd1 ph else .rd0 ph), b₁, update S .inp (b₂ :: r)⟩ := by
    cases b₁ <;> simp [TM2.step, prog, TM2.stepAux, h]
  refine Run.head h₁ (Run.single ?_)
  cases b₁ <;> simp [prog, TM2.stepAux]

private theorem cont {ph ph' : Phase} {st st' : Store} {b₁ b₂ : Bool} {r : List Bool} {v w : Bool}
    {S S₁ : ∀ k, List (Γ k)}
    (hstep : Run prog 2 ⟨some (.rd ph), v, S⟩ ⟨some (.rd ph'), w, S₁⟩)
    (hread : readAll ph (b₁ :: b₂ :: r) st = readAll ph' r st')
    (hfr : ∀ k, ¬ Tracked k → S₁ k = S k) (hok : ReadOK ph' r st' w S₁) :
    ReadOK ph (b₁ :: b₂ :: r) st v S := by
  obtain ⟨v', S', hr, hf, hh⟩ := hok
  refine ⟨v', S', ?_, fun k hk => (hf k hk).trans (hfr k hk), fun st'' h => hh st'' (hread ▸ h)⟩
  rw [hread]
  exact ((hstep.le le_rfl).trans hr).mono (by simp; omega)

private theorem stop {ph : Phase} {st : Store} {x : List Bool} {v w : Bool} {n : ℕ}
    {S S₁ : ∀ k, List (Γ k)} (hstep : Run prog n ⟨some (.rd ph), v, S⟩ ⟨some .rej, w, S₁⟩)
    (hn : n ≤ x.length + 2) (hread : readAll ph x st = none)
    (hfr : ∀ k, ¬ Tracked k → S₁ k = S k) : ReadOK ph x st v S :=
  ⟨w, S₁, by rw [hread]; exact hstep.le hn, hfr, fun _ h => by rw [hread] at h; cases h⟩

private theorem tracked_ne {k : K} (hk : ¬ Tracked k) :
    k ≠ .inp ∧ k ≠ .nn ∧ k ≠ .wt ∧ k ≠ .ka ∧ k ≠ .s2 (.lk .B) ∧ k ≠ .s1 (.lk .B) := by
  simp only [Tracked, not_or] at hk
  exact hk

private theorem read_run : ∀ (x : List Bool) (ph : Phase) (st : Store) (v : Bool)
    (S : ∀ k, List (Γ k)), Holds ph x st S → ReadOK ph x st v S := by
  intro x
  induction x using List.twoStepInduction with
  | nil =>
    intro ph st v S h
    have hi : S .inp = [] := h.1
    cases ph with
    | S m =>
      cases m
      · refine ⟨false, S, ?_, fun _ _ => rfl, fun st' h' => ?_⟩
        · simp only [readAll, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
          exact (Run.single (by simp [prog, TM2.stepAux, hi, endAct])).le (by simp)
        · simp only [readAll, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h'
          subst h'
          exact h
      · refine stop (n := 1) (S₁ := S) (w := false) ?_ (by simp) (by simp [readAll])
          (fun _ _ => rfl)
        exact Run.single (by simp [prog, TM2.stepAux, hi, endAct])
    | _ =>
      refine stop (n := 1) (S₁ := S) (w := false) ?_ (by simp) (by simp [readAll])
        (fun _ _ => rfl)
      exact Run.single (by simp [prog, TM2.stepAux, hi, endAct])
  | singleton b =>
    intro ph st v S h
    have hi : S .inp = [b] := h.1
    have h₁ : TM2.step prog ⟨some (.rd ph), v, S⟩ =
        some ⟨some (if b then .rd1 ph else .rd0 ph), b, update S .inp []⟩ := by
      cases b <;> simp [TM2.step, prog, TM2.stepAux, hi]
    refine stop (n := 2) (S₁ := update S .inp []) (w := false) (Run.head h₁ (Run.single ?_))
      (by simp) (by cases ph <;> simp [readAll]) (fun k hk => by simp [(tracked_ne hk).1])
    cases b <;> simp [prog, TM2.stepAux]
  | cons_cons b₁ b₂ r ih _ =>
    intro ph st v S h
    obtain ⟨hi, hn, hw, hk, h2, h1⟩ := h
    have hs := two_steps ph b₁ b₂ r v S hi
    have fr : ∀ (k₀ : K) (l : List (Γ k₀)), Tracked k₀ → ∀ k, ¬ Tracked k →
        update (update S .inp r) k₀ l k = S k := by
      intro k₀ l hk₀ k hk
      have hne : k ≠ k₀ := fun e => hk (e ▸ hk₀)
      simp [hne, (tracked_ne hk).1]
    have fr0 : ∀ k, ¬ Tracked k → update S .inp r k = S k :=
      fun k hk => by simp [(tracked_ne hk).1]
    cases b₁
    · cases ph with
      | N =>
        simp only [bitAct, TM2.stepAux, Bool.false_eq_true, ↓reduceIte] at hs
        exact stop hs (by simp) (by simp [readAll]) fr0
      | W =>
        simp only [bitAct, TM2.stepAux, Bool.false_eq_true, ↓reduceIte] at hs
        refine cont (st' := { st with wt := b₂ :: st.wt }) hs (by simp [readAll])
          (fr _ _ (by simp [Tracked])) (ih _ _ _ _ ?_)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hn, hw, hk, h2, h1, tb2, tb1, aDone]
      | A =>
        simp only [bitAct, TM2.stepAux, Bool.false_eq_true, ↓reduceIte] at hs
        refine cont (st' := { st with ab := st.ab ++ [b₂] }) hs (by simp [readAll])
          (fr _ _ (by simp [Tracked])) (ih _ _ _ _ ?_)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hn, hw, hk, h2, h1, tb2, tb1, aDone]
      | K =>
        simp only [bitAct, TM2.stepAux, Bool.false_eq_true, ↓reduceIte] at hs
        refine cont (st' := { st with ka := b₂ :: st.ka }) hs (by simp [readAll])
          (fr _ _ (by simp [Tracked])) (ih _ _ _ _ ?_)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hn, hw, hk, h2, h1, tb2, tb1, aDone]
      | S m =>
        simp only [bitAct, TM2.stepAux, Bool.false_eq_true, ↓reduceIte] at hs
        refine cont (st' := { st with cur := st.cur ++ [b₂] }) hs (by simp [readAll])
          (fr _ _ (by simp [Tracked])) (ih _ _ _ _ ?_)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hn, hw, hk, h2, h1, tb2, tb1, aDone]
    · cases b₂
      · cases ph with
        | N =>
          simp only [sepAct, TM2.stepAux, ↓reduceIte, id] at hs
          refine cont (st' := st) hs (by simp [readAll]) fr0 (ih _ _ _ _ ?_)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hn, hw, hk, h2, h1, tb2, tb1, aDone]
        | W =>
          simp only [sepAct, TM2.stepAux, ↓reduceIte, id] at hs
          refine cont (st' := st) hs (by simp [readAll]) fr0 (ih _ _ _ _ ?_)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hn, hw, hk, h2, h1, tb2, tb1, aDone]
        | A =>
          simp only [sepAct, TM2.stepAux, ↓reduceIte, id] at hs
          refine cont (st' := st) hs (by simp [readAll]) (fr _ _ (by simp [Tracked]))
            (ih _ _ _ _ ?_)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [hn, hw, hk, h2, h1, tb2, tb1, aDone, keysOf, tblStk, entToks, markOf]
        | K =>
          simp only [sepAct, TM2.stepAux, ↓reduceIte, id] at hs
          refine cont (st' := st) hs (by simp [readAll]) fr0 (ih _ _ _ _ ?_)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hn, hw, hk, h2, h1, tb2, tb1, aDone]
        | S m =>
          simp only [sepAct, TM2.stepAux, ↓reduceIte, id] at hs
          exact stop hs (by simp) (by simp [readAll]) fr0
      · cases ph with
        | N =>
          simp only [markAct, TM2.stepAux, ↓reduceIte, id] at hs
          refine cont (st' := { st with n := st.n + 1 }) hs (by simp [readAll])
            (fr _ _ (by simp [Tracked])) (ih _ _ _ _ ?_)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [hn, hw, hk, h2, h1, tb2, tb1, aDone, cnt, List.replicate_succ]
        | W =>
          simp only [markAct, TM2.stepAux, ↓reduceIte, id] at hs
          exact stop hs (by simp) (by simp [readAll]) fr0
        | A =>
          simp only [markAct, TM2.stepAux, ↓reduceIte, id] at hs
          exact stop hs (by simp) (by simp [readAll]) fr0
        | K =>
          simp only [markAct, TM2.stepAux, ↓reduceIte, id] at hs
          exact stop hs (by simp) (by simp [readAll]) fr0
        | S m =>
          simp only [markAct, TM2.stepAux, ↓reduceIte, id] at hs
          refine cont (st' := { st with qs := st.qs ++ [st.cur], cur := [] }) hs
            (by simp [readAll]) (fr _ _ (by simp [Tracked])) (ih _ _ _ _ ?_)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [hn, hw, hk, h2, h1, tb2, tb1, aDone, keysOf, tblStk, entToks, markOf]

/-! ### After reading -/

/-- Checking the witness length while moving the witness to both counters. -/
private theorem lw_run : ∀ (wt : List Bool) (m : ℕ) (v : Bool) (S : ∀ k, List (Γ k)),
    S .wt = wt → S .nn = cnt true m →
    ∃ (v' : Bool) (S' : ∀ k, List (Γ k)),
      RunLe prog (wt.length + 1) ⟨some .lw, v, S⟩
        ⟨some (if wt.length = m then .mvK else .rej), v', S'⟩ ∧
      S' .res = S .res ∧
      (wt.length = m → S' .wt = [] ∧ S' .nn = [] ∧
        S' (.s1 .P) = wt.reverse ++ S (.s1 .P) ∧ S' (.s2 .P) = wt.reverse ++ S (.s2 .P) ∧
        ∀ k, k ≠ .wt → k ≠ .nn → k ≠ .s1 .P → k ≠ .s2 .P → S' k = S k) := by
  intro wt
  induction wt with
  | nil =>
    intro m v S hw hn
    cases m with
    | zero =>
      have hn' : S .nn = [] := hn
      exact ⟨false, S, (Run.single (by simp [prog, TM2.stepAux, hw, hn'])).le (by simp),
        rfl, fun _ => ⟨hw, hn', by simp, by simp, fun _ _ _ _ _ => rfl⟩⟩
    | succ m =>
      have hn' : S .nn = true :: cnt true m := hn
      exact ⟨true, S, (Run.single (by simp [prog, TM2.stepAux, hw, hn'])).le (by simp),
        rfl, fun h => by simp at h⟩
  | cons b t ih =>
    intro m v S hw hn
    cases m with
    | zero =>
      have hn' : S .nn = [] := hn
      refine ⟨false, S, (Run.single (by simp [prog, TM2.stepAux, hw, hn'])).le (by simp),
        rfl, fun h => by simp at h⟩
    | succ m =>
      have hn' : S .nn = true :: cnt true m := hn
      let S₁ := update (update (update (update S .nn (cnt true m)) .wt t) (.s1 .P)
        (b :: S (.s1 .P))) (.s2 .P) (b :: S (.s2 .P))
      have h₁ : TM2.step prog ⟨some .lw, v, S⟩ = some ⟨some .lw, b, S₁⟩ := by
        simp [TM2.step, prog, TM2.stepAux, hw, hn', S₁]
      obtain ⟨v', S', r, hres, hh⟩ := ih m b S₁ (by simp [S₁]) (by simp [S₁])
      refine ⟨v', S', ?_, by rw [hres]; simp [S₁], fun h => ?_⟩
      · have e' : (if (b :: t).length = m + 1 then Lab.mvK else Lab.rej) =
            (if t.length = m then Lab.mvK else Lab.rej) := by simp
        rw [e']
        exact (((Run.head h₁ (Run.zero _)).le le_rfl).trans r).mono (by simp; omega)
      · obtain ⟨h₁w, h₁n, h₁p, h₂p, hk⟩ := hh (by simpa using h)
        refine ⟨h₁w, h₁n, ?_, ?_, fun k k1 k2 k3 k4 => ?_⟩
        · rw [h₁p]; simp [S₁]
        · rw [h₂p]; simp [S₁]
        · rw [hk k k1 k2 k3 k4]; simp [S₁, k1, k2, k3, k4]

/-! ### Running a counter copy -/

/-- The count of selected positions whose binary name is a key. -/
private def selKeys (qs : List (List Bool)) (ws : List Bool) : ℕ :=
  (List.range ws.length).countP fun i =>
    ws.getD i false && decide (Computability.encodeNat i ∈ qs)

/-- The counter from any state. -/
private theorem side_run (qs : List (List Bool)) (ws : List Bool) (v : Bool)
    (St : ∀ k, List (Side.Γ k))
    (hP : St .P = ws) (hB : St (.lk .B) = tblStk (keysOf qs))
    (hE : ∀ k, k ≠ .P → k ≠ .lk .B → St k = []) :
    ∃ (v' : Bool) (S' : ∀ k, List (Side.Γ k)),
      RunLe Side.prog (ws.length *
          Side.cost (keysOf qs) ws.length + 1)
        ⟨some .head, v, St⟩ ⟨some .done, v', S'⟩ ∧ S' .Cnt = cnt true (selKeys qs ws) := by
  open Side in
  have hInv : Inv (keysOf qs) ws 0 0 St :=
    ⟨hP, hE _ (by simp) (by simp), hE _ (by simp) (by simp), hE _ (by simp) (by simp),
      hE _ (by simp) (by simp), hE _ (by simp) (by simp), hB, hE _ (by simp) (by simp),
      hE _ (by simp) (by simp), hE _ (by simp) (by simp), hE _ (by simp) (by simp),
      fun k => hE _ (by simp) (by simp)⟩
  obtain ⟨v', S', r, h⟩ :=
    Side.loop (keysOf qs) ws 0 0 v St hInv
  refine ⟨v', S', by simpa using r, ?_⟩
  rw [h.2.2.2.2.1, Side.countSel_keysOf]
  simp [selKeys]

/-! ### From the key transfer to the answer -/

/-- The answer of the final phases. -/
private def finalAnswer (kb : List Bool) (qs : List (List Bool)) (ab : List Bool) (ws : List Bool) :
    Bool :=
  let c₁ := selKeys qs ws
  decide (selKeys [ab] ws = 1) &&
    !(Comparator.scanDigits Comparator.compareDigit
      (kb.length + (Computability.encodeNat c₁).length) false kb.reverse
      (Computability.encodeNat c₁)).1

/-- The steps of the final phases. -/
private def tailCost (kb : List Bool) (qs : List (List Bool)) (ab : List Bool) (ws : List Bool) :
    ℕ :=
  kb.length + 1 +
    (ws.length * Side.cost (keysOf qs) ws.length + 1) +
    (ws.length * Side.cost (keysOf [ab]) ws.length + 1) +
    1 + (ws.length + 1) + (710 * ws.length + 306) + 1 + (kb.length + ws.length + 1) + 2

private theorem selKeys_le (qs : List (List Bool)) (ws : List Bool) :
    selKeys qs ws ≤ ws.length := by
  unfold selKeys
  exact (List.countP_le_length).trans (by simp)

private theorem tail_bound (kb : List Bool) (qs : List (List Bool)) (ab ws : List Bool) :
    ∀ n, n ≤ kb.length + 1 +
        (ws.length * Side.cost (keysOf qs) ws.length + 1) +
        (ws.length * Side.cost (keysOf [ab]) ws.length + 1) +
        1 + (selKeys qs ws + 1) + (710 * selKeys qs ws + 306) + 1 +
        (kb.length + (Computability.encodeNat (selKeys qs ws)).length + 1) + 2 →
        n ≤ tailCost kb qs ab ws := by
  intro n hn
  have h1 := selKeys_le qs ws
  have h2 := EmitSS.encodeNat_length_le (selKeys qs ws)
  unfold tailCost
  generalize ws.length * Side.cost (keysOf qs)
    ws.length = A at hn ⊢
  generalize ws.length * Side.cost (keysOf [ab])
    ws.length = B at hn ⊢
  generalize (Computability.encodeNat (selKeys qs ws)).length = E at hn h2 ⊢
  generalize selKeys qs ws = c at hn h1 h2 ⊢
  generalize ws.length = L at hn h1 ⊢
  generalize kb.length = M at hn ⊢
  linarith

private theorem tail_run (kb : List Bool) (qs : List (List Bool)) (ab ws : List Bool) (v : Bool)
    (S : ∀ k, List (Γ k)) (hka : S .ka = kb) (hkr : S .kr = []) (hco : S .co = [])
    (hres : S .res = []) (h1P : S (.s1 .P) = ws) (h1B : S (.s1 (.lk .B)) = tblStk (keysOf qs))
    (h1E : ∀ k, k ≠ .P → k ≠ .lk .B → S (.s1 k) = [])
    (h2P : S (.s2 .P) = ws) (h2B : S (.s2 (.lk .B)) = tblStk (keysOf [ab]))
    (h2E : ∀ k, k ≠ .P → k ≠ .lk .B → S (.s2 k) = []) (hu : ∀ k, S (.u k) = []) :
    ∃ (v' : Bool) (S' : ∀ k, List (Γ k)),
      RunLe prog (tailCost kb qs ab ws) ⟨some .mvK, v, S⟩ ⟨some .done, v', S'⟩ ∧
        S' .res = [finalAnswer kb qs ab ws] := by
  -- the key bits, reversed
  obtain ⟨v₁, S₁, r₁, h₁a, h₁b, h₁o⟩ := moveB_run (M := prog) (self := .mvK) (next := .s1 .head)
    (a := .ka) (b := .kr) (d := some) (g := id) rfl (by decide) kb kb [] v S (by simp [hka])
    (by simp [IsBitBlock]) (by simp [EndsBitBlock])
  have e₁ : ∀ k, k ≠ .ka → k ≠ .kr → S₁ k = S k := h₁o
  -- the first counter
  let C₁ : ∀ k, List (Side.Γ k) := fun k => S₁ (.s1 k)
  have hag₁ : Agree s1Emb C₁ S₁ := fun k => (List.map_id _).symm
  obtain ⟨w₂, C₂, r₂, hc₂⟩ := side_run qs ws v₁ C₁ (by simp [C₁, e₁, h1P])
    (by simp [C₁, e₁, h1B]) (fun k k1 k2 => by simp [C₁, e₁, h1E k k1 k2])
  obtain ⟨S₂, r₂', hag₂, hfr₂⟩ := runLe_embed s1Label embeds_s1 r₂ hag₁
  have e₂ : ∀ k, (∀ k₀, k ≠ .s1 k₀) → S₂ k = S₁ k := fun k h => hfr₂ k (fun k₀ e => h k₀ e.symm)
  have h₂c : S₂ (.s1 .Cnt) = cnt true (selKeys qs ws) := by
    rw [show S₂ (.s1 .Cnt) = C₂ .Cnt from (hag₂ .Cnt).trans (List.map_id _), hc₂]
  -- the second counter
  let C₃ : ∀ k, List (Side.Γ k) := fun k => S₂ (.s2 k)
  have hag₃ : Agree s2Emb C₃ S₂ := fun k => (List.map_id _).symm
  obtain ⟨w₃, C₄, r₃, hc₃⟩ := side_run [ab] ws w₂ C₃ (by simp [C₃, e₂, e₁, h2P])
    (by simp [C₃, e₂, e₁, h2B]) (fun k k1 k2 => by simp [C₃, e₂, e₁, h2E k k1 k2])
  obtain ⟨S₃, r₃', hag₄, hfr₃⟩ := runLe_embed s2Label embeds_s2 r₃ hag₃
  have e₃ : ∀ k, (∀ k₀, k ≠ .s2 k₀) → S₃ k = S₂ k := fun k h => hfr₃ k (fun k₀ e => h k₀ e.symm)
  have h₃c : S₃ (.s2 .Cnt) = cnt true (selKeys [ab] ws) := by
    rw [show S₃ (.s2 .Cnt) = C₄ .Cnt from (hag₄ .Cnt).trans (List.map_id _), hc₃]
  have h₃res : S₃ .res = [] := by
    rw [e₃ .res (by simp), e₂ .res (by simp), e₁ .res (by simp) (by simp), hres]
  have hc1 := selKeys_le qs ws
  have hn1 := EmitSS.encodeNat_length_le (selKeys qs ws)
  have r123 := ((r₁.le le_rfl).trans r₂').trans r₃'
  -- the check of the second count
  by_cases hc : selKeys [ab] ws = 1
  · rw [hc] at h₃c
    let S₄ := update S₃ (.s2 .Cnt) []
    have r₄ : Run prog 1 ⟨some .chk, w₃, S₃⟩ ⟨some .mvC, false, S₄⟩ :=
      Run.single (by simp [prog, TM2.stepAux, h₃c, cnt, S₄])
    -- the first count to the converter
    have h₄c : S₄ (.s1 .Cnt) = cnt true (selKeys qs ws) ++ [] := by
      simp [S₄, e₃ (.s1 .Cnt) (by simp), h₂c]
    obtain ⟨v₅, S₅, r₅, h₅a, h₅b, h₅o⟩ := moveB_run (M := prog) (self := .mvC)
      (next := .u (.emit .hv)) (a := .s1 .Cnt) (b := .u .A) (d := some) (g := fun _ => EmitSS.U)
      rfl (by decide) (cnt true (selKeys qs ws)) (cnt true (selKeys qs ws)) [] false S₄ h₄c
      (by simp [IsBitBlock]) (by simp [EndsBitBlock])
    have e₅ : ∀ k, k ≠ .s1 .Cnt → k ≠ .u .A → S₅ k = S₄ k := h₅o
    have hu₄ : ∀ k, S₄ (.u k) = [] := fun k => by
      simp [S₄, e₃ (.u k) (by simp), e₂ (.u k) (by simp), e₁ (.u k) (by simp) (by simp), hu]
    -- binary conversion
    let C₆ : ∀ k, List (EmitSS.Γ k) := fun k => S₅ (.u k)
    have hag₆ : Agree uEmb C₆ S₅ := fun k => (List.map_id _).symm
    have hC : ∀ k, k ≠ .A → C₆ k = [] := fun k hk => by
      simp only [C₆]; rw [e₅ _ (by simp) (by simpa using hk), hu₄]
    obtain ⟨w₆, U₆, r₆, hO₆, -⟩ := UnaryNat.run_raw (selKeys qs ws) [] v₅ C₆
      (by simp [C₆, h₅b, hu₄, cnt]) (hC _ (by decide)) (hC _ (by decide)) (hC _ (by decide))
      (hC _ (by decide))
    obtain ⟨S₆, r₆', hag₆', hfr₆⟩ := runLe_embed uLabel embeds_u r₆ hag₆
    have e₆ : ∀ k, (∀ k₀, k ≠ .u k₀) → S₆ k = S₅ k := fun k h => hfr₆ k (fun k₀ e => h k₀ e.symm)
    have h₆O : S₆ (.u .O) = Computability.encodeNat (selKeys qs ws) := by
      have h : S₆ (.u .O) = U₆ .O := (hag₆' .O).trans (List.map_id _)
      rw [h, hO₆, List.append_nil]
    have h₆kr : S₆ .kr = kb.reverse := by
      rw [e₆ .kr (by simp), e₅ .kr (by simp) (by simp)]
      simp [S₄, e₃ .kr (by simp), e₂ .kr (by simp), h₁b, hkr]
    have h₆co : S₆ .co = [] := by
      rw [e₆ .co (by simp), e₅ .co (by simp) (by simp)]
      simp [S₄, e₃ .co (by simp), e₂ .co (by simp), e₁ .co (by simp) (by simp), hco]
    have h₆res : S₆ .res = [] := by
      rw [e₆ .res (by simp), e₅ .res (by simp) (by simp)]; simp [S₄, h₃res]
    have r₇ : Run prog 1 ⟨some .cmp0, w₆, S₆⟩ ⟨some (.c .run), false, S₆⟩ :=
      Run.single (by simp [prog, TM2.stepAux])
    -- the comparison
    let D : CK → List Bool := fun k => match k with
      | .a => S₆ .kr
      | .b => S₆ (.u .O)
      | .o => S₆ .co
    have hagD : Agree cEmb D S₆ := fun k => by
      cases k <;> exact (List.map_id _).symm
    have hza := Comparator.zipDigits_run (M := cprog) (a := CK.a) (b := CK.b) (out := CK.o)
      (step := Comparator.compareDigit) (self := CLab.run) (done := CLab.done) rfl (by decide)
      (by decide) (by decide)
      (kb.length + (Computability.encodeNat (selKeys qs ws)).length) false D
      (by simp [D, h₆kr]) (by simp [D, h₆O])
    obtain ⟨S₈, r₈₀, -, hfr₈⟩ := runLe_embed cLabel embeds_c hza hagD
    have r₈ : RunLe prog (kb.length + (Computability.encodeNat (selKeys qs ws)).length + 1)
        ⟨some (.c .run), false, S₆⟩ ⟨some .fin, (Comparator.scanDigits Comparator.compareDigit
          (kb.length + (Computability.encodeNat (selKeys qs ws)).length) false kb.reverse
          (Computability.encodeNat (selKeys qs ws))).1, S₈⟩ := by
      have hDa : D .a = kb.reverse := h₆kr
      have hDb : D .b = Computability.encodeNat (selKeys qs ws) := h₆O
      have h := r₈₀
      simp only [hDa, hDb] at h
      exact h
    have h₈res : S₈ .res = [] := by
      rw [hfr₈ .res (fun k e => by cases k <;> simp [cEmb, cKey] at e), h₆res]
    have hfa : finalAnswer kb qs ab ws = !(Comparator.scanDigits Comparator.compareDigit
        (kb.length + (Computability.encodeNat (selKeys qs ws)).length) false kb.reverse
        (Computability.encodeNat (selKeys qs ws))).1 := by
      simp [finalAnswer, hc]
    have hbound := tail_bound kb qs ab ws
    cases hrb : (Comparator.scanDigits Comparator.compareDigit
        (kb.length + (Computability.encodeNat (selKeys qs ws)).length) false kb.reverse
        (Computability.encodeNat (selKeys qs ws))).1 with
    | true =>
      rw [hrb] at r₈
      have r₉ : Run prog 2 ⟨some .fin, true, S₈⟩ ⟨some .done, true, update S₈ .res [false]⟩ :=
        Run.head (d := ⟨some .rej, true, S₈⟩) (by simp [TM2.step, prog, TM2.stepAux])
          (Run.single (by simp [prog, TM2.stepAux, h₈res]))
      refine ⟨true, _, ((((((r123.trans (r₄.le le_rfl)).trans (r₅.le le_rfl)).trans r₆').trans
        (r₇.le le_rfl)).trans r₈).trans (r₉.le le_rfl)).mono (hbound _ (by simp)), ?_⟩
      rw [Function.update_self, hfa, hrb]; rfl
    | false =>
      rw [hrb] at r₈
      have r₉ : Run prog 2 ⟨some .fin, false, S₈⟩ ⟨some .done, false, update S₈ .res [true]⟩ :=
        Run.head (d := ⟨some .acc, false, S₈⟩) (by simp [TM2.step, prog, TM2.stepAux])
          (Run.single (by simp [prog, TM2.stepAux, h₈res]))
      refine ⟨false, _, ((((((r123.trans (r₄.le le_rfl)).trans (r₅.le le_rfl)).trans r₆').trans
        (r₇.le le_rfl)).trans r₈).trans (r₉.le le_rfl)).mono (hbound _ (by simp)), ?_⟩
      rw [Function.update_self, hfa, hrb]; rfl
  · obtain ⟨w₄, r₄⟩ : ∃ w₄, Run prog 2 ⟨some .chk, w₃, S₃⟩ ⟨some .done, w₄,
        update (if selKeys [ab] ws = 0 then S₃ else update S₃ (.s2 .Cnt)
          (cnt true (selKeys [ab] ws - 1))) .res [false]⟩ := by
      rcases Nat.lt_or_ge (selKeys [ab] ws) 1 with h0 | h2
      · have h0' : selKeys [ab] ws = 0 := by omega
        rw [h0'] at h₃c
        simp only [h0', ↓reduceIte]
        exact ⟨false, Run.head (d := ⟨some .rej, false, S₃⟩)
          (by simp [TM2.step, prog, TM2.stepAux, h₃c, cnt])
          (Run.single (by simp [prog, TM2.stepAux, h₃res]))⟩
      · have hc' : selKeys [ab] ws ≠ 1 := hc
        obtain ⟨m, hm⟩ : ∃ m, selKeys [ab] ws = m + 2 := ⟨selKeys [ab] ws - 2, by omega⟩
        rw [hm] at h₃c
        simp only [hm, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
        refine ⟨true, Run.head (d := ⟨some .rej, true, update S₃ (.s2 .Cnt) (cnt true (m + 1))⟩)
          (by simp [TM2.step, prog, TM2.stepAux, h₃c, cnt, List.replicate_succ]) (Run.single ?_)⟩
        simp [prog, TM2.stepAux, h₃res]
    refine ⟨w₄, _, ((r123.trans (r₄.le le_rfl))).mono (by unfold tailCost; omega), ?_⟩
    simp [finalAnswer, hc]

/-! ### The whole decider -/

/-- The empty store. -/
private def st0 : Store := ⟨0, [], [], [], [], []⟩

/-- The function the decider computes. -/
def decideSide (x : List Bool) : Bool :=
  match readAll .N x st0 with
  | none => false
  | some st => decide (st.wt.length = st.n) && finalAnswer st.ka st.qs st.ab st.wt.reverse

/-- The size of a store. -/
private def size (st : Store) : ℕ :=
  st.n + st.wt.length + st.ab.length + st.ka.length + (tblStk (keysOf st.qs)).length +
    st.cur.length

private theorem readAll_size : ∀ (x : List Bool) (ph : Phase) (st st' : Store),
    readAll ph x st = some st' → size st' ≤ size st + x.length := by
  intro x
  induction x using List.twoStepInduction with
  | nil =>
    intro ph st st' h
    cases ph with
    | S m => cases m <;> simp_all [readAll]
    | _ => simp [readAll] at h
  | singleton b => intro ph st st' h; cases ph <;> simp [readAll] at h
  | cons_cons b₁ b₂ r ih _ =>
    intro ph st st' h
    cases b₁ <;> cases b₂ <;> cases ph <;> simp only [readAll, reduceCtorEq] at h <;>
      first
      | (have := ih _ _ _ h; simp only [size, List.length_cons, List.length_append,
          Side.tblStk_keysOf_length,
          List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          List.length_nil] at this ⊢; omega)

/-- The initial stacks. -/
private def init (x : List Bool) : ∀ k, List (Γ k) := update (fun _ => []) .inp (x.map id)

/-- The step bound in terms of the store. -/
private def total (x : List Bool) (st : Store) : ℕ :=
  (x.length + 2) + (st.wt.length + 1) + tailCost st.ka st.qs st.ab st.wt.reverse + 1

private theorem core_run (x : List Bool) :
    ∃ (v : Bool) (S' : ∀ k, List (Γ k)),
      RunLe prog (match readAll .N x st0 with
        | none => x.length + 3
        | some st => total x st) ⟨some (.rd .N), false, init x⟩ ⟨some .done, v, S'⟩ ∧
      S' .res = [decideSide x] := by
  have hH : Holds .N x st0 (init x) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [init, st0, tb2, tb1, aDone, keysOf, tblStk]
  obtain ⟨v₁, S₁, r₁, hf₁, hh₁⟩ := read_run x .N st0 false (init x) hH
  have hres₁ : S₁ .res = [] := by rw [hf₁ .res (by simp [Tracked])]; simp [init]
  cases hrd : readAll .N x st0 with
  | none =>
    simp only [hrd, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at r₁
    refine ⟨v₁, update S₁ .res [false], (r₁.trans
      ((Run.single (by simp [prog, TM2.stepAux, hres₁])).le le_rfl)).mono
        (by dsimp only; omega), ?_⟩
    simp [decideSide, hrd]
  | some st =>
    simp only [hrd, Option.isSome_some, ↓reduceIte] at r₁
    obtain ⟨hi, hn, hw, hk, h2, h1⟩ := hh₁ st hrd
    have hcur := readAll_cur x .N st0 st hrd (fun _ => rfl)
    obtain ⟨v₂, S₂, r₂, hres₂, hh₂⟩ := lw_run st.wt st.n v₁ S₁ hw hn
    by_cases hl : st.wt.length = st.n
    · simp only [hl, ↓reduceIte] at r₂
      obtain ⟨h₂w, h₂n, h₂1, h₂2, hk₂⟩ := hh₂ hl
      have u : ∀ k, ¬ Tracked k → k ≠ .wt → k ≠ .nn → k ≠ .s1 .P → k ≠ .s2 .P →
          S₂ k = [] := fun k hk a b c d => by
        rw [hk₂ k a b c d, hf₁ k hk]
        simp [init, (tracked_ne hk).1]
      obtain ⟨v₃, S₃, r₃, hres₃⟩ := tail_run st.ka st.qs st.ab st.wt.reverse v₂ S₂
        (by rw [hk₂ _ (by simp) (by simp) (by simp) (by simp), hk])
        (u .kr (by simp [Tracked]) (by simp) (by simp) (by simp) (by simp))
        (u .co (by simp [Tracked]) (by simp) (by simp) (by simp) (by simp))
        (by rw [hk₂ _ (by simp) (by simp) (by simp) (by simp), hres₁])
        (by rw [h₂1, hf₁ (.s1 .P) (by simp [Tracked])]; simp [init])
        (by rw [hk₂ _ (by simp) (by simp) (by simp) (by simp), h1]; simp [tb1, hcur])
        (fun k k1 k2 => u (.s1 k) (by simp [Tracked, k2]) (by simp) (by simp) (by simpa using k1)
          (by simp))
        (by rw [h₂2, hf₁ (.s2 .P) (by simp [Tracked])]; simp [init])
        (by rw [hk₂ _ (by simp) (by simp) (by simp) (by simp), h2]; simp [tb2, aDone])
        (fun k k1 k2 => u (.s2 k) (by simp [Tracked, k2]) (by simp) (by simp) (by simp)
          (by simpa using k1))
        (fun k => u (.u k) (by simp [Tracked]) (by simp) (by simp) (by simp) (by simp))
      refine ⟨v₃, S₃, ((r₁.trans r₂).trans r₃).mono (by simp only [total]; omega), ?_⟩
      rw [hres₃]
      simp [decideSide, hrd, hl]
    · simp only [hl, ↓reduceIte] at r₂
      refine ⟨v₂, update S₂ .res [false], ((r₁.trans r₂).trans
        ((Run.single (by simp [prog, TM2.stepAux, hres₂, hres₁])).le le_rfl)).mono
          (by simp only [total]; omega), ?_⟩
      simp [decideSide, hrd, hl]

/-! ### Polynomial time -/

private theorem total_le (x : List Bool) (st : Store) (h : readAll .N x st0 = some st) :
    total x st ≤ 2000 * (x.length + 1) ^ 2 := by
  have hs := readAll_size x .N st0 st h
  have h0 : size st0 = 0 := rfl
  rw [h0, zero_add] at hs
  simp only [size] at hs
  have ht1 : (tblStk (keysOf st.qs)).length ≤ x.length := by omega
  have hW : st.wt.length ≤ x.length := by omega
  have hab : st.ab.length ≤ x.length := by omega
  have hka : st.ka.length ≤ x.length := by omega
  have hab' : (tblStk (keysOf [st.ab])).length = st.ab.length + 1 := by
    simp [Side.tblStk_keysOf_length]
  unfold total tailCost
  simp only [List.length_reverse]
  set N := x.length
  have c1 : Side.cost (keysOf st.qs) st.wt.length ≤
      728 * N + 328 := by
    unfold Side.cost; omega
  have c2 : Side.cost (keysOf [st.ab]) st.wt.length ≤
      728 * N + 328 := by
    unfold Side.cost; omega
  have m1 := Nat.mul_le_mul hW c1
  have m2 := Nat.mul_le_mul hW c2
  generalize st.wt.length * Side.cost (keysOf st.qs)
    st.wt.length = A at m1 ⊢
  generalize st.wt.length * Side.cost (keysOf [st.ab])
    st.wt.length = B at m2 ⊢
  nlinarith

private instance : Fintype Phase := by
  refine ⟨⟨↑[Phase.N, .W, .A, .K, .S false, .S true], by decide⟩, fun ph => ?_⟩
  cases ph with
  | S m => cases m <;> decide
  | _ => decide

private instance : Fintype CK where
  elems := ⟨↑[CK.a, .b, .o], by decide⟩
  complete := fun k => by cases k <;> decide

private instance : Fintype CLab where
  elems := ⟨↑[CLab.run, .done], by decide⟩
  complete := fun k => by cases k <;> decide

private def sideKEnc : Side.K → Fin 5 ⊕ Lookup.K ⊕ EmitSS.K
  | .P => .inl 0 | .M => .inl 1 | .J => .inl 2 | .J2 => .inl 3 | .Cnt => .inl 4
  | .lk k => .inr (.inl k) | .un k => .inr (.inr k)

private noncomputable instance sideKFin : Fintype Side.K :=
  Fintype.ofInjective sideKEnc (fun a b h => by
    cases a <;> cases b <;>
      first
      | rfl
      | (simp only [sideKEnc, Sum.inl.injEq, Sum.inr.injEq] at h; subst h; rfl)
      | (simp [sideKEnc] at h))

private def sideLabEnc : Side.Lab → Fin 10 ⊕ UnaryNat.Lab ⊕ Lookup.Lab
  | .head => .inl 0 | .cp1 => .inl 1 | .cp2 => .inl 2 | .mv => .inl 3 | .rd => .inl 4
  | .rdT => .inl 5 | .rdF => .inl 6 | .clr => .inl 7 | .inc => .inl 8 | .done => .inl 9
  | .un l => .inr (.inl l) | .lk l => .inr (.inr l)

private noncomputable instance sideLabFin : Fintype Side.Lab :=
  Fintype.ofInjective sideLabEnc (fun a b h => by
    cases a <;> cases b <;>
      first
      | rfl
      | (simp only [sideLabEnc, Sum.inl.injEq, Sum.inr.injEq] at h; subst h; rfl)
      | (simp [sideLabEnc] at h))

private def kEnc : K → Fin 7 ⊕ Side.K ⊕ Side.K ⊕ EmitSS.K
  | .inp => .inl 0 | .nn => .inl 1 | .wt => .inl 2 | .ka => .inl 3 | .kr => .inl 4
  | .res => .inl 5 | .co => .inl 6
  | .s1 k => .inr (.inl k) | .s2 k => .inr (.inr (.inl k)) | .u k => .inr (.inr (.inr k))

private noncomputable instance kFin : Fintype K :=
  Fintype.ofInjective kEnc (fun a b h => by
    cases a <;> cases b <;>
      first
      | rfl
      | (simp only [kEnc, Sum.inl.injEq, Sum.inr.injEq] at h; subst h; rfl)
      | (simp [kEnc] at h))

private def labEnc : Lab →
    (Phase ⊕ Phase ⊕ Phase) ⊕ Fin 9 ⊕ Side.Lab ⊕ Side.Lab ⊕ UnaryNat.Lab ⊕ CLab
  | .rd ph => .inl (.inl ph) | .rd0 ph => .inl (.inr (.inl ph))
  | .rd1 ph => .inl (.inr (.inr ph))
  | .lw => .inr (.inl 0) | .mvK => .inr (.inl 1) | .chk => .inr (.inl 2)
  | .mvC => .inr (.inl 3) | .cmp0 => .inr (.inl 4) | .fin => .inr (.inl 5)
  | .acc => .inr (.inl 6) | .rej => .inr (.inl 7) | .done => .inr (.inl 8)
  | .s1 l => .inr (.inr (.inl l)) | .s2 l => .inr (.inr (.inr (.inl l)))
  | .u l => .inr (.inr (.inr (.inr (.inl l)))) | .c l => .inr (.inr (.inr (.inr (.inr l))))

private noncomputable instance labFin : Fintype Lab :=
  Fintype.ofInjective labEnc (fun a b h => by
    cases a <;> cases b <;>
      first
      | rfl
      | (simp only [labEnc, Sum.inl.injEq, Sum.inr.injEq] at h; subst h; rfl)
      | (simp [labEnc] at h))

private noncomputable instance sideΓFin : ∀ k, Fintype (Side.Γ k) := fun k => by
  cases k with
  | lk k => exact inferInstanceAs (Fintype Sym)
  | un k => exact (UnaryNat.component false).finΓ k
  | _ => exact inferInstanceAs (Fintype Bool)

private noncomputable instance ΓFin : ∀ k, Fintype (Γ k) := fun k => by
  cases k with
  | s1 k => exact sideΓFin k
  | s2 k => exact sideΓFin k
  | u k => exact (UnaryNat.component false).finΓ k
  | _ => exact inferInstanceAs (Fintype Bool)

/-- The decider as a host component. -/
private noncomputable abbrev comp : Cslib.Complexity.Host.Comp where
  K := K
  Γ := Γ
  finΓ := ΓFin
  L := Lab
  prog := prog
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks k := by simp

/-- **The side-condition decider is polynomial-time.** -/
theorem isPolyTime_decideSide : MetaMathlibExt.ComplexityTheory.IsPolyTime decideSide := by
  refine Cslib.Complexity.Host.isPolyTime_decider (c := comp) (cX := K.inp) (cO := K.res)
    (gX := id) (start := Lab.rd .N) (done := Lab.done) (Equiv.refl Bool) decideSide
    (Polynomial.C 2000 * (Polynomial.X + 1) ^ 2) rfl fun x => ?_
  obtain ⟨v, S', r, hres⟩ := core_run x
  refine ⟨v, S', r.mono ?_, by simpa using hres⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  cases h : readAll .N x st0 with
  | none => simp only []; nlinarith
  | some st => simpa using total_le x st h

/-! ### The decider on packed inputs -/

/-- A payload bit. -/
@[expose] def packBit (b : Bool) : List Bool := [false, b]
/-- The separator. -/
@[expose] def packSep : List Bool := [true, false]
/-- The mark. -/
@[expose] def packMark : List Bool := [true, true]

/-- The packed format. -/
@[expose] def pack (n : ℕ) (w : List Bool) (a₀ K : ℕ) (S : List ℕ) : List Bool :=
  (List.replicate n packMark).flatten ++ packSep ++ w.flatMap packBit ++ packSep ++
    (Computability.encodeNat a₀).flatMap packBit ++ packSep ++
    (Computability.encodeNat K).flatMap packBit ++ packSep ++
    S.flatMap (fun s => (Computability.encodeNat s).flatMap packBit ++ packMark)

/-- The number of selected positions in `S`. -/
@[expose] def selectedInS (S : List ℕ) (w : List Bool) : ℕ :=
  (List.range w.length).countP fun i => w.getD i false && decide (i ∈ S)

private theorem read_marks : ∀ (m : ℕ) (r : List Bool) (n : ℕ) wt ab ka qs cur,
    readAll .N ((List.replicate m packMark).flatten ++ r) ⟨n, wt, ab, ka, qs, cur⟩ =
      readAll .N r ⟨n + m, wt, ab, ka, qs, cur⟩ := by
  intro m
  induction m with
  | zero => intro r n wt ab ka qs cur; rfl
  | succ m ih =>
    intro r n wt ab ka qs cur
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc]
    change readAll .N (true :: true :: ((List.replicate m packMark).flatten ++ r)) _ = _
    simp only [readAll]
    rw [ih]
    congr 2
    omega

private theorem read_w : ∀ (w r : List Bool) (n : ℕ) wt ab ka qs cur,
    readAll .W (w.flatMap packBit ++ r) ⟨n, wt, ab, ka, qs, cur⟩ =
      readAll .W r ⟨n, w.reverse ++ wt, ab, ka, qs, cur⟩ := by
  intro w
  induction w with
  | nil => intro r n wt ab ka qs cur; rfl
  | cons b w ih =>
    intro r n wt ab ka qs cur
    simp only [List.flatMap_cons, packBit, List.cons_append, List.nil_append, readAll]
    rw [ih]
    simp

private theorem read_a : ∀ (bs r : List Bool) (n : ℕ) wt ab ka qs cur,
    readAll .A (bs.flatMap packBit ++ r) ⟨n, wt, ab, ka, qs, cur⟩ =
      readAll .A r ⟨n, wt, ab ++ bs, ka, qs, cur⟩ := by
  intro bs
  induction bs with
  | nil => intro r n wt ab ka qs cur; simp
  | cons b bs ih =>
    intro r n wt ab ka qs cur
    simp only [List.flatMap_cons, packBit, List.cons_append, List.nil_append, readAll]
    rw [ih]
    simp

private theorem read_k : ∀ (bs r : List Bool) (n : ℕ) wt ab ka qs cur,
    readAll .K (bs.flatMap packBit ++ r) ⟨n, wt, ab, ka, qs, cur⟩ =
      readAll .K r ⟨n, wt, ab, bs.reverse ++ ka, qs, cur⟩ := by
  intro bs
  induction bs with
  | nil => intro r n wt ab ka qs cur; rfl
  | cons b bs ih =>
    intro r n wt ab ka qs cur
    simp only [List.flatMap_cons, packBit, List.cons_append, List.nil_append, readAll]
    rw [ih]
    simp

private theorem read_key : ∀ (bs r : List Bool) (m : Bool) (n : ℕ) wt ab ka qs cur,
    readAll (.S m) (bs.flatMap packBit ++ r) ⟨n, wt, ab, ka, qs, cur⟩ =
      readAll (.S (m || !bs.isEmpty)) r ⟨n, wt, ab, ka, qs, cur ++ bs⟩ := by
  intro bs
  induction bs with
  | nil => intro r m n wt ab ka qs cur; simp
  | cons b bs ih =>
    intro r m n wt ab ka qs cur
    simp only [List.flatMap_cons, packBit, List.cons_append, List.nil_append, readAll]
    rw [ih]
    simp

private theorem read_keys : ∀ (S : List ℕ) (n : ℕ) wt ab ka qs,
    readAll (.S false) (S.flatMap fun s => (Computability.encodeNat s).flatMap packBit ++ packMark)
      ⟨n, wt, ab, ka, qs, []⟩ =
      some ⟨n, wt, ab, ka, qs ++ S.map Computability.encodeNat, []⟩ := by
  intro S
  induction S with
  | nil => intro n wt ab ka qs; simp [readAll]
  | cons s S ih =>
    intro n wt ab ka qs
    simp only [List.flatMap_cons, List.append_assoc]
    rw [read_key, show ∀ r : List Bool, packMark ++ r = true :: true :: r from fun _ => rfl]
    simp only [readAll, List.nil_append]
    rw [ih]
    simp

private theorem readAll_pack (n : ℕ) (w : List Bool) (a₀ K : ℕ) (S : List ℕ) :
    readAll .N (pack n w a₀ K S) st0 =
      some ⟨n, w.reverse, Computability.encodeNat a₀, (Computability.encodeNat K).reverse,
        S.map Computability.encodeNat, []⟩ := by
  simp only [pack, List.append_assoc, st0]
  rw [read_marks]
  simp only [packSep, List.cons_append, List.nil_append, readAll, zero_add]
  rw [read_w]
  simp only [readAll, List.append_nil]
  rw [read_a]
  simp only [readAll, List.nil_append]
  rw [read_k]
  simp only [readAll, List.append_nil]
  rw [read_keys]
  simp

theorem decideSide_pack (n : ℕ) (w : List Bool) (a₀ K : ℕ) (S : List ℕ) :
    decideSide (pack n w a₀ K S) =
      decide (w.length = n ∧ w.getD a₀ false = true ∧ K ≤ selectedInS S w) := by
  have hk : ∀ (T : List ℕ), selKeys (T.map Computability.encodeNat) w = selectedInS T w := by
    intro T
    unfold selKeys selectedInS
    congr 1
    funext i
    congr 2
    simp [encodeNat_inj]
  have h1 : selKeys [Computability.encodeNat a₀] w = selectedInS [a₀] w := hk [a₀]
  have hsingle : selectedInS [a₀] w = 1 ↔ w.getD a₀ false = true := by
    unfold selectedInS
    rw [Side.countP_single]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      by_contra hc
      rw [List.getD_eq_default _ _ (by omega)] at h
      cases h
  have hc : (!(Comparator.scanDigits Comparator.compareDigit
      ((Computability.encodeNat K).reverse.length +
        (Computability.encodeNat (selectedInS S w)).length) false
      (Computability.encodeNat K)
      (Computability.encodeNat (selectedInS S w))).1) = decide (K ≤ selectedInS S w) := by
    rw [List.length_reverse, Comparator.scan_compare _ _ _ _ (by omega) (by omega)]
    by_cases he : K = selectedInS S w
    · simp [he]
    · have : ¬ (selectedInS S w < K) ↔ K ≤ selectedInS S w := Nat.not_lt
      simp only [he, ↓reduceIte, Bool.not_eq_eq_eq_not]
      by_cases hl : selectedInS S w < K
      · simp [hl, show ¬ K ≤ selectedInS S w by omega]
      · simp [hl, show K ≤ selectedInS S w by omega]
  simp only [decideSide, readAll_pack, List.reverse_reverse, finalAnswer]
  rw [hk S, h1, hc, Bool.eq_iff_iff]
  simp [hsingle]

end MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition.SideDecider
