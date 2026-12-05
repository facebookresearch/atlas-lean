/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
import Mathlib.Tactic.FinCases
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
public import CSLibExt.Complexity.NPComplete.ConstrainedPartitionDefs
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.Karp.PartitionReductions
public import CSLibExt.Computability.Complexity.Host
public import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
public import MathlibExt.Computability.TuringMachine.BitOps
public import MathlibExt.Computability.TuringMachine.Program
import Mathlib.Tactic.Linarith
public import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
public import CSLibExt.Computability.Complexity.Karp.PartitionMembership
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.Complexity.PairProjection
public import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import MathlibExt.Computability.TuringMachine.Composition
public import CSLibExt.Complexity.NPComplete.ConstrainedPartition.SideDecider

/-!
# CONSTRAINED PARTITION is in NP

A certificate is one bit per position of the size list. The verifier checks, on the raw input `x`
and the certificate `w`:

* that `x` decodes to a well-formed instance (`InputValidation.inputOK`): a finite-state check of
  the framing and of the positivity of the sizes and of `K`, and a stack machine that compares
  `a₀` and every member of `S`, in canonical binary, with the number of sizes;
* that the selected sizes sum to half the total, with the SUBSET SUM verifier on PARTITION's
  doubled instance of the size field (`InputValidation.asField`);
* the side conditions `|w| = n`, `a₀` selected, and at least `K` distinct selected positions in
  `S`, by packing the data with finite-state passes (`SidePack.sidePack`) and running the
  side-condition decider (`SideDecider.coreRef`).

On a well-formed instance, feasibility is equivalent to such a certificate
(`Certificate.feasible_iff_witness`): the complement of an equal split is an equal split, so the
side containing `a₀` can be taken to be the selected one.

The finite-state scan toolkit (`Streaming`: `scan`, `polyScan`, `field`, `blocks`, `normList`,
`marks`, the syntax flags, `polyFramedLength` and `polyCombinePair`) is adapted from the private
helpers of `CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum`.
-/

public section

/-! ## Finite-state passes on raw bit strings

A scan with finite state runs in polynomial time; delimited fields can be projected and framed
lists rewritten block by block. -/

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition.Streaming

open MetaMathlibExt
open ComplexityTheory BitstringEncoding Computability Turing Function TM2Program
open Cslib.Complexity Cslib.Complexity.Karp


/-! ### Polynomial-time streaming passes on the raw input -/

private def scan {Q : Type} (step : Q → Bool → Q × List Bool) (finish : Q → List Bool)
    (q : Q) : List Bool → List Bool
  | [] => finish q
  | b :: x => (step q b).2 ++ scan step finish (step q b).1 x

/-- A finite-state scan stores output in reverse order and reverses it once at the end.
Each transition emits a bounded number of bits because the state and input alphabets are finite. -/
private theorem polyScan {Q : Type} [Finite Q]
    (step : Q → Bool → Q × List Bool) (finish : Q → List Bool) (q₀ : Q) :
    IsPolyTime (scan step finish q₀) := by
  classical
  let := Fintype.ofFinite Q
  let prog : Q ⊕ Bool → TM2.Stmt (fun _ : Fin 3 => Bool) (Q ⊕ Bool) Bool
    | .inl q =>
      .peek 0 (fun _ o => o.isNone) <| .branch id
        (emit 1 (finish q) (.inr false))
        (.pop 0 (fun _ o => o.getD false) <| .branch id
          (emit 1 (step q true).2 (.inl (step q true).1))
          (emit 1 (step q false).2 (.inl (step q false).1)))
    | .inr false => moveB 1 2 some id (.inr false) (.inr true)
    | .inr true => .halt
  let comp : Host.Comp := {
    K := Fin 3, Γ := fun _ => Bool, L := Q ⊕ Bool, prog := prog,
    ks := [0, 1, 2], ks_nodup := by decide, mem_ks := by decide }
  let st (x r o : List Bool) : Fin 3 → List Bool := ![x, r, o]
  have up0 (x r o l : List Bool) : update (st x r o) 0 l = st l r o := by
    funext k
    fin_cases k <;> rfl
  have up1 (x r o l : List Bool) : update (st x r o) 1 l = st x l o := by
    funext k
    fin_cases k <;> rfl
  have hr (x : List Bool) (q : Q) (v : Bool) (r : List Bool) :
      Run prog (x.length + 1) ⟨some (.inl q), v, st x r []⟩
        ⟨some (.inr false), true, st [] ((scan step finish q x).reverse ++ r) []⟩ := by
    induction x generalizing q v r with
    | nil =>
      apply Run.single
      simp [prog, TM2.stepAux, emit, stepAux_pushList, scan, up1, st]
    | cons b x ih =>
      have h := ih (step q b).1 b ((step q b).2.reverse ++ r)
      simp only [scan, List.reverse_append, List.append_assoc]
      refine Run.head ?_ h
      cases b <;>
        simp [TM2.step, prog, TM2.stepAux, emit, stepAux_pushList, up0, up1, st]
  let B := Finset.univ.sup fun q : Q =>
    max (finish q).length (max (step q true).2.length (step q false).2.length)
  have bound (x : List Bool) (q : Q) : (scan step finish q x).length ≤ (x.length + 1) * B := by
    have h (q : Q) : max (finish q).length
        (max (step q true).2.length (step q false).2.length) ≤ B :=
      Finset.le_sup (f := fun q : Q =>
        max (finish q).length (max (step q true).2.length (step q false).2.length))
        (Finset.mem_univ q)
    induction x generalizing q with
    | nil => simpa [scan] using (le_max_left _ _).trans (h q)
    | cons b x ih =>
      have hb : (step q b).2.length ≤ B := by cases b <;> have := h q <;> omega
      have hi := ih (step q b).1
      simp only [scan, List.length_append, List.length_cons, Nat.succ_mul] at hi ⊢
      omega
  apply Host.isPolyTime_reduction (c := comp) (cX := 0) (cO := 2)
    (gX := id) (start := .inl q₀) (done := .inr true) (Equiv.refl Bool) _
    ((Polynomial.X + 1) * (Polynomial.C B + 1) + 1) rfl
  intro x
  let y := scan step finish q₀ x
  have h₁ := hr x q₀ false []
  simp only [List.append_nil] at h₁
  obtain ⟨v, S, h₂, _, ho, _⟩ := moveB_run (M := prog)
    (self := Sum.inr false) (next := .inr true) (a := (1 : Fin 3)) (b := 2)
    (d := some) (g := id) rfl (by decide) y.reverse y.reverse [] true
    (st [] y.reverse []) (by simp [st]) rfl rfl
  have hi : update (fun _ : Fin 3 => ([] : List Bool)) 0 x = st x [] [] := by
    funext k
    fin_cases k <;> rfl
  refine ⟨v, S, ?_, ?_⟩
  · change RunLe prog _ ⟨_, _, update _ 0 (x.map id)⟩ _
    rw [List.map_id, hi]
    apply (h₁.trans h₂).le
    have := bound x q₀
    simp [y, Nat.mul_add] at *
    omega
  · simpa [y, st, comp] using ho

private theorem polyPair {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x, g x)) :=
  ((isPolyTime_dup.comp hg.map_fst).comp isPolyTime_swap).comp hf.map_fst

/-- Transfer a raw-string computation to encoded inputs and outputs. -/
private theorem polyEncoded {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : List Bool → List Bool} (hf : IsPolyTime f) {g : α → β}
    (he : ∀ a, f (bitEncode a) = bitEncode (g a)) : IsPolyTime g := by
  obtain ⟨m⟩ := Preimage.raw_computable hf
  refine ⟨{ m with outputsFun := fun a => ?_ }⟩
  have h := m.outputsFun (bitEncode a)
  simp only [he] at h
  exact h

/-- Read the first delimited field, then copy the suffix. Each output can be enabled separately. -/
private def splitStep (left right : Bool) : Option Bool → Bool → Option Bool × List Bool
  | none, b => (none, if right then [b] else [])
  | some false, b => (if b then some true else none, [])
  | some true, b => (some false, if left then [b] else [])

private def field (left right : Bool) := scan (splitStep left right) (fun _ => []) (some false)

private theorem polyField (left right : Bool) : IsPolyTime (field left right) :=
  polyScan _ _ _

private theorem field_delimit (left right : Bool) (p r : List Bool) :
    field left right (delimit p ++ r) = (if left then p else []) ++ (if right then r else []) := by
  have tail : scan (splitStep left right) (fun _ => []) none r = if right then r else [] := by
    induction r with
    | nil => cases right <;> rfl
    | cons b r ih => cases right <;> simp_all [scan, splitStep]
  induction p with
  | nil => simpa [field, delimit, scan, splitStep] using tail
  | cons b p ih =>
    cases left <;> simp_all [field, delimit, scan, splitStep]

private theorem polyAppend {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x ++ g x) := by
  apply (polyPair hf hg).comp (g := fun p : List Bool × List Bool => p.1 ++ p.2)
  apply polyEncoded (polyField true true)
  rintro ⟨x, y⟩
  change field _ _ (delimit (bitEncode x) ++ bitEncode y) = bitEncode (x ++ y)
  simp [field_delimit, DenseSAT.Converter.bitEncode_list, DenseSAT.Converter.encSnd]

private theorem polyDelimit : IsPolyTime delimit := by
  let step (_ : Unit) (b : Bool) : Unit × List Bool := ((), [true, b])
  have h : scan step (fun _ => [false]) () = delimit := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, step, delimit, ih]
  exact h ▸ polyScan step (fun _ => [false]) ()

private def unframeBits := scan
  (fun (payload b : Bool) => if payload then (false, [b]) else (b, [])) (fun _ => []) false

private theorem unframeBits_encode (x : List Bool) : unframeBits (bitEncode x) = x := by
  rw [DenseSAT.Converter.bitEncode_list]
  induction x with
  | nil => rfl
  | cons b x ih => simpa [unframeBits, DenseSAT.Converter.encSnd, scan] using ih

private theorem polyCombinePair {f g : List Bool × List Bool → Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun q => f q && g q) := by
  let unpack (s : List Bool) := (unframeBits (field true false s), unframeBits (field false true s))
  have hu : IsPolyTime unframeBits := polyScan _ _ _
  have hp : IsPolyTime unpack :=
    polyPair ((polyField _ _).comp hu) ((polyField _ _).comp hu)
  have hid (q : List Bool × List Bool) : unpack (bitEncode q) = q := by
    rcases q with ⟨x, y⟩
    change (unframeBits (field _ _ (delimit (bitEncode x) ++ bitEncode y)),
      unframeBits (field _ _ (delimit (bitEncode x) ++ bitEncode y))) = _
    simp [field_delimit, unframeBits_encode]
  have hr := IsPolyTime.combine Bool.and (hp.comp hf) (hp.comp hg)
  obtain ⟨m⟩ := hr
  obtain ⟨mach⟩ := tm2ComputableInPolyTime_comp (f := id)
    (g := fun s => f (unpack s) && g (unpack s)) DenseSAT.EncodeBits.computable m
  refine ⟨{ mach with outputsFun := fun q => ?_ }⟩
  have h := mach.outputsFun (bitEncode q)
  simp only [comp_apply, id_eq, hid] at h
  exact h

private theorem polyFramedLength :
    IsPolyTime (fun x : List Bool => delimit (encodeNat x.length)) := by
  let c := PolynomialEncoding.UnaryNat.component true
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 708 * Polynomial.X + Polynomial.C 304) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_framed x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨false, U, by simpa [c, S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

/-! ### Reading framed lists and checking the instance syntax -/

/-- The state records whether a payload bit is due and whether its last bit was zero.
The latter determines whether the binary decoder supplies an implicit final one. -/
private def blockStep (bit : Bool → List Bool) (close : Bool → List Bool)
    (q : Bool × Bool) (b : Bool) : (Bool × Bool) × List Bool :=
  if q.1 then ((false, !b), bit b)
  else if b then ((true, q.2), []) else ((false, false), close q.2)

private def blocks (bit : Bool → List Bool) (close : Bool → List Bool) :=
  scan (blockStep bit close) (fun _ => []) (false, false)

private theorem blocks_frame (bit : Bool → List Bool) (close : Bool → List Bool) (p r : List Bool)
    (last : Bool) :
    scan (blockStep bit close) (fun _ => []) (false, last) (delimit p ++ r) =
      p.flatMap bit ++ close ((p.getLast?.map (!·)).getD last) ++ blocks bit close r := by
  induction p generalizing last with
  | nil => simp [scan, delimit, blocks, blockStep]
  | cons b p ih =>
    simp only [delimit, List.cons_append, scan, blockStep, Bool.false_eq_true, ↓reduceIte,
      List.nil_append, List.flatMap_cons, List.append_assoc, ih]
    cases p with
    | nil => rfl
    | cons c cs =>
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp
        (show (c :: cs).getLast?.isSome by simp)
      simp [hd]

private def normList := blocks (fun b => [true, b])
  (fun extra => if extra then [true, true, false] else [false])

private def marks (tag : List Bool) := blocks (fun _ => []) (fun _ => tag)

private theorem normList_frames (ps : List (List Bool)) :
    normList (ps.map delimit).flatten = bitEncode (ps.map decodeNat) := by
  rw [PolynomialEncoding.encode_decoded_nat_blocks]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold normList blocks at ih ⊢
    rw [blocks_frame]
    change _ ++ _ ++ scan _ _ _ _ = _
    rw [← ih]
    simp only [List.append_assoc]
    rw [DenseSAT.Converter.delimit_eq, FramedCNF.normalizeNat]
    cases hl : p.getLast? with
    | none => simp
    | some b => cases b <;> simp [List.append_assoc]

private theorem marks_frames (ps : List (List Bool)) (tag : List Bool) :
    marks tag (ps.map delimit).flatten = (List.replicate ps.length tag).flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_cons, List.replicate_succ]
    change scan _ _ _ (delimit p ++ _) = _
    rw [blocks_frame]
    have hempty : p.flatMap (fun _ => ([] : List Bool)) = [] := by induction p <;> simp_all
    simp [hempty, ← ih, marks]

/-- State 0 begins a frame, 1 expects a marker inside a frame, and 2 expects a payload bit.
State 3 skips the suffix after the first complete frame in single-frame mode. -/
private def synStep (many : Bool) (q : Fin 4) (b : Bool) : Fin 4 × List Bool :=
  (if q = 3 then 3 else if q = 2 then 1 else if b then 2 else if many then 0 else 3, [])

private def syntaxFlag (many : Bool) (q : Fin 4) :=
  scan (synStep many) (fun s => [decide (s = if many then 0 else 3)]) q

private theorem syntax_frame (many : Bool) (p r : List Bool) (q : Fin 4) (hq : q < 2) :
    syntaxFlag many q (delimit p ++ r) = syntaxFlag many (if many then 0 else 3) r := by
  induction p generalizing q with
  | nil => fin_cases q <;> simp_all [syntaxFlag, scan, synStep, delimit]
  | cons b p ih =>
    have h := ih 1 (by decide)
    fin_cases q <;> simp_all [delimit, syntaxFlag, scan, synStep]

private theorem syntax_bad (many : Bool) (x : List Bool) (h : undelimit x = none)
    (q : Fin 4) (hq : q < 2) (hne : many = true → q = 0 → x ≠ []) :
    syntaxFlag many q x = [false] := by
  induction x using undelimit.induct generalizing q with
  | case1 r => simp [undelimit] at h
  | case2 b r ih =>
    have hr : undelimit r = none := by simpa [undelimit] using h
    have hi := ih hr 1 (by decide) (by simp)
    fin_cases q <;> simp_all [syntaxFlag, scan, synStep]
  | case3 x h₁ h₂ =>
    have hx : x = [] ∨ x = [true] := by
      cases x with
      | nil => simp
      | cons b xs => cases b <;> cases xs <;> simp_all
    rcases hx with rfl | rfl <;> fin_cases q <;> cases many <;>
      simp_all [syntaxFlag, scan, synStep]

private theorem syntax_one (x : List Bool) : syntaxFlag false 0 x = [(undelimit x).isSome] := by
  cases h : undelimit x with
  | none => exact syntax_bad false x h 0 (by decide) (by simp)
  | some pair =>
    obtain ⟨p, r⟩ := pair
    rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h, syntax_frame _ _ _ _ (by decide)]
    clear h
    induction r with
    | nil => rfl
    | cons b r ih => simpa [syntaxFlag, scan, synStep] using ih

private theorem syntax_list_aux (fuel : ℕ) (x : List Bool) (hx : x.length ≤ fuel) :
    syntaxFlag true 0 x = [(undelimitBlocksAux fuel x).isSome] := by
  induction fuel generalizing x with
  | zero => obtain rfl : x = [] := List.eq_nil_of_length_eq_zero (by omega); rfl
  | succ n ih =>
    cases x with
    | nil => rfl
    | cons b x =>
      unfold undelimitBlocksAux
      cases h : undelimit (b :: x) with
      | none => exact syntax_bad true _ h _ (by decide) (by simp)
      | some pair =>
        obtain ⟨p, r⟩ := pair
        have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h
        rw [he, syntax_frame _ _ _ _ (by decide)]
        have hr : r.length ≤ n := by
          rw [he, List.length_append, length_delimit] at hx
          omega
        simpa using ih r hr

end MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition.Streaming

/-! ## Validating the raw input

`inputOK x` holds exactly when `x` decodes to a well-formed instance (`inputOK_iff`); the size
field projection `asField` decodes to the instance's sizes. -/

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition.InputValidation

open ComplexityTheory BitstringEncoding Computability Turing Function TM2Program
open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition.Streaming
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)


/-! ### Raw instance shape -/

/-- The fields of `x` after the first frame. -/
private def rest : List Bool → List Bool := field false true

/-- **Raw CONSTRAINED PARTITION input.** Size payloads `ps`, `a₀` payload `a`, `S` payloads `ss`
and bound payload `k`, framed as the canonical encoding frames them (payloads may be
noncanonical binary). -/
private def rawInstance (ps : List (List Bool)) (a : List Bool) (ss : List (List Bool))
    (k : List Bool) : List Bool :=
  delimit (ps.map delimit).flatten ++ (delimit a ++ (delimit (ss.map delimit).flatten ++ k))

private theorem decode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a : α} {b : β} {p r : List Bool} (ha : bitDecode p = some a) (hb : bitDecode r = some b) :
    bitDecode (delimit p ++ r) = some (a, b) := by
  unfold bitDecode BitstringEncoding.instProd
  simp [ha, hb]

private theorem decode_frames (ps : List (List Bool)) :
    bitDecode (α := List ℕ) (ps.map delimit).flatten = some (ps.map decodeNat) := by
  simp [PolynomialEncoding.decode_list_nat, undelimitBlocks_flatten_delimit]

private theorem decode_raw (ps : List (List Bool)) (a : List Bool) (ss : List (List Bool))
    (k : List Bool) :
    bitDecode (α := ConstrainedPartitionInstance) (rawInstance ps a ss k) =
      some (ps.map decodeNat, decodeNat a, ss.map decodeNat, decodeNat k) :=
  decode_pair (decode_frames ps) (decode_pair (p := a) rfl
    (decode_pair (decode_frames ss) (r := k) rfl))

/-- Framing syntax of a CONSTRAINED PARTITION input. -/
private def valid (x : List Bool) : Bool :=
  (undelimit x).isSome && (undelimitBlocks (field true false x)).isSome &&
    (undelimit (rest x)).isSome && (undelimit (rest (rest x))).isSome &&
    (undelimitBlocks (field true false (rest (rest x)))).isSome

private theorem valid_raw (ps : List (List Bool)) (a : List Bool) (ss : List (List Bool))
    (k : List Bool) : valid (rawInstance ps a ss k) = true := by
  simp [valid, rawInstance, rest, field_delimit, undelimitBlocks_flatten_delimit]

private theorem undelimit_some {x : List Bool} (h : (undelimit x).isSome = true) :
    ∃ p r, x = delimit p ++ r := by
  obtain ⟨⟨p, r⟩, hp⟩ := Option.isSome_iff_exists.mp h
  exact ⟨p, r, (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hp⟩

private theorem blocks_some {x : List Bool} (h : (undelimitBlocks x).isSome = true) :
    ∃ ps : List (List Bool), x = (ps.map delimit).flatten := by
  obtain ⟨ps, hs⟩ := Option.isSome_iff_exists.mp h
  exact ⟨ps, PolynomialEncoding.blocks_decode_sound hs⟩

private theorem valid_iff_raw (x : List Bool) :
    valid x = true ↔ ∃ ps a ss k, x = rawInstance ps a ss k := by
  refine ⟨fun h => ?_, fun ⟨ps, a, ss, k, he⟩ => he ▸ valid_raw ps a ss k⟩
  simp only [valid, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  obtain ⟨P, r₁, rfl⟩ := undelimit_some h₁
  simp only [rest, field_delimit, ↓reduceIte, Bool.false_eq_true, List.nil_append,
    List.append_nil] at h₂ h₃ h₄ h₅ ⊢
  obtain ⟨ps, rfl⟩ := blocks_some h₂
  obtain ⟨a, r₂, rfl⟩ := undelimit_some h₃
  simp only [field_delimit, ↓reduceIte, Bool.false_eq_true, List.nil_append] at h₄ h₅
  obtain ⟨Sp, k, rfl⟩ := undelimit_some h₄
  simp only [field_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil] at h₅
  obtain ⟨ss, rfl⟩ := blocks_some h₅
  exact ⟨ps, a, ss, k, rfl⟩

/-- A bit string that is not a framed CONSTRAINED PARTITION input does not decode. -/
private theorem decode_of_not_valid {x : List Bool} (hv : valid x ≠ true) :
    bitDecode (α := ConstrainedPartitionInstance) x = none := by
  cases hd : bitDecode (α := ConstrainedPartitionInstance) x with
  | none => rfl
  | some i =>
    obtain ⟨as, a0, S, K⟩ := i
    obtain ⟨P, r₁, rfl, hP, hr₁⟩ := PolynomialEncoding.decoded_pair_parts hd
    obtain ⟨A, r₂, rfl, -, hr₂⟩ := PolynomialEncoding.decoded_pair_parts hr₁
    obtain ⟨Sp, k, rfl, hS, -⟩ := PolynomialEncoding.decoded_pair_parts hr₂
    rw [PolynomialEncoding.decode_list_nat] at hP hS
    obtain ⟨ps, hps, -⟩ := Option.map_eq_some_iff.mp hP
    obtain ⟨ss, hss, -⟩ := Option.map_eq_some_iff.mp hS
    exact (hv ((valid_iff_raw _).2 ⟨ps, A, ss, k, by
      rw [PolynomialEncoding.blocks_decode_sound hps,
        PolynomialEncoding.blocks_decode_sound hss]; rfl⟩)).elim


/-! ### Comparing indices with the number of sizes -/

namespace LessAll

/-! ### Pure semantics -/

/-- Read one frame the way the machine does: a `true` marker announces a payload bit (a missing
bit reads as `false`); a `false` marker or the end of the input ends the frame. -/
private def readP : List Bool → List Bool × List Bool
  | [] => ([], [])
  | false :: r => ([], r)
  | [true] => ([false], [])
  | true :: b :: r => (b :: (readP r).1, (readP r).2)

private theorem readP_delimit (p r : List Bool) : readP (delimit p ++ r) = (p, r) := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [delimit, readP, ih]

private theorem readP_length (y : List Bool) :
    (readP y).1.length + (readP y).2.length ≤ y.length := by
  induction y using readP.induct with
  | case4 b r ih => simp only [readP, List.length_cons]; omega
  | _ => simp [readP]

private theorem readP_fst_length_le (y : List Bool) : (readP y).1.length ≤ y.length := by
  have := readP_length y
  omega

private theorem readP_snd_length_lt (y : List Bool) (h : y ≠ []) :
    (readP y).2.length < y.length := by
  match y, h with
  | false :: r, _ => simp [readP]
  | [true], _ => simp [readP]
  | true :: b :: r, _ =>
    have := readP_length r
    simp only [readP, List.length_cons]
    omega

/-- One digit of a least-significant-first comparison: a differing digit overrides the
verdict of the lower digits; `true` means "less than". -/
private def upd (c e n : Bool) : Bool := if e = n then c else n

/-- Compare the digits of an element with the digits of the bound, padding the element. -/
private def cmpE : Bool → List Bool → List Bool → Bool
  | c, [], _ => c
  | c, e :: es, ns => cmpE (upd c e (ns.headD false)) es ns.tail

/-- Finish the comparison on the remaining digits of the bound. -/
private def drainP : Bool → List Bool → Bool
  | c, [] => c
  | c, b :: ns => drainP (upd c false b) ns

/-- Is every frame of `y` numerically below the bound digits `ns`? -/
private def elemsP (ns : List Bool) (y : List Bool) : Bool :=
  if _h : y = [] then true
  else if drainP (cmpE false (readP y).1 ns) (ns.drop (readP y).1.length) then
    elemsP ns (readP y).2
  else false
termination_by y.length
decreasing_by exact readP_snd_length_lt y _h

/-- The decider: the first frame is the bound, every later frame must be below it. -/
private def lessAll (y : List Bool) : Bool := elemsP (readP y).1 (readP y).2

private theorem upd_val (c e n : Bool) (u v : ℕ) :
    (u < v ∨ (u = v ∧ upd c e n = true)) ↔
      (e.toNat + 2 * u < n.toNat + 2 * v ∨ (e.toNat + 2 * u = n.toNat + 2 * v ∧ c = true)) := by
  cases c <;> cases e <;> cases n <;> simp [upd] <;> omega

private theorem bitsVal_cons (b : Bool) (l : List Bool) :
    bitsVal (b :: l) = b.toNat + 2 * bitsVal l := by
  cases b <;> simp only [bitsVal, List.foldr_cons, Bool.cond_true, Bool.cond_false, Bool.toNat_true,
    Bool.toNat_false] <;> omega

private theorem bitsVal_head_tail (ns : List Bool) :
    bitsVal ns = (ns.headD false).toNat + 2 * bitsVal ns.tail := by
  cases ns with
  | nil => rfl
  | cons b l => exact bitsVal_cons b l

private theorem drainP_val (c : Bool) (ns : List Bool) :
    drainP c ns = true ↔ (0 < bitsVal ns ∨ (bitsVal ns = 0 ∧ c = true)) := by
  induction ns generalizing c with
  | nil => simp [drainP, bitsVal]
  | cons b ns ih =>
    rw [drainP, ih, bitsVal_cons]
    cases b <;> cases c <;> simp [upd] <;> omega

/-- Least-significant-first comparison with zero padding computes the numeric order. -/
private theorem cmp_val (c : Bool) (es ns : List Bool) :
    drainP (cmpE c es ns) (ns.drop es.length) = true ↔
      (bitsVal es < bitsVal ns ∨ (bitsVal es = bitsVal ns ∧ c = true)) := by
  induction es generalizing c ns with
  | nil =>
    rw [cmpE, List.length_nil, List.drop_zero, drainP_val]
    simp only [show bitsVal [] = 0 from rfl]
    exact or_congr Iff.rfl (and_congr eq_comm Iff.rfl)
  | cons e es ih =>
    have hd : ns.drop (es.length + 1) = ns.tail.drop es.length := by cases ns <;> simp
    rw [cmpE, List.length_cons, hd, ih, bitsVal_cons, bitsVal_head_tail ns]
    exact upd_val c e (ns.headD false) (bitsVal es) (bitsVal ns.tail)

/-- On canonical binary codes the comparison is the order of the numbers. -/
private theorem cmp_encodeNat (u v : ℕ) :
    drainP (cmpE false (encodeNat u) (encodeNat v)) ((encodeNat v).drop (encodeNat u).length) =
      decide (u < v) := by
  rw [Bool.eq_iff_iff, cmp_val, bitsVal_encodeNat, bitsVal_encodeNat]
  simp

private theorem elemsP_nil (ns : List Bool) : elemsP ns [] = true := by
  rw [elemsP]; simp

private theorem elemsP_ne_nil (ns y : List Bool) (h : y ≠ []) :
    elemsP ns y = if drainP (cmpE false (readP y).1 ns) (ns.drop (readP y).1.length) then
      elemsP ns (readP y).2 else false := by
  rw [elemsP, dite_eq_right h]

private theorem elemsP_frame (ns p r : List Bool) :
    elemsP ns (delimit p ++ r) =
      (drainP (cmpE false p ns) (ns.drop p.length) && elemsP ns r) := by
  rw [elemsP, dite_eq_right (by cases p <;> simp [delimit]), readP_delimit]
  cases drainP (cmpE false p ns) (ns.drop p.length) <;> simp

/-- On canonical frames the decider checks that every number is below the bound. -/
private theorem lessAll_encode (n : ℕ) (vs : List ℕ) :
    lessAll (delimit (encodeNat n) ++ (vs.map fun v => delimit (encodeNat v)).flatten) =
      vs.all fun v => decide (v < n) := by
  rw [lessAll, readP_delimit]
  dsimp only
  induction vs with
  | nil => simp [elemsP_nil]
  | cons v vs ih =>
    rw [List.map_cons, List.flatten_cons, elemsP_frame, cmp_encodeNat, ih, List.all_cons]

/-! ### The machine -/

/-- Stacks: input, the bound read in reverse, the bound, saved bound digits, output. -/
private inductive K | X | A | N | T | O
  deriving DecidableEq

private instance : Fintype K :=
  ⟨⟨([.X, .A, .N, .T, .O] : List K), by decide⟩, fun k => by cases k <;> decide⟩

/-- Labels; the comparison verdict so far is part of the label. -/
private inductive Lab | readN | flip | elem | ebit (c : Bool) | drain (c : Bool) | check (c : Bool)
  | restore | done
  deriving DecidableEq

private instance : Fintype Lab :=
  ⟨⟨([.readN, .flip, .elem, .ebit false, .ebit true, .drain false, .drain true, .check false,
    .check true, .restore, .done] : List Lab), by decide⟩, fun l => by
    rcases l with _ | _ | _ | c | c | c | _ | _ <;> try cases c
    all_goals decide⟩

/-- Push the next bound digit onto the save stack and continue at `next d` with that digit
(padding with `false` when the bound is exhausted). -/
private def save (next : Bool → Lab) : TM2.Stmt (fun _ : K => Bool) Lab Bool :=
  .peek .N (fun _ o => o.isSome) <| .branch id
    (.pop .N (fun _ o => o.getD false) <| .branch id
      (.push .T (fun _ => true) <| .goto fun _ => next true)
      (.push .T (fun _ => false) <| .goto fun _ => next false))
    (.goto fun _ => next false)

/-- The comparison machine. -/
private def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .readN => .pop .X (fun _ o => o.getD false) <| .branch id
      (.pop .X (fun _ o => o.getD false) <| .branch id
        (.push .A (fun _ => true) <| .goto fun _ => .readN)
        (.push .A (fun _ => false) <| .goto fun _ => .readN))
      (.goto fun _ => .flip)
  | .flip => moveB .A .N some id .flip .elem
  | .elem => .peek .X (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .ebit false)
      (.push .O (fun _ => true) <| .goto fun _ => .done)
  | .ebit c => .pop .X (fun _ o => o.getD false) <| .branch id
      (.pop .X (fun _ o => o.getD false) <| .branch id
        (save fun d => .ebit (upd c true d)) (save fun d => .ebit (upd c false d)))
      (.goto fun _ => .drain c)
  | .drain c => .peek .N (fun _ o => o.isSome) <| .branch id
      (save fun d => .drain (upd c false d))
      (.goto fun _ => .check c)
  | .check true => .goto fun _ => .restore
  | .check false => .push .O (fun _ => false) <| .goto fun _ => .done
  | .restore => moveB .T .N some id .restore .elem
  | .done => .halt

/-- Stack contents by stack. -/
private def st (x a n t o : List Bool) : K → List Bool
  | .X => x
  | .A => a
  | .N => n
  | .T => t
  | .O => o

private theorem update_st (x a n t o : List Bool) (k : K) (l : List Bool) :
    update (st x a n t o) k l =
      match k with
      | .X => st l a n t o
      | .A => st x l n t o
      | .N => st x a l t o
      | .T => st x a n l o
      | .O => st x a n t l := by
  funext j
  cases k <;> cases j <;> rfl

private theorem readN_run (y a n t o : List Bool) (v : Bool) :
    ∃ v', RunLe prog (y.length + 1) ⟨some .readN, v, st y a n t o⟩
      ⟨some .flip, v', st (readP y).2 ((readP y).1.reverse ++ a) n t o⟩ := by
  induction y using readP.induct generalizing a v with
  | case1 =>
    refine ⟨false, (Run.single ?_).le (by simp)⟩
    simp [prog, TM2.stepAux, st, update_st, readP]
  | case2 r =>
    refine ⟨false, (Run.single ?_).le (by simp)⟩
    simp [prog, TM2.stepAux, st, update_st, readP]
  | case3 =>
    have h₁ : Run prog 1 ⟨some .readN, v, st [true] a n t o⟩
        ⟨some .readN, false, st [] (false :: a) n t o⟩ :=
      Run.single (by simp [prog, TM2.stepAux, st, update_st])
    have h₂ : Run prog 1 ⟨some .readN, false, st [] (false :: a) n t o⟩
        ⟨some .flip, false, st [] (false :: a) n t o⟩ :=
      Run.single (by simp [prog, TM2.stepAux, st, update_st])
    refine ⟨false, ?_⟩
    simpa [readP] using (h₁.trans h₂).le (B := 2) le_rfl
  | case4 b r ih =>
    obtain ⟨v', h⟩ := ih (b :: a) b
    have h₁ : Run prog 1 ⟨some .readN, v, st (true :: b :: r) a n t o⟩
        ⟨some .readN, b, st r (b :: a) n t o⟩ :=
      Run.single (by cases b <;> simp [prog, TM2.stepAux, st, update_st])
    refine ⟨v', ?_⟩
    have h' := ((h₁.le le_rfl).trans h).mono (B' := (true :: b :: r).length + 1)
      (by simp only [List.length_cons]; omega)
    simpa [readP, List.reverse_cons, List.append_assoc] using h'

private theorem ebit_step (c e : Bool) (r a ns t o : List Bool) (v : Bool) :
    ∃ v', Run prog 1 ⟨some (.ebit c), v, st (true :: e :: r) a ns t o⟩
      ⟨some (.ebit (upd c e (ns.headD false))), v', st r a ns.tail (ns.take 1 ++ t) o⟩ := by
  refine ⟨ns.headD false, Run.single ?_⟩
  cases ns with
  | nil => cases e <;> simp [prog, save, TM2.stepAux, st, update_st]
  | cons d ns => cases e <;> cases d <;> simp [prog, save, TM2.stepAux, st, update_st]

private theorem ebit_last (c : Bool) (a ns t o : List Bool) (v : Bool) :
    ∃ v', Run prog 1 ⟨some (.ebit c), v, st [true] a ns t o⟩
      ⟨some (.ebit (upd c false (ns.headD false))), v', st [] a ns.tail (ns.take 1 ++ t) o⟩ := by
  refine ⟨ns.headD false, Run.single ?_⟩
  cases ns with
  | nil => simp [prog, save, TM2.stepAux, st, update_st]
  | cons d ns => cases d <;> simp [prog, save, TM2.stepAux, st, update_st]

private theorem take_tail_reverse (ns t : List Bool) (k : ℕ) :
    (ns.tail.take k).reverse ++ (ns.take 1 ++ t) = (ns.take (k + 1)).reverse ++ t := by
  cases ns <;> simp [List.take_succ_cons]

/-- Reading one element frame compares it with the bound on the fly, saving the bound digits. -/
private theorem ebit_run (y a ns t o : List Bool) (c v : Bool) :
    ∃ v', RunLe prog (y.length + 1) ⟨some (.ebit c), v, st y a ns t o⟩
      ⟨some (.drain (cmpE c (readP y).1 ns)), v',
        st (readP y).2 a (ns.drop (readP y).1.length)
          ((ns.take (readP y).1.length).reverse ++ t) o⟩ := by
  induction y using readP.induct generalizing c ns t v with
  | case1 =>
    refine ⟨false, (Run.single ?_).le (by simp)⟩
    simp [prog, TM2.stepAux, st, update_st, readP, cmpE]
  | case2 r =>
    refine ⟨false, (Run.single ?_).le (by simp)⟩
    simp [prog, TM2.stepAux, st, update_st, readP, cmpE]
  | case3 =>
    obtain ⟨v₁, h₁⟩ := ebit_last c a ns t o v
    have h₂ : Run prog 1 ⟨some (.ebit (upd c false (ns.headD false))), v₁,
        st [] a ns.tail (ns.take 1 ++ t) o⟩
        ⟨some (.drain (upd c false (ns.headD false))), false,
          st [] a ns.tail (ns.take 1 ++ t) o⟩ :=
      Run.single (by simp [prog, TM2.stepAux, st, update_st])
    refine ⟨false, ?_⟩
    have h := (h₁.trans h₂).le (B := 2) le_rfl
    cases ns <;> simpa [readP, cmpE] using h
  | case4 b r ih =>
    obtain ⟨v₁, h₁⟩ := ebit_step c b r a ns t o v
    obtain ⟨v', h⟩ := ih ns.tail (ns.take 1 ++ t) (upd c b (ns.headD false)) v₁
    refine ⟨v', ?_⟩
    have h' := ((h₁.le le_rfl).trans h).mono (B' := (true :: b :: r).length + 1)
      (by simp only [List.length_cons]; omega)
    have hd : ns.tail.drop (readP r).1.length = ns.drop ((readP r).1.length + 1) := by
      cases ns <;> simp
    simpa [readP, cmpE, take_tail_reverse, hd] using h'

/-- Finishing the comparison moves the rest of the bound onto the save stack. -/
private theorem drain_run (x a ns t o : List Bool) (c v : Bool) :
    ∃ v', RunLe prog (ns.length + 1) ⟨some (.drain c), v, st x a ns t o⟩
      ⟨some (.check (drainP c ns)), v', st x a [] (ns.reverse ++ t) o⟩ := by
  induction ns generalizing c t v with
  | nil =>
    refine ⟨false, (Run.single ?_).le (by simp)⟩
    simp [prog, TM2.stepAux, st, drainP]
  | cons d ns ih =>
    obtain ⟨v', h⟩ := ih (d :: t) (upd c false d) d
    have h₁ : Run prog 1 ⟨some (.drain c), v, st x a (d :: ns) t o⟩
        ⟨some (.drain (upd c false d)), d, st x a ns (d :: t) o⟩ :=
      Run.single (by cases d <;> simp [prog, save, TM2.stepAux, st, update_st])
    refine ⟨v', ?_⟩
    have h' := ((h₁.le le_rfl).trans h).mono (B' := (d :: ns).length + 1)
      (by simp only [List.length_cons]; omega)
    simpa [drainP, List.reverse_cons, List.append_assoc] using h'

private theorem isBitBlock_some (xs : List Bool) : IsBitBlock some xs xs := by
  simp [IsBitBlock]

private theorem endsBitBlock_nil : EndsBitBlock (some : Bool → Option Bool) [] := rfl

/-- Restoring the bound moves the save stack back. -/
private theorem restore_run (x a n t o : List Bool) (v : Bool) :
    ∃ v', Run prog (t.length + 1) ⟨some .restore, v, st x a n t o⟩
      ⟨some .elem, v', st x a (t.reverse ++ n) [] o⟩ := by
  obtain ⟨v', S', h, hT, hN, hk⟩ := moveB_run (M := prog) (self := .restore) (next := .elem)
    (a := K.T) (b := K.N) (d := some) (g := id) rfl (by decide) t t [] v (st x a n t o)
    (by simp [st]) (isBitBlock_some t) endsBitBlock_nil
  have hS : S' = st x a (t.reverse ++ n) [] o := by
    funext k
    cases k
    · exact hk .X (by decide) (by decide)
    · exact hk .A (by decide) (by decide)
    · simpa [st] using hN
    · simpa [st] using hT
    · exact hk .O (by decide) (by decide)
  exact ⟨v', hS ▸ h⟩

/-- Moving the reversed bound onto its working stack. -/
private theorem flip_run (x a n t o : List Bool) (v : Bool) :
    ∃ v', Run prog (a.length + 1) ⟨some .flip, v, st x a n t o⟩
      ⟨some .elem, v', st x [] (a.reverse ++ n) t o⟩ := by
  obtain ⟨v', S', h, hA, hN, hk⟩ := moveB_run (M := prog) (self := .flip) (next := .elem)
    (a := K.A) (b := K.N) (d := some) (g := id) rfl (by decide) a a [] v (st x a n t o)
    (by simp [st]) (isBitBlock_some a) endsBitBlock_nil
  have hS : S' = st x [] (a.reverse ++ n) t o := by
    funext k
    cases k
    · exact hk .X (by decide) (by decide)
    · simpa [st] using hA
    · simpa [st] using hN
    · exact hk .T (by decide) (by decide)
    · exact hk .O (by decide) (by decide)
  exact ⟨v', hS ▸ h⟩

/-- The element loop: every frame is compared with the bound, which is restored after each. -/
private theorem elems_run (ns : List Bool) : ∀ (y a : List Bool) (v : Bool), ∃ v' S',
    RunLe prog ((y.length + 1) * (y.length + 2 * ns.length + 8))
      ⟨some .elem, v, st y a ns [] []⟩ ⟨some .done, v', S'⟩ ∧ S' .O = [elemsP ns y] := by
  intro y
  induction hy : y.length using Nat.strong_induction_on generalizing y with
  | _ m ih =>
  intro a v
  by_cases hnil : y = []
  · subst hnil
    refine ⟨false, st [] a ns [] [true], (Run.single ?_).le (by nlinarith),
      by simp [st, elemsP_nil]⟩
    simp [prog, TM2.stepAux, st, update_st]
  obtain ⟨b, y', rfl⟩ := List.exists_cons_of_ne_nil hnil
  rw [← hy]
  set e := (readP (b :: y')).1
  set r := (readP (b :: y')).2
  set c := drainP (cmpE false e ns) (ns.drop e.length)
  have h₀ : Run prog 1 ⟨some .elem, v, st (b :: y') a ns [] []⟩
      ⟨some (.ebit false), true, st (b :: y') a ns [] []⟩ :=
    Run.single rfl
  obtain ⟨v₁, h₁⟩ := ebit_run (b :: y') a ns [] [] false true
  obtain ⟨v₂, h₂⟩ := drain_run r a (ns.drop e.length) ((ns.take e.length).reverse ++ [])
    [] (cmpE false e ns) v₁
  have hT : (ns.drop e.length).reverse ++ ((ns.take e.length).reverse ++ []) = ns.reverse := by
    rw [List.append_nil, ← List.reverse_append, List.take_append_drop]
  rw [hT] at h₂
  have hcd : drainP (cmpE false e ns) (ns.drop e.length) = c := rfl
  rw [hcd] at h₂
  have hr : r.length < m := hy ▸ readP_snd_length_lt _ hnil
  have hns : (ns.drop e.length).length ≤ ns.length := by simp
  have hcost : 1 + ((b :: y').length + 1) + ((ns.drop e.length).length + 1) ≤
      (b :: y').length + 2 * ns.length + 4 := by omega
  cases hc : c with
  | false =>
    have h₃ : Run prog 1 ⟨some (.check false), v₂, st r a [] ns.reverse []⟩
        ⟨some .done, v₂, st r a [] ns.reverse [false]⟩ :=
      Run.single (by simp [prog, TM2.stepAux, st, update_st])
    rw [hc] at h₂
    refine ⟨v₂, st r a [] ns.reverse [false], ?_, ?_⟩
    · have h := (((h₀.le le_rfl).trans h₁).trans h₂).trans (h₃.le le_rfl)
      refine h.mono ?_
      have : (b :: y').length + 2 * ns.length + 5 ≤
          ((b :: y').length + 1) * ((b :: y').length + 2 * ns.length + 8) := by nlinarith
      omega
    · rw [elemsP_ne_nil _ _ hnil]
      have hc' : drainP (cmpE false e ns) (ns.drop e.length) = false := hc
      simp only [e] at hc'
      simp [st, hc']
  | true =>
    have h₃ : Run prog 1 ⟨some (.check true), v₂, st r a [] ns.reverse []⟩
        ⟨some .restore, v₂, st r a [] ns.reverse []⟩ :=
      Run.single (by simp [prog, TM2.stepAux])
    rw [hc] at h₂
    obtain ⟨v₄, h₄⟩ := restore_run r a [] ns.reverse [] v₂
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h₄
    obtain ⟨v', S', h₅, hO⟩ := ih r.length hr r rfl a v₄
    refine ⟨v', S', ?_, ?_⟩
    · have h := ((((h₀.le le_rfl).trans h₁).trans h₂).trans (h₃.le le_rfl)).trans
        ((h₄.le le_rfl).trans h₅)
      refine h.mono ?_
      have hr' : r.length + 1 ≤ (b :: y').length := hy ▸ hr
      have : (r.length + 1) * (r.length + 2 * ns.length + 8) ≤
          (b :: y').length * ((b :: y').length + 2 * ns.length + 8) :=
        Nat.mul_le_mul hr' (by omega)
      nlinarith
    · rw [hO, elemsP_ne_nil _ _ hnil]
      have hc' : drainP (cmpE false e ns) (ns.drop e.length) = true := hc
      simp only [e, r] at hc' ⊢
      simp [hc']

/-- The whole decider run. -/
private theorem lessAll_run (y : List Bool) : ∃ v S',
    RunLe prog (12 * (y.length + 1) ^ 2) ⟨some .readN, false, st y [] [] [] []⟩
      ⟨some .done, v, S'⟩ ∧ S' .O = [lessAll y] := by
  obtain ⟨v₁, h₁⟩ := readN_run y [] [] [] [] false
  rw [List.append_nil] at h₁
  obtain ⟨v₂, h₂⟩ := flip_run (readP y).2 (readP y).1.reverse [] [] [] v₁
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h₂
  obtain ⟨v, S', h₃, hO⟩ := elems_run (readP y).1 (readP y).2 [] v₂
  refine ⟨v, S', ?_, hO⟩
  have h := (h₁.trans (h₂.le le_rfl)).trans h₃
  refine h.mono ?_
  have ha := readP_length y
  have hb : ((readP y).2.length + 1) * ((readP y).2.length + 2 * (readP y).1.length + 8) ≤
      (y.length + 1) * (3 * y.length + 8) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- The comparison machine as a host component. -/
private def comp : Host.Comp where
  K := K
  Γ := fun _ => Bool
  L := Lab
  prog := prog
  ks := [.X, .A, .N, .T, .O]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

private theorem isPolyTime : ComplexityTheory.IsPolyTime lessAll := by
  apply Host.isPolyTime_decider (c := comp) (cX := K.X) (cO := K.O) (gX := id)
    (start := Lab.readN) (done := Lab.done) (Equiv.refl Bool) lessAll
    (Polynomial.C 12 * (Polynomial.X + 1) ^ 2) rfl
  intro x
  obtain ⟨v, S', h, hO⟩ := lessAll_run x
  have hS : update (fun _ : K => ([] : List Bool)) K.X (x.map id) = st x [] [] [] [] := by
    funext k
    cases k <;> simp [st]
  refine ⟨v, S', ?_, hO⟩
  change RunLe prog _ ⟨some Lab.readN, false,
    update (fun _ : K => ([] : List Bool)) K.X (x.map id)⟩ ⟨some Lab.done, v, S'⟩
  rw [hS]
  exact h.mono (le_of_eq (by simp))

end LessAll


/-! ### Finite-state checks on the fields -/

/-- State `0` begins a frame, `2` expects a payload bit, `1` expects a marker after a bit; the
flag records an empty frame. -/
private def posStep (q : Fin 3 × Bool) (b : Bool) : (Fin 3 × Bool) × List Bool :=
  (if q.1 = 0 then (if b then (2, q.2) else (0, true))
   else if q.1 = 2 then (1, q.2)
   else if b then (2, q.2) else (0, q.2), [])

/-- Emits `[true]` exactly when no frame of a framed list is empty. -/
private def posScan : List Bool → List Bool := scan posStep (fun q => [!q.2]) (0, false)

private theorem posScan_frame_inner (p r : List Bool) (bad : Bool) :
    scan posStep (fun q => [!q.2]) (1, bad) (delimit p ++ r) =
      scan posStep (fun q => [!q.2]) (0, bad) r := by
  induction p with
  | nil => simp [delimit, scan, posStep]
  | cons b p ih => simpa [delimit, scan, posStep] using ih

private theorem posScan_frame (p r : List Bool) (bad : Bool) :
    scan posStep (fun q => [!q.2]) (0, bad) (delimit p ++ r) =
      scan posStep (fun q => [!q.2]) (0, bad || p.isEmpty) r := by
  cases p with
  | nil => simp [delimit, scan, posStep]
  | cons b p => simpa [delimit, scan, posStep] using posScan_frame_inner p r bad

private theorem posScan_frames (ps : List (List Bool)) :
    posScan (ps.map delimit).flatten = [ps.all fun p => !p.isEmpty] := by
  suffices h : ∀ bad, scan posStep (fun q => [!q.2]) (0, bad) (ps.map delimit).flatten =
      [!bad && ps.all fun p => !p.isEmpty] from by simpa [posScan] using h false
  induction ps with
  | nil => intro bad; simp [scan]
  | cons p ps ih =>
    intro bad
    rw [List.map_cons, List.flatten_cons, posScan_frame, ih]
    cases bad <;> cases p <;> simp

/-- Emits `[true]` exactly when the input is nonempty. -/
private def nonemptyScan : List Bool → List Bool :=
  scan (fun _ _ => (true, [])) (fun q => [q]) false

private theorem nonemptyScan_eq (y : List Bool) : nonemptyScan y = [!y.isEmpty] := by
  have h : ∀ y, scan (fun (_ : Bool) (_ : Bool) => (true, ([] : List Bool))) (fun q => [q])
      true y = [true] := by
    intro y
    induction y with
    | nil => rfl
    | cons b y ih => simpa [scan] using ih
  cases y with
  | nil => rfl
  | cons b y => simpa [nonemptyScan, scan] using h y

/-- Copy the first frame verbatim, emit the payload of the second frame, drop the rest. -/
private def selStep (q : Fin 5) (b : Bool) : Fin 5 × List Bool :=
  if q = 0 then (if b then (1, [true]) else (2, [false]))
  else if q = 1 then (0, [b])
  else if q = 2 then (if b then (3, []) else (4, []))
  else if q = 3 then (2, [b])
  else (4, [])

private def sel : List Bool → List Bool := scan selStep (fun _ => []) 0

private theorem sel_drop (k : List Bool) : scan selStep (fun _ => []) 4 k = [] := by
  induction k with
  | nil => rfl
  | cons b k ih => simpa [scan, selStep] using ih

private theorem sel_second (p k : List Bool) :
    scan selStep (fun _ => []) 2 (delimit p ++ k) = p := by
  induction p with
  | nil => simpa [delimit, scan, selStep] using sel_drop k
  | cons b p ih => simpa [delimit, scan, selStep] using ih

private theorem sel_raw (a p k : List Bool) :
    sel (delimit a ++ (delimit p ++ k)) = delimit a ++ p := by
  unfold sel
  induction a with
  | nil => simpa [delimit, scan, selStep] using sel_second p k
  | cons b a ih => simpa [delimit, scan, selStep] using ih

/-- The comparison input: the number of sizes in canonical binary, then `a₀` and the members of
`S`, each normalized to its canonical binary frame. -/
private def pre (x : List Bool) : List Bool :=
  delimit (encodeNat (marks [true] (field true false x)).length) ++ normList (sel (rest x))

private theorem marks_length (ps : List (List Bool)) :
    (marks [true] (ps.map delimit).flatten).length = ps.length := by
  rw [marks_frames]
  simp

private theorem normList_encode (ps : List (List Bool)) :
    normList (ps.map delimit).flatten =
      ((ps.map decodeNat).map fun v => delimit (encodeNat v)).flatten := by
  rw [normList_frames]
  change (((ps.map decodeNat).map encodeNat).map delimit).flatten = _
  simp [List.map_map, Function.comp_def]

private theorem pre_raw (ps : List (List Bool)) (a : List Bool) (ss : List (List Bool))
    (k : List Bool) :
    pre (rawInstance ps a ss k) = delimit (encodeNat ps.length) ++
      (((a :: ss).map decodeNat).map fun v => delimit (encodeNat v)).flatten := by
  simp only [pre, rawInstance, rest, field_delimit, ↓reduceIte, Bool.false_eq_true,
    List.append_nil, List.nil_append, marks_length, sel_raw]
  rw [← normList_encode]
  rfl

/-! ### The validity decider -/

/-- **Raw input validation.** Accept exactly the bit strings that decode to a well-formed
CONSTRAINED PARTITION instance. -/
private def inputOK (x : List Bool) : Bool :=
  valid x && (posScan (field true false x)).headD false &&
    (nonemptyScan (rest (rest (rest x)))).headD false && LessAll.lessAll (pre x)

private theorem decodeNat_pos_iff (p : List Bool) : 0 < decodeNat p ↔ p ≠ [] := by
  constructor
  · rintro h rfl
    simp [decodeNat, decodeNum] at h
  · intro h
    simp only [decodeNat, decodeNum, h, ↓reduceIte]
    rw [PosNum.cast_to_num, Num.cast_pos]
    exact PosNum.cast_pos (α := ℕ) (decodePosNum p)

private theorem inputOK_raw (ps : List (List Bool)) (a : List Bool) (ss : List (List Bool))
    (k : List Bool) :
    inputOK (rawInstance ps a ss k) = true ↔
      WellFormed (ps.map decodeNat, decodeNat a, ss.map decodeNat, decodeNat k) := by
  have hl : LessAll.lessAll (pre (rawInstance ps a ss k)) =
      ((a :: ss).map decodeNat).all fun v => decide (v < ps.length) := by
    rw [pre_raw, LessAll.lessAll_encode]
  simp only [inputOK, valid_raw, Bool.true_and, hl]
  simp only [rawInstance, rest, field_delimit, ↓reduceIte, Bool.false_eq_true,
    List.append_nil, List.nil_append, posScan_frames, nonemptyScan_eq]
  simp only [WellFormed, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, decodeNat_pos_iff, List.length_map, List.map_cons, List.all_cons,
    List.all_map, Bool.and_eq_true, List.all_eq_true, Function.comp_apply, decide_eq_true_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, List.headD_cons]
  tauto

/-- **Correctness of raw input validation.** -/
private theorem inputOK_iff (x : List Bool) :
    inputOK x = true ↔ ∃ i, bitDecode (α := ConstrainedPartitionInstance) x = some i ∧
      WellFormed i := by
  by_cases hv : valid x = true
  · obtain ⟨ps, a, ss, k, rfl⟩ := (valid_iff_raw x).1 hv
    rw [inputOK_raw, decode_raw]
    simp
  · have hn : inputOK x = false := by simp [inputOK, Bool.eq_false_iff.2 hv]
    simp [hn, decode_of_not_valid hv]


/-! ### Polynomial time -/

private theorem polyHead : IsPolyTime (fun x : List Bool => x.headD false) :=
  isPolyTime_dup.comp (isPolyTime_heads fun a _ => a)

private theorem polyRest : IsPolyTime rest := polyField false true

private theorem polyUndelimit : IsPolyTime (fun x : List Bool => (undelimit x).isSome) := by
  have h := (polyScan (synStep false) _ (0 : Fin 4)).comp polyHead (f := syntaxFlag false 0)
  simpa [Function.comp_def, syntax_one] using h

private theorem polyBlocksSome : IsPolyTime (fun x : List Bool => (undelimitBlocks x).isSome) := by
  have h := (polyScan (synStep true) _ (0 : Fin 4)).comp polyHead (f := syntaxFlag true 0)
  have he (x : List Bool) : syntaxFlag true 0 x = [(undelimitBlocks x).isSome] :=
    syntax_list_aux x.length x le_rfl
  simpa [Function.comp_def, he] using h

private theorem polyValid : IsPolyTime valid :=
  (((polyUndelimit.combine Bool.and ((polyField true false).comp polyBlocksSome)).combine
    Bool.and (polyRest.comp polyUndelimit)).combine Bool.and
      ((polyRest.comp polyRest).comp polyUndelimit)).combine Bool.and
        (((polyRest.comp polyRest).comp (polyField true false)).comp polyBlocksSome)

private theorem polyPre : IsPolyTime pre :=
  polyAppend ((polyField true false).comp ((polyScan _ _ _).comp polyFramedLength))
    (polyRest.comp ((polyScan selStep _ _).comp (polyScan _ _ _)))

/-- **Raw input validation is polynomial-time.** -/
private theorem isPolyTime_inputOK : IsPolyTime inputOK :=
  (((polyValid.combine Bool.and
    (((polyField true false).comp (polyScan posStep _ _)).comp polyHead)).combine Bool.and
      ((((polyRest.comp polyRest).comp polyRest).comp (polyScan _ _ _)).comp polyHead)).combine
        Bool.and (polyPre.comp LessAll.isPolyTime))

/-! ### Field projections -/

/-- **The sizes field.** The raw frame payload holding the PARTITION sizes. -/
private def asField : List Bool → List Bool := field true false

private theorem isPolyTime_asField : IsPolyTime asField := polyField true false

/-- The sizes field decodes to the instance's PARTITION component, so
`Partition.reduceToSubsetSum (asField x)` is the SUBSET SUM image of the sizes. -/
private theorem bitDecode_asField (x : List Bool) (i : ConstrainedPartitionInstance)
    (h : bitDecode (α := ConstrainedPartitionInstance) x = some i) :
    bitDecode (α := List ℕ) (asField x) = some i.1 := by
  obtain ⟨p, r, rfl, hp, -⟩ := PolynomialEncoding.decoded_pair_parts h
  simpa [asField, field_delimit] using hp

/-- The interface form used by the membership assembly. -/
private theorem bitDecode_asField_of_wellFormed (x : List Bool) (i : ConstrainedPartitionInstance)
    (h : bitDecode (α := ConstrainedPartitionInstance) x = some i) (_ : WellFormed i) :
    bitDecode (α := List ℕ) (asField x) = some i.1 :=
  bitDecode_asField x i h

/-- The `a₀` field. -/
private def a0Field (x : List Bool) : List Bool := field true false (rest x)

/-- The `S` field. -/
private def sField (x : List Bool) : List Bool := field true false (rest (rest x))

/-- The bound field. -/
private def kField (x : List Bool) : List Bool := rest (rest (rest x))

private theorem isPolyTime_a0Field : IsPolyTime a0Field := polyRest.comp (polyField true false)

private theorem isPolyTime_sField : IsPolyTime sField :=
  (polyRest.comp polyRest).comp (polyField true false)

private theorem isPolyTime_kField : IsPolyTime kField := (polyRest.comp polyRest).comp polyRest

private theorem bitDecode_fields (x : List Bool) (i : ConstrainedPartitionInstance)
    (h : bitDecode (α := ConstrainedPartitionInstance) x = some i) :
    bitDecode (α := ℕ) (a0Field x) = some i.2.1 ∧
      bitDecode (α := List ℕ) (sField x) = some i.2.2.1 ∧
        bitDecode (α := ℕ) (kField x) = some i.2.2.2 := by
  obtain ⟨p, r₁, rfl, -, h₁⟩ := PolynomialEncoding.decoded_pair_parts h
  obtain ⟨a, r₂, rfl, ha, h₂⟩ := PolynomialEncoding.decoded_pair_parts h₁
  obtain ⟨sp, k, rfl, hs, hk⟩ := PolynomialEncoding.decoded_pair_parts h₂
  simp only [a0Field, sField, kField, rest, field_delimit, ↓reduceIte, Bool.false_eq_true,
    List.append_nil, List.nil_append]
  exact ⟨ha, hs, hk⟩

/-- One `true` per size: a unary count of the sizes. -/
private def sizeMarks (x : List Bool) : List Bool := marks [true] (asField x)

private theorem isPolyTime_sizeMarks : IsPolyTime sizeMarks :=
  isPolyTime_asField.comp (polyScan _ _ _)

private theorem sizeMarks_eq (x : List Bool) (i : ConstrainedPartitionInstance)
    (h : bitDecode (α := ConstrainedPartitionInstance) x = some i) :
    sizeMarks x = List.replicate i.1.length true := by
  have hd := bitDecode_asField x i h
  rw [PolynomialEncoding.decode_list_nat] at hd
  obtain ⟨ps, hps, he⟩ := Option.map_eq_some_iff.mp hd
  rw [sizeMarks, PolynomialEncoding.blocks_decode_sound hps, marks_frames, ← he,
    List.length_map, List.flatten_replicate_singleton]

end MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition.InputValidation

/-! ## The certificate and the assembly of the verifier

On a well-formed instance, feasibility is equivalent to a positional certificate
(`feasible_iff_witness`); three polynomial-time checks with their specifications give NP
membership (`mem_NP_of_helpers`). -/

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition.Certificate

open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition
open Cslib.Complexity.Karp

/-- The positions selected by `ws`, as a list. -/
private def selList (ws : List Bool) : List ℕ :=
  (List.range ws.length).filter fun j => ws.getD j false

/-! ### Selection by a mask -/

private theorem pick_eq : ∀ (as : List ℕ) (ws : List Bool),
    SSVerify.pick as ws =
      ((List.range as.length).filter fun j => ws.getD j false).map (as.getD · 0) := by
  intro as
  induction as with
  | nil => intro ws; rfl
  | cons a as ih =>
    intro ws
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    cases ws with
    | nil =>
      simp only [SSVerify.pick, List.headD_nil, Bool.false_eq_true, ↓reduceIte, List.tail_nil,
        ih, List.getD_nil]
      simp
    | cons b t =>
      cases b <;> simp [SSVerify.pick, ih, Function.comp_def]

private theorem countP_range_eq_card (p : ℕ → Bool) (n : ℕ) :
    (List.range n).countP p = ((Finset.range n).filter fun j => p j = true).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext j
  simp

private theorem sum_range_getD (as : List ℕ) :
    ∑ j ∈ Finset.range as.length, as.getD j 0 = as.sum := by
  induction as using List.reverseRecOn with
  | nil => simp
  | append_singleton as a ih =>
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ, List.sum_append,
      List.sum_singleton, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_singleton]
    rw [← ih]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hj',
      List.getElem_append_left hj']

section Mask

variable (as : List ℕ) (ws : List Bool) (hl : ws.length = as.length)

/-- The selected positions as a set. -/
private def selSet : Finset ℕ := (selList ws).toFinset

private theorem mem_selSet {j : ℕ} : j ∈ selSet ws ↔ j < ws.length ∧ ws.getD j false = true := by
  simp [selSet, selList]

include hl in
private theorem pick_double_sum :
    (SSVerify.pick (as.map (· * 2)) ws).sum = 2 * ∑ j ∈ selSet ws, as.getD j 0 := by
  rw [pick_eq, List.length_map, selSet, selList, hl,
    List.sum_toFinset _ (List.nodup_range.filter _), ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [show (0 : ℕ) = 0 * 2 from rfl, List.getD_map]
  ring

private theorem selCount_eq (S : List ℕ) :
    SideDecider.selectedInS S ws = (S.toFinset.filter (· ∈ selSet ws)).card := by
  rw [SideDecider.selectedInS, countP_range_eq_card]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    List.mem_toFinset, mem_selSet]
  constructor
  · rintro ⟨hj, hw, hs⟩; exact ⟨hs, hj, hw⟩
  · rintro ⟨hs, hj, hw⟩; exact ⟨hj, hw, hs⟩

end Mask

/-- The mask of a set of positions. -/
private def maskOf (n : ℕ) (A : Finset ℕ) : List Bool := (List.range n).map fun j => decide (j ∈ A)

private theorem maskOf_length (n : ℕ) (A : Finset ℕ) : (maskOf n A).length = n := by simp [maskOf]

private theorem selSet_maskOf (n : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.range n) :
    selSet (maskOf n A) = A := by
  ext j
  rw [mem_selSet, maskOf_length]
  constructor
  · rintro ⟨hj, hw⟩
    rw [List.getD_eq_getElem _ _ (by rw [maskOf_length]; exact hj)] at hw
    simpa [maskOf] using hw
  · intro hj
    have hn := Finset.mem_range.1 (hA hj)
    refine ⟨hn, ?_⟩
    rw [List.getD_eq_getElem _ _ (by rw [maskOf_length]; exact hn)]
    simp [maskOf, hj]

/-! ### The certificate characterization -/

/-- The side conditions on a positional witness. -/
private def SideOK (i : ConstrainedPartitionInstance) (ws : List Bool) : Prop :=
  ws.length = i.1.length ∧ ws.getD i.2.1 false = true ∧ i.2.2.2 ≤ SideDecider.selectedInS i.2.2.1 ws

private theorem feasible_iff_witness (i : ConstrainedPartitionInstance) (hw : WellFormed i) :
    ConstrainedPartitionFeasible i ↔
      ∃ ws : List Bool, SideOK i ws ∧ (SSVerify.pick (i.1.map (· * 2)) ws).sum = i.1.sum := by
  classical
  obtain ⟨-, hp₀, hS, -⟩ := hw
  constructor
  · rintro ⟨A', hA', heq, hcount⟩
    -- Put `a₀` on the selected side.
    obtain ⟨A, hA, hp, hhalf, hK⟩ : ∃ A : Finset ℕ, A ⊆ Finset.range i.1.length ∧ i.2.1 ∈ A ∧
        2 * ∑ j ∈ A, i.1.getD j 0 = i.1.sum ∧
          i.2.2.2 ≤ (i.2.2.1.toFinset.filter (· ∈ A)).card := by
      have htot := Finset.sum_sdiff (f := fun j => i.1.getD j 0) hA'
      rw [sum_range_getD] at htot
      by_cases h : i.2.1 ∈ A'
      · refine ⟨A', hA', h, by omega, hcount.trans (le_of_eq ?_)⟩
        congr 1; ext s; simp [h]
      · refine ⟨Finset.range i.1.length \ A', Finset.sdiff_subset,
          Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hp₀, h⟩, by omega, hcount.trans (le_of_eq ?_)⟩
        congr 1
        ext s
        simp only [Finset.mem_filter, List.mem_toFinset, h, iff_false, Finset.mem_sdiff,
          Finset.mem_range]
        exact ⟨fun ⟨hs, hn⟩ => ⟨hs, hS s hs, hn⟩, fun ⟨hs, _, hn⟩ => ⟨hs, hn⟩⟩
    refine ⟨maskOf i.1.length A, ⟨maskOf_length _ _, ?_, ?_⟩, ?_⟩
    · have := (mem_selSet (maskOf i.1.length A)).1 (by rw [selSet_maskOf _ _ hA]; exact hp)
      exact this.2
    · rw [selCount_eq, selSet_maskOf _ _ hA]
      exact hK
    · rw [pick_double_sum _ _ (maskOf_length _ _), selSet_maskOf _ _ hA, hhalf]
  · rintro ⟨ws, ⟨hl, hp, hK⟩, hsum⟩
    have hA : selSet ws ⊆ Finset.range i.1.length := by
      intro j hj
      exact Finset.mem_range.2 (hl ▸ ((mem_selSet ws).1 hj).1)
    have hpA : i.2.1 ∈ selSet ws := (mem_selSet ws).2 ⟨hl ▸ hp₀, hp⟩
    have hhalf := pick_double_sum i.1 ws hl
    rw [hsum] at hhalf
    refine ⟨selSet ws, hA, ?_, ?_⟩
    · have htot := Finset.sum_sdiff (f := fun j => i.1.getD j 0) hA
      rw [sum_range_getD] at htot
      omega
    · rw [selCount_eq] at hK
      refine hK.trans (le_of_eq ?_)
      congr 1; ext s; simp [hpA]

/-! ### Assembly -/

/-- The helper functions on raw bitstrings and their specifications. -/
private structure Helpers where
  /-- Some well-formed instance decodes. -/
  inputOK : List Bool → Bool
  /-- The raw size field. -/
  asField : List Bool → List Bool
  /-- The side conditions on the positional witness. -/
  sideCheck : List Bool × List Bool → Bool
  poly_input : ComplexityTheory.IsPolyTime inputOK
  poly_as : ComplexityTheory.IsPolyTime asField
  poly_side : ComplexityTheory.IsPolyTime sideCheck
  input_spec : ∀ x, inputOK x = true ↔
    ∃ i, bitDecode (α := ConstrainedPartitionInstance) x = some i ∧ WellFormed i
  as_spec : ∀ x i, bitDecode (α := ConstrainedPartitionInstance) x = some i → WellFormed i →
    bitDecode (α := List ℕ) (asField x) = some i.1
  side_spec : ∀ x i w, bitDecode (α := ConstrainedPartitionInstance) x = some i →
    WellFormed i → (sideCheck (x, w) = true ↔ SideOK i w)

open MetaMathlibExt.Complexity.NPComplete.Partition in
/-- The verifier. -/
private def verifier (H : Helpers) (q : List Bool × List Bool) : Bool :=
  (H.inputOK q.1 && SSVerify.ssCheck (reduceToSubsetSum (H.asField q.1)) q.2) && H.sideCheck q

private theorem ssCheck_encode (as : List ℕ) (t : ℕ) (w : List Bool) :
    SSVerify.ssCheck (encodeSS as t) w = true ↔ (SSVerify.pick as w).sum = t := by
  simp [SSVerify.ssCheck, SSVerify.decodeSS_eq_some.mpr (rfl : encodeSS as t = _)]

open MetaMathlibExt.Complexity.NPComplete.Partition in
private theorem verifier_poly (H : Helpers) : ComplexityTheory.IsPolyTime (verifier H) := by
  have h₁ : ComplexityTheory.IsPolyTime fun q : List Bool × List Bool => H.inputOK q.1 :=
    Cslib.Complexity.isPolyTime_fst.comp H.poly_input
  have h₂ : ComplexityTheory.IsPolyTime fun q : List Bool × List Bool =>
      SSVerify.ssCheck (reduceToSubsetSum (H.asField q.1)) q.2 :=
    (H.poly_as.comp MembershipMachine.isPolyTime_reduceToSubsetSum).map_fst.comp
      isPolyTime_ssCheck
  exact Streaming.polyCombinePair (Streaming.polyCombinePair h₁ h₂) H.poly_side

open MetaMathlibExt.Complexity.NPComplete.Partition in
/-- **CONSTRAINED PARTITION is in NP, given the helpers.** -/
private theorem mem_NP_of_helpers (H : Helpers) :
    constrainedPartitionDec ∈ ComplexityTheory.NP := by
  classical
  refine ⟨Polynomial.X, verifier H, verifier_poly H, fun x => ?_⟩
  rw [Polynomial.eval_X]
  cases hd : bitDecode (α := ConstrainedPartitionInstance) x with
  | none =>
    have hin : H.inputOK x = false := by
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨i, hi, -⟩ := (H.input_spec x).1 h
      rw [hd] at hi
      cases hi
    simp [constrainedPartitionDec, hd, verifier, hin]
  | some i =>
    by_cases hw : WellFormed i
    · have hin : H.inputOK x = true := (H.input_spec x).2 ⟨i, hd, hw⟩
      have hred : reduceToSubsetSum (H.asField x) = encodeSS (i.1.map (· * 2)) i.1.sum := by
        simp [reduceToSubsetSum, H.as_spec x i hd hw]
      have hn : i.1.length ≤ x.length := by
        obtain ⟨as, r⟩ := i
        exact Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hd
      have hdec : constrainedPartitionDec x = true ↔ ConstrainedPartitionFeasible i := by
        simp [constrainedPartitionDec, hd, hw]
      rw [hdec, feasible_iff_witness i hw]
      constructor
      · rintro ⟨ws, hside, hsum⟩
        refine ⟨ws, hside.1 ▸ hn, ?_⟩
        simp only [verifier, hin, Bool.true_and, Bool.and_eq_true, hred, ssCheck_encode]
        exact ⟨hsum, (H.side_spec x i ws hd hw).2 hside⟩
      · rintro ⟨w, -, hv⟩
        simp only [verifier, hin, Bool.true_and, Bool.and_eq_true, hred, ssCheck_encode] at hv
        exact ⟨w, (H.side_spec x i w hd hw).1 hv.2, hv.1⟩
    · have hin : H.inputOK x = false := by
        rw [Bool.eq_false_iff]
        intro h
        obtain ⟨i', hi, hw'⟩ := (H.input_spec x).1 h
        rw [hd] at hi
        cases hi
        exact hw hw'
      simp [constrainedPartitionDec, hd, hw, verifier, hin]

end MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition.Certificate

/-! ## Packing the side-condition data

`sidePack (x, w)` writes, with finite-state passes only, the packed input of the side-condition
decider: on an input decoding to `i`, it is `SideDecider.pack` of `i` and `w`. -/

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition.SidePack

open MetaMathlibExt MetaMathlibExt.BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition.Streaming
open MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition.SideDecider
  (packBit packSep packMark)

/-! ### The packed format -/

/-- The packed side-condition data of an instance and a witness. -/
private def packSide (i : ConstrainedPartitionInstance) (w : List Bool) : List Bool :=
  (List.replicate i.1.length packMark).flatten ++ packSep ++ w.flatMap packBit ++ packSep ++
    (Computability.encodeNat i.2.1).flatMap packBit ++ packSep ++
    (Computability.encodeNat i.2.2.2).flatMap packBit ++ packSep ++
    i.2.2.1.flatMap (fun s => (Computability.encodeNat s).flatMap packBit ++ packMark)

/-! ### Finite-state passes -/

/-- Canonical binary code of each block, each followed by `tail`. -/
private def numCode (tail : List Bool) : List Bool → List Bool :=
  blocks packBit fun extra => (if extra then packBit true else []) ++ tail

private theorem numCode_frame (tail p r : List Bool) :
    numCode tail (delimit p ++ r) =
      (encodeNat (decodeNat p)).flatMap packBit ++ tail ++ numCode tail r := by
  unfold numCode
  rw [blocks, blocks_frame, ← FramedCNF.normalizeNat_eq_encode_decode, FramedCNF.normalizeNat]
  cases hl : p.getLast? with
  | none =>
    simp
    rfl
  | some b => (cases b <;> simp [List.append_assoc]) <;> rfl

private theorem numCode_single (tail p : List Bool) :
    numCode tail (delimit p) = (encodeNat (decodeNat p)).flatMap packBit ++ tail := by
  simpa [show numCode tail [] = [] from rfl] using numCode_frame tail p []

private theorem numCode_frames (tail : List Bool) (ps : List (List Bool)) :
    numCode tail (ps.map delimit).flatten =
      ps.flatMap fun p => (encodeNat (decodeNat p)).flatMap packBit ++ tail := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, numCode_frame, ih,
      List.append_assoc]

/-- One `mark` per block. -/
private def markAll : List Bool → List Bool := blocks (fun _ => []) fun _ => packMark

private theorem markAll_frames (ps : List (List Bool)) :
    markAll (ps.map delimit).flatten = (List.replicate ps.length packMark).flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_cons, List.replicate_succ]
    change scan _ _ _ (delimit p ++ _) = _
    rw [blocks_frame]
    have hempty : p.flatMap (fun _ => ([] : List Bool)) = [] := by induction p <;> simp_all
    simp [hempty, ← ih, markAll, blocks]

/-- Each witness bit as a payload bit. -/
private def codeAll : List Bool → List Bool :=
  scan (fun (_ : Unit) b => ((), packBit b)) (fun _ => []) ()

private theorem codeAll_eq (w : List Bool) : codeAll w = w.flatMap packBit := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [codeAll, scan, List.flatMap_cons, List.append_cancel_left_eq] at ih ⊢; exact ih

/-- The constant map. -/
private def constBits (c : List Bool) : List Bool → List Bool :=
  scan (fun (_ : Unit) _ => ((), [])) (fun _ => c) ()

private theorem constBits_eq (c w : List Bool) : constBits c w = c := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [constBits, scan] using ih

/-- The list encoding of bit lists, as a scan. -/
private def encBits : List Bool → List Bool :=
  scan (fun (_ : Unit) b => ((), [true, b, false])) (fun _ => []) ()

private theorem encBits_eq (w : List Bool) : encBits w = bitEncode w := by
  rw [DenseSAT.Converter.bitEncode_list]
  induction w with
  | nil => rfl
  | cons b w ih => simpa [encBits, scan, DenseSAT.Converter.encSnd] using ih

/-! ### The packing map -/

/-- The packing map on a raw input `x` and a witness `w`. -/
private def sideRaw (x w : List Bool) : List Bool :=
  markAll (field true false x) ++ packSep ++ codeAll w ++ packSep ++
    numCode packSep (delimit (field true false (field false true x))) ++
    numCode packSep (delimit (field false true (field false true (field false true x)))) ++
    numCode packMark (field true false (field false true (field false true x)))

/-- **The side-condition packer** on a raw input and a witness. -/
private def sidePack (q : List Bool × List Bool) : List Bool := sideRaw q.1 q.2

/-! ### Correctness on decodable inputs -/

private theorem decode_nat {p : List Bool} {a : ℕ} (h : bitDecode (α := ℕ) p = some a) :
    a = decodeNat p := (Option.some.inj h).symm

private theorem decode_list {p : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) p = some as) :
    ∃ ps : List (List Bool), p = (ps.map delimit).flatten ∧ ps.map decodeNat = as := by
  rw [PolynomialEncoding.decode_list_nat] at h
  obtain ⟨ps, hs, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨ps, PolynomialEncoding.blocks_decode_sound hs, he⟩

/-- **The packer computes the packed data** of every decodable input. -/
private theorem sidePack_eq (x w : List Bool) (i : ConstrainedPartitionInstance)
    (hx : bitDecode (α := ConstrainedPartitionInstance) x = some i) :
    sidePack (x, w) = packSide i w := by
  obtain ⟨as, a₀, S, K⟩ := i
  obtain ⟨p₁, r₁, rfl, h₁, hr₁⟩ := PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨p₂, r₂, rfl, h₂, hr₂⟩ := PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨p₃, p₄, rfl, h₃, h₄⟩ := PolynomialEncoding.decoded_pair_parts hr₂
  obtain ⟨qs, rfl, rfl⟩ := decode_list h₁
  obtain ⟨ps, rfl, rfl⟩ := decode_list h₃
  obtain rfl := decode_nat h₂
  obtain rfl := decode_nat h₄
  simp only [sidePack, sideRaw, packSide, field_delimit, ↓reduceIte, Bool.false_eq_true,
    List.nil_append, List.append_nil, markAll_frames, codeAll_eq, numCode_single, numCode_frames,
    List.length_map, List.flatMap_map, List.append_assoc]

/-- The interface form: on a decoded well-formed instance. -/
private theorem sidePack_spec (x w : List Bool) (i : ConstrainedPartitionInstance)
    (hx : bitDecode (α := ConstrainedPartitionInstance) x = some i) (_ : WellFormed i) :
    sidePack (x, w) = packSide i w :=
  sidePack_eq x w i hx

/-! ### Polynomial time -/

private theorem polyBlocks (bit : Bool → List Bool) (close : Bool → List Bool) :
    IsPolyTime (blocks bit close) := polyScan _ _ _

private theorem polyConst (c : List Bool) : IsPolyTime (constBits c) := polyScan _ _ _

private theorem polyAppend₃ {f g h : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g)
    (hh : IsPolyTime h) : IsPolyTime (fun x => f x ++ g x ++ h x) :=
  polyAppend (polyAppend hf hg) hh

/-- The packer on the raw encoding of the pair, with its output list-encoded. -/
private def packRaw (s : List Bool) : List Bool :=
  encBits (sideRaw (unframeBits (field true false s)) (unframeBits (field false true s)))

private theorem polyPackRaw : IsPolyTime packRaw := by
  have hu : IsPolyTime unframeBits := polyScan _ _ _
  have hX : IsPolyTime fun s => unframeBits (field true false s) := (polyField _ _).comp hu
  have hW : IsPolyTime fun s => unframeBits (field false true s) := (polyField _ _).comp hu
  have hsep : IsPolyTime fun s : List Bool => packSep := by
    have h := polyConst packSep
    rwa [show constBits packSep = fun _ => packSep from funext (constBits_eq packSep)] at h
  -- the pieces of `sideRaw` as functions of the raw pair
  have p₁ : IsPolyTime fun s => markAll (field true false (unframeBits (field true false s))) :=
    (hX.comp (polyField _ _)).comp (polyBlocks _ _)
  have p₂ : IsPolyTime fun s => codeAll (unframeBits (field false true s)) :=
    hW.comp (polyScan _ _ _)
  have p₃ : IsPolyTime fun s =>
      numCode packSep (delimit (field true false (field false true
        (unframeBits (field true false s))))) :=
    (((hX.comp (polyField _ _)).comp (polyField _ _)).comp polyDelimit).comp (polyBlocks _ _)
  have p₄ : IsPolyTime fun s =>
      numCode packSep (delimit (field false true (field false true (field false true
        (unframeBits (field true false s)))))) :=
    (((((hX.comp (polyField _ _)).comp (polyField _ _)).comp (polyField _ _)).comp
      polyDelimit).comp (polyBlocks _ _))
  have p₅ : IsPolyTime fun s =>
      numCode packMark (field true false (field false true (field false true
        (unframeBits (field true false s))))) :=
    ((((hX.comp (polyField _ _)).comp (polyField _ _)).comp (polyField _ _)).comp
      (polyBlocks _ _))
  have hraw : IsPolyTime fun s =>
      sideRaw (unframeBits (field true false s)) (unframeBits (field false true s)) := by
    have h := polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
      (polyAppend p₁ hsep) p₂) hsep) p₃) p₄) p₅) (polyConst [])
    simpa [sideRaw, constBits_eq, List.append_assoc, Function.comp_def] using h
  exact hraw.comp (polyScan _ _ _)

/-- **The packer is polynomial-time** on all pairs of bit lists. -/
private theorem isPolyTime_sidePack : IsPolyTime sidePack := by
  apply polyEncoded polyPackRaw
  rintro ⟨x, w⟩
  change encBits (sideRaw (unframeBits (field true false (delimit (bitEncode x) ++ bitEncode w)))
    (unframeBits (field false true (delimit (bitEncode x) ++ bitEncode w)))) = _
  simp [field_delimit, unframeBits_encode, encBits_eq, sidePack]

end MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition.SidePack

/-! ## Membership -/

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition.Membership

open MetaMathlibExt MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition

/-- The side check on the raw input and the witness. -/
private def sideCheck (q : List Bool × List Bool) : Bool :=
  SideDecider.decideSide (SidePack.sidePack q)

private theorem isPolyTime_sideCheck : ComplexityTheory.IsPolyTime sideCheck :=
  SidePack.isPolyTime_sidePack.comp SideDecider.isPolyTime_decideSide

private theorem packSide_eq (i : ConstrainedPartitionInstance) (w : List Bool) :
    SidePack.packSide i w = SideDecider.pack i.1.length w i.2.1 i.2.2.2 i.2.2.1 := rfl

private theorem sideCheck_spec (x : List Bool) (i : ConstrainedPartitionInstance) (w : List Bool)
    (hx : BitstringEncoding.bitDecode (α := ConstrainedPartitionInstance) x = some i)
    (hw : WellFormed i) : sideCheck (x, w) = true ↔ Certificate.SideOK i w := by
  rw [sideCheck, SidePack.sidePack_spec x w i hx hw, packSide_eq, SideDecider.decideSide_pack,
    decide_eq_true_iff]
  rfl

/-- The helpers, discharged. -/
private noncomputable def helpers : Certificate.Helpers where
  inputOK := InputValidation.inputOK
  asField := InputValidation.asField
  sideCheck := sideCheck
  poly_input := InputValidation.isPolyTime_inputOK
  poly_as := InputValidation.isPolyTime_asField
  poly_side := isPolyTime_sideCheck
  input_spec := InputValidation.inputOK_iff
  as_spec := InputValidation.bitDecode_asField_of_wellFormed
  side_spec := sideCheck_spec

/-- **CONSTRAINED PARTITION is in NP.** -/
theorem constrainedPartitionDec_mem_NP :
    constrainedPartitionDec ∈ MetaMathlibExt.ComplexityTheory.NP :=
  Certificate.mem_NP_of_helpers helpers

end MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition.Membership
