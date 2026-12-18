/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipPad
public import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Polynomial-time functions through raw realizers

A function `g : α → β` between types with canonical bitstring encodings is *polynomially
realized* (`PolyFun g`) when some polynomial-time function `r` on raw bit strings sends the
encoding of every `a` to the encoding of `g a`; then `g` is polynomial-time (`PolyFun.isPolyTime`).
Realizers are total functions on bit strings, so they compose freely: polynomially realized
functions are closed under composition, pairing, projections, constants, conditionals and finite-
state scans of the encodings.

`Raw` is the type of bit strings encoded by themselves, so that functions on raw bit strings are
functions between types with canonical encodings.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan

/-- **Raw bit strings.** A wrapper type for bit strings, each encoded as a bit string by itself.

Source: introduced here. -/
structure Raw where
  /-- The bits. -/
  bits : List Bool
  deriving DecidableEq

instance : BitstringEncoding Raw where
  encode r := r.bits
  decode l := some ⟨l⟩
  decode_encode _ := rfl

@[simp] theorem bitEncode_raw (r : Raw) : bitEncode r = r.bits := rfl

variable {α β γ δ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
  [BitstringEncoding δ]

/-- **Polynomially realized function.** A function $g : \alpha \to \beta$ between types with bit
string encodings is polynomially realized when some polynomial-time function on raw bit strings
sends the encoding of every $a$ to the encoding of $g(a)$.

Source: introduced here. -/
def PolyFun (g : α → β) : Prop :=
  ∃ r : List Bool → List Bool, IsPolyTime r ∧ ∀ a, r (bitEncode a) = bitEncode (g a)

namespace PolyFun

theorem isPolyTime {g : α → β} (h : PolyFun g) : IsPolyTime g := by
  obtain ⟨r, hr, he⟩ := h
  exact polyEncoded hr he

theorem of_raw {r : List Bool → List Bool} (hr : IsPolyTime r) {g : α → β}
    (he : ∀ a, r (bitEncode a) = bitEncode (g a)) : PolyFun g := ⟨r, hr, he⟩

theorem congr {g g' : α → β} (h : PolyFun g) (he : ∀ a, g a = g' a) : PolyFun g' := by
  obtain ⟨r, hr, hre⟩ := h
  exact ⟨r, hr, fun a => by rw [hre, he]⟩

theorem scan_copy (x : List Bool) :
    scan (fun (_ : Unit) b => ((), [b])) (fun _ => []) () x = x := by
  induction x with
  | nil => rfl
  | cons b x ih => simpa [scan] using ih

theorem isPolyTime_copy : IsPolyTime (fun x : List Bool => x) := by
  have := polyScan (fun (_ : Unit) b => ((), [b])) (fun _ => []) ()
  rwa [show scan (fun (_ : Unit) b => ((), [b])) (fun _ => []) () = fun x => x from
    funext scan_copy] at this

theorem id' : PolyFun (fun a : α => a) := ⟨fun x => x, isPolyTime_copy, fun _ => rfl⟩

theorem comp {f : α → β} {g : β → γ} (hf : PolyFun f) (hg : PolyFun g) :
    PolyFun (fun a => g (f a)) := by
  obtain ⟨r, hr, hre⟩ := hf
  obtain ⟨s, hs, hse⟩ := hg
  exact ⟨s ∘ r, hr.comp hs, fun a => by simp [hre, hse]⟩

theorem pair {f : α → β} {g : α → γ} (hf : PolyFun f) (hg : PolyFun g) :
    PolyFun (fun a => (f a, g a)) := by
  obtain ⟨r, hr, hre⟩ := hf
  obtain ⟨s, hs, hse⟩ := hg
  refine ⟨fun x => delimit (r x) ++ s x, polyAppend (hr.comp polyDelimit) hs, fun a => ?_⟩
  simp only [hre, hse]
  rfl

theorem fst : PolyFun (Prod.fst : α × β → α) := by
  refine ⟨field true false, polyField true false, fun p => ?_⟩
  change field true false (delimit (bitEncode p.1) ++ bitEncode p.2) = _
  simp [field_delimit]

theorem snd : PolyFun (Prod.snd : α × β → β) := by
  refine ⟨field false true, polyField false true, fun p => ?_⟩
  change field false true (delimit (bitEncode p.1) ++ bitEncode p.2) = _
  simp [field_delimit]

theorem const (b : β) : PolyFun (fun _ : α => b) := by
  refine ⟨scan (fun (_ : Unit) _ => ((), [])) (fun _ => bitEncode b) (), polyScan _ _ _,
    fun a => ?_⟩
  generalize bitEncode a = x
  induction x with
  | nil => rfl
  | cons _ x ih => simpa [scan] using ih

theorem prodMap {f : α → γ} {g : β → δ} (hf : PolyFun f) (hg : PolyFun g) :
    PolyFun (fun p : α × β => (f p.1, g p.2)) :=
  pair (fst.comp hf) (snd.comp hg)

/- A finite-state scan of the encodings realizes a function. -/
theorem ofScan {Q : Type} [Finite Q] (step : Q → Bool → Q × List Bool) (finish : Q → List Bool)
    (q₀ : Q) {g : α → β} (he : ∀ a, scan step finish q₀ (bitEncode a) = bitEncode (g a)) :
    PolyFun g :=
  ⟨_, polyScan step finish q₀, he⟩

/-! ### Conditionals -/

/- States of the selecting scan. -/
inductive SelQ
  | tag0 | bit0 | end0 (b : Bool)
  | tag (b : Bool) | payload (b : Bool) | rest (b : Bool)
  deriving DecidableEq, Fintype

/- The selecting scan: on `delimit [b] ++ delimit p ++ r` it outputs `p` if `b` and `r`
otherwise. -/
def selStep : SelQ → Bool → SelQ × List Bool
  | .tag0, _ => (.bit0, [])
  | .bit0, b => (.end0 b, [])
  | .end0 b, _ => (.tag b, [])
  | .tag b, t => if t then (.payload b, []) else (.rest b, [])
  | .payload b, x => (.tag b, if b then [x] else [])
  | .rest b, x => (.rest b, if b then [] else [x])

theorem scan_rest (b : Bool) (r : List Bool) :
    scan selStep (fun _ => []) (.rest b) r = if b then [] else r := by
  induction r with
  | nil => cases b <;> rfl
  | cons x r ih => cases b <;> simp_all [scan, selStep]

theorem scan_tag (b : Bool) (p r : List Bool) :
    scan selStep (fun _ => []) (.tag b) (delimit p ++ r) = if b then p else r := by
  induction p with
  | nil => simp [delimit, scan, selStep, scan_rest]
  | cons x p ih => cases b <;> simp_all [delimit, scan, selStep]

theorem scan_select (b : Bool) (p r : List Bool) :
    scan selStep (fun _ => []) .tag0 (delimit [b] ++ delimit p ++ r) = if b then p else r := by
  simp only [delimit, List.cons_append, List.nil_append]
  simp only [scan, selStep]
  exact scan_tag b p r

theorem ite {c : α → Bool} {f g : α → β} (hc : PolyFun c) (hf : PolyFun f) (hg : PolyFun g) :
    PolyFun (fun a => if c a then f a else g a) := by
  obtain ⟨r, hr, hre⟩ := pair hc (pair hf hg)
  refine ⟨fun x => scan selStep (fun _ => []) .tag0 (r x), hr.comp (polyScan _ _ _), fun a => ?_⟩
  simp only [hre]
  change scan selStep (fun _ => []) .tag0
    (delimit [c a] ++ (delimit (bitEncode (f a)) ++ bitEncode (g a))) = _
  rw [← List.append_assoc, scan_select]
  split <;> rfl

/-! ### Comparing lengths -/

/- States of the marking scan: in the tag of a frame, in its payload, or after it. -/
inductive MarkQ
  | tag | payload | rest
  deriving DecidableEq

instance : Finite MarkQ :=
  Finite.of_surjective (fun i : Fin 3 => match i with | 0 => MarkQ.tag | 1 => .payload | 2 => .rest)
    (fun q => by cases q; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩])

/- The marking scan: `delimit u ++ v` goes to `delimit u' ++ v'` with `u'` all `true` of the
length of `u` and `v'` all `true` of length `c + |v|`. -/
def markStep (c : ℕ) : MarkQ → Bool → MarkQ × List Bool
  | .tag, t => if t then (.payload, []) else (.rest, false :: List.replicate c true)
  | .payload, _ => (.tag, [true, true])
  | .rest, _ => (.rest, [true])

theorem scan_mark_rest (c : ℕ) (v : List Bool) :
    scan (markStep c) (fun _ => []) .rest v = v.map fun _ => true := by
  induction v with
  | nil => rfl
  | cons x v ih => simp [scan, markStep, ih]

theorem scan_mark (c : ℕ) (u v : List Bool) :
    scan (markStep c) (fun _ => []) .tag (delimit u ++ v) =
      delimit (u.map fun _ => true) ++ (List.replicate c true ++ v.map fun _ => true) := by
  induction u with
  | nil => simp [delimit, scan, markStep, scan_mark_rest]
  | cons x u ih => simp [delimit, scan, markStep, ih]

/- The comparing scan on interleaved bits: a `true` bit of the first string facing a `false`
bit of the second marks the first string as longer. -/
def cmpStep : Bool × Option Bool → Bool → (Bool × Option Bool) × List Bool
  | (bad, none), x => ((bad, some x), [])
  | (bad, some x), y => ((bad || (x && !y), none), [])

theorem scan_cmp_nil (b : ℕ) (bad : Bool) :
    scan cmpStep (fun q => [!q.1]) (bad, none)
      (ZipPad.interleave [] (List.replicate b true)) = [!bad] := by
  induction b with
  | zero => simp [scan]
  | succ b ih =>
    simp only [List.replicate_succ, ZipPad.interleave_nil_cons, scan, cmpStep, Bool.false_and,
      Bool.or_false]
    exact ih

theorem scan_cmp_nil' (a : ℕ) (bad : Bool) :
    scan cmpStep (fun q => [!q.1]) (bad, none)
      (ZipPad.interleave (List.replicate a true) []) = [!(bad || decide (0 < a))] := by
  induction a generalizing bad with
  | zero => simp [scan]
  | succ a ih =>
    simp only [List.replicate_succ, ZipPad.interleave_cons_nil, scan, cmpStep, Bool.not_false,
      Bool.and_true]
    rw [ih]
    simp

theorem scan_cmp (a b : ℕ) (bad : Bool) :
    scan cmpStep (fun q => [!q.1]) (bad, none)
      (ZipPad.interleave (List.replicate a true) (List.replicate b true)) =
      [!(bad || decide (b < a))] := by
  induction a generalizing b bad with
  | zero => rw [List.replicate_zero, scan_cmp_nil]; simp
  | succ a ih =>
    cases b with
    | zero => rw [List.replicate_zero, scan_cmp_nil']
    | succ b =>
      simp only [List.replicate_succ, ZipPad.interleave_cons_cons, scan, cmpStep, Bool.not_true,
        Bool.and_false, Bool.or_false]
      rw [ih b bad]
      simp

/- **Length comparison.** `delimit u ++ v` goes to `[decide (|u| ≤ |v| + c)]`. -/
def lenLe (c : ℕ) (x : List Bool) : List Bool :=
  scan cmpStep (fun q => [!q.1]) (false, none)
    (ZipPad.zipPad (scan (markStep c) (fun _ => []) .tag x))

theorem isPolyTime_lenLe (c : ℕ) : IsPolyTime (lenLe c) :=
  ((polyScan _ _ _).comp ZipPad.isPolyTime_zipPad).comp (polyScan _ _ _)

theorem lenLe_delimit_append (c : ℕ) (u v : List Bool) :
    lenLe c (delimit u ++ v) = [decide (u.length ≤ v.length + c)] := by
  unfold lenLe
  rw [scan_mark, ZipPad.zipPad_delimit_append]
  have h1 : (u.map fun _ => true) = List.replicate u.length true := by
    rw [List.map_const']
  have h2 :
      List.replicate c true ++ (v.map fun _ => true) = List.replicate (c + v.length) true := by
    rw [List.map_const', List.replicate_add]
  rw [h1, h2, scan_cmp]
  by_cases h : u.length ≤ v.length + c
  · simp [h]; omega
  · simp [h]; omega

/-! ### Bounded iteration -/

/- The step clamped to inputs whose image is at most `c` bits longer. -/
def clamp (r : List Bool → List Bool) (c : ℕ) (x : List Bool) : List Bool :=
  if (r x).length ≤ x.length + c then r x else x

theorem isPolyTime_clamp {r : List Bool → List Bool} (hr : IsPolyTime r) (c : ℕ) :
    IsPolyTime (clamp r c) := by
  have hR : PolyFun (fun x : Raw => (⟨r x.bits⟩ : Raw)) := ⟨r, hr, fun _ => rfl⟩
  have hL : PolyFun (fun x : Raw => decide ((r x.bits).length ≤ x.bits.length + c)) := by
    refine (pair hR (id' (α := Raw))).comp (of_raw (isPolyTime_lenLe c)
      (g := fun p : Raw × Raw => decide (p.1.bits.length ≤ p.2.bits.length + c)) fun p => ?_)
    change lenLe c (delimit p.1.bits ++ p.2.bits) = _
    rw [lenLe_delimit_append]
    rfl
  obtain ⟨s, hs, hse⟩ := ite hL hR id'
  refine (show s = clamp r c from funext fun x => ?_) ▸ hs
  have := hse ⟨x⟩
  simp only [bitEncode_raw] at this
  rw [this, clamp]
  split <;> simp_all

theorem length_bitEncode_list (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  rw [DenseSAT.Converter.bitEncode_list]
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [DenseSAT.Converter.encSnd, List.flatMap_cons, List.length_append,
      List.length_cons, List.length_nil] at ih ⊢
    omega

/- **Bounded iteration of a polynomially realized function.** If `f` lengthens encodings by at
most `c` bits, then iterating `f` a number of times linear in the length of the encoding of the
argument is polynomially realized. -/
theorem iterate {f : β → β} (hf : PolyFun f) (c : ℕ)
    (hc : ∀ b, (bitEncode (f b)).length ≤ (bitEncode b).length + c) :
    PolyFun (fun b => f^[3 * (bitEncode b).length + 1] b) := by
  obtain ⟨r, hr, hre⟩ := hf
  have hcl := isPolyTime_clamp hr c
  have hit := IsPolyTime.iterate hcl (3 * c) (fun x => by
    rw [length_bitEncode_list, length_bitEncode_list]
    unfold clamp
    split <;> omega)
  have key : ∀ (k : ℕ) (b : β), (clamp r c)^[k] (bitEncode b) = bitEncode (f^[k] b) := by
    intro k
    induction k with
    | zero => intro b; rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have : clamp r c (bitEncode b) = bitEncode (f b) := by
        unfold clamp
        rw [hre, ite_eq_left (hc b)]
      rw [this, ih]
  refine ⟨_, hit, fun b => ?_⟩
  show (clamp r c)^[(bitEncode (bitEncode b)).length + 1] (bitEncode b) = _
  rw [length_bitEncode_list, key]

/-! ### Loops with a size bound -/

theorem length_scan_le {Q : Type} (step : Q → Bool → Q × List Bool) (finish : Q → List Bool)
    (hs : ∀ q b, (step q b).2.length ≤ 1) (hf : ∀ q, finish q = []) (q : Q) (x : List Bool) :
    (scan step finish q x).length ≤ x.length := by
  induction x generalizing q with
  | nil => simp [scan, hf]
  | cons b x ih =>
    simp only [scan, List.length_append, List.length_cons]
    have := hs q b
    have := ih (step q b).1
    omega

/- The payload of the first frame. -/
def payStep : Option Bool → Bool → Option Bool × List Bool
  | some false, t => (if t then some true else none, [])
  | some true, b => (some false, [b])
  | none, _ => (none, [])

/- What follows the first frame. -/
def sufStep : Option Bool → Bool → Option Bool × List Bool
  | some false, t => (if t then some true else none, [])
  | some true, _ => (some false, [])
  | none, b => (none, [b])

/- The payload of the first frame of a raw bit string. -/
def payload (x : List Bool) : List Bool := scan payStep (fun _ => []) (some false) x

/- The rest of a raw bit string after its first frame. -/
def suffix (x : List Bool) : List Bool := scan sufStep (fun _ => []) (some false) x

theorem payload_delimit_append (p r : List Bool) : payload (delimit p ++ r) = p := by
  have h : ∀ r : List Bool, scan payStep (fun _ => []) none r = [] := by
    intro r; induction r with
    | nil => rfl
    | cons b r ih => simp [scan, payStep, ih]
  induction p with
  | nil => simp [payload, delimit, scan, payStep, h]
  | cons b p ih => simpa [payload, delimit, scan, payStep] using ih

theorem suffix_delimit_append (p r : List Bool) : suffix (delimit p ++ r) = r := by
  have h : ∀ r : List Bool, scan sufStep (fun _ => []) none r = r := by
    intro r; induction r with
    | nil => rfl
    | cons b r ih => simp [scan, sufStep, ih]
  induction p with
  | nil => simp [suffix, delimit, scan, sufStep, h]
  | cons b p ih => simpa [suffix, delimit, scan, sufStep] using ih

theorem length_payload_le (x : List Bool) : (payload x).length ≤ x.length :=
  length_scan_le _ _ (fun q b => by cases q with
    | none => simp [payStep]
    | some c => cases c <;> cases b <;> simp [payStep]) (fun _ => rfl) _ _

theorem isPolyTime_payload : IsPolyTime payload := polyScan _ _ _

theorem isPolyTime_suffix : IsPolyTime suffix := polyScan _ _ _

/- One step of a padded loop on `delimit pad ++ s`: apply `r` to `s` when the result is no longer
than `pad`, and otherwise stay. -/
def padStep (r : List Bool → List Bool) (x : List Bool) : List Bool :=
  if (r (suffix x)).length ≤ (payload x).length + 0 then delimit (payload x) ++ r (suffix x) else x

theorem isPolyTime_padStep {r : List Bool → List Bool} (hr : IsPolyTime r) :
    IsPolyTime (padStep r) := by
  have hP : PolyFun (fun x : Raw => (⟨payload x.bits⟩ : Raw)) :=
    ⟨_, isPolyTime_payload, fun _ => rfl⟩
  have hS : PolyFun (fun x : Raw => (⟨r (suffix x.bits)⟩ : Raw)) :=
    ⟨_, isPolyTime_suffix.comp hr, fun _ => rfl⟩
  have hN : PolyFun (fun x : Raw => (⟨delimit (payload x.bits) ++ r (suffix x.bits)⟩ : Raw)) :=
    (pair hP hS).comp (g := fun p : Raw × Raw => (⟨delimit p.1.bits ++ p.2.bits⟩ : Raw))
      ⟨fun x => x, isPolyTime_copy, fun _ => rfl⟩
  have hL : PolyFun (fun x : Raw =>
      decide ((r (suffix x.bits)).length ≤ (payload x.bits).length + 0)) := by
    refine (pair hS hP).comp (of_raw (isPolyTime_lenLe 0)
      (g := fun p : Raw × Raw => decide (p.1.bits.length ≤ p.2.bits.length + 0)) fun p => ?_)
    change lenLe 0 (delimit p.1.bits ++ p.2.bits) = _
    rw [lenLe_delimit_append]
    rfl
  obtain ⟨t, ht, hte⟩ := ite hL hN id'
  refine (show t = padStep r from funext fun x => ?_) ▸ ht
  have := hte ⟨x⟩
  simp only [bitEncode_raw] at this
  rw [this, padStep]
  split <;> simp_all

theorem padStep_bound (r : List Bool → List Bool) (x : List Bool) : ∀ i,
    (payload ((padStep r)^[i] x)).length ≤ x.length ∧
      ((padStep r)^[i] x).length ≤ 3 * x.length + 1 := by
  intro i
  induction i with
  | zero => exact ⟨length_payload_le x, by simp; omega⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize (padStep r)^[i] x = y at ih ⊢
    unfold padStep
    split
    · rename_i h
      rw [payload_delimit_append]
      refine ⟨ih.1, ?_⟩
      simp only [List.length_append, BitstringEncoding.length_delimit]
      omega
    · exact ih

/- **Loops.** Iterating a polynomially realized step from a start state, with a pad no shorter
than any state of the run, is polynomially realized: the realizer sends the encoding of
`(pad, b)` to that of `(pad, f^[N] b)`, `N` being three times the length of the encoding of
`(pad, b)` plus one. -/
theorem loop {f : β → β} (hf : PolyFun f) :
    ∃ R : List Bool → List Bool, IsPolyTime R ∧ ∀ (p : Raw) (b : β),
      (∀ i ≤ 3 * (bitEncode (p, b)).length + 1,
        (bitEncode (f^[i] b)).length ≤ p.bits.length) →
      R (bitEncode (p, b)) = bitEncode (p, f^[3 * (bitEncode (p, b)).length + 1] b) := by
  obtain ⟨r, hr, hre⟩ := hf
  have hstep := isPolyTime_padStep hr
  have hit := IsPolyTime.iterate_poly hstep (Polynomial.C 3 * Polynomial.X + Polynomial.C 3)
    (fun x i _ => by
      rw [length_bitEncode_list, length_bitEncode_list]
      have := (padStep_bound r x i).2
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  refine ⟨_, hit, fun p b hb => ?_⟩
  have key : ∀ i ≤ 3 * (bitEncode (p, b)).length + 1,
      (padStep r)^[i] (bitEncode (p, b)) = bitEncode (p, f^[i] b) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega)]
      change padStep r (delimit p.bits ++ bitEncode (f^[i] b)) = _
      unfold padStep
      rw [payload_delimit_append, suffix_delimit_append, hre, ite_eq_left]
      · rw [← Function.iterate_succ_apply' f]; rfl
      · rw [← Function.iterate_succ_apply' f]
        have := hb (i + 1) hi
        omega
  change (padStep r)^[(bitEncode (bitEncode (p, b))).length + 1] (bitEncode (p, b)) = _
  rw [length_bitEncode_list, key _ le_rfl]

/- **Loops as polynomially realized functions.** For a polynomially realized step `f`, start
state `init a`, pad `pad a` no shorter than any state of the run, and output map `out`, running
`f` from `init a` the number of times fixed by the length of the encoding of `(pad a, init a)` and
reading the result with `out` is polynomially realized. -/
theorem ofLoop {f : β → β} {init : α → β} {pad : α → Raw} {out : β → γ} (hf : PolyFun f)
    (hinit : PolyFun init) (hpad : PolyFun pad) (hout : PolyFun out)
    (hsize : ∀ a, ∀ i ≤ 3 * (bitEncode (pad a, init a)).length + 1,
      (bitEncode (f^[i] (init a))).length ≤ (pad a).bits.length) :
    PolyFun (fun a => out (f^[3 * (bitEncode (pad a, init a)).length + 1] (init a))) := by
  obtain ⟨R, hR, hRe⟩ := loop hf
  obtain ⟨rP, hrP, hrPe⟩ := pair hpad hinit
  obtain ⟨rO, hrO, hrOe⟩ := hout
  refine ⟨fun x => rO (suffix (R (rP x))), ((hrP.comp hR).comp isPolyTime_suffix).comp hrO,
    fun a => ?_⟩
  simp only [hrPe]
  rw [hRe _ _ (hsize a)]
  change rO (suffix (delimit (pad a).bits ++ _)) = _
  rw [suffix_delimit_append, hrOe]

end PolyFun

end Cslib.Complexity.PolynomialEncoding
