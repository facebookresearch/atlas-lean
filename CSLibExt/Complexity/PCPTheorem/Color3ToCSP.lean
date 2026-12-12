/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCPTheorem.Defs
public import CSLibExt.Computability.Complexity.PolyTimeLib
public import CSLibExt.Computability.Complexity.Karp.Color
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-time reduction from `col3Dec` to `RawCSP16` and bitstring encodings for CSPs

This file provides:

* Concrete bitstring-encodable representations `Edge16Enc` and `CSP16Enc` for `Edge16` and
  `RawCSP16` (representing each `Fin 16 → Fin 16 → Bool` predicate as a 256-bit `List Bool`);
* A polynomial-time parser `parseCol3` for `Cslib.Complexity.Karp.encodeE` unary graph encodings;
* `col3ToCSPEnc` / `col3ToCSP`, transforming any bitstring `x` into a non-empty, well-formed
  `RawCSP16` instance of linear size (`numVars ≤ x.length + 1`, `edges.length ≤ x.length + 1`)
  that is satisfiable if and only if `col3Dec x = true`, and has unsatisfiability fraction at
  least `1 / edges.length` whenever `col3Dec x = false`.
-/

@[expose] public section

namespace Cslib.Complexity.PCPTheorem

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
  Cslib.Complexity.Karp
  Cslib.Complexity.PolyTimeCore Cslib.Complexity.PolyTimeLib

/-! ### Bitstring-encodable representations for `RawCSP16` -/

/-- Encoded `Edge16`: endpoints `(u, v)` together with a 256-bit truth table. -/
abbrev Edge16Enc := (ℕ × ℕ) × List Bool

/-- Encoded `RawCSP16`: `(numVars, encodedEdges)`. -/
abbrev CSP16Enc := ℕ × List Edge16Enc

/-- Encode a `Fin 16 → Fin 16 → Bool` constraint table as a 256-bit list. -/
def encodePred16 (f : Fin 16 → Fin 16 → Bool) : List Bool :=
  (List.range 256).map fun k =>
    if h1 : k / 16 < 16 then f ⟨k / 16, h1⟩ ⟨k % 16, Nat.mod_lt k (by decide)⟩ else false

/-- Decode a 256-bit list into a `Fin 16 → Fin 16 → Bool` constraint table. -/
def decodePred16 (tbl : List Bool) : Fin 16 → Fin 16 → Bool :=
  fun a b => tbl.getD (16 * a.val + b.val) false

theorem length_encodePred16 (f : Fin 16 → Fin 16 → Bool) : (encodePred16 f).length = 256 := by
  simp [encodePred16]

theorem decodePred16_encodePred16 (f : Fin 16 → Fin 16 → Bool) :
    decodePred16 (encodePred16 f) = f := by
  funext a b
  have hk : 16 * a.val + b.val < 256 := by omega
  have hdiv : (16 * a.val + b.val) / 16 = a.val := by omega
  have hmod : (16 * a.val + b.val) % 16 = b.val := by omega
  simp only [decodePred16, encodePred16, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some,
    hdiv, hmod, a.isLt, dite_true]

/-- Encode one `Edge16`. -/
def encodeEdge16 (e : Edge16) : Edge16Enc :=
  ((e.u, e.v), encodePred16 e.pred)

/-- Decode one `Edge16Enc`. -/
def decodeEdge16 (e : Edge16Enc) : Edge16 :=
  ⟨e.1.1, e.1.2, decodePred16 e.2⟩

theorem decodeEdge16_encodeEdge16 (e : Edge16) : decodeEdge16 (encodeEdge16 e) = e := by
  cases e
  simp [decodeEdge16, encodeEdge16, decodePred16_encodePred16]

/-- Encode a `RawCSP16`. -/
def encodeCSP16 (C : RawCSP16) : CSP16Enc :=
  (C.numVars, C.edges.map encodeEdge16)

/-- Decode a `CSP16Enc`. -/
def decodeCSP16 (C : CSP16Enc) : RawCSP16 :=
  ⟨C.1, C.2.map decodeEdge16⟩

theorem decodeCSP16_encodeCSP16 (C : RawCSP16) : decodeCSP16 (encodeCSP16 C) = C := by
  cases C with
  | mk numVars edges =>
      simp only [decodeCSP16, encodeCSP16, List.map_map]
      congr 1
      have : (decodeEdge16 ∘ encodeEdge16) = id := funext decodeEdge16_encodeEdge16
      simp [this]

/-! ### Unary run-length parser for `Cslib.Complexity.Karp.encodeE` -/

/-- One step of the unary run-length scanner. -/
def runStep (st : ℕ × List ℕ) (b : Bool) : ℕ × List ℕ :=
  if b then (st.1 + 1, st.2) else (0, st.1 :: st.2)

/-- Scan `x` into `(trailingOnes, reversedCompletedRuns)` where each `false` terminates a unary
natural number. -/
def parseUnaryRuns (x : List Bool) : ℕ × List ℕ :=
  let st := x.foldl runStep (0, [])
  (st.1, st.2.reverse)

private theorem foldl_runStep_replicate_true (n : ℕ) (cur : ℕ) (acc : List ℕ) :
    (List.replicate n true).foldl runStep (cur, acc) = (cur + n, acc) := by
  induction n generalizing cur with
  | zero => simp
  | succ n ih =>
      simp only [List.replicate_succ, List.foldl_cons, runStep, ite_true, ih]
      congr 1; omega

private theorem foldl_runStep_unary (n : ℕ) (acc : List ℕ) :
    (List.replicate n true ++ [false]).foldl runStep (0, acc) = (0, n :: acc) := by
  rw [List.foldl_append, foldl_runStep_replicate_true, List.foldl_cons, List.foldl_nil]
  simp [runStep]

private theorem foldl_runStep_flatMap_edges (es : List (ℕ × ℕ)) (acc : List ℕ) :
    (es.flatMap fun e =>
      List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])).foldl
      runStep (0, acc) = (0, (es.flatMap fun e => [e.1, e.2]).reverse ++ acc) := by
  induction es generalizing acc with
  | nil => simp
  | cons e t ih =>
      simp only [List.flatMap_cons]
      have h1 : List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false]) =
          (List.replicate e.1 true ++ [false]) ++ (List.replicate e.2 true ++ [false]) := by
        simp [List.append_assoc]
      rw [h1, List.foldl_append, List.foldl_append, foldl_runStep_unary, foldl_runStep_unary, ih]
      simp [List.append_assoc]

private theorem encodeRuns_of_foldl_runStep (x : List Bool) :
    ∀ (cur : ℕ) (acc : List ℕ),
      let st := x.foldl runStep (cur, acc)
      st.2.reverse.flatMap (fun k => List.replicate k true ++ [false]) ++
          List.replicate st.1 true =
        acc.reverse.flatMap (fun k => List.replicate k true ++ [false]) ++
          List.replicate cur true ++ x := by
  induction x with
  | nil => intro cur acc; simp
  | cons b t ih =>
      intro cur acc
      simp only [List.foldl_cons, runStep]
      cases b with
      | true =>
          simp only [ite_true]
          have h := ih (cur + 1) acc
          rw [h, List.replicate_succ']
          simp [List.append_assoc]
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          have h := ih 0 (cur :: acc)
          rw [h]
          simp [List.reverse_cons, List.flatMap_append, List.append_assoc]

private theorem foldl_runStep_bound (x : List Bool) :
    ∀ (cur : ℕ) (acc : List ℕ),
      let st := x.foldl runStep (cur, acc)
      st.1 ≤ cur + x.length ∧
      (bitEncode st.2).length ≤
        (bitEncode acc).length + x.length * (2 * (cur + x.length).size + 1) := by
  induction x with
  | nil => intro cur acc; simp
  | cons b t ih =>
      intro cur acc
      simp only [List.foldl_cons, runStep, List.length_cons]
      cases b with
      | true =>
          simp only [ite_true]
          obtain ⟨h1, h2⟩ := ih (cur + 1) acc
          refine ⟨by omega, ?_⟩
          have hsz : cur + 1 + t.length = cur + (t.length + 1) := by omega
          rw [hsz] at h2
          rw [Nat.add_mul, Nat.one_mul]
          omega
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          obtain ⟨h1, h2⟩ := ih 0 (cur :: acc)
          refine ⟨by omega, ?_⟩
          rw [length_bitEncode_cons, MetaMathlibExt.BinaryNatEncoding.length_bitEncode] at h2
          have hsz1 : cur.size ≤ (cur + (t.length + 1)).size := Nat.size_le_size (by omega)
          have hsz2 : (0 + t.length).size ≤ (cur + (t.length + 1)).size :=
            Nat.size_le_size (by omega)
          have hmul : t.length * (2 * (0 + t.length).size + 1) ≤
              t.length * (2 * (cur + (t.length + 1)).size + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          rw [Nat.add_mul, Nat.one_mul]
          omega

private theorem isPolyTime_parseUnaryRuns : IsPolyTime parseUnaryRuns := by
  have hstep : IsPolyTime (fun p : (ℕ × List ℕ) × Bool => runStep p.1 p.2) :=
    isPolyTime_ite isPolyTime_snd
      (isPolyTime_pair ((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_natSucc)
        (isPolyTime_fst.comp isPolyTime_snd))
      (isPolyTime_pair (isPolyTime_const (0 : ℕ))
        ((isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst)
          (isPolyTime_fst.comp isPolyTime_snd)).comp isPolyTime_cons))
  let B : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 4 +
      Polynomial.X * (Polynomial.C 2 * Polynomial.X + Polynomial.C 3)
  have hfold := isPolyTime_foldl_poly hstep B (fun ⟨cur, acc⟩ x i _ => by
    obtain ⟨h1, h2⟩ := foldl_runStep_bound (x.take i) cur acc
    rw [length_bitEncode_pair, MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    set N := (bitEncode ((cur, acc), x)).length
    have hN_eq : N = 2 * (2 * cur.size + 1 + (bitEncode acc).length) + 1 + 3 * x.length := by
      simp only [N, length_bitEncode_pair, MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
        length_bitEncode_list_bool]
    have htake_le : (x.take i).length ≤ x.length := by simp
    have hsz_add : (cur + (x.take i).length).size ≤ cur.size + (x.take i).length := by
      have : ∀ m : ℕ, (cur + m).size ≤ cur.size + m := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
            have hsucc : (cur + m + 1).size ≤ (cur + m).size + 1 := by
              rw [Nat.size_le]
              have hlt := Nat.lt_size_self (cur + m)
              have hpos : 1 ≤ 2 ^ (cur + m).size := Nat.one_le_two_pow
              have hp : 2 ^ ((cur + m).size + 1) = 2 * 2 ^ (cur + m).size := by
                rw [Nat.pow_succ]; ring
              omega
            rw [← Nat.add_assoc]; omega
      exact this _
    have hsz_le : (cur + (x.take i).length).size ≤ N := by omega
    have h1_sz : (((x.take i).foldl runStep (cur, acc)).1).size ≤ N :=
      (Nat.size_le_size h1).trans hsz_le
    have hmul : (x.take i).length * (2 * (cur + (x.take i).length).size + 1) ≤
        N * (2 * N + 3) :=
      Nat.mul_le_mul (by omega) (by omega)
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    set st := (x.take i).foldl runStep (cur, acc)
    change 2 * st.1.size + 1 + (bitEncode st.2).length ≤ _
    omega)
  have hprep : IsPolyTime (fun x : List Bool => (((0 : ℕ), ([] : List ℕ)), x)) :=
    isPolyTime_pair (isPolyTime_const ((0 : ℕ), ([] : List ℕ))) isPolyTime_id
  exact (hprep.comp hfold).comp (isPolyTime_pair isPolyTime_fst (isPolyTime_snd.comp
    isPolyTime_reverse))

/-! ### Pairing a flat even-length list of endpoints into `List (ℕ × ℕ)` -/

/-- One step of the list-pairing fold. -/
def pairUpStep (st : (Bool × ℕ) × List (ℕ × ℕ)) (a : ℕ) : (Bool × ℕ) × List (ℕ × ℕ) :=
  if st.1.1 then ((false, 0), (st.1.2, a) :: st.2) else ((true, a), st.2)

/-- Pair consecutive elements of a list: `[u₁, v₁, u₂, v₂, ...] ↦ [(u₁, v₁), (u₂, v₂), ...]`. -/
def pairUp (l : List ℕ) : List (ℕ × ℕ) :=
  (l.foldl pairUpStep ((false, 0), [])).2.reverse

private theorem foldl_pairUpStep_two (u v : ℕ) (t : List ℕ) (acc : List (ℕ × ℕ)) :
    (u :: v :: t).foldl pairUpStep ((false, 0), acc) =
      t.foldl pairUpStep ((false, 0), (u, v) :: acc) := by
  simp [pairUpStep]

private theorem pairUp_flatMap (es : List (ℕ × ℕ)) :
    pairUp (es.flatMap fun e => [e.1, e.2]) = es := by
  have h : ∀ (l : List (ℕ × ℕ)) (acc : List (ℕ × ℕ)),
      ((l.flatMap fun e => [e.1, e.2]).foldl pairUpStep ((false, 0), acc)).2 =
        l.reverse ++ acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons e t ih =>
        intro acc
        rcases e with ⟨u, v⟩
        simp only [List.flatMap_cons, List.cons_append, List.nil_append]
        rw [foldl_pairUpStep_two, ih]
        simp [List.reverse_cons, List.append_assoc]
  rw [pairUp, h es [], List.append_nil, List.reverse_reverse]

private theorem flatMap_pairUp_of_even (l : List ℕ) (heven : l.length % 2 = 0) :
    (pairUp l).flatMap (fun e => [e.1, e.2]) = l := by
  have h : ∀ (n : ℕ) (xs : List ℕ) (acc : List (ℕ × ℕ)), xs.length = 2 * n →
      ((xs.foldl pairUpStep ((false, 0), acc)).2.reverse.flatMap fun e => [e.1, e.2]) =
        acc.reverse.flatMap (fun e => [e.1, e.2]) ++ xs := by
    intro n
    induction n with
    | zero =>
        intro xs acc hlen
        obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero hlen
        simp
    | succ n ih =>
        intro xs acc hlen
        rcases xs with _ | ⟨u, _ | ⟨v, t⟩⟩
        · simp at hlen
        · simp at hlen; omega
        · simp only [List.length_cons] at hlen
          rw [foldl_pairUpStep_two, ih t ((u, v) :: acc) (by omega)]
          simp [List.reverse_cons, List.flatMap_append, List.append_assoc]
  have hlen : l.length = 2 * (l.length / 2) := by omega
  have hres := h (l.length / 2) l [] hlen
  simpa [pairUp] using hres

private theorem foldl_pairUpStep_bound (l : List ℕ) :
    ∀ (b : Bool) (prev : ℕ) (acc : List (ℕ × ℕ)),
      let st := l.foldl pairUpStep ((b, prev), acc)
      st.1.2.size ≤ prev.size + (bitEncode l).length ∧
      (bitEncode st.2).length ≤
        (bitEncode acc).length + 4 * prev.size + 4 * (bitEncode l).length + 4 * l.length := by
  induction l with
  | nil => intro b prev acc; simp; omega
  | cons a t ih =>
      intro b prev acc
      simp only [List.foldl_cons, pairUpStep, length_bitEncode_cons,
        MetaMathlibExt.BinaryNatEncoding.length_bitEncode, List.length_cons]
      cases b with
      | true =>
          simp only [ite_true]
          obtain ⟨h1, h2⟩ := ih false 0 ((prev, a) :: acc)
          rw [length_bitEncode_cons, length_bitEncode_pair,
            MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
            MetaMathlibExt.BinaryNatEncoding.length_bitEncode] at h2
          simp only [Nat.size_zero] at h1 h2
          refine ⟨by omega, by omega⟩
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          obtain ⟨h1, h2⟩ := ih true a acc
          refine ⟨by omega, by omega⟩

private theorem isPolyTime_pairUp : IsPolyTime pairUp := by
  have hstep : IsPolyTime (fun p : ((Bool × ℕ) × List (ℕ × ℕ)) × ℕ => pairUpStep p.1 p.2) :=
    isPolyTime_ite ((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_fst)
      (isPolyTime_pair (isPolyTime_const (false, (0 : ℕ)))
        ((isPolyTime_pair (isPolyTime_pair ((isPolyTime_fst.comp isPolyTime_fst).comp
          isPolyTime_snd) isPolyTime_snd) (isPolyTime_fst.comp isPolyTime_snd)).comp
          isPolyTime_cons))
      (isPolyTime_pair (isPolyTime_pair (isPolyTime_const true) isPolyTime_snd)
        (isPolyTime_fst.comp isPolyTime_snd))
  let B : Polynomial ℕ := Polynomial.C 16 * Polynomial.X + Polynomial.C 16
  have hfold := isPolyTime_foldl_poly hstep B (fun ⟨⟨b, prev⟩, acc⟩ l i _ => by
    obtain ⟨h1, h2⟩ := foldl_pairUpStep_bound (l.take i) b prev acc
    rw [length_bitEncode_pair, length_bitEncode_pair, bitEncode_bool, List.length_singleton,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    set N := (bitEncode (((b, prev), acc), l)).length
    have hN_eq : N = 2 * (2 * (2 * 1 + 1 + prev.size) + 1 + (bitEncode acc).length) + 1 +
        (bitEncode l).length := by
      simp only [N, length_bitEncode_pair, bitEncode_bool, List.length_singleton,
        MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    have htake_enc : (bitEncode (l.take i)).length ≤ (bitEncode l).length :=
      length_bitEncode_take_le l i
    have htake_len : (l.take i).length ≤ (bitEncode l).length := by
      have h3 : (l.take i).length ≤ l.length := by simp
      have h4 := length_le_length_bitEncode_list l
      omega
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    set st := (l.take i).foldl pairUpStep ((b, prev), acc)
    change 2 * (2 * 1 + 1 + st.1.2.size) + 1 + (bitEncode st.2).length ≤ _
    omega)
  have hprep : IsPolyTime (fun l : List ℕ => (((false, (0 : ℕ)), ([] : List (ℕ × ℕ))), l)) :=
    isPolyTime_pair (isPolyTime_const ((false, (0 : ℕ)), ([] : List (ℕ × ℕ)))) isPolyTime_id
  exact isPolyTime_of_eq (((hprep.comp hfold).comp isPolyTime_snd).comp isPolyTime_reverse)
    fun _ => rfl

/-! ### Complete `col3Dec` parser and `RawCSP16` reduction -/

/-- Parse a bitstring `x` as `(isValid, (n, es))` matching `Cslib.Complexity.Karp.encodeE`. -/
def parseCol3 (x : List Bool) : Bool × (ℕ × List (ℕ × ℕ)) :=
  let pr := parseUnaryRuns x
  let runs := pr.2
  let n := runs.headD 0
  let rest := runs.tail
  let es := pairUp rest
  let ok := decide (pr.1 = 0) && !runs.isEmpty && decide (rest.length % 2 = 0) &&
    es.all fun e => decide (e.1 < n) && decide (e.2 < n)
  (ok, (n, es))

theorem isPolyTime_parseCol3 : IsPolyTime parseCol3 := by
  have hcur : IsPolyTime (fun x : List Bool => (parseUnaryRuns x).1) :=
    isPolyTime_parseUnaryRuns.comp isPolyTime_fst
  have hruns : IsPolyTime (fun x : List Bool => (parseUnaryRuns x).2) :=
    isPolyTime_parseUnaryRuns.comp isPolyTime_snd
  have hn : IsPolyTime (fun x : List Bool => (parseUnaryRuns x).2.headD 0) :=
    (isPolyTime_pair hruns (isPolyTime_const (0 : ℕ))).comp isPolyTime_headD
  have hrest : IsPolyTime (fun x : List Bool => (parseUnaryRuns x).2.tail) :=
    hruns.comp isPolyTime_tail
  have hes : IsPolyTime (fun x : List Bool => pairUp (parseUnaryRuns x).2.tail) :=
    hrest.comp isPolyTime_pairUp
  have h1 : IsPolyTime (fun x : List Bool => decide ((parseUnaryRuns x).1 = 0)) :=
    (isPolyTime_pair hcur (isPolyTime_const (0 : ℕ))).comp isPolyTime_beq
  have h2 : IsPolyTime (fun x : List Bool => !(parseUnaryRuns x).2.isEmpty) :=
    (hruns.comp isPolyTime_isEmpty).comp isPolyTime_not
  have h3 : IsPolyTime (fun x : List Bool => decide ((parseUnaryRuns x).2.tail.length % 2 = 0)) :=
    (isPolyTime_pair
      ((isPolyTime_pair (hrest.comp isPolyTime_length) (isPolyTime_const (2 : ℕ))).comp
        isPolyTime_natMod)
      (isPolyTime_const (0 : ℕ))).comp isPolyTime_beq
  have h4 : IsPolyTime (fun x : List Bool =>
      (pairUp (parseUnaryRuns x).2.tail).all fun e =>
        decide (e.1 < (parseUnaryRuns x).2.headD 0) &&
        decide (e.2 < (parseUnaryRuns x).2.headD 0)) :=
    (isPolyTime_pair hn hes).comp
      (isPolyTime_allWithEnv
        ((isPolyTime_pair
          ((isPolyTime_pair (isPolyTime_snd.comp isPolyTime_fst) isPolyTime_fst).comp
            isPolyTime_natLt)
          ((isPolyTime_pair (isPolyTime_snd.comp isPolyTime_snd) isPolyTime_fst).comp
            isPolyTime_natLt)).comp isPolyTime_and))
  have hok : IsPolyTime (fun x : List Bool => (parseCol3 x).1) :=
    (isPolyTime_pair
      ((isPolyTime_pair ((isPolyTime_pair h1 h2).comp isPolyTime_and) h3).comp isPolyTime_and)
      h4).comp isPolyTime_and
  exact isPolyTime_pair hok (isPolyTime_pair hn hes)

theorem parseCol3_encodeE (n : ℕ) (es : List (ℕ × ℕ)) (hbd : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    parseCol3 (encodeE n es) = (true, (n, es)) := by
  have hruns : parseUnaryRuns (encodeE n es) = (0, n :: es.flatMap fun e => [e.1, e.2]) := by
    simp only [parseUnaryRuns, encodeE]
    have hsplit : List.replicate n true ++ false ::
        (es.flatMap fun e =>
          List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) =
        (List.replicate n true ++ [false]) ++
        (es.flatMap fun e =>
          List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) := by
      rw [List.append_assoc, List.singleton_append]
    have hfold : (List.replicate n true ++ false ::
        (es.flatMap fun e =>
          List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false]))).foldl
          runStep (0, []) = (0, (es.flatMap fun e => [e.1, e.2]).reverse ++ [n]) := by
      rw [hsplit, List.foldl_append, foldl_runStep_unary, foldl_runStep_flatMap_edges]
    rw [hfold]
    simp
  have heven : (es.flatMap fun e => [e.1, e.2]).length % 2 = 0 := by
    have : ∀ l : List (ℕ × ℕ), (l.flatMap fun e => [e.1, e.2]).length = 2 * l.length := by
      intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
    rw [this]; omega
  simp only [parseCol3, hruns, List.headD_cons, List.tail_cons, pairUp_flatMap,
    List.isEmpty_cons, Bool.not_false, decide_true, Bool.true_and, heven]
  have hall : (es.all fun e => decide (e.1 < n) && decide (e.2 < n)) = true := by
    rw [List.all_eq_true]
    intro e he
    simp [hbd e he]
  rw [hall]

theorem encodeE_of_parseCol3_true {x : List Bool} (hok : (parseCol3 x).1 = true) :
    encodeE (parseCol3 x).2.1 (parseCol3 x).2.2 = x ∧
      ∀ e ∈ (parseCol3 x).2.2, e.1 < (parseCol3 x).2.1 ∧ e.2 < (parseCol3 x).2.1 := by
  simp only [parseCol3, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true] at hok ⊢
  obtain ⟨⟨⟨hcur, hne⟩, heven⟩, hbd⟩ := hok
  rcases hruns_eq : (parseUnaryRuns x).2 with _ | ⟨n, rest⟩
  · exact absurd hruns_eq hne
  · simp only [hruns_eq, List.headD_cons, List.tail_cons] at heven hbd ⊢
    refine ⟨?_, hbd⟩
    have hrec := encodeRuns_of_foldl_runStep x 0 []
    simp only [List.reverse_nil, List.flatMap_nil, List.replicate_zero, List.nil_append] at hrec
    have hruns_pair1 : (x.foldl runStep (0, [])).1 = (parseUnaryRuns x).1 := by
      simp [parseUnaryRuns]
    have hruns_pair2 : (x.foldl runStep (0, [])).2.reverse = (parseUnaryRuns x).2 := by
      simp [parseUnaryRuns]
    rw [hruns_pair1, hruns_pair2, hruns_eq, hcur, List.replicate_zero, List.append_nil,
      List.flatMap_cons] at hrec
    have hrest_eq : rest = (pairUp rest).flatMap fun e => [e.1, e.2] :=
      (flatMap_pairUp_of_even rest heven).symm
    have hflat_edges : ∀ es : List (ℕ × ℕ),
        (es.flatMap fun e => [e.1, e.2]).flatMap (fun k => List.replicate k true ++ [false]) =
          es.flatMap fun e =>
            List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false]) := by
      intro es
      induction es with
      | nil => simp
      | cons e t ih =>
          simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil, ih]
          simp [List.append_assoc]
    rw [hrest_eq, hflat_edges] at hrec
    simpa [encodeE, List.append_assoc] using hrec

/-- Constant truth table accepting every pair in `Fin 16 × Fin 16`. -/
def pred16True : List Bool := encodePred16 (fun _ _ => true)

/-- Constant truth table rejecting every pair in `Fin 16 × Fin 16`. -/
def pred16False : List Bool := encodePred16 (fun _ _ => false)

/-- Truth table encoding proper 3-coloring: both colors in `{0, 1, 2}` and distinct. -/
def pred16Col3 : List Bool :=
  encodePred16 (fun a b => decide (a.val < 3 ∧ b.val < 3 ∧ a ≠ b))

/-- Polynomial-time encoded reduction from `col3Dec` bitstrings to `CSP16Enc`. -/
def col3ToCSPEnc (x : List Bool) : CSP16Enc :=
  let parsed := parseCol3 x
  if !parsed.1 then
    (1, [((0, 0), pred16False)])
  else if parsed.2.2.isEmpty then
    (1, [((0, 0), pred16True)])
  else
    (parsed.2.1, parsed.2.2.map fun e =>
      if decide (e.1 = e.2) then (e, pred16True) else (e, pred16Col3))

/-- The decoded `RawCSP16` instance produced from a `col3Dec` input `x`. -/
def col3ToCSP (x : List Bool) : RawCSP16 :=
  decodeCSP16 (col3ToCSPEnc x)

/-- **`col3ToCSPEnc` is polynomial-time.** -/
theorem isPolyTime_col3ToCSPEnc : IsPolyTime col3ToCSPEnc := by
  have hmapEdge : IsPolyTime (fun e : ℕ × ℕ =>
      if decide (e.1 = e.2) then (e, pred16True) else (e, pred16Col3)) :=
    isPolyTime_ite isPolyTime_beq
      (isPolyTime_pair isPolyTime_id (isPolyTime_const pred16True))
      (isPolyTime_pair isPolyTime_id (isPolyTime_const pred16Col3))
  have hbranch : IsPolyTime (fun p : Bool × (ℕ × List (ℕ × ℕ)) =>
      if !p.1 then (1, [((0, 0), pred16False)])
      else if p.2.2.isEmpty then (1, [((0, 0), pred16True)])
      else (p.2.1, p.2.2.map fun e =>
        if decide (e.1 = e.2) then (e, pred16True) else (e, pred16Col3))) :=
    isPolyTime_ite (isPolyTime_fst.comp isPolyTime_not)
      (isPolyTime_const ((1 : ℕ), [(((0 : ℕ), (0 : ℕ)), pred16False)]))
      (isPolyTime_ite ((isPolyTime_snd.comp isPolyTime_snd).comp isPolyTime_isEmpty)
        (isPolyTime_const ((1 : ℕ), [(((0 : ℕ), (0 : ℕ)), pred16True)]))
        (isPolyTime_pair (isPolyTime_snd.comp isPolyTime_fst)
          ((isPolyTime_snd.comp isPolyTime_snd).comp (isPolyTime_map hmapEdge))))
  exact isPolyTime_parseCol3.comp hbranch

theorem col3ToCSP_wellFormed (x : List Bool) : (col3ToCSP x).WellFormed := by
  simp only [col3ToCSP, col3ToCSPEnc, decodeCSP16]
  cases hok : (parseCol3 x).1 with
  | false =>
      simp only [Bool.not_false, ite_true, RawCSP16.WellFormed, List.map_cons, List.map_nil,
        List.mem_singleton]
      rintro e rfl
      simp [decodeEdge16]
  | true =>
      obtain ⟨_, hbd⟩ := encodeE_of_parseCol3_true hok
      cases hes : (parseCol3 x).2.2 with
      | nil =>
          simp only [Bool.not_true, Bool.false_eq_true, ite_false, List.isEmpty_nil, ite_true,
            RawCSP16.WellFormed, List.map_cons, List.map_nil, List.mem_singleton]
          rintro e rfl
          simp [decodeEdge16]
      | cons e0 rest =>
          simp only [Bool.not_true, Bool.false_eq_true, ite_false, List.isEmpty_cons,
            RawCSP16.WellFormed, List.map_map, List.mem_map]
          rintro e ⟨p, hp, rfl⟩
          have hp_mem : p ∈ (parseCol3 x).2.2 := by rw [hes]; exact hp
          obtain ⟨hu, hv⟩ := hbd p hp_mem
          by_cases heq : p.1 = p.2 <;> simp [Function.comp_apply, decodeEdge16, heq, hu, hv]

theorem col3ToCSP_edges_pos (x : List Bool) : 0 < (col3ToCSP x).edges.length := by
  simp only [col3ToCSP, col3ToCSPEnc, decodeCSP16]
  cases hok : (parseCol3 x).1 with
  | false => simp
  | true =>
      cases hes : (parseCol3 x).2.2 with
      | nil => simp
      | cons _ _ => simp

private theorem length_encodeE_ge (n : ℕ) (es : List (ℕ × ℕ)) :
    n + 1 + 2 * es.length ≤ (encodeE n es).length := by
  simp only [encodeE, List.length_append, List.length_replicate, List.length_cons]
  have hflat : ∀ l : List (ℕ × ℕ),
      2 * l.length ≤ (l.flatMap fun e =>
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])).length := by
    intro l
    induction l with
    | nil => simp
    | cons e t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_replicate, List.length_cons,
          List.length_nil]
        omega
  have := hflat es
  omega

theorem col3ToCSP_numVars_le (x : List Bool) : (col3ToCSP x).numVars ≤ x.length + 1 := by
  simp only [col3ToCSP, col3ToCSPEnc, decodeCSP16]
  cases hok : (parseCol3 x).1 with
  | false => simp
  | true =>
      obtain ⟨henc, _⟩ := encodeE_of_parseCol3_true hok
      have hlen := length_encodeE_ge (parseCol3 x).2.1 (parseCol3 x).2.2
      rw [henc] at hlen
      cases hes : (parseCol3 x).2.2 with
      | nil => simp
      | cons _ _ => simp; omega

theorem col3ToCSP_edges_le (x : List Bool) : (col3ToCSP x).edges.length ≤ x.length + 1 := by
  simp only [col3ToCSP, col3ToCSPEnc, decodeCSP16]
  cases hok : (parseCol3 x).1 with
  | false => simp
  | true =>
      obtain ⟨henc, _⟩ := encodeE_of_parseCol3_true hok
      have hlen := length_encodeE_ge (parseCol3 x).2.1 (parseCol3 x).2.2
      rw [henc] at hlen
      cases hes : (parseCol3 x).2.2 with
      | nil => simp
      | cons _ _ =>
          rw [hes] at hlen
          simp at hlen ⊢
          omega

theorem decodePred16_pred16True : decodePred16 pred16True = fun _ _ => true :=
  decodePred16_encodePred16 _

theorem decodePred16_pred16False : decodePred16 pred16False = fun _ _ => false :=
  decodePred16_encodePred16 _

theorem decodePred16_pred16Col3 :
    decodePred16 pred16Col3 = fun a b => decide (a.val < 3 ∧ b.val < 3 ∧ a ≠ b) :=
  decodePred16_encodePred16 _

private theorem unsatCount_eq_zero_iff (G : RawCSP16) (σ : ℕ → Fin 16) :
    G.unsatCount σ = 0 ↔ ∀ e ∈ G.edges, e.pred (σ e.u) (σ e.v) = true := by
  simp only [RawCSP16.unsatCount, Edge16.sat, List.length_eq_zero_iff, List.filter_eq_nil_iff,
    Bool.not_eq_true', Bool.eq_false_iff, not_not]

/-- **Satisfiability of `col3ToCSP x` is equivalent to `col3Dec x = true`.** -/
theorem col3ToCSP_satisfiable_iff (x : List Bool) :
    (col3ToCSP x).Satisfiable ↔ col3Dec x = true := by
  simp only [col3Dec, decide_eq_true_eq, RawCSP16.Satisfiable, unsatCount_eq_zero_iff]
  cases hok : (parseCol3 x).1 with
  | false =>
      constructor
      · rintro ⟨σ, hσ⟩
        have hbad : (⟨0, 0, decodePred16 pred16False⟩ : Edge16) ∈ (col3ToCSP x).edges := by
          simp [col3ToCSP, col3ToCSPEnc, decodeCSP16, decodeEdge16, hok]
        have hsat := hσ _ hbad
        simp [decodePred16_pred16False] at hsat
      · rintro ⟨n, es, henc, hbd, _⟩
        have hp := parseCol3_encodeE n es hbd
        rw [henc] at hp
        rw [hp] at hok
        simp at hok
  | true =>
      obtain ⟨henc, hbd⟩ := encodeE_of_parseCol3_true hok
      set n := (parseCol3 x).2.1
      set es := (parseCol3 x).2.2
      have huniq : ∀ n' es', encodeE n' es' = x → (∀ e ∈ es', e.1 < n' ∧ e.2 < n') →
          n' = n ∧ es' = es := by
        intro n' es' henc' hbd'
        have hp := parseCol3_encodeE n' es' hbd'
        rw [henc'] at hp
        exact ⟨by simpa [n] using (congrArg (fun p => p.2.1) hp).symm,
          by simpa [es] using (congrArg (fun p => p.2.2) hp).symm⟩
      cases hes : es with
      | nil =>
          constructor
          · intro _
            refine ⟨n, [], by rwa [← hes], by simp, ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩⟩
            intro u v hadj
            simp [edgeGraph, SimpleGraph.fromRel_adj] at hadj
          · intro _
            refine ⟨fun _ => 0, fun e he => ?_⟩
            have he_eq : e = ⟨0, 0, decodePred16 pred16True⟩ := by
              simpa [col3ToCSP, col3ToCSPEnc, decodeCSP16, decodeEdge16, hok, es, hes] using he
            subst he_eq
            simp [decodePred16_pred16True]
      | cons e0 rest =>
          constructor
          · rintro ⟨σ, hσ⟩
            refine ⟨n, es, henc, hbd, ?_⟩
            let col : Fin n → Fin 3 := fun i =>
              if h : (σ i.val).val < 3 then ⟨(σ i.val).val, h⟩ else 0
            refine ⟨SimpleGraph.Coloring.mk col ?_⟩
            intro i j hadj
            rw [edgeGraph, SimpleGraph.fromRel_adj] at hadj
            obtain ⟨hne, hmem | hmem⟩ := hadj
            · have hne_nat : i.val ≠ j.val := fun h => hne (Fin.ext h)
              have he_mem : decodeEdge16 ((i.val, j.val), pred16Col3) ∈ (col3ToCSP x).edges := by
                simp only [col3ToCSP, col3ToCSPEnc, decodeCSP16, hok, Bool.not_true,
                  Bool.false_eq_true, ite_false, show (parseCol3 x).2.2 = es from rfl, hes,
                  List.isEmpty_cons, List.map_map, List.mem_map]
                exact ⟨(i.val, j.val), by rwa [← hes], by simp [hne_nat]⟩
              have hsat := hσ _ he_mem
              simp only [decodeEdge16, decodePred16_pred16Col3, decide_eq_true_eq] at hsat
              obtain ⟨hi3, hj3, hne_val⟩ := hsat
              intro heq_col
              simp only [col, hi3, hj3, dite_true, Fin.mk.injEq] at heq_col
              exact hne_val (Fin.ext heq_col)
            · have hne_nat : j.val ≠ i.val := fun h => hne (Fin.ext h.symm)
              have he_mem : decodeEdge16 ((j.val, i.val), pred16Col3) ∈ (col3ToCSP x).edges := by
                simp only [col3ToCSP, col3ToCSPEnc, decodeCSP16, hok, Bool.not_true,
                  Bool.false_eq_true, ite_false, show (parseCol3 x).2.2 = es from rfl, hes,
                  List.isEmpty_cons, List.map_map, List.mem_map]
                exact ⟨(j.val, i.val), by rwa [← hes], by simp [hne_nat]⟩
              have hsat := hσ _ he_mem
              simp only [decodeEdge16, decodePred16_pred16Col3, decide_eq_true_eq] at hsat
              obtain ⟨hj3, hi3, hne_val⟩ := hsat
              intro heq_col
              simp only [col, hi3, hj3, dite_true, Fin.mk.injEq] at heq_col
              exact hne_val (Fin.ext heq_col.symm)
          · rintro ⟨n', es', henc', hbd', ⟨col⟩⟩
            obtain ⟨rfl, rfl⟩ := huniq n' es' henc' hbd'
            let σ : ℕ → Fin 16 := fun k =>
              if h : k < n then ⟨(col ⟨k, h⟩).val, by omega⟩ else 0
            refine ⟨σ, fun e he => ?_⟩
            simp only [col3ToCSP, col3ToCSPEnc, decodeCSP16, hok, Bool.not_true,
              Bool.false_eq_true, ite_false, show (parseCol3 x).2.2 = es from rfl, hes,
              List.isEmpty_cons, List.map_map, List.mem_map] at he
            obtain ⟨p, hp, rfl⟩ := he
            have hp_mem : p ∈ es := by rw [hes]; exact hp
            obtain ⟨hu, hv⟩ := hbd p hp_mem
            by_cases hloop : p.1 = p.2
            · simp only [Function.comp_apply, hloop, decide_true, ite_true, decodeEdge16,
                decodePred16_pred16True]
            · simp only [Function.comp_apply, hloop, ite_false,
                decodeEdge16, decodePred16_pred16Col3, decide_eq_true_eq]
              have hadj : (edgeGraph n es).Adj ⟨p.1, hu⟩ ⟨p.2, hv⟩ := by
                rw [edgeGraph, SimpleGraph.fromRel_adj]
                exact ⟨fun h => hloop (congrArg Fin.val h), Or.inl hp_mem⟩
              have hne_col : col ⟨p.1, hu⟩ ≠ col ⟨p.2, hv⟩ := col.valid hadj
              simp only [σ, hu, hv, dite_true]
              refine ⟨(col ⟨p.1, hu⟩).isLt, (col ⟨p.2, hv⟩).isLt, ?_⟩
              intro hfin
              exact hne_col (Fin.ext (Fin.mk.inj hfin))

/-- **Whenever `col3Dec x = false`, `col3ToCSP x` has unsatisfiability fraction at least
`1 / edges.length`.** -/
theorem col3ToCSP_unsat_of_false (x : List Bool) (hx : col3Dec x = false) :
    (col3ToCSP x).UnsatAtLeast (1 / ((col3ToCSP x).edges.length : ℚ)) := by
  intro σ
  have hnot : ¬ (col3ToCSP x).Satisfiable := by
    rw [col3ToCSP_satisfiable_iff, hx]
    simp
  have hpos : 0 < (col3ToCSP x).edges.length := col3ToCSP_edges_pos x
  have hcnt : 1 ≤ (col3ToCSP x).unsatCount σ := by
    by_contra h0
    exact hnot ⟨σ, by omega⟩
  have hne : (col3ToCSP x).edges.isEmpty = false := by
    cases h : (col3ToCSP x).edges with
    | nil => simp [h] at hpos
    | cons _ _ => rfl
  rw [RawCSP16.unsatFracOf, hne]
  simp only [Bool.false_eq_true, ite_false]
  have hq_pos : (0 : ℚ) < ((col3ToCSP x).edges.length : ℚ) := Nat.cast_pos.mpr hpos
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcnt) hq_pos.le

end Cslib.Complexity.PCPTheorem
