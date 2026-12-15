/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Machine.BinSucc
public import MathlibExt.Computability.TuringMachine.IterationFrom
public import CSLibExt.Computability.Complexity.MapFirst
public import CSLibExt.Computability.Complexity.PairEncodingConverter
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Reduction.CompressionArith

/-! # An indexed register loop on bit strings

The state is a register file `pk items unary binary arg acc` of delimited fields. Each step
consumes the first block of `items`, feeds it with the indices and the remaining blocks to a
polynomial-time map `g`, and appends the output to `acc`. Everything but `g` is a finite-state
scan, so the loop is polynomial-time by `IsPolyTime.iterate_from`.
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.Machine

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Computability

/-- The register file. -/
def pk (it cu cb arg acc : List Bool) : List Bool :=
  delimit it ++ (delimit cu ++ (delimit cb ++ (delimit arg ++ acc)))

/-- The first frame payload of a raw string. -/
def r0 : List Bool → List Bool := field true false
/-- The suffix after the first frame of a raw string. -/
def r1 : List Bool → List Bool := field false true

theorem polyR0 : IsPolyTime r0 := polyField _ _
theorem polyR1 : IsPolyTime r1 := polyField _ _

theorem r0_delimit (p q : List Bool) : r0 (delimit p ++ q) = p := by
  simp [r0, field_delimit]

theorem r1_delimit (p q : List Bool) : r1 (delimit p ++ q) = q := by
  simp [r1, field_delimit]

def eIt (s : List Bool) : List Bool := r0 s
def eCu (s : List Bool) : List Bool := r0 (r1 s)
def eCb (s : List Bool) : List Bool := r0 (r1 (r1 s))
def eArg (s : List Bool) : List Bool := r0 (r1 (r1 (r1 s)))
def eAcc (s : List Bool) : List Bool := r1 (r1 (r1 (r1 s)))

@[simp] theorem eIt_pk (it cu cb arg acc : List Bool) : eIt (pk it cu cb arg acc) = it := by
  simp [eIt, pk, r0_delimit]
@[simp] theorem eCu_pk (it cu cb arg acc : List Bool) : eCu (pk it cu cb arg acc) = cu := by
  simp [eCu, pk, r0_delimit, r1_delimit]
@[simp] theorem eCb_pk (it cu cb arg acc : List Bool) : eCb (pk it cu cb arg acc) = cb := by
  simp [eCb, pk, r0_delimit, r1_delimit]
@[simp] theorem eArg_pk (it cu cb arg acc : List Bool) : eArg (pk it cu cb arg acc) = arg := by
  simp [eArg, pk, r0_delimit, r1_delimit]
@[simp] theorem eAcc_pk (it cu cb arg acc : List Bool) : eAcc (pk it cu cb arg acc) = acc := by
  simp [eAcc, pk, r1_delimit]

theorem polyPk {A B C D E : List Bool → List Bool} (hA : IsPolyTime A) (hB : IsPolyTime B)
    (hC : IsPolyTime C) (hD : IsPolyTime D) (hE : IsPolyTime E) :
    IsPolyTime (fun s => pk (A s) (B s) (C s) (D s) (E s)) := by
  unfold pk
  exact polyAppend (hA.comp polyDelimit) (polyAppend (hB.comp polyDelimit)
    (polyAppend (hC.comp polyDelimit) (polyAppend (hD.comp polyDelimit) hE)))

theorem polyConst (c : List Bool) : IsPolyTime (fun _ : List Bool => c) := by
  have h := polyScan (fun (_ : Unit) (_ : Bool) => ((), ([] : List Bool))) (fun _ => c) ()
  convert h using 1
  funext l
  induction l with
  | nil => rfl
  | cons b l ih => simpa [scan] using ih

theorem polyEIt : IsPolyTime eIt := polyR0
theorem polyECu : IsPolyTime eCu := polyR1.comp polyR0
theorem polyECb : IsPolyTime eCb := (polyR1.comp polyR1).comp polyR0
theorem polyEArg : IsPolyTime eArg := ((polyR1.comp polyR1).comp polyR1).comp polyR0
theorem polyEAcc : IsPolyTime eAcc := ((polyR1.comp polyR1).comp polyR1).comp polyR1

/-- The step of the test whether the first frame of a raw string is complete: state 0 expects a
marker, state 1 a payload bit, state 2 means the frame was closed. -/
def neStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (1, [])
  | 0, false => (2, [])
  | 1, _ => (0, [])
  | 2, _ => (2, [])

/-- A single bit telling whether the first frame of a raw string is complete. -/
def ne : List Bool → List Bool := scan neStep (fun q => [decide (q = 2)]) 0

theorem polyNe : IsPolyTime ne := polyScan _ _ _

theorem ne_nil : ne [] = [false] := rfl

theorem scan_ne_two (l : List Bool) : scan neStep (fun q => [decide (q = 2)]) 2 l = [true] := by
  induction l with
  | nil => rfl
  | cons b l ih => simpa [scan, neStep] using ih

theorem ne_delimit_append (p r : List Bool) : ne (delimit p ++ r) = [true] := by
  have : ∀ p : List Bool, scan neStep (fun q => [decide (q = 2)]) 0 (delimit p ++ r) = [true] := by
    intro p
    induction p with
    | nil => simpa [delimit, scan, neStep] using scan_ne_two r
    | cons b p ih => simpa [delimit, scan, neStep] using ih
  exact this p

theorem length_ne_le (x : List Bool) : (ne x).length ≤ 1 := by
  have : ∀ (q : Fin 3) (x : List Bool), (scan neStep (fun q => [decide (q = 2)]) q x).length
      = 1 := by
    intro q x
    induction x generalizing q with
    | nil => rfl
    | cons b x ih =>
      have := ih (neStep q b).1
      have h0 : (neStep q b).2 = [] := by fin_cases q <;> cases b <;> rfl
      simpa [scan, h0] using this
  rw [ne, this]

/-- Keep the tail of a string if its first bit is set. -/
def ccStep : Option Bool → Bool → Option Bool × List Bool
  | none, b => (some b, [])
  | some f, b => (some f, if f then [b] else [])

def condCopy : List Bool → List Bool := scan ccStep (fun _ => []) none

theorem polyCondCopy : IsPolyTime condCopy := polyScan _ _ _

theorem condCopy_true (x : List Bool) : condCopy (true :: x) = x := by
  have : ∀ x : List Bool, scan ccStep (fun _ => []) (some true) x = x := by
    intro x; induction x with
    | nil => rfl
    | cons b x ih => simp [scan, ccStep, ih]
  simp [condCopy, scan, ccStep, this]

theorem condCopy_false (x : List Bool) : condCopy (false :: x) = [] := by
  have : ∀ x : List Bool, scan ccStep (fun _ => []) (some false) x = [] := by
    intro x; induction x with
    | nil => rfl
    | cons b x ih => simp [scan, ccStep, ih]
  simp [condCopy, scan, ccStep, this]

/-- The input of `g` at one step. -/
def gIn (s : List Bool) : List Bool :=
  delimit (r0 (eIt s)) ++ (delimit (eCu s) ++ (delimit (eCb s) ++
    (delimit (eArg s) ++ r1 (eIt s))))

theorem polyGIn : IsPolyTime gIn := by
  unfold gIn
  exact polyAppend ((polyEIt.comp polyR0).comp polyDelimit) (polyAppend
    (polyECu.comp polyDelimit) (polyAppend (polyECb.comp polyDelimit)
      (polyAppend (polyEArg.comp polyDelimit) (polyEIt.comp polyR1))))

/-- One step of the loop. -/
def stepFn (g : List Bool → List Bool) (s : List Bool) : List Bool :=
  pk (r1 (eIt s)) (eCu s ++ [true]) (binSucc (eCb s)) (eArg s)
    (eAcc s ++ condCopy (ne (eIt s) ++ g (gIn s)))

theorem polyStepFn {g : List Bool → List Bool} (hg : IsPolyTime g) : IsPolyTime (stepFn g) := by
  unfold stepFn
  refine polyPk (polyEIt.comp polyR1) (polyAppend polyECu (polyConst [true]))
    (polyECb.comp polyBinSucc) polyEArg (polyAppend polyEAcc ?_)
  exact (polyAppend (polyEIt.comp polyNe) (polyGIn.comp hg)).comp polyCondCopy

theorem stepFn_pk (g : List Bool → List Bool) (it cu cb arg acc : List Bool) :
    stepFn g (pk it cu cb arg acc) = pk (r1 it) (cu ++ [true]) (binSucc cb) arg
      (acc ++ condCopy (ne it ++ g (delimit (r0 it) ++ (delimit cu ++ (delimit cb ++
        (delimit arg ++ r1 it)))))) := by
  simp [stepFn, gIn]

/-- The register file before the first step. -/
def initFn (s : List Bool) : List Bool := pk (r0 s) [] [] (r1 s) []

theorem polyInitFn : IsPolyTime initFn :=
  polyPk polyR0 (polyConst []) (polyConst []) polyR1 (polyConst [])

/-- Length bounds of the scans. -/
theorem length_scan_split_le (l r : Bool) : ∀ (q : Option Bool) (x : List Bool),
    (scan (splitStep l r) (fun _ => []) q x).length ≤ x.length := by
  intro q x
  induction x generalizing q with
  | nil => simp [scan]
  | cons b x ih =>
    have h := ih (splitStep l r q b).1
    have h1 : (splitStep l r q b).2.length ≤ 1 := by
      rcases q with _ | _ | _ <;> simp [splitStep] <;> split_ifs <;> simp
    simp only [scan, List.length_append, List.length_cons]
    omega

theorem length_r0_le (x : List Bool) : (r0 x).length ≤ x.length :=
  length_scan_split_le true false _ x

theorem length_r1_le (x : List Bool) : (r1 x).length ≤ x.length :=
  length_scan_split_le false true _ x

theorem length_condCopy_le (x : List Bool) : (condCopy x).length ≤ x.length := by
  have : ∀ (q : Option Bool) (x : List Bool),
      (scan ccStep (fun _ => []) q x).length ≤ x.length := by
    intro q x
    induction x generalizing q with
    | nil => simp [scan]
    | cons b x ih =>
      have h := ih (ccStep q b).1
      have h1 : (ccStep q b).2.length ≤ 1 := by
        rcases q with _ | _ | _ <;> simp [ccStep]
      simp only [scan, List.length_append, List.length_cons]
      omega
  exact this none x

/-- The input of `g` at a state with the given registers. -/
def gInOf (it cu cb arg : List Bool) : List Bool :=
  delimit (r0 it) ++ (delimit cu ++ (delimit cb ++ (delimit arg ++ r1 it)))

theorem length_gInOf_le (it cu cb arg : List Bool) :
    (gInOf it cu cb arg).length ≤ 3 * it.length + 2 * cu.length + 2 * cb.length +
      2 * arg.length + 4 := by
  have h0 := length_r0_le it
  have h1 := length_r1_le it
  simp only [gInOf, List.length_append, length_delimit]
  omega

/-- The accumulator after `k` steps. -/
def accK (g : List Bool → List Bool) (it0 arg0 : List Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 => accK g it0 arg0 k ++ condCopy (ne ((r1)^[k] it0) ++
      g (gInOf ((r1)^[k] it0) (List.replicate k true) (encodeNat k) arg0))

/-- The orbit of the loop. -/
theorem orbit (g : List Bool → List Bool) (it0 arg0 : List Bool) (k : ℕ) :
    (stepFn g)^[k] (pk it0 [] [] arg0 []) =
      pk ((r1)^[k] it0) (List.replicate k true) (encodeNat k) arg0 (accK g it0 arg0 k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, stepFn_pk, binSucc_encodeNat,
        Function.iterate_succ_apply']
    simp [accK, gInOf, List.replicate_succ']

theorem length_iterate_r1_le (k : ℕ) (x : List Bool) : ((r1)^[k] x).length ≤ x.length := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (length_r1_le x)

theorem length_encodeNat_le (k : ℕ) : (encodeNat k).length ≤ k := by
  rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
  exact CompressionArith.size_le_self k

theorem length_bitEncode_bits (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_list]
  induction l with
  | nil => rfl
  | cons b l ih => simp [Cslib.Complexity.DenseSAT.Converter.encSnd] at ih ⊢; omega

theorem length_accK_le {g : List Bool → List Bool} {q : Polynomial ℕ}
    (hq : ∀ x, (g x).length ≤ q.eval x.length) (it0 arg0 : List Bool) (K : ℕ) :
    ∀ k ≤ K, (accK g it0 arg0 k).length ≤
      k * (1 + q.eval (3 * it0.length + 2 * arg0.length + 4 * K + 4)) := by
  intro k
  induction k with
  | zero => intro _; simp [accK]
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := length_gInOf_le ((r1)^[k] it0) (List.replicate k true) (encodeNat k) arg0
    have h3 := length_iterate_r1_le k it0
    have h4 := length_encodeNat_le k
    simp only [List.length_replicate] at h2
    have h5 : (gInOf ((r1)^[k] it0) (List.replicate k true) (encodeNat k) arg0).length ≤
        3 * it0.length + 2 * arg0.length + 4 * K + 4 := by omega
    have h6 := (hq (gInOf ((r1)^[k] it0) (List.replicate k true) (encodeNat k) arg0)).trans
      (CompressionArith.eval_mono q h5)
    have h7 := length_condCopy_le (ne ((r1)^[k] it0) ++
      g (gInOf ((r1)^[k] it0) (List.replicate k true) (encodeNat k) arg0))
    have h8 : (ne ((r1)^[k] it0)).length ≤ 1 := length_ne_le _
    simp only [accK, List.length_append] at h7 ⊢
    nlinarith

/-- The accumulator after the loop of `g` over the blocks of the first field. -/
def idxLoop (g : List Bool → List Bool) (s : List Bool) : List Bool :=
  eAcc ((stepFn g)^[(bitEncode (initFn s)).length + 1] (initFn s))

theorem length_pk (it cu cb arg acc : List Bool) :
    (pk it cu cb arg acc).length =
      2 * it.length + 2 * cu.length + 2 * cb.length + 2 * arg.length + 4 + acc.length := by
  simp only [pk, List.length_append, length_delimit]
  omega

theorem polyIdxLoop {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime (idxLoop g) := by
  obtain ⟨q, hq⟩ := IsPolyTime.length_bound hg
  have hPB : CompressionArith.PB (fun N => 3 * (4 * N + 4 * (N + 1) + 5 +
      (N + 1) * (1 + q.eval (9 * N + 8)))) := by
    have h1 : CompressionArith.PB fun N : ℕ => N + 1 :=
      CompressionArith.PB.id.add (CompressionArith.PB.const 1)
    have h2 : CompressionArith.PB fun N : ℕ => q.eval (9 * N + 8) :=
      (show CompressionArith.PB fun n => q.eval n from ⟨q, fun _ => le_rfl⟩).comp
        (((CompressionArith.PB.const 9).mul CompressionArith.PB.id).add
          (CompressionArith.PB.const 8))
    exact (CompressionArith.PB.const 3).mul
      ((((CompressionArith.PB.const 4).mul CompressionArith.PB.id).add
        ((CompressionArith.PB.const 4).mul h1)).add (CompressionArith.PB.const 5) |>.add
        (h1.mul ((CompressionArith.PB.const 1).add h2)))
  obtain ⟨P, hP⟩ := hPB
  have hit := IsPolyTime.iterate_from (init := initFn) polyInitFn (polyStepFn hg) P (by
    intro s i hi
    set it0 := r0 s with hit0
    set arg0 := r1 s with harg0
    have hinit : initFn s = pk it0 [] [] arg0 [] := rfl
    have hN : (bitEncode (initFn s)).length = 3 * (2 * it0.length + 2 * arg0.length + 4) := by
      rw [length_bitEncode_bits, hinit, length_pk]
      simp
    set N := (bitEncode (initFn s)).length with hNdef
    have ha : it0.length ≤ N := by omega
    have hb : arg0.length ≤ N := by omega
    rw [hinit, orbit, length_bitEncode_bits, length_pk]
    have h1 := length_iterate_r1_le i it0
    have h2 := length_encodeNat_le i
    have h3 := length_accK_le hq it0 arg0 (N + 1) i hi
    have h4 : q.eval (3 * it0.length + 2 * arg0.length + 4 * (N + 1) + 4) ≤ q.eval (9 * N + 8) :=
      CompressionArith.eval_mono q (by omega)
    have h5 : i * (1 + q.eval (3 * it0.length + 2 * arg0.length + 4 * (N + 1) + 4)) ≤
        (N + 1) * (1 + q.eval (9 * N + 8)) := Nat.mul_le_mul (by omega) (by omega)
    simp only [List.length_replicate]
    refine le_trans ?_ (hP N)
    have : 2 * ((r1)^[i] it0).length + 2 * i + 2 * (encodeNat i).length + 2 * arg0.length + 4 +
        (accK g it0 arg0 i).length
            ≤ 4 * N + 4 * (N + 1) + 5 + (N + 1) * (1 + q.eval (9 * N + 8)) := by
      have := hi
      nlinarith
    exact Nat.mul_le_mul_left 3 this)
  exact hit.comp polyEAcc

/-- The block sequence of a list of payloads. -/
def blocksOf (ps : List (List Bool)) : List Bool := (ps.map delimit).flatten

@[simp] theorem blocksOf_nil : blocksOf [] = [] := rfl
@[simp] theorem blocksOf_cons (p : List Bool) (ps : List (List Bool)) :
    blocksOf (p :: ps) = delimit p ++ blocksOf ps := rfl

theorem length_blocksOf_ge (ps : List (List Bool)) : ps.length ≤ (blocksOf ps).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [blocksOf_cons, List.length_append, length_delimit, List.length_cons]
    omega

theorem r1_nil : r1 [] = [] := rfl

theorem iterate_r1_nil (j : ℕ) : (r1)^[j] [] = [] := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, r1_nil, ih]

theorem iterate_r1_blocksOf (ps : List (List Bool)) (j : ℕ) :
    (r1)^[j] (blocksOf ps) = blocksOf (ps.drop j) := by
  induction j generalizing ps with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    cases ps with
    | nil => simp [r1_nil, iterate_r1_nil]
    | cons p ps => simp [r1_delimit, ih]

theorem ne_blocksOf_cons (p : List Bool) (ps : List (List Bool)) :
    ne (blocksOf (p :: ps)) = [true] := by
  rw [blocksOf_cons]; exact ne_delimit_append p _

/-- The input of `g` at index `j`. -/
def gInSem (p : List Bool) (j : ℕ) (arg rest : List Bool) : List Bool :=
  delimit p ++ (delimit (List.replicate j true) ++ (delimit (encodeNat j) ++
    (delimit arg ++ rest)))

/-- The output of the step at index `j`. -/
def termAt (g : List Bool → List Bool) (ps : List (List Bool)) (arg : List Bool) (j : ℕ) :
    List Bool :=
  match ps[j]? with
  | some p => g (gInSem p j arg (blocksOf (ps.drop (j + 1))))
  | none => []

/-- The specification of the loop. -/
def loopSpec (g : List Bool → List Bool) (ps : List (List Bool)) (arg : List Bool) :
    List Bool := (List.range ps.length).flatMap (termAt g ps arg)

theorem accK_eq (g : List Bool → List Bool) (ps : List (List Bool)) (arg : List Bool) (k : ℕ) :
    accK g (blocksOf ps) arg k = (List.range k).flatMap (termAt g ps arg) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ← ih]
    simp only [accK, iterate_r1_blocksOf, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    rcases hd : ps.drop k with _ | ⟨p, rest⟩
    · have : ps[k]? = none := by
        rw [List.getElem?_eq_none_iff]
        have := List.drop_eq_nil_iff.mp hd
        omega
      simp [termAt, this, ne_nil, condCopy_false]
    · have h1 : ps[k]? = some p := by
        have : (ps.drop k)[0]? = ps[k + 0]? := List.getElem?_drop
        rw [hd] at this
        simpa using this.symm
      have h2 : ps.drop (k + 1) = rest := by
        have : ps.drop (k + 1) = (ps.drop k).drop 1 := by simp [List.drop_drop]
        rw [this, hd]; rfl
      have hne : ne (delimit p ++ blocksOf rest) = [true] := by
        rw [← blocksOf_cons]; exact ne_blocksOf_cons p rest
      simp [termAt, h1, hne, condCopy_true, gInOf, gInSem, r0_delimit, r1_delimit, h2]

theorem flatMap_range_stable {f : ℕ → List Bool} {n : ℕ} (hf : ∀ j, n ≤ j → f j = []) :
    ∀ m, n ≤ m → (List.range m).flatMap f = (List.range n).flatMap f := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [List.range_succ, List.flatMap_append, ih]; simp [hf m hm]

theorem idxLoop_spec (g : List Bool → List Bool) (ps : List (List Bool)) (arg : List Bool) :
    idxLoop g (delimit (blocksOf ps) ++ arg) = loopSpec g ps arg := by
  have hinit : initFn (delimit (blocksOf ps) ++ arg) = pk (blocksOf ps) [] [] arg [] := by
    simp [initFn, r0_delimit, r1_delimit]
  unfold idxLoop
  rw [hinit, orbit, eAcc_pk, accK_eq]
  have hge : ps.length ≤ (bitEncode (pk (blocksOf ps) [] [] arg [])).length + 1 := by
    rw [length_bitEncode_bits, length_pk]
    have := length_blocksOf_ge ps
    simp
    omega
  rw [flatMap_range_stable (n := ps.length) _ _ hge]
  · rfl
  · intro j hj
    have : ps[j]? = none := List.getElem?_eq_none hj
    simp [termAt, this]

/-- The frames of the payload bits of an unfinished frame sequence, without the closing marker. -/
def framesOf (bits : List Bool) : List Bool := bits.flatMap fun b => [true, b]

theorem ne_frames (bits : List Bool) : ne (framesOf bits) = [false] := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simpa [framesOf, ne, scan, neStep] using ih

theorem r1_frames (bits : List Bool) : r1 (framesOf bits) = [] := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simpa [framesOf, r1, field, scan, splitStep] using ih

/-- A string without a complete first frame, whose frame skipping gives nothing. -/
def Partial (j : List Bool) : Prop := ne j = [false] ∧ r1 j = []

theorem partial_nil : Partial [] := ⟨rfl, rfl⟩

theorem partial_frames (bits : List Bool) : Partial (framesOf bits) :=
  ⟨ne_frames bits, r1_frames bits⟩

theorem iterate_r1_junk {junk : List Bool} (hj : Partial junk) (ps : List (List Bool)) (j : ℕ) :
    (r1)^[j] (blocksOf ps ++ junk) =
      if j ≤ ps.length then blocksOf (ps.drop j) ++ junk else [] := by
  induction j generalizing ps with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    cases ps with
    | nil => simp [hj.2, iterate_r1_nil]
    | cons p ps =>
      simp only [blocksOf_cons, List.append_assoc, r1_delimit]
      have := ih ps
      simp only [List.length_cons, List.drop_succ_cons, Nat.succ_le_succ_iff] at this ⊢
      exact this

/-- The output of the step at index `j`, with trailing junk in the remaining items. -/
def termAtJ (g : List Bool → List Bool) (ps : List (List Bool)) (junk arg : List Bool) (j : ℕ) :
    List Bool :=
  match ps[j]? with
  | some p => g (gInSem p j arg (blocksOf (ps.drop (j + 1)) ++ junk))
  | none => []

/-- The specification of the loop with junk. -/
def loopSpecJ (g : List Bool → List Bool) (ps : List (List Bool)) (junk arg : List Bool) :
    List Bool := (List.range ps.length).flatMap (termAtJ g ps junk arg)

theorem accK_eq_junk (g : List Bool → List Bool) {junk : List Bool} (hj : Partial junk)
    (ps : List (List Bool)) (arg : List Bool) (k : ℕ) :
    accK g (blocksOf ps ++ junk) arg k = (List.range k).flatMap (termAtJ g ps junk arg) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ← ih]
    simp only [accK, iterate_r1_junk hj, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    by_cases hk : k < ps.length
    · obtain ⟨p, rest, hd⟩ : ∃ p rest, ps.drop k = p :: rest :=
        ⟨ps[k], ps.drop (k + 1), List.drop_eq_getElem_cons hk⟩
      have h1 : ps[k]? = some p := by
        have : (ps.drop k)[0]? = ps[k + 0]? := List.getElem?_drop
        rw [hd] at this
        simpa using this.symm
      have h2 : ps.drop (k + 1) = rest := by
        have : ps.drop (k + 1) = (ps.drop k).drop 1 := by simp [List.drop_drop]
        rw [this, hd]; rfl
      have hne : ne (delimit p ++ (blocksOf rest ++ junk)) = [true] := ne_delimit_append _ _
      have hif : (if k ≤ ps.length then blocksOf (ps.drop k) ++ junk else []) =
          delimit p ++ (blocksOf rest ++ junk) := by
        rw [ite_eq_left hk.le, hd, blocksOf_cons, List.append_assoc]
      rw [hif, hne]
      simp only [termAtJ, h1, h2, gInOf, gInSem, r0_delimit, r1_delimit, List.singleton_append,
        condCopy_true]
    · have h1 : ps[k]? = none := List.getElem?_eq_none (by omega)
      by_cases hk2 : k = ps.length
      · subst hk2
        simp [termAtJ, hj.1, condCopy_false]
      · rw [ite_eq_right (by omega), ne_nil]
        simp [termAtJ, h1, condCopy_false]

theorem idxLoop_spec_junk (g : List Bool → List Bool) {junk : List Bool} (hj : Partial junk)
    (ps : List (List Bool)) (arg : List Bool) :
    idxLoop g (delimit (blocksOf ps ++ junk) ++ arg) = loopSpecJ g ps junk arg := by
  have hinit : initFn (delimit (blocksOf ps ++ junk) ++ arg) =
      pk (blocksOf ps ++ junk) [] [] arg [] := by
    simp [initFn, r0_delimit, r1_delimit]
  unfold idxLoop
  rw [hinit, orbit, eAcc_pk, accK_eq_junk g hj]
  have hge : ps.length ≤ (bitEncode (pk (blocksOf ps ++ junk) [] [] arg [])).length + 1 := by
    rw [length_bitEncode_bits, length_pk]
    have := length_blocksOf_ge ps
    simp only [List.length_append]
    simp
    omega
  rw [flatMap_range_stable (n := ps.length) _ _ hge]
  · rfl
  · intro j hj'
    have : ps[j]? = none := List.getElem?_eq_none hj'
    simp [termAtJ, this]

attribute [irreducible] idxLoop

end Cslib.Complexity.PermutationConsensus.Machine
