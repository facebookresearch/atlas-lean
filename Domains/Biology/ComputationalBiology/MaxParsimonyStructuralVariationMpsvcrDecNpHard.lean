/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariation
import CSLibExt.Complexity.NPComplete.AtomTransferPathway.Internal.Machine
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.DenseSATInNP
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin

/-!
# NP-hardness of MPSV-CR for all positive weights

For a haploid ($p = 1$) or diploid ($p = 2$) genome and all positive rational weights $k$ and $l$,
the threshold decision version `mpsvcrDec p k l` of MPSV-CR is NP-hard. This is the statement
`mpsvcrDec_npHard` recorded in
`WantedExt.Biology.ComputationalBiology.MaxParsimonyStructuralVariationWanted`, proved here under
the same name.

The proof reduces dense CNF-SAT (`Cslib.Complexity.DenseSAT.denseSatDec`, NP-hard by
`Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard`) to `mpsvcrDec p k l` through set cover.

* **Formula to set cover.** For formula bits $w$ with $m$ clauses, put $n = |w| + 1$. The machine
  of the complete grouped coverage reduction (`GroupedMachine.assembled`) writes a set-cover
  instance with the requirements $0, \dots, n + m - 1$, requirement $v$ written as the arc
  $(2v, 2v + 1)$ and the seed $2v$. Its sets are the literal groups: the group of the literal
  $x_i = b$, for $i < n$, holds the requirement $i$ and the requirement $n + c$ of every clause $c$
  with that literal. Its budget $n + 1$ asks for a cover by at most $n$ groups, which takes one
  literal of each variable and meets every clause, so it exists exactly when the formula is
  satisfiable.
* **Set cover to MPSV-CR.** A rewriting of that encoding (`toMpsv`) writes the conflict-free
  MPSV-CR instance with $c = \lceil k / l \rceil$ reads with the single alignment $2v$ for each
  requirement $v$ and one cluster with the alignments $2v$ of the requirements of each group,
  together with $c$ reads and one cluster with the alignment $1$, and the threshold $k (n + 1)$.
  An uncovered requirement leaves $c$ reads unassigned at a cost of $c\,l \ge k$, the cost of one
  more cluster, so a satisfiable set of clusters of cost at most $k (n + 1)$ exists exactly when
  the requirements have a cover by at most $n$ groups (`exists_cost_le_iff`). This follows the
  reduction from minimum set cover to which Hormozdiari et al. refer in Section 4.2.1, in the form
  of `setCoverInstance` and `exists_cover_iff` of the model module; the cluster of the alignment
  $1$ adds one cluster to every cheap set, so the threshold is $k$ times the budget.

The rewriting is a composition of finite-state scans
(`Cslib.Complexity.PolynomialEncoding.StreamScan`): it reads fields of the encoding, wraps each
seed in a one-element list, keeps the first endpoint of every arc of every group, repeats the
reads $c$ times and multiplies the budget by the numerator of $k$ in binary. It is therefore
computable in polynomial time (`polyToMpsv`), and it sends the machine's output to the canonical
encoding of the MPSV-CR instance and threshold (`toMpsv_assembled`).

## References

* F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan, E. E. Eichler and
  S. C. Sahinalp, *Next-generation VariationHunter: combinatorial algorithms for transposon
  insertion discovery*, Bioinformatics 26 (2010), i350–i357,
  <https://doi.org/10.1093/bioinformatics/btq216>, PMCID PMC2881400: Section 4.2.1, NP-hardness
  for all $k, l > 0$ by a reduction from minimum set cover, with the proof in the Supplementary
  Material.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariationMpsvcrDecNpHard

open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding Computability
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding.StreamScan
open CSLibExt.Complexity.NPComplete.AtomTransferPathway.Internal
open Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariation

/-! ### Streaming passes -/

/-- Every bit `d` written as `true, d`: a delimited block without its final `false`. -/
private def dbl (l : List Bool) : List Bool := l.flatMap fun d => [true, d]

private theorem dbl_append (a b : List Bool) : dbl (a ++ b) = dbl a ++ dbl b := by
  simp [dbl]

private theorem delimit_eq_dbl (l : List Bool) : delimit l = dbl l ++ [false] := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [delimit, dbl, ih]

/-- Run a scan inside every frame of a raw sequence of frames and frame each result again. The
first state component is true when a payload bit is due; the second is the inner state. -/
private def frameStep {Q : Type} (step : Q → Bool → Q × List Bool) (finish : Q → List Bool)
    (q₀ : Q) : Bool × Q → Bool → (Bool × Q) × List Bool
  | (true, q), b => ((false, (step q b).1), dbl (step q b).2)
  | (false, q), true => ((true, q), [])
  | (false, q), false => ((false, q₀), dbl (finish q) ++ [false])

private theorem scan_frameStep {Q : Type} (step : Q → Bool → Q × List Bool)
    (finish : Q → List Bool) (q₀ : Q) (p r : List Bool) (q : Q) :
    scan (frameStep step finish q₀) (fun _ => []) (false, q) (delimit p ++ r) =
      delimit (scan step finish q p) ++
        scan (frameStep step finish q₀) (fun _ => []) (false, q₀) r := by
  induction p generalizing q with
  | nil =>
    change scan (frameStep step finish q₀) (fun _ => []) (false, q) (false :: r) = _
    simp only [scan, frameStep, delimit_eq_dbl, List.append_assoc, List.cons_append,
      List.nil_append]
  | cons b p ih =>
    change scan (frameStep step finish q₀) (fun _ => []) (false, q)
      (true :: b :: (delimit p ++ r)) = _
    simp only [scan, frameStep, List.nil_append]
    rw [ih]
    simp only [delimit_eq_dbl, dbl_append, List.append_assoc]

/-- The frame-wise run of a scan. -/
private def frames {Q : Type} (step : Q → Bool → Q × List Bool) (finish : Q → List Bool)
    (q₀ : Q) : List Bool → List Bool :=
  scan (frameStep step finish q₀) (fun _ => []) (false, q₀)

private theorem frames_flatten {Q : Type} (step : Q → Bool → Q × List Bool)
    (finish : Q → List Bool) (q₀ : Q) (ps : List (List Bool)) :
    frames step finish q₀ (ps.map delimit).flatten =
      (ps.map fun p => delimit (scan step finish q₀ p)).flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [frames, scan_frameStep]
    exact congrArg (delimit (scan step finish q₀ p) ++ ·) ih

private theorem polyFrames {Q : Type} [Finite Q] (step : Q → Bool → Q × List Bool)
    (finish : Q → List Bool) (q₀ : Q) : IsPolyTime (frames step finish q₀) :=
  polyScan _ _ _

/-- Copy the payload of the first frame and drop everything after it. -/
private def firstStep : Option Bool → Bool → Option Bool × List Bool
  | none, _ => (none, [])
  | some false, b => (if b then some true else none, [])
  | some true, b => (some false, [b])

private theorem scan_firstStep (p r : List Bool) :
    scan firstStep (fun _ => []) (some false) (delimit p ++ r) = p := by
  have tail : ∀ r : List Bool, scan firstStep (fun _ => []) none r = [] := by
    intro r
    induction r with
    | nil => rfl
    | cons b r ih => simpa [scan, firstStep] using ih
  induction p with
  | nil => simp [delimit, scan, firstStep, tail]
  | cons b p ih => simp [delimit, scan, firstStep, ih]

/-- The scan that writes the delimited block of its input. -/
private def dlmStep (_ : Unit) (b : Bool) : Unit × List Bool := ((), [true, b])

private theorem scan_dlmStep (x : List Bool) :
    scan dlmStep (fun _ => [false]) () x = delimit x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [scan, dlmStep, delimit, ih]

private theorem bitEncode_list {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = ((l.map bitEncode).map delimit).flatten := rfl

private theorem bitEncode_singleton {α : Type} [BitstringEncoding α] (a : α) :
    bitEncode [a] = delimit (bitEncode a) := by
  simp [bitEncode_list]

private theorem bitEncode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  simp [bitEncode_list]

private theorem bitEncode_flatten_replicate {α : Type} [BitstringEncoding α] (c : ℕ)
    (xs : List α) : (List.replicate c (bitEncode xs)).flatten =
      bitEncode (List.replicate c xs).flatten := by
  induction c with
  | zero => rfl
  | succ c ih => simp [List.replicate_succ, bitEncode_append, ih]

/-- Wrap every frame of a list of numbers in one more frame: a list of one-element lists. -/
private def wrap : List Bool → List Bool := frames dlmStep (fun _ => [false]) ()

private theorem wrap_bitEncode (l : List ℕ) :
    wrap (bitEncode l) = bitEncode (l.map fun s => [s]) := by
  rw [wrap, bitEncode_list, frames_flatten, bitEncode_list]
  simp [List.map_map, Function.comp_def, scan_dlmStep, bitEncode_singleton]

/-- Keep, in every pair of every frame of a list of lists of pairs, its first component. -/
private def firsts : List Bool → List Bool :=
  frames (frameStep firstStep (fun _ => []) (some false)) (fun _ => []) (false, some false)

private theorem firsts_bitEncode (gs : List (List (ℕ × ℕ))) :
    firsts (bitEncode gs) = bitEncode (gs.map (List.map Prod.fst)) := by
  have hp : ∀ pr : ℕ × ℕ,
      scan firstStep (fun _ => []) (some false) (bitEncode pr) = bitEncode pr.1 := fun pr =>
    scan_firstStep (bitEncode pr.1) (bitEncode pr.2)
  have inner : ∀ g : List (ℕ × ℕ),
      scan (frameStep firstStep (fun _ => []) (some false)) (fun _ => []) (false, some false)
        (bitEncode g) = bitEncode (g.map Prod.fst) := by
    intro g
    change frames firstStep (fun _ => []) (some false) (bitEncode g) = _
    rw [bitEncode_list, frames_flatten, bitEncode_list]
    simp [List.map_map, Function.comp_def, hp]
  rw [firsts, bitEncode_list, frames_flatten, bitEncode_list]
  simp [List.map_map, Function.comp_def, inner]

/-- Multiply a binary number, least significant bit first, by `K`; the state is the carry. -/
private def mulStep (K : ℕ) (c : Fin (K + 1)) (d : Bool) : Fin (K + 1) × List Bool :=
  (⟨(d.toNat * K + c.val) / 2, by have := c.isLt; cases d <;> simp <;> omega⟩,
    [decide ((d.toNat * K + c.val) % 2 = 1)])

/-- The binary code of `K` times the number with binary code `x`. -/
private def mulBits (K : ℕ) : List Bool → List Bool :=
  scan (mulStep K) (fun c => encodeNat c.val) 0

open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat) in
private theorem bitsVal_scan_mulStep (K : ℕ) (l : List Bool) (c : Fin (K + 1)) :
    bitsVal (scan (mulStep K) (fun c => encodeNat c.val) c l) = K * bitsVal l + c.val := by
  induction l generalizing c with
  | nil => simp [scan, bitsVal_encodeNat]
  | cons d l ih =>
    simp only [scan, mulStep, List.singleton_append, Karp.EmitSS.bitsVal_cons, ih]
    have hm : (decide ((d.toNat * K + c.val) % 2 = 1)).toNat = (d.toNat * K + c.val) % 2 := by
      rcases Nat.mod_two_eq_zero_or_one (d.toNat * K + c.val) with h | h <;> simp [h]
    rw [hm, show K * (d.toNat + 2 * bitsVal l) = d.toNat * K + 2 * (K * bitsVal l) by ring]
    omega

private theorem getLast_scan_mulStep (K : ℕ) (hK : 0 < K) (l : List Bool) (c : Fin (K + 1))
    (hl : l.getLast? ≠ some false) :
    (scan (mulStep K) (fun c => encodeNat c.val) c l).getLast? ≠ some false := by
  induction l generalizing c with
  | nil => simpa [scan] using Karp.EmitSS.encodeNat_getLast c.val
  | cons d l ih =>
    cases l with
    | nil =>
      have hd : d = true := by cases d <;> simp_all
      subst hd
      simp only [scan, mulStep, List.singleton_append, Bool.toNat_true, one_mul]
      by_cases h0 : (K + c.val) / 2 = 0
      · have h1 : K + c.val = 1 := by omega
        rw [h0, h1]
        decide
      · have hne : encodeNat ((K + c.val) / 2) ≠ [] := fun h => by
          have h2 := Computability.decode_encodeNat ((K + c.val) / 2)
          rw [h] at h2
          exact h0 (h2.symm.trans rfl)
        obtain ⟨b, bs, hb⟩ := List.exists_cons_of_ne_nil hne
        have hlast := Karp.EmitSS.encodeNat_getLast ((K + c.val) / 2)
        rw [hb] at hlast ⊢
        simpa using hlast
    | cons e l =>
      have hl' : (e :: l).getLast? ≠ some false := by simpa using hl
      have h := ih (mulStep K c d).1 hl'
      obtain ⟨x, xs, hx⟩ : ∃ x xs, scan (mulStep K) (fun c => encodeNat c.val) (mulStep K c d).1
          (e :: l) = x :: xs := ⟨_, _, rfl⟩
      rw [show scan (mulStep K) (fun c => encodeNat c.val) c (d :: e :: l) =
        (mulStep K c d).2 ++ scan (mulStep K) (fun c => encodeNat c.val) (mulStep K c d).1 (e :: l)
        from rfl, hx]
      rw [hx] at h
      simpa [mulStep] using h

private theorem mulBits_encodeNat (K : ℕ) (hK : 0 < K) (B : ℕ) :
    mulBits K (encodeNat B) = encodeNat (K * B) := by
  have h1 := bitsVal_scan_mulStep K (encodeNat B) 0
  have h2 := getLast_scan_mulStep K hK (encodeNat B) 0 (Karp.EmitSS.encodeNat_getLast B)
  rw [MetaMathlibExt.TM2Recursive.bitsVal_encodeNat] at h1
  rw [mulBits, ← Karp.EmitSS.encodeNat_bitsVal _ h2, h1]
  simp

private theorem polyConst (c : List Bool) : IsPolyTime fun _ : List Bool => c := by
  have h : scan (fun (_ : Unit) (_ : Bool) => ((), ([] : List Bool))) (fun _ => c) () =
      fun _ => c := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan] using ih
  exact h ▸ polyScan _ _ _

private theorem polyRep (c : ℕ) {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun x => (List.replicate c (f x)).flatten := by
  induction c with
  | zero => simpa using polyConst []
  | succ c ih => simpa [List.replicate_succ] using polyAppend hf ih

/-! ### The map on bit strings -/

/-- The fixed bits of a read, or of a cluster, with the single alignment `1`. -/
private def oneBits : List Bool := delimit (bitEncode ([1] : List ℕ))

/-- The seeds field of an encoded grouped coverage instance. -/
private def seedsOf (y : List Bool) : List Bool :=
  field true false (field false true (field false true (field true false y)))

/-- The groups field of an encoded grouped coverage instance. -/
private def groupsOf (y : List Bool) : List Bool :=
  field true false (field false true (field true false y))

/-- The reads: `c` copies of one read for each seed and of one read with the alignment `1`. -/
private def readsBits (c : ℕ) (y : List Bool) : List Bool :=
  (List.replicate c (wrap (seedsOf y) ++ oneBits)).flatten

/-- The clusters: the first endpoints of the arcs of every group, then the cluster `{1}`. -/
private def clustersBits (y : List Bool) : List Bool := firsts (groupsOf y) ++ oneBits

/-- From an encoded grouped coverage instance, the encoded MPSV-CR instance with `c` copies of
every read and no conflicts (the final `[]` encodes the empty list of conflicting pairs), and the
threshold `K` times the budget over `D`. -/
private def toMpsv (K D c : ℕ) (y : List Bool) : List Bool :=
  delimit (delimit (readsBits c y) ++ (delimit (clustersBits y) ++ [])) ++
    (delimit (mulBits K (field false true y)) ++ encodeNat D)

private theorem polyToMpsv (K D c : ℕ) : IsPolyTime (toMpsv K D c) := by
  have hseeds : IsPolyTime seedsOf :=
    (((polyField true false).comp (polyField false true)).comp (polyField false true)).comp
      (polyField true false)
  have hgroups : IsPolyTime groupsOf :=
    ((polyField true false).comp (polyField false true)).comp (polyField true false)
  have hwrap : IsPolyTime wrap := polyFrames _ _ _
  have hfirsts : IsPolyTime firsts := polyFrames _ _ _
  have hmul : IsPolyTime (mulBits K) := polyScan _ _ _
  have hreads : IsPolyTime (readsBits c) :=
    polyRep c (polyAppend (hseeds.comp hwrap) (polyConst oneBits))
  have hclusters : IsPolyTime clustersBits :=
    polyAppend (hgroups.comp hfirsts) (polyConst oneBits)
  exact polyAppend
    ((polyAppend (hreads.comp polyDelimit)
      (polyAppend (hclusters.comp polyDelimit) (polyConst []))).comp polyDelimit)
    (polyAppend ((polyField false true).comp (hmul.comp polyDelimit)) (polyConst (encodeNat D)))

/-! ### The grouped coverage instance written by the machine -/

/-- The arc of requirement `v`. -/
private def incidence (v : ℕ) : ℕ × ℕ := (2 * v, 2 * v + 1)

/-- Whether clause `c` of `cs` holds the literal `x_v = b`. -/
private def clauseHolds (cs : DenseSAT.CNF) (c v : ℕ) (b : Bool) : Bool :=
  (((cs[c]?).getD [])[v]?) == some (some b)

private theorem bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (xs : List α) :
    bitEncode (a :: xs) = delimit (bitEncode a) ++ bitEncode xs := rfl

/-- The requirements `base + c` of the clauses `c` that hold the literal `x_i = b`. -/
private def clauseSlots (base i : ℕ) (b : Bool) (cs : DenseSAT.CNF) : List ℕ :=
  ((List.range cs.length).filter (fun c => clauseHolds cs c i b)).map (base + ·)

private theorem payload_eq (cs : DenseSAT.CNF) (base i : ℕ) (b : Bool) :
    GroupedMaskedEdges.payload (cs.map (DenseLiteralColumn.slotMatches i b)) base =
      bitEncode ((clauseSlots base i b cs).map incidence) := by
  induction cs generalizing base with
  | nil => rfl
  | cons a cs ih =>
    have h : ((clauseSlots base i b (a :: cs)).map incidence) =
        (if DenseLiteralColumn.slotMatches i b a then [incidence base] else []) ++
          (clauseSlots (base+1) i b cs).map incidence := by
      have hs (c : ℕ) : clauseHolds (a :: cs) (Nat.succ c) i b = clauseHolds cs c i b := by
        simp only [clauseHolds, List.getElem?_cons_succ]
      have h₀ : clauseHolds (a :: cs) 0 i b = DenseLiteralColumn.slotMatches i b a := rfl
      have hadd : (fun c : ℕ => incidence (base + c.succ)) = fun c => incidence (base+1+c) := by
        funext c
        congr 1
        omega
      rw [clauseSlots, List.length_cons, List.range_succ_eq_map, List.filter_cons, h₀]
      cases DenseLiteralColumn.slotMatches i b a <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, List.map_cons, List.nil_append,
          List.cons_append, List.filter_map, List.map_map, Function.comp_def, hs, clauseSlots,
          hadd, Nat.add_zero]
    rw [h, bitEncode_append, List.map_cons, GroupedMaskedEdges.payload, ih]
    cases DenseLiteralColumn.slotMatches i b a with
    | false => rfl
    | true =>
      simp only [ite_true, bitEncode_cons, show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl,
        List.append_nil, GroupedMaskedEdges.entry, incidence]

/-- The group of the literal `x_i = b`: its variable requirement, then its clause requirements. -/
private def varGroup (base : ℕ) (cs : DenseSAT.CNF) (i : ℕ) (b : Bool) : List ℕ :=
  i :: clauseSlots base i b cs

private theorem groupFrame_eq (base i : ℕ) (b : Bool) (w : List Bool) :
    GroupedEmitGroup.groupFrame base i b w =
      delimit (bitEncode ((varGroup base (DenseSAT.decodeCNF w) i b).map incidence)) := by
  rw [GroupedEmitGroup.groupFrame, payload_eq]
  rfl

/-- The groups of the literals of the first `k` variables, the negative literal first. -/
private def groupsUpTo (base : ℕ) (cs : DenseSAT.CNF) (k : ℕ) : List (List ℕ) :=
  List.ofFn fun j : Fin (2*k) => varGroup base cs (j.val / 2) (decide (j.val % 2 = 1))

private theorem groupsUpTo_succ (base : ℕ) (cs : DenseSAT.CNF) (k : ℕ) :
    groupsUpTo base cs (k+1) = groupsUpTo base cs k ++
      [varGroup base cs k false, varGroup base cs k true] := by
  unfold groupsUpTo
  change List.ofFn (n := 2*k+2) _ = _
  rw [List.ofFn_add]
  congr 1
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  have h₀ : (2*k+0)/2 = k ∧ (2*k+0)%2 ≠ 1 := by omega
  have h₁ : (2*k+1)/2 = k ∧ (2*k+1)%2 = 1 := by omega
  change [varGroup base cs ((2*k+0)/2) (decide ((2*k+0)%2 = 1)),
    varGroup base cs ((2*k+1)/2) (decide ((2*k+1)%2 = 1))] = _
  rw [h₀.1,h₁.1,decide_eq_false h₀.2,decide_eq_true h₁.2]

private theorem groupsPrefix_eq (base : ℕ) (w : List Bool) (k : ℕ) :
    GroupedFamily.groupsPrefix base w k =
      bitEncode ((groupsUpTo base (DenseSAT.decodeCNF w) k).map (List.map incidence)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [GroupedFamily.groupsPrefix, ih, groupFrame_eq, groupFrame_eq, groupsUpTo_succ,
      List.map_append, bitEncode_append]
    simp only [List.map_cons, List.map_nil, bitEncode_cons,
      show bitEncode ([] : List (List (ℕ × ℕ))) = [] from rfl, List.append_nil]

private theorem vertexPayload_eq (b : Bool) (q : ℕ) : GroupedVertexList.vertexPayload b q =
    bitEncode ((List.range q).map (GroupedVertexList.value b)) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [GroupedVertexList.vertexPayload, ih, List.range_succ, List.map_append, bitEncode_append]
    change _ ++ _ = _ ++ (delimit (bitEncode (GroupedVertexList.value b q)) ++ [])
    rw [List.append_nil]

private theorem assembled_eq (w : List Bool) :
    GroupedMachine.assembled w =
      delimit (delimit (bitEncode (2 * (w.length + 1 + (DenseSAT.decodeCNF w).length))) ++
        (delimit (bitEncode ((groupsUpTo (w.length + 1) (DenseSAT.decodeCNF w)
            (w.length + 1)).map (List.map incidence))) ++
          (delimit (bitEncode ((List.range (w.length + 1 + (DenseSAT.decodeCNF w).length)).map
            (GroupedVertexList.value false))) ++
          bitEncode ((List.range (w.length + 1 + (DenseSAT.decodeCNF w).length)).map
            (GroupedVertexList.value true))))) ++
      bitEncode (w.length + 1 + 1) := by
  simp only [GroupedMachine.assembled, groupsPrefix_eq, vertexPayload_eq]

/-! ### The MPSV-CR instance -/

/-- The reads for `q` requirements: one read with the alignment `2 v` for every `v < q`, and one
read with the alignment `1`. -/
private def readsOf (q : ℕ) : List (List ℕ) := (List.range q).map (fun v => [2 * v]) ++ [[1]]

/-- The clusters for a formula `cs` and `n` variable requirements: the doubled requirements of
every literal group, then the cluster `{1}`. -/
private def clustersOf (n : ℕ) (cs : DenseSAT.CNF) : List (List ℕ) :=
  (groupsUpTo n cs n).map (List.map (2 * ·)) ++ [[1]]

/-- The MPSV-CR instance: `c` copies of the reads, the clusters, and no conflicts. -/
private def rawOf (c n : ℕ) (cs : DenseSAT.CNF) : RawInstance :=
  ((List.replicate c (readsOf (n + cs.length))).flatten, clustersOf n cs, [])

private theorem bitEncode_raw (A M : List (List ℕ)) (a b : ℕ) :
    bitEncode (((A, M, []) : RawInstance), a, b) =
      delimit (delimit (bitEncode A) ++ delimit (bitEncode M)) ++
        (delimit (encodeNat a) ++ encodeNat b) := by
  change delimit (delimit (bitEncode A) ++ (delimit (bitEncode M) ++ [])) ++
    (delimit (encodeNat a) ++ encodeNat b) = _
  rw [List.append_nil]

private theorem toMpsv_assembled (K D c : ℕ) (hK : 0 < K) (w : List Bool) :
    toMpsv K D c (GroupedMachine.assembled w) =
      bitEncode ((rawOf c (w.length + 1) (DenseSAT.decodeCNF w), K * (w.length + 1 + 1), D) :
        RawInstance × ℕ × ℕ) := by
  have hreads : bitEncode ((List.range (w.length + 1 + (DenseSAT.decodeCNF w).length)).map
      (GroupedVertexList.value false) |>.map fun s => [s]) ++ oneBits =
      bitEncode (readsOf (w.length + 1 + (DenseSAT.decodeCNF w).length)) := by
    rw [readsOf, bitEncode_append, oneBits, ← bitEncode_singleton]
    congr 2
    simp [List.map_map, Function.comp_def, GroupedVertexList.value]
  have hclusters : bitEncode (((groupsUpTo (w.length + 1) (DenseSAT.decodeCNF w)
      (w.length + 1)).map (List.map incidence)).map (List.map Prod.fst)) ++ oneBits =
      bitEncode (clustersOf (w.length + 1) (DenseSAT.decodeCNF w)) := by
    rw [clustersOf, bitEncode_append, oneBits, ← bitEncode_singleton]
    congr 2
    simp [List.map_map, Function.comp_def, incidence]
  simp only [toMpsv, readsBits, clustersBits, seedsOf, groupsOf, assembled_eq, field_delimit,
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, wrap_bitEncode,
    firsts_bitEncode, hreads, hclusters, bitEncode_flatten_replicate,
    BinaryNatEncoding.bitEncode_nat, mulBits_encodeNat K hK]
  rw [rawOf, bitEncode_raw]

/-! ### The instance has a cheap set of clusters exactly when the formula is satisfiable -/

private theorem isSatisfiable_rawOf {p : ℕ} (hp : 1 ≤ p) (c n : ℕ) (cs : DenseSAT.CNF)
    (SC : Finset (Fin (rawOf c n cs).2.1.length)) :
    (rawOf c n cs).toInstance.IsSatisfiable p (rawOf c n cs).conflictGraph SC := by
  refine Instance.isSatisfiable_of_hypergraph_eq_empty
    (Finset.eq_empty_of_forall_notMem fun e he => ?_) (Finset.subset_univ SC)
  simp only [conflictHypergraph, Finset.mem_filter, Finset.mem_powersetCard] at he
  obtain ⟨⟨_, hcard⟩, hcl⟩ := he
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 (by omega : 1 < e.card)
  have h := (SimpleGraph.fromRel_adj _ _ _).1 (hcl u hu v hv huv)
  simp [rawOf] at h

private theorem length_groupsUpTo (base : ℕ) (cs : DenseSAT.CNF) (k : ℕ) :
    (groupsUpTo base cs k).length = 2 * k := by
  simp [groupsUpTo]

private theorem length_clustersOf (n : ℕ) (cs : DenseSAT.CNF) :
    (clustersOf n cs).length = 2 * n + 1 := by
  simp [clustersOf, length_groupsUpTo]

private theorem mem_clustersOf {n : ℕ} {cs : DenseSAT.CNF} {j a : ℕ} :
    a ∈ (clustersOf n cs).getD j [] ↔
      (j < 2 * n ∧ (a = 2 * (j / 2) ∨ ∃ c < cs.length,
        clauseHolds cs c (j / 2) (decide (j % 2 = 1)) = true ∧ a = 2 * (n + c))) ∨
      (j = 2 * n ∧ a = 1) := by
  by_cases h : j < 2 * n
  · have hj : j < ((groupsUpTo n cs n).map (List.map (2 * ·))).length := by
      simp [length_groupsUpTo, h]
    rw [clustersOf, List.getD_eq_getElem _ _ (by simp [length_groupsUpTo]; omega),
      List.getElem_append_left hj]
    simp only [groupsUpTo, varGroup, clauseSlots, List.getElem_map, List.getElem_ofFn,
      List.map_cons, List.mem_cons, List.map_map, List.mem_map, List.mem_filter, List.mem_range,
      Function.comp_def]
    constructor
    · rintro (h1 | ⟨c, ⟨hc, hh⟩, he⟩)
      · exact Or.inl ⟨h, Or.inl h1⟩
      · exact Or.inl ⟨h, Or.inr ⟨c, hc, hh, he.symm⟩⟩
    · rintro (⟨-, h1 | ⟨c, hc, hh, he⟩⟩ | ⟨h2, -⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨c, ⟨hc, hh⟩, he.symm⟩
      · omega
  · by_cases h2 : j = 2 * n
    · subst h2
      rw [clustersOf, List.getD_eq_getElem _ _ (by simp [length_groupsUpTo]),
        List.getElem_append_right (by simp [length_groupsUpTo])]
      simp [length_groupsUpTo]
    · rw [List.getD_eq_default _ _ (by rw [length_clustersOf]; omega)]
      simp only [List.not_mem_nil, false_iff]
      omega

/-- Some cluster with index in `T` contains the alignment `a`. -/
private def Cov (n : ℕ) (cs : DenseSAT.CNF) (T : Finset ℕ) (a : ℕ) : Prop :=
  ∃ j ∈ T, a ∈ (clustersOf n cs).getD j []

open Classical in
private theorem uncovered_rawOf (c n : ℕ) (cs : DenseSAT.CNF)
    (SC : Finset (Fin (rawOf c n cs).2.1.length)) :
    (rawOf c n cs).toInstance.uncovered SC =
      c * (((List.range (n + cs.length)).map fun v =>
          if Cov n cs (SC.map Fin.valEmbedding) (2 * v) then 0 else 1).sum +
        if Cov n cs (SC.map Fin.valEmbedding) 1 then 0 else 1) := by
  have hcov : ∀ r : List ℕ,
      (∃ V ∈ SC, ∃ a ∈ r.toFinset, a ∈ ((rawOf c n cs).2.1[V]).toFinset) ↔
        ∃ a ∈ r, Cov n cs (SC.map Fin.valEmbedding) a := by
    intro r
    simp only [Cov, List.mem_toFinset, Finset.mem_map, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨V, hV, a, ha, haV⟩
      exact ⟨a, ha, V.val, ⟨V, hV, rfl⟩, by
        rw [List.getD_eq_getElem (clustersOf n cs) [] V.isLt]; exact haV⟩
    · rintro ⟨a, ha, j, ⟨V, hV, rfl⟩, haV⟩
      exact ⟨V, hV, a, ha, by
        rw [List.getD_eq_getElem (clustersOf n cs) [] V.isLt] at haV; exact haV⟩
  let g : List ℕ → ℕ := fun r => if ∃ a ∈ r, Cov n cs (SC.map Fin.valEmbedding) a then 0 else 1
  have hsum : (rawOf c n cs).toInstance.uncovered SC =
      ∑ i : Fin (rawOf c n cs).1.length, g (rawOf c n cs).1[i.1] := by
    unfold Instance.uncovered Instance.delta
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((hcov _).1 h1) h2
    · exact absurd ((hcov _).2 h2) h1
    · rfl
  rw [hsum, Fin.sum_univ_fun_getElem,
    show (rawOf c n cs).1 = (List.replicate c (readsOf (n + cs.length))).flatten from rfl]
  simp only [List.map_flatten, List.map_replicate, List.sum_flatten, List.sum_replicate,
    smul_eq_mul, readsOf, List.map_append, List.map_map, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  congr 2
  · simp only [g, Function.comp_def, List.mem_singleton, exists_eq_left]
  · by_cases h : Cov n cs (SC.map Fin.valEmbedding) 1 <;> simp [g, h]

private theorem cov_marker {n : ℕ} {cs : DenseSAT.CNF} {T : Finset ℕ} {v : ℕ} (hv : v < n) :
    Cov n cs T (2 * v) ↔ ∃ j ∈ T, j < 2 * n ∧ j / 2 = v := by
  simp only [Cov, mem_clustersOf]
  constructor
  · rintro ⟨j, hj, (⟨hj2, h | ⟨c, -, -, h⟩⟩ | ⟨-, h⟩)⟩
    · exact ⟨j, hj, hj2, by omega⟩
    · omega
    · omega
  · rintro ⟨j, hj, hj2, rfl⟩
    exact ⟨j, hj, Or.inl ⟨hj2, Or.inl rfl⟩⟩

private theorem cov_clause {n : ℕ} {cs : DenseSAT.CNF} {T : Finset ℕ} {c : ℕ}
    (hc : c < cs.length) :
    Cov n cs T (2 * (n + c)) ↔
      ∃ j ∈ T, j < 2 * n ∧ clauseHolds cs c (j / 2) (decide (j % 2 = 1)) = true := by
  simp only [Cov, mem_clustersOf]
  constructor
  · rintro ⟨j, hj, (⟨hj2, h | ⟨c', -, hh, h⟩⟩ | ⟨-, h⟩)⟩
    · omega
    · obtain rfl : c' = c := by omega
      exact ⟨j, hj, hj2, hh⟩
    · omega
  · rintro ⟨j, hj, hj2, hh⟩
    exact ⟨j, hj, Or.inl ⟨hj2, Or.inr ⟨c, hc, hh, rfl⟩⟩⟩

private theorem cov_one {n : ℕ} {cs : DenseSAT.CNF} {T : Finset ℕ} :
    Cov n cs T 1 ↔ 2 * n ∈ T := by
  simp only [Cov, mem_clustersOf]
  constructor
  · rintro ⟨j, hj, (⟨-, h | ⟨c', -, -, h⟩⟩ | ⟨rfl, -⟩)⟩
    · omega
    · omega
    · exact hj
  · intro h
    exact ⟨2 * n, h, by simp⟩

private theorem sum_list_range (f : ℕ → ℕ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]

open Classical in
/-- A set of cluster indices that, with its uncovered alignments, counts at most `n + 1` gives
a satisfying assignment. -/
private theorem sat_of_count {n : ℕ} {cs : DenseSAT.CNF} {T : Finset ℕ}
    (hT : ∀ j ∈ T, j < 2 * n + 1)
    (h : T.card + (((List.range (n + cs.length)).map fun v =>
        if Cov n cs T (2 * v) then 0 else 1).sum + if Cov n cs T 1 then 0 else 1) ≤ n + 1) :
    ∃ a, DenseSAT.cnfSat cs a := by
  set T₀ := T.filter (· < 2 * n) with hT₀
  have hcard : T.card = T₀.card + if 2 * n ∈ T then 1 else 0 := by
    rw [← Finset.card_filter_add_card_filter_not (s := T) (fun j => j < 2 * n)]
    congr 1
    split_ifs with h2
    · rw [Finset.card_eq_one]
      refine ⟨2 * n, Finset.ext fun j => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_singleton, not_lt]
      constructor
      · rintro ⟨hj, hj'⟩
        have := hT j hj
        omega
      · rintro rfl
        exact ⟨h2, le_rfl⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj hj'
      have := hT j hj
      exact h2 (by rwa [show j = 2 * n by omega] at hj)
  let F : ℕ → Finset ℕ := fun v => T₀.filter (· / 2 = v)
  have hfib : T₀.card = ∑ v ∈ Finset.range n, (F v).card :=
    Finset.card_eq_sum_card_fiberwise fun j hj => by
      simp only [hT₀, Finset.coe_filter, Finset.coe_range, Set.mem_Iio] at hj ⊢
      have := (show j ∈ T ∧ j < 2 * n from hj).2
      omega
  have hmark : ∀ v < n, Cov n cs T (2 * v) ↔ (F v).Nonempty := by
    intro v hv
    rw [cov_marker hv]
    constructor
    · rintro ⟨j, hj, hj2, rfl⟩
      exact ⟨j, by simp [F, hT₀, hj, hj2]⟩
    · rintro ⟨j, hj⟩
      simp only [F, hT₀, Finset.mem_filter] at hj
      exact ⟨j, hj.1.1, hj.1.2, hj.2⟩
  rw [List.range_add, List.map_append, List.sum_append, List.map_map, sum_list_range,
    sum_list_range, hcard, cov_one] at h
  let g : ℕ → ℕ := fun v => (F v).card + if Cov n cs T (2 * v) then 0 else 1
  have hg : ∑ v ∈ Finset.range n, g v + ∑ c ∈ Finset.range cs.length,
      (if Cov n cs T (2 * (n + c)) then 0 else 1) ≤ n := by
    rw [Finset.sum_add_distrib, ← hfib]
    simp only [Function.comp_apply] at h
    split_ifs at h <;> omega
  have hg1 : ∀ v ∈ Finset.range n, 1 ≤ g v := by
    intro v hv
    have hv' := Finset.mem_range.1 hv
    by_cases hc : Cov n cs T (2 * v)
    · obtain ⟨j, hj⟩ := (hmark v hv').1 hc
      have := Finset.card_pos.2 ⟨j, hj⟩
      simp only [g, hc, ite_true]
      omega
    · simp only [g, hc, ite_false]
      omega
  have hn : n ≤ ∑ v ∈ Finset.range n, g v := by
    simpa using Finset.card_nsmul_le_sum _ _ _ hg1
  have hclauses : ∀ c < cs.length, Cov n cs T (2 * (n + c)) := by
    intro c hc
    by_contra hnc
    have h1 : 1 ≤ ∑ c ∈ Finset.range cs.length, (if Cov n cs T (2 * (n + c)) then 0 else 1) :=
      le_trans (by simp [hnc]) (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 hc))
    omega
  have hle1 : ∀ v < n, (F v).card ≤ 1 := by
    intro v hv
    have hvs : v ∈ Finset.range n := Finset.mem_range.2 hv
    have he := Finset.add_sum_erase (Finset.range n) g hvs
    have hrest : n - 1 ≤ ∑ x ∈ (Finset.range n).erase v, g x := by
      have h1 := Finset.card_nsmul_le_sum ((Finset.range n).erase v) g 1
        (fun x hx => hg1 x (Finset.mem_of_mem_erase hx))
      rw [Finset.card_erase_of_mem hvs, Finset.card_range, smul_eq_mul, mul_one] at h1
      exact h1
    have : g v ≤ 1 := by omega
    simp only [g] at this
    omega
  refine ⟨List.ofFn fun v : Fin n => decide (2 * v.val + 1 ∈ T), fun cl hcl => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.1 hcl
  obtain ⟨j, hj, hj2, hh⟩ := (cov_clause hc).1 (hclauses c hc)
  have hv : j / 2 < n := by omega
  refine ⟨j / 2, decide (j % 2 = 1), ?_, ?_⟩
  · simpa [clauseHolds, List.getElem?_eq_getElem hc] using hh
  · simp only [List.getElem?_ofFn, hv, ↓reduceDIte, Option.some.injEq]
    by_cases hodd : j % 2 = 1
    · have : 2 * (j / 2) + 1 = j := by omega
      simp [hodd, this, hj]
    · simp only [hodd, decide_false, decide_eq_false_iff_not]
      intro hmem
      have h2 : ({j, 2 * (j / 2) + 1} : Finset ℕ) ⊆ F (j / 2) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [F, hT₀, Finset.mem_filter]
        rcases hx with rfl | rfl
        · exact ⟨⟨hj, hj2⟩, rfl⟩
        · exact ⟨⟨hmem, by omega⟩, by omega⟩
      have h3 := Finset.card_le_card h2
      rw [Finset.card_pair (by omega)] at h3
      have := hle1 (j / 2) hv
      omega

/-- A satisfying assignment gives at most `n + 1` cluster indices covering every alignment. -/
private theorem count_of_sat {n : ℕ} {cs : DenseSAT.CNF} (hlen : ∀ cl ∈ cs, cl.length ≤ n)
    {a : List Bool} (ha : DenseSAT.cnfSat cs a) :
    ∃ T : Finset ℕ, (∀ j ∈ T, j < 2 * n + 1) ∧ T.card ≤ n + 1 ∧
      (∀ v < n + cs.length, Cov n cs T (2 * v)) ∧ Cov n cs T 1 := by
  let T : Finset ℕ :=
    (Finset.range n).image (fun v => 2 * v + (a.getD v false).toNat) ∪ {2 * n}
  have hmemT : ∀ v < n, 2 * v + (a.getD v false).toNat ∈ T := fun v hv =>
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨v, Finset.mem_range.2 hv, rfl⟩)
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_singleton] at hj
    rcases hj with ⟨v, hv, rfl⟩ | rfl
    · cases a.getD v false <;> simp <;> omega
    · omega
  · have h1 := Finset.card_union_le ((Finset.range n).image
      (fun v => 2 * v + (a.getD v false).toNat)) {2 * n}
    have h2 := Finset.card_image_le (s := Finset.range n)
      (f := fun v => 2 * v + (a.getD v false).toNat)
    simp only [Finset.card_range, Finset.card_singleton] at h1 h2
    simp only [T]
    omega
  · intro v hv
    by_cases hvn : v < n
    · rw [cov_marker hvn]
      refine ⟨2 * v + (a.getD v false).toNat, hmemT v hvn, ?_, ?_⟩ <;>
        cases a.getD v false <;> simp <;> omega
    · obtain ⟨c, rfl⟩ : ∃ c, v = n + c := ⟨v - n, by omega⟩
      have hc : c < cs.length := by omega
      rw [cov_clause hc]
      obtain ⟨j, b, hj, hb⟩ := ha cs[c] (List.getElem_mem hc)
      have hjlen : j < cs[c].length := (List.getElem?_eq_some_iff.1 hj).1
      have hjn : j < n := lt_of_lt_of_le hjlen (hlen _ (List.getElem_mem hc))
      have hab : a.getD j false = b := by simp [List.getD_eq_getElem?_getD, hb]
      have h1 : (2 * j + b.toNat) / 2 = j := by
        cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
      have h2 : decide ((2 * j + b.toNat) % 2 = 1) = b := by cases b <;> simp
      refine ⟨2 * j + b.toNat, hab ▸ hmemT j hjn, by cases b <;> simp <;> omega, ?_⟩
      rw [h1, h2]
      simp [clauseHolds, List.getElem?_eq_getElem hc, hj]
  · rw [cov_one]
    simp [T]

/-- **The instance and the formula.** For positive weights with `k ≤ l c`, some satisfiable set
of clusters of the instance has cost at most `k (n + 1)` exactly when some assignment satisfies
the formula, provided no clause is longer than `n`. -/
private theorem exists_cost_le_iff {p : ℕ} (hp : 1 ≤ p) {k l : ℝ} (hk : 0 < k) {c : ℕ}
    (hc : k ≤ l * c) {n : ℕ} {cs : DenseSAT.CNF} (hlen : ∀ cl ∈ cs, cl.length ≤ n) :
    (∃ SC, (rawOf c n cs).toInstance.IsSatisfiable p (rawOf c n cs).conflictGraph SC ∧
      (rawOf c n cs).toInstance.cost k l SC ≤ k * (n + 1)) ↔ ∃ a, DenseSAT.cnfSat cs a := by
  classical
  constructor
  · rintro ⟨SC, -, hcost⟩
    have hT : ∀ j ∈ SC.map Fin.valEmbedding, j < 2 * n + 1 := by
      intro j hj
      obtain ⟨V, -, rfl⟩ := Finset.mem_map.1 hj
      have := V.isLt
      simp only [rawOf, length_clustersOf] at this
      exact this
    refine sat_of_count hT ?_
    unfold Instance.cost at hcost
    rw [uncovered_rawOf] at hcost
    rw [Finset.card_map]
    generalize (((List.range (n + cs.length)).map fun v =>
        if Cov n cs (SC.map Fin.valEmbedding) (2 * v) then 0 else 1).sum +
      if Cov n cs (SC.map Fin.valEmbedding) 1 then 0 else 1) = X at hcost ⊢
    have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    have h1 : k * ((SC.card + X : ℕ) : ℝ) ≤ k * ((n + 1 : ℕ) : ℝ) := by
      push_cast at hcost ⊢
      nlinarith
    exact_mod_cast le_of_mul_le_mul_left h1 hk
  · rintro ⟨a, ha⟩
    obtain ⟨T, hT, hcard, hmark, hone⟩ := count_of_sat hlen ha
    let SC : Finset (Fin (rawOf c n cs).2.1.length) := Finset.univ.filter fun j => j.val ∈ T
    have hSC : SC.map Fin.valEmbedding = T := by
      ext j
      simp only [SC, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply]
      constructor
      · rintro ⟨V, hV, rfl⟩
        exact hV
      · intro hj
        have hlt : j < (rawOf c n cs).2.1.length := by
          simpa [rawOf, length_clustersOf] using hT j hj
        exact ⟨⟨j, hlt⟩, hj, rfl⟩
    refine ⟨SC, isSatisfiable_rawOf hp c n cs SC, ?_⟩
    unfold Instance.cost
    rw [uncovered_rawOf, hSC]
    have h0 : (((List.range (n + cs.length)).map fun v =>
        if Cov n cs T (2 * v) then 0 else 1).sum + if Cov n cs T 1 then 0 else 1) = 0 := by
      simp only [hone, ite_true, add_zero]
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      simp [hmark v (List.mem_range.1 hv)]
    have hcardSC : (SC.card : ℝ) ≤ n + 1 := by
      rw [← Finset.card_map Fin.valEmbedding, hSC]
      exact_mod_cast hcard
    rw [h0]
    simp only [mul_zero, Nat.cast_zero, add_zero]
    exact mul_le_mul_of_nonneg_left hcardSC hk.le

end Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariationMpsvcrDecNpHard

namespace WantedExt.Biology.ComputationalBiology.MaxParsimonyStructuralVariationWanted

open Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariation MetaMathlibExt
open Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariationMpsvcrDecNpHard
open CSLibExt.Complexity.NPComplete.AtomTransferPathway.Internal

/-- **NP-hardness of MPSV-CR for all positive weights.** For a haploid ($p = 1$) or diploid
($p = 2$) genome and positive rational weights $k$ and $l$, the MPSV-CR problem takes discordant
paired-end reads with candidate alignments, candidate SV clusters of alignments and a conflict
graph on the clusters, and asks for a set $\mathrm{SC}$ of clusters with no $p + 1$ pairwise
conflicting clusters minimizing
$g(\mathrm{SC}) = k\,|\mathrm{SC}| + l \sum_{pe} \delta(\mathrm{SC}, pe)$, where
$\delta(\mathrm{SC}, pe) = 1$ when no cluster of $\mathrm{SC}$ contains an alignment of $pe$
and $0$ otherwise. Its threshold decision version over the canonical bitstring encoding
(`mpsvcrDec p k l`: is there such a set with $g(\mathrm{SC}) \le a / b$ for a given threshold
$(a, b)$?) is NP-hard: every decision problem in NP has a polynomial-time many-one reduction to
it.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2.1; the proof,
a reduction from minimum set cover, is in Supplementary Material, Section 2. -/
public theorem mpsvcrDec_npHard (p : ℕ) (hp : p = 1 ∨ p = 2) (k l : ℚ) (hk : 0 < k)
    (hl : 0 < l) : Cslib.Complexity.NPHard (mpsvcrDec p k l) := by
  have hp1 : 1 ≤ p := by omega
  have hK : 0 < k.num.toNat := by
    have := Rat.num_pos.2 hk
    omega
  have hc : (k : ℝ) ≤ (l : ℝ) * (⌈k / l⌉₊ : ℕ) := by
    have h := Nat.le_ceil (k / l)
    rw [div_le_iff₀ hl] at h
    have h' : k ≤ l * (⌈k / l⌉₊ : ℚ) := by linarith
    exact_mod_cast h'
  refine Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard
    ⟨toMpsv k.num.toNat k.den ⌈k / l⌉₊ ∘ GroupedMachine.assembled,
      GroupedMachine.assembled_poly.comp (polyToMpsv _ _ _), fun w => ?_⟩
  have hlen : ∀ cl ∈ Cslib.Complexity.DenseSAT.decodeCNF w, cl.length ≤ w.length + 1 := by
    intro cl hcl
    have := Cslib.Complexity.DenseSAT.length_le_of_mem_decodeAux w [] cl hcl
    simp only [List.length_nil, zero_add] at this
    omega
  have hthr : ((k.num.toNat * (w.length + 1 + 1) : ℕ) : ℝ) / (k.den : ℝ) =
      (k : ℝ) * (((w.length + 1 : ℕ) : ℝ) + 1) := by
    have hnum : ((k.num.toNat : ℕ) : ℝ) = (k.num : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_pos.2 hk).le]
    have hden : (k.den : ℝ) ≠ 0 := by positivity
    rw [Rat.cast_def, Nat.cast_mul, hnum]
    field_simp
    push_cast
    ring
  rw [Function.comp_apply, toMpsv_assembled _ _ _ hK]
  refine Bool.eq_iff_iff.mpr ?_
  rw [mpsvcrDec_bitEncode, hthr, exists_cost_le_iff hp1 (by exact_mod_cast hk) hc hlen]
  simp only [Cslib.Complexity.DenseSAT.denseSatDec, decide_eq_true_eq]
  exact Iff.rfl

end WantedExt.Biology.ComputationalBiology.MaxParsimonyStructuralVariationWanted
