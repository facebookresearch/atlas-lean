/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MULTI-MODE RCPSP FEASIBILITY (NONRENEWABLE RESOURCES) belongs to NP

Source:
R. Kolisch and A. Drexl, "Local search for nonpreemptive multi-mode resource-constrained
project scheduling", IIE Transactions 29 (1997), 987-999, doi:10.1080/07408179708966417;
S. Hartmann, "Project scheduling with multiple modes: a genetic algorithm", Annals of
Operations Research 102 (2001), 111-135, doi:10.1023/A:1010902015091, Sections 2 and 3.3.
-/
module

public import CSLibExt.Complexity.NPComplete.MultiModeRcpspFeasibilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# MULTI-MODE RCPSP FEASIBILITY (NONRENEWABLE RESOURCES) belongs to NP

An instance has `K` resources with availabilities `R_0, …, R_{K-1}` and activities
`0, …, J-1`, each a list of modes, each mode a list of `K` consumptions. A certificate has one
row per activity `j`: a mode `μ_j` of the activity and, for each resource `k`, the pair
`(p_{jk}, s_{jk})` of the totals consumed by the activities before `j` and up to `j` under the
chosen modes. The check `check i T` asks that the instance is well formed, that there is one row
per activity, that `μ_j` is a mode of activity `j` and `p_{jk} + r_{j μ_j k} = s_{jk}`, and that
consecutive rows fit together: `p_{0k} = 0`, `s_{jk} = p_{(j+1)k}`, and `s_{(J-1)k} ≤ R_k`.
Every total of a passing certificate for a feasible instance is at most an availability, so the
certificate has at most `25 (|x| + 1)³` bits on an encoding `x`.

The check is read on the raw instance and certificate with the polynomial-time loops over frames
of `Cslib.Complexity.PolynomialEncoding.FrameLoop`. Consecutive rows are compared by running the
lockstep loop over the certificate with an empty frame put before it and over the certificate
with an empty frame put after it. The sums `p + r = s` are checked by a bounded iteration that
reads the three binary numbers one bit at a time with a carry.

## Main statements

* `multiModeRcpspFeasibility_mem_NP`: MULTI-MODE RCPSP FEASIBILITY (NONRENEWABLE RESOURCES)
  belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiModeRcpspFeasibility

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)

/-! ### Checking a binary sum -/

private theorem bitsVal_eq (a : List Bool) :
    bitsVal a = (a.headD false).toNat + 2 * bitsVal a.tail := by
  cases a with
  | nil => rfl
  | cons b l => cases b <;> simp [bitsVal]; omega

-- The carry out of adding the bits `x`, `y` and the carry `c`.
private def carry (x y c : Bool) : Bool := (x && y) || (c && (x || y))

-- One step on the addition state `delimit a ++ delimit b ++ delimit c ++ [cr, ok]`: the bits of
-- `a`, `b` and `c` still to read, least significant first, the carry, and whether the bits of
-- `c` read so far are those of `a + b`.
private def stepAdd (s : List Bool) : List Bool :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let c := firstFrame (afterFrame (afterFrame s))
  let v := afterFrame (afterFrame (afterFrame s))
  delimit a.tail ++ (delimit b.tail ++ (delimit c.tail ++
    [carry (a.headD false) (b.headD false) (v.headD false),
      v.tail.headD false &&
        (c.headD false == (a.headD false ^^ b.headD false ^^ v.headD false))]))

private theorem add_bit (x y z c : Bool) (A B C : ℕ) :
    ((z == (x ^^ y ^^ c)) && decide (A + B + (carry x y c).toNat = C)) =
      decide (x.toNat + 2 * A + (y.toNat + 2 * B) + c.toNat = z.toNat + 2 * C) := by
  cases x <;> cases y <;> cases z <;> cases c <;> simp [carry] <;> omega

private theorem stepAdd_iterate : ∀ (k : ℕ) (a b c : List Bool) (cr ok : Bool),
    a.length ≤ k → b.length ≤ k → c.length ≤ k →
      ∃ cr' ok', stepAdd^[k] (delimit a ++ (delimit b ++ (delimit c ++ [cr, ok]))) =
          delimit [] ++ (delimit [] ++ (delimit [] ++ [cr', ok'])) ∧
        (ok' && !cr') = (ok && decide (bitsVal a + bitsVal b + cr.toNat = bitsVal c)) := by
  intro k
  induction k with
  | zero =>
    intro a b c cr ok ha hb hc
    rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : b.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : c.length = 0)]
    refine ⟨cr, ok, rfl, ?_⟩
    cases cr <;> simp [bitsVal]
  | succ k ih =>
    intro a b c cr ok ha hb hc
    rw [Function.iterate_succ_apply]
    have hs : stepAdd (delimit a ++ (delimit b ++ (delimit c ++ [cr, ok]))) =
        delimit a.tail ++ (delimit b.tail ++ (delimit c.tail ++
          [carry (a.headD false) (b.headD false) cr,
            ok && (c.headD false == (a.headD false ^^ b.headD false ^^ cr))])) := by
      simp [stepAdd]
    rw [hs]
    obtain ⟨cr', ok', he, hv⟩ := ih a.tail b.tail c.tail _ _ (by simp; omega) (by simp; omega)
      (by simp; omega)
    refine ⟨cr', ok', he, ?_⟩
    rw [hv, Bool.and_assoc, add_bit, bitsVal_eq a, bitsVal_eq b, bitsVal_eq c]

private theorem length_stepAdd (s : List Bool) : (stepAdd s).length ≤ s.length + 5 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  simp only [stepAdd, List.length_append, length_delimit, List.length_tail, List.length_cons,
    List.length_nil]
  omega

private theorem polyBit {g : List Bool → Bool} (hg : IsPolyTime g) :
    IsPolyTime (fun x => [g x]) :=
  hg.comp isPolyTime_singleton

private theorem polyStepAdd : IsPolyTime stepAdd := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := polyHead hF
  have hb := polyHead (hA.comp hF)
  have hc := polyHead ((hA.comp hA).comp hF)
  have hv := polyHead ((hA.comp hA).comp hA)
  have hw := polyHead (((hA.comp hA).comp hA).comp polyTail)
  have hcarry : IsPolyTime fun s => carry ((firstFrame s).headD false)
      ((firstFrame (afterFrame s)).headD false)
      ((afterFrame (afterFrame (afterFrame s))).headD false) :=
    combine Bool.or (combine Bool.and ha hb) (combine Bool.and hv (combine Bool.or ha hb))
  have hsum := combine (fun x y => x == y) hc (combine xor (combine xor ha hb) hv)
  exact polyPack (hF.comp polyTail) (polyPack ((hA.comp hF).comp polyTail)
    (polyPack (((hA.comp hA).comp hF).comp polyTail)
      (polyAppend (polyBit hcarry) (polyBit (combine Bool.and hw hsum)))))

-- The addition check of `normalizeNat a`, `normalizeNat b` and `normalizeNat c` on
-- `delimit a ++ delimit b ++ c`, leaving the final carry and flag.
private def addRun (s : List Bool) : List Bool :=
  let t := delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame s)) ++
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame (afterFrame s))) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (afterFrame (afterFrame s))) ++
        [false, true]))
  afterFrame (afterFrame (afterFrame (stepAdd^[(bitEncode t).length + 1] t)))

private theorem polyAddRun : IsPolyTime addRun := by
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hinit := polyPack (polyFirstFrame.comp hN)
    (polyPack ((polyAfterFrame.comp polyFirstFrame).comp hN)
      (polyPack ((polyAfterFrame.comp polyAfterFrame).comp hN) (polyConst [false, true])))
  have hiter := IsPolyTime.iterate polyStepAdd 15 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepAdd t
    omega)
  exact (hinit.comp hiter).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)

private theorem bitsVal_normalizeNat (p : List Bool) :
    bitsVal (Cslib.Complexity.FramedCNF.normalizeNat p) = decodeNat p := by
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, bitsVal_encodeNat]

private theorem addRun_eq (s : List Bool) :
    ((addRun s).tail.headD false && !(addRun s).headD false) =
      decide (decodeNat (firstFrame s) + decodeNat (firstFrame (afterFrame s)) =
        decodeNat (afterFrame (afterFrame s))) := by
  simp only [addRun]
  set a := Cslib.Complexity.FramedCNF.normalizeNat (firstFrame s)
  set b := Cslib.Complexity.FramedCNF.normalizeNat (firstFrame (afterFrame s))
  set c := Cslib.Complexity.FramedCNF.normalizeNat (afterFrame (afterFrame s))
  have hl : (bitEncode (delimit a ++ (delimit b ++ (delimit c ++ [false, true])))).length =
      3 * (2 * a.length + 1 + (2 * b.length + 1 + (2 * c.length + 1 + 2))) := by
    rw [length_bitEncode_bits]
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]
  obtain ⟨cr', ok', he, hv⟩ := stepAdd_iterate
    ((bitEncode (delimit a ++ (delimit b ++ (delimit c ++ [false, true])))).length + 1)
    a b c false true (by omega) (by omega) (by omega)
  rw [he]
  simp only [afterFrame_delimit, List.tail_cons, List.headD_cons]
  rw [hv]
  simp [a, b, c, bitsVal_normalizeNat]

-- The test `val a + val b = val c` on payloads given by polynomial-time maps is
-- polynomial-time, where `val` is the value that `Computability.decodeNat` gives a payload.
private theorem polyNatAddEq {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have h := combine Bool.and (polyHead (polyAddRun.comp polyTail))
    (polyNotB (polyHead polyAddRun))
  have h' : IsPolyTime fun s => decide (decodeNat (firstFrame s) +
      decodeNat (firstFrame (afterFrame s)) = decodeNat (afterFrame (afterFrame s))) := by
    convert h using 2 with s
    simp only [Function.comp_apply]
    rw [addRun_eq]
  have := (polyPack ha (polyPack hb hc)).comp h'
  simpa [Function.comp_def] using this

/-! ### Lists of pairs of neighbours -/

private theorem all_zip_of_getElem {α β : Type} {l₁ : List α} {l₂ : List β}
    {f : α × β → Bool}
    (h : ∀ k (h₁ : k < l₁.length) (h₂ : k < l₂.length), f (l₁[k], l₂[k]) = true) :
    (l₁.zip l₂).all f = true := by
  rw [List.all_eq_true]
  intro t ht
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
  rw [List.getElem_zip]
  exact h k _ _

private theorem getElem_of_all_zip {α β : Type} {l₁ : List α} {l₂ : List β}
    {f : α × β → Bool} (h : (l₁.zip l₂).all f = true) (k : ℕ) (h₁ : k < l₁.length)
    (h₂ : k < l₂.length) : f (l₁[k], l₂[k]) = true := by
  rw [List.all_eq_true] at h
  have hk : k < (l₁.zip l₂).length := by simp; omega
  have := h _ (List.getElem_mem hk)
  rwa [List.getElem_zip] at this

-- The pairs `(d, l₀), (l₀, l₁), …, (l_{n-1}, d)` of a list `l` with a boundary `d` on both
-- sides.
private theorem all_zip_shift {β : Type} (g : β → β → Bool) (d : β) :
    ∀ (o : β) (l : List β), ((o :: l).zip (l ++ [d])).all (fun q => g q.1 q.2) = true ↔
      g o (l.getD 0 d) = true ∧ ∀ n (hn : n < l.length), g l[n] (l.getD (n + 1) d) = true
  | o, [] => by simp
  | o, a :: l => by
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      all_zip_shift g d a l]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨by simpa using h0, fun n hn => ?_⟩
      cases n with
      | zero => simpa using h1
      | succ n => simpa using h2 n (by simp at hn; omega)
    · rintro ⟨h0, h⟩
      refine ⟨by simpa using h0, ?_, fun n hn => ?_⟩
      · have := h 0 (by simp)
        simp only [List.getElem_cons_zero] at this
        simpa using this
      · have := h (n + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        simpa using this

private theorem getD_map_some {α : Type} :
    ∀ (l : List α) (n : ℕ), (l.map some).getD n none = l[n]?
  | [], n => by simp
  | a :: l, 0 => by simp
  | a :: l, n + 1 => by simpa using getD_map_some l n

/-! ### The check on decoded instances -/

/-- A certificate row: a mode `μ` and, for each resource, the pair `(p, s)` of the totals before
and after the activity. -/
private abbrev Row := ℕ × List (ℕ × ℕ)

/-- The certificate: one row per activity. -/
private abbrev Certificate := List Row

-- An activity has a mode, and each of its modes lists `K` consumptions.
private def actOk (K : ℕ) (act : List (List ℕ)) : Bool :=
  decide (0 < act.length) && act.all fun m => decide (m.length = K)

-- Well-formedness of an instance.
private def instOk (i : MultiModeRcpspFeasibilityInstance) : Bool :=
  decide (1 < i.1) && decide (i.2.2.length = i.1) && i.2.1.all (actOk i.1)

private theorem instOk_iff (i : MultiModeRcpspFeasibilityInstance) :
    instOk i = true ↔ WellFormed i := by
  obtain ⟨K, acts, caps⟩ := i
  simp only [instOk, actOk, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.length_pos_iff, ne_eq]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

-- The row of an activity `act`: its mode `μ` is a mode of `act`, and the totals grow by the
-- consumptions `r_k` of that mode, `p_k + r_k = s_k`.
private def rowOk (act : List (List ℕ)) (row : Row) : Bool :=
  decide (row.1 < act.length) &&
    (decide ((act.getD row.1 []).length = row.2.length) &&
      ((act.getD row.1 []).zip row.2).all fun q => decide (q.2.1 + q.1 = q.2.2))

-- Neighbouring rows, `none` standing for the boundary: the first row starts from zero totals,
-- each row starts from the totals the previous row ends with, and the totals of the last row
-- are within the availabilities `caps`.
private def link (caps : List ℕ) : Option Row → Option Row → Bool
  | none, none => true
  | none, some r => r.2.all fun q => decide (q.1 = 0)
  | some r, none =>
    decide (r.2.length = caps.length) && (r.2.zip caps).all fun q => decide (q.1.2 ≤ q.2)
  | some r, some r' =>
    decide (r.2.length = r'.2.length) && (r.2.zip r'.2).all fun q => decide (q.1.2 = q.2.1)

/-- The check of a certificate against a decoded instance. -/
private def check (i : MultiModeRcpspFeasibilityInstance) (rows : Certificate) : Bool :=
  instOk i &&
    (decide (i.2.1.length = rows.length) && (i.2.1.zip rows).all fun q => rowOk q.1 q.2) &&
    ((none :: rows.map some).zip (rows.map some ++ [none])).all fun q => link i.2.2 q.1 q.2

/-- **Soundness.** A passing certificate gives a well-formed, feasible instance. -/
private theorem check_sound {i : MultiModeRcpspFeasibilityInstance} {rows : Certificate}
    (h : check i rows = true) : WellFormed i ∧ MultiModeRcpspFeasibilityFeasible i := by
  obtain ⟨K, acts, caps⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hinst, hlen, hrows⟩, hlinks⟩ := h
  have hwf := (instOk_iff _).1 hinst
  refine ⟨hwf, ?_⟩
  obtain ⟨-, hcaps, hacts⟩ := hwf
  dsimp only at hlen hrows hlinks hacts hcaps ⊢
  rw [all_zip_shift (link caps) none none (rows.map some)] at hlinks
  obtain ⟨hfirst, hnext⟩ := hlinks
  -- The mode, the chosen consumptions and the totals of row `n`, at resource `k`.
  let μ : ℕ → ℕ := fun n => (rows.getD n (0, [])).1
  let r : ℕ → ℕ → ℕ := fun n k => ((acts.getD n []).getD (μ n) []).getD k 0
  let p : ℕ → ℕ → ℕ := fun n k => ((rows.getD n (0, [])).2.getD k (0, 0)).1
  let s : ℕ → ℕ → ℕ := fun n k => ((rows.getD n (0, [])).2.getD k (0, 0)).2
  -- The facts of each row.
  have hrow : ∀ n (hn : n < rows.length), μ n < (acts.getD n []).length ∧
      (rows.getD n (0, [])).2.length = K ∧ ∀ k < K, p n k + r n k = s n k := by
    intro n hn
    have h := getElem_of_all_zip hrows n (by omega) hn
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hμ, hl, hz⟩ := h
    have hga : acts.getD n [] = acts[n] := List.getD_eq_getElem _ _ (by omega)
    have hgr : rows.getD n (0, []) = rows[n] := List.getD_eq_getElem _ _ hn
    have hm : (acts[n].getD rows[n].1 []).length = K := by
      rw [List.getD_eq_getElem _ _ hμ]
      exact (hacts _ (List.getElem_mem _)).2 _ (List.getElem_mem _)
    refine ⟨by simp only [μ]; rw [hga, hgr]; exact hμ, by rw [hgr, ← hl, hm], fun k hk => ?_⟩
    have hq := getElem_of_all_zip hz k (by omega) (by omega)
    simp only [decide_eq_true_eq] at hq
    simp only [p, r, s, μ, hga, hgr]
    rw [List.getD_eq_getElem _ _ (by omega : k < rows[n].2.length),
      List.getD_eq_getElem _ _ (by omega : k < (acts[n].getD rows[n].1 []).length)]
    exact hq
  -- The first row starts from zero totals.
  have hp0 : 0 < rows.length → ∀ k < K, p 0 k = 0 := by
    intro hJ k hk
    obtain ⟨-, hl0, -⟩ := hrow 0 hJ
    rw [getD_map_some, List.getElem?_eq_getElem hJ] at hfirst
    simp only [link, List.all_eq_true, decide_eq_true_eq] at hfirst
    have hgr : rows.getD 0 (0, []) = rows[0] := List.getD_eq_getElem _ _ hJ
    rw [hgr] at hl0
    simp only [p, hgr]
    rw [List.getD_eq_getElem _ _ (by omega : k < rows[0].2.length)]
    exact hfirst _ (List.getElem_mem _)
  -- Each row starts from the totals the previous row ends with.
  have hchain : ∀ n, n + 1 < rows.length → ∀ k < K, s n k = p (n + 1) k := by
    intro n hn k hk
    have h := hnext n (by simp; omega)
    rw [List.getElem_map, getD_map_some, List.getElem?_eq_getElem hn] at h
    simp only [link, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hl, hz⟩ := h
    obtain ⟨-, hl1, -⟩ := hrow n (by omega)
    have hgr : rows.getD n (0, []) = rows[n] := List.getD_eq_getElem _ _ (by omega)
    have hgr' : rows.getD (n + 1) (0, []) = rows[n + 1] := List.getD_eq_getElem _ _ hn
    rw [hgr] at hl1
    have hq := getElem_of_all_zip hz k (by omega) (by omega)
    simp only [decide_eq_true_eq] at hq
    simp only [s, p, hgr, hgr']
    rw [List.getD_eq_getElem _ _ (by omega : k < rows[n].2.length),
      List.getD_eq_getElem _ _ (by omega : k < rows[n + 1].2.length)]
    exact hq
  -- The totals of the last row are within the availabilities.
  have hlast : 0 < rows.length → ∀ k < K, s (rows.length - 1) k ≤ caps.getD k 0 := by
    intro hJ k hk
    have h := hnext (rows.length - 1) (by simp; omega)
    rw [List.getElem_map, getD_map_some, List.getElem?_eq_none (by omega)] at h
    simp only [link, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hl, hz⟩ := h
    have hgr : rows.getD (rows.length - 1) (0, []) = rows[rows.length - 1] :=
      List.getD_eq_getElem _ _ (by omega)
    have hq := getElem_of_all_zip hz k (by omega) (by omega)
    simp only [decide_eq_true_eq] at hq
    simp only [s, hgr]
    rw [List.getD_eq_getElem _ _ (by omega : k < rows[rows.length - 1].2.length),
      List.getD_eq_getElem _ _ (by omega : k < caps.length)]
    exact hq
  refine ⟨fun j => μ j, fun j => ?_, fun k hk => ?_⟩
  · have hj : (j : ℕ) < rows.length := by have := j.isLt; dsimp only at this; omega
    have := (hrow j hj).1
    rwa [List.getD_eq_getElem _ _ j.isLt, ← List.get_eq_getElem] at this
  · have hsum : (∑ j : Fin acts.length, ((acts.get j).getD (μ j) []).getD k 0) =
        ∑ n ∈ Finset.range acts.length, r n k := by
      rw [← Fin.sum_univ_eq_sum_range (fun n => r n k)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [r]
      rw [List.getD_eq_getElem _ _ j.isLt, List.get_eq_getElem]
    -- The totals before row `n` are the sum of the chosen consumptions of the rows before it.
    have htel : ∀ n < rows.length, ∑ t ∈ Finset.range n, r t k = p n k := by
      intro n hn
      induction n with
      | zero => simp [hp0 hn k hk]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih (by omega), (hrow n (by omega)).2.2 k hk,
          hchain n hn k hk]
    rw [hsum, hlen]
    rcases Nat.eq_zero_or_pos rows.length with h0 | hJ
    · simp [h0]
    · obtain ⟨J', hJ'⟩ : ∃ J', rows.length = J' + 1 := ⟨rows.length - 1, by omega⟩
      have := hlast hJ k hk
      rw [hJ', Nat.add_sub_cancel] at this
      rw [hJ', Finset.sum_range_succ, htel J' (by omega), (hrow J' (by omega)).2.2 k hk]
      exact this

/-- The totals consumed by the activities before `n`, at resource `k`, under the modes `μ`. -/
private def total (i : MultiModeRcpspFeasibilityInstance) (μ : ℕ → ℕ) (n k : ℕ) : ℕ :=
  ∑ t ∈ Finset.range n, ((i.2.1.getD t []).getD (μ t) []).getD k 0

/-- The certificate of a mode assignment `μ`: row `j` is `μ j` with the totals before and after
activity `j`. -/
private def certificateOf (i : MultiModeRcpspFeasibilityInstance) (μ : ℕ → ℕ) : Certificate :=
  (List.range i.2.1.length).map fun j =>
    (μ j, (List.range i.1).map fun k => (total i μ j k, total i μ (j + 1) k))

/-- **Completeness.** A well-formed instance with a mode assignment `μ` whose totals are within
the availabilities passes the certificate of `μ`. -/
private theorem check_complete {i : MultiModeRcpspFeasibilityInstance} (hw : WellFormed i)
    {μ : ℕ → ℕ} (hμ : ∀ j < i.2.1.length, μ j < (i.2.1.getD j []).length)
    (hcap : ∀ k < i.1, total i μ i.2.1.length k ≤ i.2.2.getD k 0) :
    check i (certificateOf i μ) = true := by
  obtain ⟨K, acts, caps⟩ := i
  have hinst := (instOk_iff _).2 hw
  obtain ⟨-, hcaps, hacts⟩ := hw
  dsimp only at hμ hcap hcaps hacts
  have hlen : (certificateOf (K, acts, caps) μ).length = acts.length := by simp [certificateOf]
  have hrow : ∀ j (hj : j < (certificateOf (K, acts, caps) μ).length),
      (certificateOf (K, acts, caps) μ)[j] = (μ j, (List.range K).map fun k =>
        (total (K, acts, caps) μ j k, total (K, acts, caps) μ (j + 1) k)) := by
    intro j hj
    simp [certificateOf]
  simp only [check, hinst, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨hlen.symm, all_zip_of_getElem fun j h₁ h₂ => ?_⟩, ?_⟩
  · have hj := hμ j h₁
    rw [List.getD_eq_getElem _ _ h₁] at hj
    have hmode : (acts[j].getD (μ j) []).length = K := by
      rw [List.getD_eq_getElem _ _ hj]
      exact (hacts _ (List.getElem_mem _)).2 _ (List.getElem_mem _)
    rw [hrow j h₂]
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.length_range]
    refine ⟨hj, hmode, all_zip_of_getElem fun k h₁' h₂' => ?_⟩
    simp only [List.getElem_map, List.getElem_range, decide_eq_true_eq]
    simp only [total, Finset.sum_range_succ]
    rw [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₁']
  · rw [all_zip_shift (link caps) none none ((certificateOf (K, acts, caps) μ).map some)]
    refine ⟨?_, fun n hn => ?_⟩
    · rw [getD_map_some]
      rcases Nat.eq_zero_or_pos acts.length with h0 | hJ
      · rw [List.getElem?_eq_none (by omega)]
        rfl
      · rw [List.getElem?_eq_getElem (by omega), hrow 0 (by omega)]
        simp only [link, List.all_eq_true, decide_eq_true_eq, List.mem_map, List.mem_range]
        rintro q ⟨k, -, rfl⟩
        simp [total]
    · simp only [List.length_map] at hn
      rw [List.getElem_map, getD_map_some, hrow n hn]
      rcases Nat.lt_or_ge (n + 1) (certificateOf (K, acts, caps) μ).length with hn1 | hn1
      · rw [List.getElem?_eq_getElem hn1, hrow (n + 1) hn1]
        simp only [link, Bool.and_eq_true, decide_eq_true_eq, List.length_map,
          List.length_range, true_and]
        exact all_zip_of_getElem fun k h₁ h₂ => by simp
      · rw [List.getElem?_eq_none hn1]
        simp only [link, Bool.and_eq_true, decide_eq_true_eq, List.length_map,
          List.length_range]
        refine ⟨hcaps.symm, all_zip_of_getElem fun k h₁ h₂ => ?_⟩
        simp only [List.length_map, List.length_range] at h₁
        have hn' : n + 1 = acts.length := by omega
        simp only [List.getElem_map, List.getElem_range, decide_eq_true_eq, hn']
        have := hcap k h₁
        rwa [List.getD_eq_getElem _ _ h₂] at this

end MetaMathlibExt.Complexity.NPComplete.MultiModeRcpspFeasibility
