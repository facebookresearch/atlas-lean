/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.Sv

/-! # The certificate computation for `I(1/2)` -/

@[expose] public section

namespace Domains.Biology.ShapeConformationalRatio.Num

open Pv

/-! ### Constants -/

def cLam : Pv := Pv.const 146797 100000
def cXi : Pv := Pv.const 762581 1000000
def cSg : Pv := Pv.const 492536 10000000
def cMu : Pv := Pv.const 395857 10000000
def cOne : Pv := Pv.one
/- `σ / ξ`. -/
def cK : Pv := Pv.div cSg cXi
/- `λ σ / ξ`. -/
def cC1 : Pv := Pv.mul cLam cK
/- `σ / ξ - μ`. -/
def cEdge : Pv := Pv.sub cK cMu
/- `1 + ξ`. -/
def cXi1 : Pv := Pv.add cOne cXi
/- `λ σ`. -/
def cLS : Pv := Pv.mul cLam cSg

/-! ### Nodes -/

/- Values at a node `ℓ`: `y = e^ℓ`, `t = e^{-ξℓ}`, `eny = e^{-y}`. -/
structure NV where
  y : Pv
  t : Pv
  eny : Pv

def lAbs (l : ℤ) : Pv := Pv.const l.natAbs 100000000

def mkNode (l : ℤ) : NV :=
  let la := lAbs l
  if 0 ≤ l then
    let y := expPosIv la
    ⟨y, expNegIv (Pv.mul cXi la), expNegIv y⟩
  else
    let y := expNegIv la
    ⟨y, expPosIv (Pv.mul cXi la), expNegIv y⟩

/-! ### One panel -/

/- Output of one panel step. -/
structure PO where
  A : Pv
  B : Pv
  dPpos : Pv
  dPneg : Pv
  dSpos : Pv
  dSneg : Pv
  tau : Pv
  glo : Pv
  ghi : Pv
  Alo : ℕ
  Ahi : ℕ
  Blo : ℕ
  Bhi : ℕ
  g1hi : Pv
  ok : Bool

/-! The components of a panel step. `na` is the left end in `W` (larger `y`), `nb` the right end
and `nc` an interior point. -/

def ppDy (na nb : NV) : Pv := Pv.sub na.y nb.y
def ppDt (na nb : NV) : Pv := Pv.sub nb.t na.t
def ppTau (na nb : NV) : Pv := Pv.mul cK (ppDt na nb)
def ppLt (na nb : NV) : Pv := Pv.mul cC1 (ppDt na nb)
def ppQ (na nb : NV) : Pv := expNegIv (ppLt na nb)
def ppOmq (na nb : NV) : Pv := Pv.sub cOne (ppQ na nb)
def ppIhi (na nb : NV) : Pv :=
  Pv.div (Pv.mul (ppDy na nb) (Pv.sub nb.eny (Pv.mul na.eny (ppQ na nb))))
    (Pv.add (ppDy na nb) (ppLt na nb))
def ppDphi (nc : NV) : Pv := Pv.add cOne (Pv.mul cLS (Pv.div nc.t nc.y))
def ppHc (nb nc : NV) : Pv := Pv.mul nc.eny (expNegIv (Pv.mul cC1 (Pv.sub nb.t nc.t)))
def ppE1 (nb nc : NV) : Pv := expPosIv (Pv.mul (ppDphi nc) (Pv.sub nc.y nb.y))
def ppE2 (na nc : NV) : Pv := expNegIv (Pv.mul (ppDphi nc) (Pv.sub na.y nc.y))
def ppIlo (na nb nc : NV) : Pv :=
  Pv.div (Pv.mul (ppHc nb nc) (Pv.sub (ppE1 nb nc) (ppE2 na nc))) (ppDphi nc)
def ppGlo (na nb : NV) : Pv := Pv.div (Pv.mul nb.y na.eny) (Pv.mul cSg nb.t)
def ppGhi (na nb : NV) : Pv := Pv.div (Pv.mul na.y nb.eny) (Pv.mul cSg na.t)
def ppPAy (na nb nc : NV) : Pv :=
  ⟨(Pv.mul cLam (ppIlo na nb nc)).lo, (Pv.mul cLam (ppIhi na nb)).hi⟩
def ppPAg (na nb : NV) : Pv :=
  ⟨(Pv.mul (ppGlo na nb) (ppOmq na nb)).lo, (Pv.mul (ppGhi na nb) (ppOmq na nb)).hi⟩
def ppPA (na nb nc : NV) : Pv :=
  ⟨max (ppPAy na nb nc).lo (ppPAg na nb).lo, min (ppPAy na nb nc).hi (ppPAg na nb).hi⟩
def ppEB (na nb : NV) : Pv :=
  Pv.div (Pv.sub cOne (Pv.mul (ppQ na nb) (Pv.add cOne (ppLt na nb)))) cLam
def ppPB (na nb : NV) : Pv := Pv.mul (Pv.hull (ppGlo na nb) (ppGhi na nb)) (ppEB na nb)
def ppYmax (na : NV) : Pv := ⟨max na.y.lo cXi1.lo, max na.y.hi cXi1.hi⟩

/- One panel. -/
def panelStep (na nb nc : NV) (A B : Pv) : PO :=
  let tau := ppTau na nb
  let q := ppQ na nb
  let omq := ppOmq na nb
  let PA := ppPA na nb nc
  let PB := ppPB na nb
  let NA := Pv.mul omq A
  let NB := Pv.mul omq B
  let qtA := Pv.mul q (Pv.mul tau A)
  let posB := Pv.add qtA PB
  let A' := Pv.add (Pv.mul q A) PA
  let B' := Pv.add (Pv.mul q B) posB
  let dG := Pv.sub nb.eny na.eny
  let dPpos := Pv.add dG (Pv.div NA cLam)
  let dPneg := Pv.div PA cLam
  let Wp := Pv.mul cK nb.t
  let dSpos := Pv.add (Pv.add (Pv.mul Wp PA) (Pv.mul cEdge NA)) (Pv.add (Pv.mul tau A) (Pv.mulNat
      NB 2))
  let dSneg := Pv.add (Pv.add (Pv.mul Wp NA) (Pv.mul cEdge PA)) (Pv.mulNat posB 2)
  let glo := ppGlo na nb
  let ghi := ppGhi na nb
  let Alo := min A.lo (Pv.add (Pv.mul omq glo) (Pv.mul q A)).lo
  let Ahi := max A.hi (Pv.add (Pv.mul omq ghi) (Pv.mul q A)).hi
  let Blo := (Pv.mul q B).lo
  let Bhi := (Pv.add B (Pv.add (Pv.mul tau A) (Pv.mul ghi (Pv.divNat (Pv.mul cLam (Pv.mul tau tau))
      2)))).hi
  let g1hi := Pv.div (Pv.mul ghi (ppYmax na)) (Pv.mul cSg na.t)
  let ok := decide (0 < (Pv.add (ppDy na nb) (ppLt na nb)).lo) && decide (0 < nc.y.lo) &&
    decide (0 < (Pv.mul cSg nb.t).lo) && decide (0 < (Pv.mul cSg na.t).lo)
  ⟨A', B', dPpos, dPneg, dSpos, dSneg, tau, glo, ghi, Alo, Ahi, Blo, Bhi, g1hi, ok⟩

/-! ### Bins -/

/- Accumulated data over the panels of a bin. -/
structure Acc where
  dPpos : Pv
  dPneg : Pv
  dSpos : Pv
  dSneg : Pv
  glo : ℕ
  ghi : ℕ
  Alo : ℕ
  Ahi : ℕ
  Blo : ℕ
  Bhi : ℕ
  g1hi : ℕ
  ok : Bool

def Acc.zero : Acc := ⟨Pv.zero, Pv.zero, Pv.zero, Pv.zero, 2 ^ 400, 0, 2 ^ 400, 0, 2 ^ 400, 0, 0,
    true⟩

def stepAcc (acc : Acc) (po : PO) (ok : Bool) : Acc :=
  ⟨Pv.add acc.dPpos po.dPpos, Pv.add acc.dPneg po.dPneg, Pv.add acc.dSpos po.dSpos,
    Pv.add acc.dSneg po.dSneg, min acc.glo po.glo.lo, max acc.ghi po.ghi.hi,
    min acc.Alo po.Alo, max acc.Ahi po.Ahi, min acc.Blo po.Blo, max acc.Bhi po.Bhi,
    max acc.g1hi po.g1hi.hi, acc.ok && ok⟩

/- `|x - y|` bound for `x ∈ p`, `y ∈ n`. -/
def absSub (p n : Pv) : ℕ := max (p.hi - n.lo) (n.hi - p.lo)

/- Lower bound for `|x - y|`. -/
def absSubLo (p n : Pv) : ℕ := max (p.lo - n.hi) (n.lo - p.hi)

/-! The components of a bin term. `tS`, `tE` are the `t`-values at the two ends of the bin. -/

def btT (tS tE : Pv) : Pv := Pv.mul cK (Pv.sub tE tS)
def btWp (tS tE : Pv) : Pv := ⟨(Pv.mul cK tS).lo, (Pv.mul cK tE).hi⟩
def btWmax (tS tE : Pv) : ℕ := max (btWp tS tE).hi cEdge.hi
def btM (acc : Acc) (tS tE : Pv) : Pv :=
  let M0 := Pv.sub acc.dPpos acc.dPneg
  ⟨max M0.lo (Pv.mul (btT tS tE) ⟨acc.Alo, acc.Alo⟩).lo,
    min M0.hi (Pv.mul (btT tS tE) ⟨acc.Ahi, acc.Ahi⟩).hi⟩
def btD (acc : Acc) : Pv :=
  ⟨absSubLo acc.dSpos acc.dSneg, absSub acc.dSpos acc.dSneg⟩
def btG (acc : Acc) : Pv := ⟨acc.glo, acc.ghi⟩
def btA (acc : Acc) : Pv := ⟨acc.Alo, acc.Ahi⟩
def btB (acc : Acc) : Pv := ⟨acc.Blo, acc.Bhi⟩
def btLam2 : Pv := Pv.mul cLam cLam
def btPos1 (acc : Acc) (tS tE : Pv) : Pv :=
  Pv.add (Pv.add (Pv.mul (Pv.mul cLam (btWp tS tE)) (btG acc))
    (Pv.mul (Pv.mul cLam cEdge) (btA acc))) (Pv.mulNat (Pv.mul cLam (btB acc)) 2)
def btNeg1 (acc : Acc) (tS tE : Pv) : Pv :=
  Pv.add (Pv.add (Pv.mul (Pv.mul cLam cEdge) (btG acc)) (btA acc))
    (Pv.mul (Pv.mul cLam (btWp tS tE)) (btA acc))
def btPos2 (acc : Acc) (tS tE : Pv) : Pv :=
  Pv.add (Pv.add (Pv.mul (Pv.mul btLam2 cEdge) (btG acc))
    (Pv.mulNat (Pv.mul cLam (btA acc)) 2)) (Pv.mul (Pv.mul btLam2 (btWp tS tE)) (btA acc))
def btNeg2 (acc : Acc) (tS tE : Pv) : Pv :=
  Pv.add (Pv.add (Pv.mul (Pv.mul btLam2 (btWp tS tE)) (btG acc))
    (Pv.mul (Pv.mul btLam2 cEdge) (btA acc))) (Pv.mulNat (Pv.mul btLam2 (btB acc)) 2)
def btP1 (acc : Acc) (tS tE : Pv) : Pv :=
  ⟨absSub (btPos1 acc tS tE) (btNeg1 acc tS tE), absSub (btPos1 acc tS tE) (btNeg1 acc tS tE)⟩
def btP2 (acc : Acc) (tS tE : Pv) : Pv :=
  Pv.add (Pv.mul (Pv.mul cLam ⟨btWmax tS tE, btWmax tS tE⟩) ⟨acc.g1hi, acc.g1hi⟩)
    ⟨absSub (btPos2 acc tS tE) (btNeg2 acc tS tE), absSub (btPos2 acc tS tE) (btNeg2 acc tS tE)⟩
def btA1 (acc : Acc) : Pv :=
  Pv.mul cLam ⟨absSub (btG acc) (btA acc), absSub (btG acc) (btA acc)⟩
def btAlo (acc : Acc) : Pv := ⟨acc.Alo, acc.Alo⟩
def btR (acc : Acc) (tS tE : Pv) : Pv :=
  Pv.mulNat (Pv.add (Pv.div (btP2 acc tS tE) (btAlo acc))
    (Pv.divSq (Pv.mul (btP1 acc tS tE) (btA1 acc)) acc.Alo)) 2
def btRho (acc : Acc) (tS tE : Pv) : Pv := Pv.mul (btR acc tS tE) (btT tS tE)
def btLow (acc : Acc) (tS tE : Pv) : Pv :=
  Pv.div (Pv.mulNat (Pv.mul (btD acc) (btD acc)) 4) (btM acc tS tE)
def btUp (acc : Acc) (tS tE : Pv) : Pv :=
  Pv.add (btLow acc tS tE) (Pv.mul (btM acc tS tE)
    (Pv.mul (btRho acc tS tE) (btRho acc tS tE)))

/- Lower and upper contributions of a bin, and a validity flag. -/
def binTerms (acc : Acc) (tS tE : Pv) : ℕ × ℕ × Bool :=
  ((btLow acc tS tE).lo, (btUp acc tS tE).hi,
    acc.ok && decide (0 < (btM acc tS tE).lo) && decide (0 < acc.Alo))

/- State while running panels: remaining nodes, current node `la` with its values `na`,
the enclosures `A`, `B` there, and the bin accumulator. -/
structure PS where
  ls : List ℤ
  la : ℤ
  na : NV
  A : Pv
  B : Pv
  acc : Acc

/- One panel step. -/
def stepP (ps : PS) : PS :=
  match ps.ls with
  | [] => { ps with acc := { ps.acc with ok := false } }
  | lb :: ls =>
    let nb := mkNode lb
    let nc := mkNode ((ps.la + lb) / 2)
    let po := panelStep ps.na nb nc ps.A ps.B
    let ok := decide (lb < ps.la) && decide ((ps.la + lb) % 2 = 0) && po.ok
    ⟨ls, lb, nb, po.A, po.B, stepAcc ps.acc po ok⟩

/- Run `n` panels. -/
def runPanels : ℕ → PS → PS
  | 0, ps => ps
  | n + 1, ps => runPanels n (stepP ps)

/- Checkpoint state between chunks. -/
structure St where
  la : ℤ
  A : Pv
  B : Pv
  lo : ℕ
  up : ℕ
  ok : Bool
  deriving DecidableEq

/- Loop over bins, threading the current node values. -/
def runBinsGo : List ℕ → PS → ℕ → ℕ → Bool → PS × ℕ × ℕ × Bool
  | [], ps, lo, up, ok => (ps, lo, up, ok)
  | n :: bs, ps, lo, up, ok =>
    let r := runPanels n ps
    let tt := binTerms r.acc ps.na.t r.na.t
    runBinsGo bs { r with acc := Acc.zero } (lo + tt.1) (up + tt.2.1)
      (ok && tt.2.2 && decide (0 < n))

/- One chunk of bins. -/
def runChunk (ls : List ℤ) (bs : List ℕ) (st : St) : St :=
  let r := runBinsGo bs ⟨ls, st.la, mkNode st.la, st.A, st.B, Acc.zero⟩ st.lo st.up st.ok
  ⟨r.1.la, r.1.A, r.1.B, r.2.1, r.2.2.1, r.2.2.2 && r.1.ls.isEmpty⟩

/- Burn-in: `n` panels without bins. -/
def runBurn (ls : List ℤ) (n : ℕ) (st : St) : St :=
  let r := runPanels n ⟨ls, st.la, mkNode st.la, st.A, st.B, Acc.zero⟩
  ⟨r.la, r.A, r.B, st.lo, st.up, st.ok && r.acc.ok && r.ls.isEmpty⟩

/- The initial state at node `l0`: `A ∈ [0, g(W₀)]`, `B ∈ [0, g(W₀)/λ]`. -/
def initSt (l0 : ℤ) : St :=
  let n0 := mkNode l0
  let g0 := Pv.div (Pv.mul n0.y n0.eny) (Pv.mul cSg n0.t)
  ⟨l0, ⟨0, g0.hi⟩, ⟨0, (Pv.div g0 cLam).hi⟩, 0, 0,
    decide (0 < (Pv.mul cSg n0.t).lo) && decide (cXi1.hi ≤ n0.y.lo)⟩

/- Decode `cnt` digits in base `2^w` from a natural number. -/
def decodeNat (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | cnt + 1, n => n % 2 ^ w :: decodeNat w cnt (n / 2 ^ w)

def decodeInts (n cnt : ℕ) : List ℤ :=
  (decodeNat 32 cnt n).map fun x => (x : ℤ) - 2 ^ 31

def decodeBins (n cnt : ℕ) : List ℕ := decodeNat 16 cnt n


/- A checkpoint state from its seven words. -/
def stOfWords (w : List ℕ) : St :=
  ⟨(w.getD 0 0 : ℤ) - 2 ^ 31, ⟨w.getD 1 0, w.getD 2 0⟩, ⟨w.getD 3 0, w.getD 4 0⟩, w.getD 5 0,
    w.getD 6 0, true⟩

/- Verify all chunks: from checkpoint state `st`, with remaining states `sts` (seven words each).
Returns the final state. -/
def verifyChunks : List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → St → Option St
  | l :: ls, lc :: lcs, b :: bs, bc :: bcs, sts, st =>
    let st' := stOfWords (sts.take 7)
    if runChunk (decodeInts l lc) (decodeBins b bc) st = st' then
      verifyChunks ls lcs bs bcs (sts.drop 7) st'
    else none
  | [], [], [], [], sts, st => if sts.isEmpty then some st else none
  | _, _, _, _, _, _ => none

/- The whole certificate run: burn-in from `l0`, then the chunks. -/
def runCert (l0 : ℤ) (burnL burnN : ℕ) (chL chLc chB chBc sts : List ℕ) : Option St :=
  let st1 := stOfWords (sts.take 7)
  if runBurn (decodeInts burnL burnN) burnN (initSt l0) = st1 then
    verifyChunks chL chLc chB chBc (sts.drop 7) st1
  else none

end Domains.Biology.ShapeConformationalRatio.Num
