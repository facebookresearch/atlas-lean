/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
public import CSLibExt.Complexity.NPComplete.AtomTransferPathway.Internal.Scans
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
public import MathlibExt.Computability.BinaryNatEncoding

/-!
Prepare the unary sizes and serialize the vertex lists and outer frames.
-/

@[expose] public section

namespace CSLibExt.Complexity.NPComplete.AtomTransferPathway.Internal

/- Move a framed encoding into the front of an output tape. -/

open Turing Function MetaMathlibExt.TM2Program
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

namespace FramedMove

variable {K Λ : Type} [DecidableEq K] {Γ : K → Type}

/- The source and scratch are consumed and all other tapes, except the target, are unchanged. -/
theorem run {M : Λ → TM2.Stmt Γ Λ Bool} {a t b : K}
    {start mid done : Λ} {da : Γ a → Option Bool} {dt : Γ t → Option Bool}
    {ga : Bool → Γ a} {gt : Bool → Γ t} {gb : Bool → Γ b}
    (h₁ : M start = emitFrame a t da gt start mid) (h₂ : M mid = moveB t b dt gb mid done)
    (hat : a ≠ t) (htb : t ≠ b) (hab : a ≠ b)
    (ha : ∀ x, da (ga x) = some x) (ht : ∀ x, dt (gt x) = some x)
    (bits : List Bool) (v : Bool) (S : ∀ k, List (Γ k))
    (hsrc : S a = bits.map ga) (hempty : S t = []) :
    ∃ f T, Run M (3*bits.length+3) ⟨some start,v,S⟩ ⟨some done,f,T⟩ ∧
      T a = [] ∧ T t = [] ∧ T b = (delimit bits).map gb ++ S b ∧
      ∀ k, k ≠ a → k ≠ t → k ≠ b → T k = S k := by
  obtain ⟨S₁, r₁, h₁a, h₁t, h₁f⟩ := emitFrame_run h₁ hat ga ha bits [] v S rfl
    (by simpa only [List.append_nil] using hsrc)
  have he : S₁ t = ((delimit bits).map gt).reverse := by rw [h₁t, hempty, List.append_nil]
  obtain ⟨f, T, r₂, h₂t, h₂b, h₂f⟩ := moveB_run h₂ htb (delimit bits).reverse
    ((delimit bits).map gt).reverse [] false S₁ (by simpa only [List.append_nil] using he)
    (by simp [IsBitBlock, ← List.map_reverse, ht]) rfl
  refine ⟨f,T,(r₁.trans r₂).of_eq ?_, (h₂f _ hat hab).trans h₁a,h₂t,?_,fun k hka hkt hkb =>
    (h₂f _ hkt hkb).trans (h₁f _ hka hkt)⟩
  · rw [List.length_reverse,length_delimit]; omega
  · rw [h₂b, ← List.map_reverse, List.reverse_reverse, h₁f _ hab.symm htb.symm]

end FramedMove

/- Prepare the unary sizes for the canonical dense-SAT graph encoding. -/

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding Cslib.Complexity.Karp
open Cslib.Complexity.SatVerifier (Sym)

namespace GroupedPrepare

inductive K | source | copyBuffer | len | vars | total | budget | c (k : DenseClauseCount.K)
  deriving DecidableEq
inductive Lab
  | len₁ | len₂ | bumpLen | bumpBudget | fan | c₁ | c₂ | c (l : DenseClauseCount.Lab)
  | addClauses | done
  deriving DecidableEq

@[reducible] def Γ : K → Type
  | .source | .copyBuffer | .c _ => Bool
  | .len | .vars | .total | .budget => Sym

abbrev U := EmitSS.U

def emb : SEmb DenseClauseCount.Γ Γ := ⟨K.c, fun _ _ h => K.c.inj h, fun _ => Equiv.refl _⟩
def dest : DenseClauseCount.Lab → Lab
  | .done => .addClauses
  | l => .c l

def prog : Lab → TM2.Stmt Γ Lab Bool
  | .len₁ => moveB .source .copyBuffer some id .len₁ .len₂
  | .len₂ => splitB .copyBuffer .source .len some id (fun _ => U) .len₂ .bumpLen
  | .bumpLen => incr .len U .bumpBudget
  | .bumpBudget => incr .budget U .fan
  | .fan => xfer .len [⟨.vars,U⟩,⟨.total,U⟩,⟨.budget,U⟩] .fan .c₁
  | .c₁ => moveB .source .copyBuffer some id .c₁ .c₂
  | .c₂ => splitB .copyBuffer .source (.c .input) some id id .c₂ (.c .first)
  | .c l => mapS emb dest (DenseClauseCount.prog l)
  | .addClauses => xfer (.c .clauses) [⟨.total,U⟩] .addClauses .done
  | .done => .halt

private theorem embeds : Embeds emb dest DenseClauseCount.prog prog := by
  intro l; cases l with | first | second _ => exact Or.inl rfl | done => exact Or.inr rfl

def st (w : List Bool) (l n q k : ℕ) (x : List Bool) (m : ℕ) : ∀ j : K, List (Γ j)
  | .source => w
  | .copyBuffer => []
  | .len => cnt U l
  | .vars => cnt U n
  | .total => cnt U q
  | .budget => cnt U k
  | .c j => DenseClauseCount.tapes x m j

private theorem getLen (w : List Bool) (v : Bool) :
    Run prog (2*w.length+2) ⟨some .len₁,v,st w 0 0 0 0 [] 0⟩
      ⟨some .bumpLen,false,st w w.length 0 0 0 [] 0⟩ := by
  let S := st w 0 0 0 0 [] 0
  obtain ⟨T,r,hs,hb,hl,hf⟩ := copyB_run (M := prog) (a := K.source) (b := K.len) (t := K.copyBuffer)
    (da := some) (dt := some) (ga := id) (gb := fun _ => U) (gt := id)
    (first := Lab.len₁) (second := Lab.len₂) (next := Lab.bumpLen)
    rfl rfl (by decide) (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)
    w [] v S (by simp [S, st]) rfl rfl
  have he : T = st w w.length 0 0 0 [] 0 := by
    funext k
    cases k with
    | source => exact hs
    | copyBuffer => exact hb
    | len => simpa [S,st,List.map_const] using hl
    | vars | total | budget => exact hf _ (by decide) (by decide) (by decide)
    | c k => exact hf _ K.noConfusion K.noConfusion K.noConfusion
  rwa [he] at r

private theorem prepFan (w : List Bool) (l : ℕ) :
    Run prog (l+1+1+2) ⟨some .bumpLen,false,st w l 0 0 0 [] 0⟩
      ⟨some .c₁,false,st w 0 (l+1) (l+1) (l+2) [] 0⟩ := by
  have r₁ := incr_run_cnt (M := prog) (self := Lab.bumpLen) (next := Lab.bumpBudget)
    (k := K.len) (u := U) rfl false (S := st w l 0 0 0 [] 0) (n := l) rfl
  have e₁ : update (st w l 0 0 0 [] 0) .len (cnt U (l+1)) = st w (l+1) 0 0 0 [] 0 := by
    funext k; cases k <;> rfl
  rw [e₁] at r₁
  have r₂ := incr_run_cnt (M := prog) (self := Lab.bumpBudget) (next := Lab.fan)
    (k := K.budget) (u := U) rfl false (S := st w (l+1) 0 0 0 [] 0) (n := 0) rfl
  have e₂ : update (st w (l+1) 0 0 0 [] 0) .budget (cnt U 1) = st w (l+1) 0 0 1 [] 0 := by
    funext k; cases k <;> rfl
  rw [e₂] at r₂
  let ps : List (Σ k, Γ k) := [⟨.vars,U⟩,⟨.total,U⟩,⟨.budget,U⟩]
  have r₃ := xfer_run (M := prog) (self := Lab.fan) (next := Lab.c₁) (k := K.len)
    (ps := ps) rfl (by simp [ps, List.NodupKeys]) (by decide) U (l+1) false
    (st w (l+1) 0 0 1 [] 0) rfl
  have e₃ : addU ps (l+1) (update (st w (l+1) 0 0 1 [] 0) .len []) =
      st w 0 (l+1) (l+1) (l+2) [] 0 := by
    funext k; cases k with
    | source | copyBuffer | len | vars | total =>
      simp [ps, addU, st, List.dlookup_cons_eq, List.dlookup_cons_ne]
    | budget =>
      simpa [ps, addU, st, List.dlookup_cons_eq, List.dlookup_cons_ne] using cnt_add U (l+1) 1
    | c k => cases k <;> rfl
  rw [e₃] at r₃
  exact ((r₁.trans r₂).trans r₃).of_eq (by omega)

private theorem copyToCount (w : List Bool) (n : ℕ) :
    Run prog (2*w.length+2) ⟨some .c₁,false,st w 0 n n (n+1) [] 0⟩
      ⟨some (.c .first),false,st w 0 n n (n+1) w 0⟩ := by
  let S := st w 0 n n (n+1) [] 0
  obtain ⟨T,r,hs,hb,hi,hf⟩ := copyB_run (M := prog) (a := K.source) (b := K.c .input)
    (t := K.copyBuffer)
    (da := some) (dt := some) (ga := id) (gb := id) (gt := id)
    (first := Lab.c₁) (second := Lab.c₂) (next := Lab.c .first)
    rfl rfl (by decide) (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)
    w [] false S (by simp [S, st]) rfl rfl
  have he : T = st w 0 n n (n+1) w 0 := by
    funext k
    cases k with
    | source => exact hs
    | copyBuffer => exact hb
    | len | vars | total | budget => exact hf _ (by decide) (by decide) (by decide)
    | c k => cases k with
      | input => simpa [S,st,DenseClauseCount.tapes] using hi
      | clauses => exact hf _ (by decide) (by decide) (by decide)
  rwa [he] at r

private theorem count (w : List Bool) (n : ℕ) :
    RunLe prog (w.length+1) ⟨some (.c .first),false,st w 0 n n (n+1) w 0⟩
      ⟨some .addClauses,false,st w 0 n n (n+1) [] (DenseSAT.decodeCNF w).length⟩ := by
  have r := (DenseClauseCount.run w [] false 0).le le_rfl
  simp only [Nat.zero_add] at r
  let S := st w 0 n n (n+1) w 0
  have hs : Agree emb (DenseClauseCount.tapes w 0) S := by intro k; exact (List.map_id _).symm
  obtain ⟨T,hr,ha,hf⟩ := runLe_embed (φ := dest) embeds r hs
  have he : T = st w 0 n n (n+1) [] (DenseSAT.decodeCNF w).length := by
    funext k
    cases k with
    | c k => exact (ha k).trans (List.map_id _)
    | source | copyBuffer | len | vars | total | budget =>
      exact hf _ (by intro a; exact K.noConfusion)
  rwa [he] at hr

private theorem addClauseCount (w : List Bool) (n m : ℕ) :
    Run prog (m+1) ⟨some .addClauses,false,st w 0 n n (n+1) [] m⟩
      ⟨some .done,false,st w 0 n (n+m) (n+1) [] 0⟩ := by
  have r := xfer_run (M := prog) (self := Lab.addClauses) (next := Lab.done)
    (k := K.c .clauses) (ps := [⟨K.total,U⟩]) rfl (single_nodupKeys U) (by decide)
    true m false (st w 0 n n (n+1) [] m) rfl
  have he : addU [⟨K.total,U⟩] m (update (st w 0 n n (n+1) [] m) (.c .clauses) []) =
      st w 0 n (n+m) (n+1) [] 0 := by
    funext k
    cases k with
    | total =>
      rw [addU_single_self]
      change cnt U m ++ cnt U n = cnt U (n+m)
      rw [cnt_add, Nat.add_comm]
    | c k => cases k <;> rfl
    | source | copyBuffer | len | vars | budget => rfl
  rwa [he] at r

theorem clauses_le (w : List Bool) (c : DenseSAT.Clause) :
    (DenseSAT.decodeAux w c).length ≤ w.length := by
  induction w, c using DenseSAT.decodeAux.induct with
  | case1 w c ih => simp [DenseSAT.decodeAux]; omega
  | case2 w c ih => simp [DenseSAT.decodeAux]; omega
  | case3 s w c ih => simp [DenseSAT.decodeAux]; omega
  | case4 w c h1 h2 h3 =>
    rcases w with _ | ⟨a, _ | ⟨b,w⟩⟩
    · simp [DenseSAT.decodeAux]
    · cases a <;> simp [DenseSAT.decodeAux]
    · cases a <;> cases b <;> simp_all

/- Obtain `n`, `n + m` and `n + 1`, with the formula bits preserved. -/
theorem run (w : List Bool) (v : Bool) :
    RunLe prog (30*(w.length+1)) ⟨some .len₁,v,st w 0 0 0 0 [] 0⟩
       ⟨some .done,false,st w 0 (w.length+1) (w.length+1+(DenseSAT.decodeCNF w).length)
         (w.length+2) [] 0⟩ := by
  let n := w.length+1
  let m := (DenseSAT.decodeCNF w).length
  have h := (((getLen w v).trans (prepFan w w.length)).trans (copyToCount w n)).le le_rfl
  have hr := (h.trans (count w n)).trans ((addClauseCount w n m).le le_rfl)
  have hm : m ≤ w.length := clauses_le w []
  exact hr.mono (by omega)

end GroupedPrepare

/- Emit the encoded list of the even or odd labels below a given vertex bound. -/

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.Karp
open Cslib.Complexity.SatVerifier (Sym)

namespace GroupedVertexList

inductive K | idx | buf | enc (k : EmitSS.K) deriving DecidableEq
inductive Lab | head | first | second | plus | enc (l : UnaryNat.Lab) | done deriving DecidableEq

@[reducible] def Γ : K → Type
  | .idx | .buf => Sym
  | .enc k => EmitSS.Γ k

abbrev U := EmitSS.U
abbrev A := K.enc .A

def emb : SEmb EmitSS.Γ Γ := ⟨K.enc, fun _ _ h => K.enc.inj h, fun _ => Equiv.refl _⟩
def lab : UnaryNat.Lab → Lab
  | .done => .head
  | l => .enc l

def prog (odd : Bool) : Lab → TM2.Stmt Γ Lab Bool
  | .head => decr .idx .done .first
  | .first => xfer .idx [⟨.buf,U⟩,⟨A,U⟩] .first .second
  | .second => xfer .buf [⟨.idx,U⟩,⟨A,U⟩] .second .plus
  | .plus => if odd then incr A U (.enc (.emit .hv)) else .goto fun _ => .enc (.emit .hv)
  | .enc l => mapS emb lab (UnaryNat.prog true l)
  | .done => .halt

private theorem embed (odd : Bool) : Embeds emb lab (UnaryNat.prog true) (prog odd) := by
  intro l
  cases l with
  | emit | clean | read | back => exact Or.inl rfl
  | done => exact Or.inr rfl

def st (i tmp n : ℕ) (out : List Bool) : ∀ k : K, List (Γ k)
  | .idx => cnt U i
  | .buf => cnt U tmp
  | .enc .A => cnt U n
  | .enc .O => out
  | .enc _ => []

private theorem double (odd v : Bool) (i : ℕ) (o : List Bool) :
    Run (prog odd) (i+1+(i+1)) ⟨some .first,v,st i 0 0 o⟩ ⟨some .plus,false,st i 0 (i+i) o⟩ := by
  let ps : List (Σ k, Γ k) := [⟨.buf,U⟩,⟨A,U⟩]
  let qs : List (Σ k, Γ k) := [⟨.idx,U⟩,⟨A,U⟩]
  have h₁ := xfer_run (M := prog odd) (k := K.idx) (self := Lab.first) (next := Lab.second)
    (ps := ps) rfl (by simp [ps,List.NodupKeys]) (by decide) U i v (st i 0 0 o) rfl
  have e₁ : addU ps i (update (st i 0 0 o) .idx []) = st 0 i i o := by
    funext k
    cases k with
    | idx | buf => simp [ps, addU, st, List.dlookup_cons_eq, List.dlookup_cons_ne]
    | enc k => cases k <;> simp [ps, addU, st, List.dlookup_cons_eq, List.dlookup_cons_ne]
  rw [e₁] at h₁
  have h₂ := xfer_run (M := prog odd) (k := K.buf) (self := Lab.second) (next := Lab.plus)
    (ps := qs) rfl (by simp [qs,List.NodupKeys]) (by decide) U i false (st 0 i i o) rfl
  have e₂ : addU qs i (update (st 0 i i o) .buf []) = st i 0 (i+i) o := by
    funext k
    cases k with
    | idx | buf => simp [qs, addU, st, List.dlookup_cons_eq, List.dlookup_cons_ne]
    | enc k => cases k <;> simp [qs, addU, st, List.dlookup_cons_eq, List.dlookup_cons_ne]
  rw [e₂] at h₂
  exact h₁.trans h₂

def value (odd : Bool) (i : ℕ) : ℕ := 2*i + if odd then 1 else 0

private theorem bump (odd : Bool) (i : ℕ) (o : List Bool) :
    Run (prog odd) 1 ⟨some .plus,false,st i 0 (i+i) o⟩
      ⟨some (.enc (.emit .hv)),false,st i 0 (value odd i) o⟩ := by
  cases odd with
  | false => simpa only [value, two_mul, Bool.false_eq_true, ite_false, Nat.add_zero] using
      (Run.single (M := prog false) (l := Lab.plus) (v := false) (S := st i 0 (i+i) o)
        (d := ⟨some (.enc (.emit .hv)),false,st i 0 (i+i) o⟩) rfl)
  | true =>
    have h := incr_run_cnt (M := prog true) (self := Lab.plus) (next := Lab.enc (.emit .hv))
      (k := A) (u := U) rfl false (S := st i 0 (i+i) o) (n := i+i) rfl
    have hst : update (st i 0 (i+i) o) A (cnt U (i+i+1)) = st i 0 (value true i) o := by
      rw [value, two_mul]
      funext k
      cases k with
      | idx | buf => rfl
      | enc k => cases k <;> rfl
    rw [hst] at h
    exact h

private theorem emit (odd : Bool) (i : ℕ) (o : List Bool) :
    ∃ v, RunLe (prog odd) (708*(value odd i)+304)
      ⟨some (.enc (.emit .hv)),false,st i 0 (value odd i) o⟩
      ⟨some .head,v,st i 0 0 (delimit (bitEncode (value odd i)) ++ o)⟩ := by
  let X := st i 0 (value odd i) o
  let S := fun k => X (.enc k)
  obtain ⟨Y,hY,ho,ha,hh,ht,hf⟩ := UnaryNat.run_framed (value odd i) o false S rfl rfl rfl rfl
  have agree : Agree emb S X := by intro k; exact (List.map_id _).symm
  obtain ⟨T,h,ag,fr⟩ := runLe_embed (φ := lab) (embed odd) hY agree
  have he (k : EmitSS.K) : T (.enc k) = Y k := (ag k).trans (List.map_id _)
  have hT : T = st i 0 0 (delimit (bitEncode (value odd i)) ++ o) := by
    funext k
    cases k with
    | idx | buf => exact fr _ (by intro k; exact K.noConfusion)
    | enc k =>
      rw [he]
      cases k <;> first | exact ha | exact hh | exact ht | exact ho |
        exact hf _ (by decide) (by decide) (by decide) (by decide)
  rw [hT] at h
  exact ⟨false,h⟩

def vertexPayload (odd : Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => vertexPayload odd n ++ delimit (bitEncode (value odd n))

/- Emit all vertex-label entries in order, without changing any previous suffix. -/
theorem run (odd v : Bool) (i cap : ℕ) (out : List Bool) (hcap : i ≤ cap) :
    RunLe (prog odd) (i * (1500*cap+1100) + 1) ⟨some .head,v,st i 0 0 out⟩
      ⟨some .done,false,st 0 0 0 (vertexPayload odd i ++ out)⟩ := by
  induction i generalizing v out with
  | zero =>
    have h : Run (prog odd) 1 ⟨some .head,v,st 0 0 0 out⟩ ⟨some .done,false,st 0 0 0 out⟩ := by
      apply Run.single
      change (⟨some Lab.done,false,update (st 0 0 0 out) .idx []⟩ : TM2.Cfg Γ Lab Bool) = _
      rw [← show st 0 0 0 out K.idx = [] from rfl, update_eq_self]
    simpa only [Nat.zero_mul, Nat.zero_add, vertexPayload, List.nil_append]
      using h.le (show 1 ≤ 1 by omega)
  | succ i ih =>
    have h₁ : Run (prog odd) 1 ⟨some .head,v,st (i+1) 0 0 out⟩ ⟨some .first,true,st i 0 0 out⟩ := by
      apply Run.single
      change (⟨some Lab.first, true, update (st (i+1) 0 0 out) .idx (cnt U i)⟩ :
        TM2.Cfg Γ Lab Bool) = _
      have hs : update (st (i+1) 0 0 out) .idx (cnt U i) = st i 0 0 out := by
        funext k; cases k with
        | idx | buf => rfl
        | enc a => cases a <;> rfl
      rw [hs]
    have hpre := (h₁.trans (double odd true i out)).trans (bump odd i out)
    obtain ⟨b,h₂⟩ := emit odd i out
    have h₃ := ih b (delimit (bitEncode (value odd i)) ++ out) (by omega)
    have h := ((hpre.le le_rfl).trans h₂).trans h₃
    rw [vertexPayload, List.append_assoc]
    have hv : value odd i ≤ 2*i+1 := by cases odd <;> simp [value]
    have hb : (1 + (i+1+(i+1)) + 1) + (708*(value odd i)+304) + (i*(1500*cap+1100)+1) ≤
        (i+1)*(1500*cap+1100)+1 := by rw [Nat.add_mul,Nat.one_mul]; omega
    exact h.mono hb

/- The emitted vertex list is at most quadratic in the unary bound. -/
theorem vertexPayload_length (odd : Bool) (i cap : ℕ) (hi : i ≤ cap) :
    (vertexPayload odd i).length ≤ i*(4*cap+3) := by
  induction i with
  | zero => simp [vertexPayload]
  | succ i ih =>
    have hv : value odd i ≤ 2*cap+1 := by cases odd <;> simp [value] <;> omega
    have he := (EmitSS.encodeNat_length_le (value odd i)).trans hv
    change (bitEncode (value odd i)).length ≤ 2*cap+1 at he
    rw [vertexPayload,List.length_append,length_delimit,Nat.add_mul,Nat.one_mul]
    have h := ih (by omega)
    omega

end GroupedVertexList

end CSLibExt.Complexity.NPComplete.AtomTransferPathway.Internal
