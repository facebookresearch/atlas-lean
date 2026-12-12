/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AtomTransferPathway.Internal.Output
public import CSLibExt.Complexity.NPComplete.AtomTransferPathway.Internal.Groups
public import CSLibExt.Computability.Complexity.Host
public import Mathlib.Tactic.DeriveFintype

/-!
The finite stack-machine reduction from dense SAT to complete grouped reachability.
-/

@[expose] public section

namespace CSLibExt.Complexity.NPComplete.AtomTransferPathway.Internal

/- Assemble the prepared Boolean reduction and emit canonical nested frames. -/

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding Cslib.Complexity.Karp
open Cslib.Complexity.SatVerifier (Sym)

namespace GroupedMachine

inductive K
  | prep (k : GroupedPrepare.K) | family (k : GroupedFamily.K)
  | verts (k : GroupedVertexList.K) | nat (k : EmitSS.K)
  | counterBuf | frameBuf | graph | output
  deriving DecidableEq

inductive Phase | seeds | groups | graph deriving DecidableEq

inductive Lab
  | prep (l : GroupedPrepare.Lab)
  | cpQ (b : Bool) | restoreQ (b : Bool) | verts (b : Bool) (l : GroupedVertexList.Lab)
  | family (l : GroupedFamily.Lab)
  | frame (phase : Phase) | move (phase : Phase)
  | double₁ | double₂ | num (framed : Bool) (l : UnaryNat.Lab) | done
  deriving DecidableEq

@[reducible] def Γ : K → Type
  | .prep k => GroupedPrepare.Γ k
  | .family k => GroupedFamily.Γ k
  | .verts k => GroupedVertexList.Γ k
  | .nat k => EmitSS.Γ k
  | .counterBuf => Sym
  | .frameBuf | .graph | .output => Bool

abbrev U := EmitSS.U
abbrev qK := K.prep .total
abbrev vK := K.verts .idx
abbrev seedsK := K.verts (.enc .O)
abbrev groupsK := K.family (.g .groups)

def prepEmb : SEmb GroupedPrepare.Γ Γ :=
  ⟨K.prep, fun _ _ h => K.prep.inj h, fun _ => Equiv.refl _⟩

def familySlot : GroupedFamily.K → K
  | .source => .prep .source
  | .idx => .prep .vars
  | .total => .prep .total
  | k => .family k

def familyEmb : SEmb GroupedFamily.Γ Γ where
  e := familySlot
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  ι k := by cases k <;> exact Equiv.refl _

def vertSlot (b : Bool) : GroupedVertexList.K → K
  | .enc .O => if b then .graph else seedsK
  | k => .verts k

def vertsEmb (b : Bool) : SEmb GroupedVertexList.Γ Γ where
  e := vertSlot b
  inj := by
    let ret : K → GroupedVertexList.K
      | .graph => .enc .O
      | .verts k => k
      | _ => .idx
    have h : Function.LeftInverse ret (vertSlot b) := by
      intro k
      cases b <;> cases k <;> first | rfl | (rename_i a; cases a <;> rfl)
    exact h.injective
  ι k := by cases b <;> cases k <;> first | exact Equiv.refl _ |
    (rename_i a; cases a <;> exact Equiv.refl _)

def natSlot (framed : Bool) : EmitSS.K → K
  | .A => if framed then .nat .A else .prep .budget
  | .O => if framed then .graph else .output
  | k => .nat k

def natEmb (framed : Bool) : SEmb EmitSS.Γ Γ where
  e := natSlot framed
  inj a b h := by cases framed <;> cases a <;> cases b <;> cases h <;> rfl
  ι k := by cases framed <;> cases k <;> exact Equiv.refl _

def prepDest : GroupedPrepare.Lab → Lab
  | .done => .cpQ true
  | l => .prep l

def vertsDest (b : Bool) : GroupedVertexList.Lab → Lab
  | .done => if b then .cpQ false else .frame .seeds
  | l => .verts b l

def familyDest : GroupedFamily.Lab → Lab
  | .done => .frame .groups
  | l => .family l

def natDest (framed : Bool) : UnaryNat.Lab → Lab
  | .done => if framed then .num false (.emit .hv) else .frame .graph
  | l => .num framed l

def fromFrame : Phase → K
  | .seeds => seedsK
  | .groups => groupsK
  | .graph => .graph

def toFrame : Phase → K
  | .seeds | .groups => .graph
  | .graph => .output

def afterFrame : Phase → Lab
  | .seeds => .family .head
  | .groups => .double₁
  | .graph => .done

abbrev readFrame (p : Phase) : Γ (fromFrame p) → Option Bool := by cases p <;> exact some
abbrev putFrame (p : Phase) : Bool → Γ (toFrame p) := by cases p <;> exact id

def prog : Lab → TM2.Stmt Γ Lab Bool
  | .prep l => mapS prepEmb prepDest (GroupedPrepare.prog l)
  | .cpQ b => xfer qK [⟨.counterBuf,U⟩] (.cpQ b) (.restoreQ b)
  | .restoreQ b => xfer .counterBuf [⟨qK,U⟩,⟨vK,U⟩] (.restoreQ b) (.verts b .head)
  | .verts b l => mapS (vertsEmb b) (vertsDest b) (GroupedVertexList.prog b l)
  | .family l => mapS familyEmb familyDest (GroupedFamily.prog l)
  | .frame phase => emitFrame (fromFrame phase) .frameBuf (readFrame phase) id
      (.frame phase) (.move phase)
  | .move phase => moveB .frameBuf (toFrame phase) some (putFrame phase)
      (.move phase) (afterFrame phase)
  | .double₁ => xfer qK [⟨.counterBuf,U⟩,⟨.nat .A,U⟩] .double₁ .double₂
  | .double₂ => xfer .counterBuf [⟨.nat .A,U⟩] .double₂ (.num true (.emit .hv))
  | .num framed l => mapS (natEmb framed) (natDest framed) (UnaryNat.prog framed l)
  | .done => .halt

private theorem prep_embeds : Embeds prepEmb prepDest GroupedPrepare.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl
private theorem family_embeds : Embeds familyEmb familyDest GroupedFamily.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl
private theorem verts_embeds (b : Bool) :
    Embeds (vertsEmb b) (vertsDest b) (GroupedVertexList.prog b) prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl
private theorem nat_embeds (b : Bool) : Embeds (natEmb b) (natDest b) (UnaryNat.prog b) prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

structure State where
  w : List Bool
  n : ℕ
  q : ℕ
  budget : ℕ
  groups : List Bool := []
  vcount : ℕ := 0
  even : List Bool := []
  natcount : ℕ := 0
  graph : List Bool := []
  out : List Bool := []

def st (s : State) : ∀ k : K, List (Γ k)
  | .prep k => GroupedPrepare.st s.w 0 s.n s.q s.budget [] 0 k
  | .family k => GroupedFamily.wrap [] 0 0 (GroupedEmitGroup.st [] 0 0 [] 0 [] 0 [] s.groups) k
  | .verts k => GroupedVertexList.st s.vcount 0 0 s.even k
  | .nat .A => cnt U s.natcount
  | .nat _ => []
  | .graph => s.graph
  | .output => s.out
  | .counterBuf | .frameBuf => []

private theorem prepRun (w : List Bool) :
    RunLe prog (30*(w.length+1))
      ⟨some (.prep .len₁),false,st ⟨w,0,0,0,[],0,[],0,[],[]⟩⟩
      ⟨some (.cpQ true),false,st {
        w := w, n := w.length+1, q := w.length+1+(DenseSAT.decodeCNF w).length,
        budget := w.length+2}⟩ := by
  let S : State := {w := w,n := 0,q := 0,budget := 0}
  let T : State := {
    w := w, n := w.length + 1, q := w.length + 1 + (DenseSAT.decodeCNF w).length,
    budget := w.length + 2}
  have hA : Agree prepEmb (GroupedPrepare.st w 0 0 0 0 [] 0) (st S) := by
    intro k; exact (List.map_id _).symm
  obtain ⟨Y, hY, ha, hf⟩ := runLe_embed (φ := prepDest) prep_embeds (GroupedPrepare.run w false) hA
  have eq : Y = st T := by
    funext k
    cases k with
    | prep k => exact (ha k).trans (List.map_id _)
    | family k =>
      rw [hf _ (by intro j; exact K.noConfusion)]
      cases k with
      | g k => rfl
      | copyBuffer | scratch | source => rfl
      | idx | total =>
        -- These are unused duplicate locations: the embedded family uses the preparation counters.
        rfl
    | nat k =>
      rw [hf (K.nat k) (by intro j; exact K.noConfusion)]
      cases k <;> rfl
    | verts _ | counterBuf | frameBuf | graph | output =>
      exact hf _ (by intro j; exact K.noConfusion)
  rw [eq] at hY
  exact hY

private theorem copyQRun (b v : Bool) (s : State) (hzero : s.vcount = 0) :
    Run prog (s.q+1+(s.q+1)) ⟨some (.cpQ b),v,st s⟩
      ⟨some (.verts b .head),false,st {s with vcount := s.q}⟩ := by
  have h := UnaryCopy.run (M := prog) (a := qK) (t := K.counterBuf) (u := U) (ut := U)
    (ps := [⟨vK,U⟩]) (first := Lab.cpQ b) (mid := Lab.restoreQ b) (next := Lab.verts b .head)
    (by decide) (by decide) (by decide) (single_nodupKeys U) rfl rfl s.q v (st s) rfl rfl
  have he : addU [⟨vK,U⟩] s.q (st s) = st {s with vcount := s.q} := by
    funext k
    by_cases hk : k = vK
    · subst k
      rw [addU_single_self]
      change cnt U s.q ++ cnt U s.vcount = cnt U s.q
      simp [hzero]
    rw [addU_single_ne _ _ _ hk]
    cases k with
    | verts k => cases k with
      | idx => exact (hk rfl).elim
      | buf => rfl
      | enc j => cases j <;> rfl
    | nat j => cases j <;> rfl
    | prep _ | family _ | counterBuf | frameBuf | graph | output => rfl
  rwa [he] at h

def vertexData (b : Bool) (s : State) := if b then s.graph else s.even
def vertexState (b : Bool) (s : State) : State :=
  if b then {s with vcount := 0, graph := GroupedVertexList.vertexPayload true s.vcount ++ s.graph}
  else {s with vcount := 0, even := GroupedVertexList.vertexPayload false s.vcount ++ s.even}

private theorem vertsRun (b v : Bool) (s : State) (cap : ℕ) (hc : s.vcount ≤ cap) :
    RunLe prog (s.vcount*(1500*cap+1100)+1) ⟨some (.verts b .head),v,st s⟩
      ⟨some (vertsDest b .done),false,st (vertexState b s)⟩ := by
  have h := GroupedVertexList.run b v s.vcount cap (vertexData b s) hc
  have hA : Agree (vertsEmb b) (GroupedVertexList.st s.vcount 0 0 (vertexData b s)) (st s) := by
    intro k; cases b <;> cases k <;> first | exact (List.map_id _).symm |
      (rename_i j; cases j <;> exact (List.map_id _).symm)
  obtain ⟨Y,hY,ha,hf⟩ := runLe_embed (φ := vertsDest b) (verts_embeds b) h hA
  have he : Y = st (vertexState b s) := by
    funext k
    cases k with
    | verts k =>
      cases k with
      | idx => cases b <;> exact (ha .idx).trans (List.map_id _)
      | buf => cases b <;> exact (ha .buf).trans (List.map_id _)
      | enc j =>
        cases b with
        | false => cases j <;> first | exact (ha (.enc .A)).trans (List.map_id _) |
            exact (ha (.enc .C)).trans (List.map_id _) |
            exact (ha (.enc .H)).trans (List.map_id _) |
            exact (ha (.enc .T)).trans (List.map_id _) |
            exact (ha (.enc .X)).trans (List.map_id _) |
            exact (ha (.enc .O)).trans (List.map_id _) |
            exact (ha (.enc .N)).trans (List.map_id _) |
            exact (ha (.enc .M)).trans (List.map_id _) |
            exact (ha (.enc .S1)).trans (List.map_id _) |
            exact (ha (.enc .S2)).trans (List.map_id _) |
            exact (ha (.enc .Y)).trans (List.map_id _) |
            exact (ha (.enc .Z)).trans (List.map_id _) |
            exact (ha (.enc .L)).trans (List.map_id _) |
            exact (ha (.enc .R)).trans (List.map_id _) |
            exact (ha (.enc .Rt)).trans (List.map_id _)
        | true =>
          cases j with
          | O => exact hf _ (by intro a; cases a <;> first | decide |
              (rename_i z; cases z <;> decide))
          | _ => first | exact (ha (.enc .A)).trans (List.map_id _) |
              exact (ha (.enc .C)).trans (List.map_id _) |
              exact (ha (.enc .H)).trans (List.map_id _) |
              exact (ha (.enc .T)).trans (List.map_id _) |
              exact (ha (.enc .X)).trans (List.map_id _) |
              exact (ha (.enc .N)).trans (List.map_id _) |
              exact (ha (.enc .M)).trans (List.map_id _) |
              exact (ha (.enc .S1)).trans (List.map_id _) |
              exact (ha (.enc .S2)).trans (List.map_id _) |
              exact (ha (.enc .Y)).trans (List.map_id _) |
              exact (ha (.enc .Z)).trans (List.map_id _) |
              exact (ha (.enc .L)).trans (List.map_id _) |
              exact (ha (.enc .R)).trans (List.map_id _) |
              exact (ha (.enc .Rt)).trans (List.map_id _)
    | graph =>
      cases b with
      | false => exact hf K.graph (by intro a; cases a <;> first | exact K.noConfusion |
          (rename_i z; cases z <;> exact K.noConfusion))
      | true => exact (ha (.enc .O)).trans (List.map_id _)
    | nat j =>
      rw [hf (K.nat j) (by intro a; cases b <;> cases a <;> first | exact K.noConfusion |
        (rename_i z; cases z <;> exact K.noConfusion))]
      cases b <;> cases j <;> rfl
    | prep _ | family _ | counterBuf | frameBuf | output =>
      rw [hf _ (by intro a; cases b <;> cases a <;> first | exact K.noConfusion |
        (rename_i z; cases z <;> exact K.noConfusion))]
      cases b <;> rfl
  rwa [he] at hY

def rawFrame (p : Phase) (s : State) := match p with
  | .seeds => s.even
  | .groups => s.groups
  | .graph => s.graph

def frameState (p : Phase) (s : State) : State := match p with
  | .seeds => {s with even := [], graph := delimit s.even ++ s.graph}
  | .groups => {s with groups := [], graph := delimit s.groups ++ s.graph}
  | .graph => {s with graph := [], out := delimit s.graph ++ s.out}

private theorem frameRun (p : Phase) (v : Bool) (s : State) :
    ∃ f, Run prog (3*(rawFrame p s).length+3) ⟨some (.frame p),v,st s⟩
      ⟨some (afterFrame p),f,st (frameState p s)⟩ := by
  let ga : Bool → Γ (fromFrame p) := by cases p <;> exact id
  have hsrc : st s (fromFrame p) = (rawFrame p s).map ga := by
    cases p <;> exact (List.map_id _).symm
  obtain ⟨f,Y,hr,ha,ht,hb,hf⟩ := FramedMove.run (M := prog) (a := fromFrame p) (t := K.frameBuf)
    (b := toFrame p) (start := Lab.frame p) (mid := Lab.move p) (done := afterFrame p)
    (da := readFrame p) (dt := some) (ga := ga) (gt := id) (gb := putFrame p)
    (by cases p <;> rfl) rfl (by cases p <;> decide) (by cases p <;> decide) (by cases p <;> decide)
    (by cases p <;> intro b <;> rfl) (fun _ => rfl) (rawFrame p s) v (st s) hsrc rfl
  have e : Y = st (frameState p s) := by
    funext k
    by_cases h₁ : k = fromFrame p
    · subst k; cases p <;> exact ha
    by_cases h₂ : k = K.frameBuf
    · subst k; cases p <;> exact ht
    by_cases h₃ : k = toFrame p
    · subst k
      cases p with
      | seeds =>
        change Y .graph = List.map id (delimit s.even) ++ s.graph at hb
        change Y .graph = delimit s.even ++ s.graph
        simpa only [List.map_id] using hb
      | groups =>
        change Y .graph = List.map id (delimit s.groups) ++ s.graph at hb
        change Y .graph = delimit s.groups ++ s.graph
        simpa only [List.map_id] using hb
      | graph =>
        change Y .output = List.map id (delimit s.graph) ++ s.out at hb
        change Y .output = delimit s.graph ++ s.out
        simpa only [List.map_id] using hb
    rw [hf _ h₁ h₂ h₃]
    cases p <;> cases k <;> try rfl
    all_goals try (solve | simp [fromFrame] at h₁ | simp [toFrame] at h₃)
    all_goals rename_i z; cases z
    all_goals try rfl
    all_goals first
      | (solve | simp [fromFrame] at h₁ | simp [toFrame] at h₃)
      | (rename_i z; cases z <;> (first | rfl | simp [fromFrame] at h₁))
  rw [e] at hr
  exact ⟨f,hr⟩

private theorem familyRun (v : Bool) (s : State) (base cap : ℕ)
    (eqQ : s.q = base + (DenseSAT.decodeCNF s.w).length)
    (hq : s.q ≤ cap) (hn : s.n ≤ cap) (hw : s.w.length ≤ cap) :
    RunLe prog (s.n*(8200*(cap+1)^2+1)+1) ⟨some (.family .head),v,st s⟩
      ⟨some (.frame .groups),false,st {
        s with n := 0, groups := GroupedFamily.groupsPrefix base s.w s.n ++ s.groups}⟩ := by
  let target := GroupedFamily.groupsPrefix base s.w s.n ++ s.groups
  have h := GroupedFamily.run v s.w base s.n cap s.groups (eqQ ▸ hq) hn hw
  rw [← eqQ] at h
  let F := GroupedFamily.wrap s.w s.n s.q (GroupedEmitGroup.st [] 0 0 [] 0 [] 0 [] s.groups)
  have hA : Agree familyEmb F (st s) := by intro k; cases k <;> exact (List.map_id _).symm
  obtain ⟨Y,hY,ha,hf⟩ := runLe_embed (φ := familyDest) family_embeds h hA
  have he : Y = st {s with n := 0, groups := target} := by
    funext k
    cases k with
    | prep k => cases k with
      | source => exact (ha .source).trans (List.map_id _)
      | vars => exact (ha .idx).trans (List.map_id _)
      | total => exact (ha .total).trans (List.map_id _)
      | c _ | copyBuffer | len | budget =>
        exact hf _ (by intro a h; cases a <;> simp [familyEmb, familySlot] at h)
    | family k => cases k with
      | g z => exact (ha (.g z)).trans (List.map_id _)
      | copyBuffer => exact (ha .copyBuffer).trans (List.map_id _)
      | scratch => exact (ha .scratch).trans (List.map_id _)
      | source | idx | total =>
        exact hf _ (by intro a h; cases a <;> simp [familyEmb, familySlot] at h)
    | nat k =>
      rw [hf (K.nat k) (by intro a h; cases a <;> simp [familyEmb, familySlot] at h)]
      cases k <;> rfl
    | verts _ | counterBuf | frameBuf | graph | output =>
      exact hf _ (by intro a h; cases a <;> simp [familyEmb, familySlot] at h)
  rwa [he] at hY

private theorem doubleRun (v : Bool) (s : State) (h0 : s.natcount = 0) :
    Run prog (s.q+1+(s.q+1)) ⟨some .double₁,v,st s⟩
      ⟨some (.num true (.emit .hv)),false,st {s with q := 0,natcount := 2*s.q}⟩ := by
  let ps : List (Σ k, Γ k) := [⟨K.counterBuf,U⟩,⟨K.nat .A,U⟩]
  let T := update (st {s with q := 0,natcount := s.q}) K.counterBuf (cnt U s.q)
  have h₁ := xfer_run (M := prog) (self := Lab.double₁) (next := Lab.double₂) (k := qK)
    (ps := ps) rfl (by simp [ps,List.NodupKeys]) (by decide) U s.q v (st s) rfl
  have e₁ : addU ps s.q (update (st s) qK []) = T := by
    funext k
    dsimp only [T]
    cases k with
    | prep k => cases k <;> simp [ps, addU, st, GroupedPrepare.st, List.dlookup_cons_ne]
    | nat k => cases k <;> simp [ps, addU, st, List.dlookup_cons_eq, List.dlookup_cons_ne, h0]
    | family _ | verts _ | counterBuf | frameBuf | graph | output =>
      simp [ps, addU, st, List.dlookup_cons_eq, List.dlookup_cons_ne]
  rw [e₁] at h₁
  have h₂ := xfer_run (M := prog) (self := Lab.double₂) (next := Lab.num true (.emit .hv))
    (k := K.counterBuf) (ps := [⟨K.nat .A,U⟩]) rfl (single_nodupKeys U) (by decide)
    U s.q false T rfl
  have e₂ : addU [⟨K.nat .A,U⟩] s.q (update T .counterBuf []) =
      st {s with q := 0,natcount := 2*s.q} := by
    funext k
    by_cases h : k = K.nat .A
    · subst k
      rw [addU_single_self]
      change cnt U s.q ++ cnt U s.q = cnt U (2*s.q)
      rw [cnt_add,two_mul]
    rw [addU_single_ne _ _ _ h]
    dsimp only [T]
    rw [update_idem]
    cases k with
    | nat k => cases k <;> first | rfl | exact (h rfl).elim
    | prep _ | family _ | verts _ | counterBuf | frameBuf | graph | output => rfl
  rw [e₂] at h₂
  exact h₁.trans h₂

def numTapes (n : ℕ) (bs : List Bool) : ∀ k : EmitSS.K, List (EmitSS.Γ k)
  | .A => cnt U n
  | .O => bs
  | _ => []

private theorem framedNumber (s : State) (v : Bool) :
    RunLe prog (708*s.natcount+304) ⟨some (.num true (.emit .hv)),v,st s⟩
      ⟨some (.num false (.emit .hv)),false,st {
        s with natcount := 0,graph := delimit (bitEncode s.natcount) ++ s.graph}⟩ := by
  let S := numTapes s.natcount s.graph
  obtain ⟨Y,hY,hO,hA,hH,hT,hkeep⟩ := UnaryNat.run_framed s.natcount s.graph v S rfl rfl rfl rfl
  have ag : Agree (natEmb true) S (st s) := by intro k; cases k <;> exact (List.map_id _).symm
  obtain ⟨Z,hZ,ha,hf⟩ := runLe_embed (φ := natDest true) (nat_embeds true) hY ag
  have unchanged (k : EmitSS.K) (ka : k ≠ .A) (kh : k ≠ .H) (kt : k ≠ .T) (ko : k ≠ .O) :
      Z (.nat k) = st s (.nat k) := by
    have hh := (ha k).trans (congrArg (List.map _) (hkeep k ka kh kt ko)) |>.trans (ag k).symm
    cases k <;> first | contradiction | exact hh
  have e : Z = st {s with natcount := 0,graph := delimit (bitEncode s.natcount) ++ s.graph} := by
    funext k
    cases k with
    | graph => exact (ha .O).trans ((List.map_id _).trans hO)
    | nat k => cases k with
      | O => exact hf _ (by intro a h; cases a <;> simp [natEmb,natSlot] at h)
      | A => exact (ha .A).trans ((List.map_id _).trans hA)
      | H => exact (ha .H).trans ((List.map_id _).trans hH)
      | T => exact (ha .T).trans ((List.map_id _).trans hT)
      | _ => exact unchanged _ (by decide) (by decide) (by decide) (by decide)
    | prep _ | family _ | verts _ | counterBuf | frameBuf | output =>
      exact hf _ (by intro a h; cases a <;> simp [natEmb,natSlot] at h)
  rwa [e] at hZ

private theorem rawNumber (s : State) (v : Bool) :
    ∃ f, RunLe prog (710*s.budget+306) ⟨some (.num false (.emit .hv)),v,st s⟩
      ⟨some (.frame .graph),f,st {s with budget := 0,out := bitEncode s.budget ++ s.out}⟩ := by
  let S := numTapes s.budget s.out
  obtain ⟨f,Y,hY,hO,hA,hH,hT,hX,hkeep⟩ := UnaryNat.run_raw s.budget s.out v S rfl rfl rfl rfl rfl
  have ag : Agree (natEmb false) S (st s) := by intro k; cases k <;> exact (List.map_id _).symm
  obtain ⟨Z,hZ,ha,hf⟩ := runLe_embed (φ := natDest false) (nat_embeds false) hY ag
  have unchanged (k : EmitSS.K) (ka : k ≠ .A) (kh : k ≠ .H) (kt : k ≠ .T) (ko : k ≠ .O)
      (kx : k ≠ .X) : Z (.nat k) = st s (.nat k) := by
    have hh := (ha k).trans (congrArg (List.map _) (hkeep k ka kh kt ko kx)) |>.trans (ag k).symm
    cases k <;> first | contradiction | exact hh
  have e : Z = st {s with budget := 0,out := bitEncode s.budget ++ s.out} := by
    funext k
    cases k with
    | output => exact (ha .O).trans ((List.map_id _).trans hO)
    | prep k => cases k with
      | budget => exact (ha .A).trans ((List.map_id _).trans hA)
      | _ => exact hf _ (by intro a h; cases a <;> simp [natEmb,natSlot] at h)
    | nat k => cases k with
      | A | O => exact hf _ (by intro a h; cases a <;> simp [natEmb,natSlot] at h)
      | H => exact (ha .H).trans ((List.map_id _).trans hH)
      | T => exact (ha .T).trans ((List.map_id _).trans hT)
      | X => exact (ha .X).trans ((List.map_id _).trans hX)
      | _ => exact unchanged _ (by decide) (by decide) (by decide) (by decide) (by decide)
    | family _ | verts _ | counterBuf | frameBuf | graph =>
      exact hf _ (by intro a h; cases a <;> simp [natEmb,natSlot] at h)
  rw [e] at hZ
  exact ⟨f,hZ⟩

/- The nested frames written by the machine, in their final order. -/
def assembled (w : List Bool) : List Bool :=
  let n := w.length + 1
  let q := n + (DenseSAT.decodeCNF w).length
  let seeds := GroupedVertexList.vertexPayload false q
  let targets := GroupedVertexList.vertexPayload true q
  let groups := GroupedFamily.groupsPrefix n w n
  delimit (delimit (bitEncode (2*q)) ++ (delimit groups ++ (delimit seeds ++ targets))) ++
    bitEncode (n+1)

def init (w : List Bool) : ∀ k, List (Γ k) := st {w := w,n := 0,q := 0,budget := 0}

private theorem bounded (w : List Bool) :
    ∃ f S, RunLe prog (150000 * (w.length+1)^3)
      ⟨some (.prep .len₁),false,init w⟩ ⟨some .done,f,S⟩ ∧ S .output = assembled w := by
  let n := w.length+1
  let m := (DenseSAT.decodeCNF w).length
  let q := n+m
  let cap := 2*n
  let P : State := {w := w,n := n,q := q,budget := n+1}
  let ev := GroupedVertexList.vertexPayload false q
  let od := GroupedVertexList.vertexPayload true q
  let gr := GroupedFamily.groupsPrefix n w n
  let body₁ := delimit ev ++ od
  let body₂ := delimit gr ++ body₁
  let body₃ := delimit (bitEncode (2*q)) ++ body₂
  have hm : m ≤ w.length := GroupedPrepare.clauses_le w []
  have hn : w.length ≤ n := by dsimp [n]; omega
  have hn0 : 0 < n := by dsimp [n]; omega
  have hq : q ≤ cap := by dsimp [q,cap]; omega
  have hnc : n ≤ cap := by dsimp [cap]; omega
  have hwc : w.length ≤ cap := hn.trans hnc
  have h₁ := prepRun w
  have h₂ := (copyQRun true false P rfl).le le_rfl
  have h₃ := vertsRun true false {P with vcount := q} cap hq
  have h₄ := (copyQRun false false {P with graph := od} rfl).le le_rfl
  have h₅ := vertsRun false false {P with graph := od,vcount := q} cap hq
  obtain ⟨f₆,h₆⟩ := frameRun .seeds false {P with graph := od,even := ev}
  have h₇ := familyRun f₆ {P with graph := body₁} n cap rfl hq hnc hwc
  obtain ⟨f₈,h₈⟩ := frameRun .groups false {P with n := 0,groups := gr,graph := body₁}
  have h₉ := (doubleRun f₈ {P with n := 0,graph := body₂} rfl).le le_rfl
  have h₁₀ := framedNumber {P with n := 0,q := 0,natcount := 2*q,graph := body₂} false
  obtain ⟨f₁₁,h₁₁⟩ := rawNumber {P with n := 0,q := 0,graph := body₃} false
  obtain ⟨f₁₂,h₁₂⟩ := frameRun .graph f₁₁
    {P with n := 0,q := 0,budget := 0,graph := body₃,out := bitEncode (n+1)}
  simp only [vertexState, frameState, rawFrame, vertsDest, afterFrame, ite_true, ite_false,
    Bool.false_eq_true] at h₃ h₅ h₆ h₇ h₈ h₁₀ h₁₁ h₁₂
  simp only [show P.out = [] from rfl, List.append_nil] at h₁₁
  simp only [show P.graph = [] from rfl, show P.even = [] from rfl,
    show P.groups = [] from rfl, List.append_nil] at h₃ h₅ h₇
  have h := h₁ |>.trans h₂ |>.trans h₃ |>.trans h₄ |>.trans h₅ |>.trans (h₆.le le_rfl)
    |>.trans h₇ |>.trans (h₈.le le_rfl) |>.trans h₉ |>.trans h₁₀ |>.trans h₁₁
    |>.trans (h₁₂.le le_rfl)
  refine ⟨f₁₂,_,h.mono ?_,rfl⟩
  have he := GroupedVertexList.vertexPayload_length false q cap hq
  have ho := GroupedVertexList.vertexPayload_length true q cap hq
  have hg := GroupedFamily.groupsPrefix_length n w n cap hq hnc
  have hb : body₃.length ≤ 2*(2*q)+1 + (2*gr.length+1) + (2*ev.length+1) + od.length := by
    have hc := EmitSS.encodeNat_length_le (2*q)
    change (bitEncode (2*q)).length ≤ 2*q at hc
    simp only [body₃,body₂,body₁,List.length_append,length_delimit]
    omega
  change 30*n + (q+1+(q+1)) + (q*(1500*cap+1100)+1) + (q+1+(q+1)) +
    (q*(1500*cap+1100)+1) + (3*ev.length+3) + (n*(8200*(cap+1)^2+1)+1) +
    (3*gr.length+3) + (q+1+(q+1)) + (708*(2*q)+304) + (710*(n+1)+306) +
    (3*body₃.length+3) ≤ 150000*n^3
  have hbig : q*(1500*cap+1100) ≤ cap*(1500*cap+1100) := Nat.mul_le_mul_right _ hq
  have hsize : q*(4*cap+3) ≤ cap*(4*cap+3) := Nat.mul_le_mul_right _ hq
  have sq : n*n ≤ n*n*n := Nat.le_mul_of_pos_right _ hn0
  have lin : n ≤ n*n := Nat.le_mul_of_pos_right _ hn0
  change ev.length ≤ q*(4*cap+3) at he
  change od.length ≤ q*(4*cap+3) at ho
  change gr.length ≤ n*(70*(cap+1)^2) at hg
  dsimp only [cap] at hbig hsize hq hg he ho ⊢
  nlinarith only [he,ho,hg,hb,hq,hbig,hsize,sq,lin,hn0]

deriving instance Fintype for DenseClauseCount.Lab
instance : Fintype DenseClauseCount.K :=
  Fintype.ofList [.input, .clauses] (by intro k; cases k <;> decide)
instance : Fintype DenseLiteralColumn.K :=
  Fintype.ofList [.inp, .leftN, .spent, .output] (by intro k; cases k <;> decide)
deriving instance Fintype for DenseLiteralColumn.Lab
deriving instance Fintype for GroupedIncidence.K
deriving instance Fintype for GroupedIncidence.Lab
deriving instance Fintype for GroupedMaskedEdges.Lab
deriving instance Fintype for GroupedEmitGroup.K
deriving instance Fintype for GroupedEmitGroup.Lab
deriving instance Fintype for GroupedFamily.K
deriving instance Fintype for GroupedFamily.Lab
deriving instance Fintype for GroupedVertexList.K
deriving instance Fintype for GroupedVertexList.Lab
deriving instance Fintype for GroupedPrepare.K
deriving instance Fintype for GroupedPrepare.Lab
deriving instance Fintype for K
instance : Fintype Phase :=
  Fintype.ofList [.seeds, .groups, .graph] (by intro p; cases p <;> decide)
deriving instance Fintype for Lab

/- The concrete component realizes the specified assembly in the canonical model. -/
theorem assembled_poly : MetaMathlibExt.ComplexityTheory.IsPolyTime assembled := by
  let c : Host.Comp := {
    K := K
    Γ := Γ
    finΓ := fun k => by
      cases k with
      | prep k => cases k <;> infer_instance
      | family k => cases k with
        | g j => cases j with
          | scan j => infer_instance
          | edge j => cases j with
            | edge j => cases j with
              | «local» j => cases j <;> infer_instance
              | _ => infer_instance
            | _ => infer_instance
          | _ => infer_instance
        | _ => infer_instance
      | verts k => cases k with
        | enc j => cases j <;> infer_instance
        | _ => infer_instance
      | nat k => cases k <;> infer_instance
      | _ => infer_instance
    L := Lab
    prog := prog
    ks := Finset.univ.toList
    ks_nodup := Finset.nodup_toList _
    mem_ks := by simp }
  refine Host.isPolyTime_reduction (c := c) (cX := .prep .source) (cO := .output)
    (gX := id) (start := .prep .len₁) (done := .done) (Equiv.refl Bool)
    assembled (Polynomial.C 150000 * (Polynomial.X+1)^3) rfl ?_
  intro w
  have hi : update (fun k : K => ([] : List (Γ k))) (.prep .source) (w.map id) = init w := by
    funext k
    rw [List.map_id]
    cases k with
    | prep k => cases k with
      | c k => cases k <;> rfl
      | _ => rfl
    | family j => cases j with
      | g j => cases j with
        | scan k => cases k <;> rfl
        | edge k => cases k with
          | edge k => cases k with
            | «local» k => cases k <;> rfl
            | _ => rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | verts j => cases j with
      | enc k => cases k <;> rfl
      | _ => rfl
    | nat k => cases k <;> rfl
    | _ => rfl
  change ∃ f S, RunLe prog ((Polynomial.C (150000:ℕ) * (Polynomial.X+1)^3).eval w.length)
    ⟨some (.prep .len₁),false,update (fun k : K => ([] : List (Γ k))) (.prep .source) (w.map id)⟩
    ⟨some .done,f,S⟩ ∧ S .output = (assembled w).map (Equiv.refl Bool).symm
  rw [hi]
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    using bounded w

end GroupedMachine

end CSLibExt.Complexity.NPComplete.AtomTransferPathway.Internal
