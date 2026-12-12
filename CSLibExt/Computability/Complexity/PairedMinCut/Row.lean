/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PairedMinCut.EmitWeightedEdge

/-!
# One physical row of the Independent Set paired-cut emitter

A true adjacency bit consumes one auxiliary index and emits the four weighted edges of its
conflict gadget. The weighted-edge component preserves its input counters, so the row shares
its number, column, anchor, weight and auxiliary counters across four call sites.
-/

@[expose] public section

namespace CSLibExt.Complexity.NPComplete.PairedMinCut.Row

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp
open Cslib.Complexity.SatVerifier (Sym)

/-- Row traversal counters, static gadget parameters and weighted-edge workspace. -/
inductive K | bits | i | j | left | aux | nst | mst | pst | we (k : EmitWeightedEdge.K)
  deriving DecidableEq

instance : Fintype K where
  elems := {K.bits, .i, .j, .left, .aux, .nst, .mst, .pst} ∪
    Finset.univ.image K.we
  complete k := by cases k <;> simp

/-- Adjacency bits, inherited emission stacks and unary counters. -/
@[reducible] def Γ : K → Type
  | .bits => Bool
  | .we k => EmitWeightedEdge.Γ k
  | _ => Sym

/-- Anchor forcing, original edge, first-endpoint penalty and second-endpoint penalty calls. -/
inductive Site | e0 | e1 | e2 | e3
  deriving DecidableEq

instance : Fintype Site where
  elems := {Site.e0, .e1, .e2, .e3}
  complete s := by cases s <;> simp

/-- The first endpoint's physical counter at each weighted-edge call. -/
def first : Site → K
  | .e0 => .nst
  | .e1 | .e2 => .i
  | .e3 => .j

/-- The second endpoint's physical counter at each weighted-edge call. -/
def second : Site → K
  | .e1 => .j
  | _ => .aux

/-- The forcing edge uses `P`; the other three edges use `M`. -/
def weight : Site → K
  | .e0 => .pst
  | _ => .mst

/-- Only the original edge has its second endpoint on the false side. -/
def side : Site → Bool
  | .e1 => false
  | _ => true

/-- Route the three preserved input counters; retain a disjoint common emission workspace. -/
def place (s : Site) : EmitWeightedEdge.K → K
  | .cnt .ia => first s
  | .cnt .ib => second s
  | .cnt .iw => weight s
  | k => .we k

/-- A site's stack and alphabet embedding. -/
def emb (s : Site) : SEmb EmitWeightedEdge.Γ Γ where
  e := place s
  inj a b h := by
    cases a with
    | cnt a =>
      cases b with
      | cnt b => cases s <;> cases a <;> cases b <;> simp_all [place, first, second, weight]
      | code b => cases s <;> cases a <;> simp_all [place, first, second, weight]
      | bool b => cases s <;> cases a <;> simp_all [place, first, second, weight]
    | code a =>
      cases b with
      | cnt b => cases s <;> cases b <;> simp_all [place, first, second, weight]
      | code b => simp_all [place]
      | bool b => simp_all [place]
    | bool a =>
      cases b with
      | cnt b => cases s <;> cases b <;> simp_all [place, first, second, weight]
      | code b => simp_all [place]
      | bool b => simp_all [place]
  ι k := by
    cases s <;> cases k with
    | cnt c => cases c <;> exact Equiv.refl _
    | code k => exact Equiv.refl _
    | bool b => exact Equiv.refl _

/-- Row control and the four calls' embedded labels. -/
inductive Lab | head | bit | dec | we (s : Site) (l : EmitWeightedEdge.Lab) | next | done
  deriving DecidableEq

instance : Fintype Lab where
  elems := {Lab.head, .bit, .dec, .next, .done} ∪
    Finset.univ.image (fun p : Site × EmitWeightedEdge.Lab => Lab.we p.1 p.2)
  complete l := by
    cases l with
    | we s l =>
      apply Finset.mem_union.mpr
      exact Or.inr (Finset.mem_image.mpr ⟨(s, l), Finset.mem_univ _, rfl⟩)
    | head | bit | dec | next | done => exact Finset.mem_union.mpr (Or.inl (by simp))

/-- Prepend the four edges in reverse call order so their final list order is e0,e1,e2,e3. -/
def redirect (s : Site) : EmitWeightedEdge.Lab → Lab
  | .done => match s with
    | .e3 => .we .e2 .cpA
    | .e2 => .we .e1 .cpA
    | .e1 => .we .e0 .cpA
    | .e0 => .next
  | l => .we s l

/-- Consume a physical row count, read each bit, emit its gadget if true, then increment `j`. -/
def prog : Lab → TM2.Stmt Γ Lab Bool
  | .head => decr .left .done .bit
  | .bit => .pop .bits (fun _ o => o.getD false) <| .branch id
      (.goto fun _ => .dec) (.goto fun _ => .next)
  | .dec => decr .aux (.we .e3 .cpA) (.we .e3 .cpA)
  | .we s l => mapS (emb s) (redirect s) (EmitWeightedEdge.prog (side s) l)
  | .next => incr .j EmitSS.U .head
  | .done => .halt

/-- The four list frames for the edge `(i,j)` at auxiliary index `c`. -/
def block (n M P i j c : ℕ) : List Bool :=
  delimit (bitEncode (EmitWeightedEdge.edge n c P true)) ++
    delimit (bitEncode (EmitWeightedEdge.edge i j M false)) ++
    delimit (bitEncode (EmitWeightedEdge.edge i c M true)) ++
    delimit (bitEncode (EmitWeightedEdge.edge j c M true))

/-- Exact physical row-boundary layout, with all non-output emission workspace empty. -/
def st (n M P : ℕ) (bits : List Bool) (i j left c : ℕ) (out : List Bool) :
    (k : K) → List (Γ k)
  | .bits => bits
  | .i => cnt EmitSS.U i
  | .j => cnt EmitSS.U j
  | .left => cnt EmitSS.U left
  | .aux => cnt EmitSS.U c
  | .nst => cnt EmitSS.U n
  | .mst => cnt EmitSS.U M
  | .pst => cnt EmitSS.U P
  | .we k => match k with | .bool .out => out | _ => []

/-- Pure row action: decrement the auxiliary index on true bits and prepend that gadget. -/
def row (n M P i : ℕ) : ℕ → ℕ → List Bool → List Bool → ℕ × List Bool
  | _, c, [], out => (c, out)
  | j, c, b :: bs, out =>
    let c' := if b then c - 1 else c
    row n M P i (j + 1) c' bs (if b then block n M P i j c' ++ out else out)

private theorem embeds (s : Site) :
    Embeds (emb s) (redirect s) (EmitWeightedEdge.prog (side s)) prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private def pull (s : Site) (S : ∀ k, List (Γ k)) : ∀ k, List (EmitWeightedEdge.Γ k) :=
  fun k => (S ((emb s).e k)).map ((emb s).ι k).symm

private theorem agree_pull (s : Site) (S : ∀ k, List (Γ k)) :
    Agree (emb s) (pull s S) S := by
  intro k
  simp [pull, List.map_map, Function.comp_def]

private theorem pull_output (s : Site) (S : ∀ k, List (Γ k)) :
    pull s S (.bool .out) = S (.we (.bool .out)) := by
  cases s <;> exact List.map_id _

private theorem embedded_output_update (s : Site) (S R : ∀ k, List (Γ k))
    (value : List Bool)
    (hA : Agree (emb s) (update (pull s S) (.bool .out) value) R)
    (hF : Frame (emb s) S R) : R = update S (.we (.bool .out)) value := by
  funext k'
  by_cases himage : ∃ k, (emb s).e k = k'
  · obtain ⟨k, rfl⟩ := himage
    by_cases hk : k = .bool .out
    · subst k
      have h := hA (EmitWeightedEdge.K.bool .out)
      cases s <;>
        change R (.we (EmitWeightedEdge.K.bool .out)) = List.map id value at h <;>
        rw [List.map_id] at h <;> simpa [emb, place, Function.update] using h
    · have hk' : (emb s).e k ≠ .we (.bool .out) := by
        intro h
        apply hk
        exact (emb s).inj h
      rw [Function.update_of_ne hk']
      have h := hA k
      rw [Function.update_of_ne hk] at h
      exact h.trans (agree_pull s S k).symm
  · have hko : k' ≠ .we (.bool .out) := by
      intro h
      apply himage
      exact ⟨.bool .out, h.symm⟩
    rw [Function.update_of_ne hko]
    apply hF
    intro k hk
    exact himage ⟨k, hk⟩

private theorem call_run (s : Site) (a b w : ℕ) (v : Bool) (S : ∀ k, List (Γ k))
    (ha : pull s S (.cnt .ia) = cnt EmitSS.U a)
    (hb : pull s S (.cnt .ib) = cnt EmitSS.U b)
    (hw : pull s S (.cnt .iw) = cnt EmitSS.U w)
    (hc : EmitWeightedEdge.Clean (pull s S)) :
    ∃ flag, RunLe prog (760 * (a + b + w) + 1100) ⟨some (.we s .cpA), v, S⟩
      ⟨some (redirect s .done), flag, update S (.we (.bool .out))
        (delimit (bitEncode (EmitWeightedEdge.edge a b w (side s))) ++ S (.we (.bool .out)))⟩ := by
  obtain ⟨flag, hr⟩ := EmitWeightedEdge.run (side s) a b w v (pull s S) ha hb hw hc
  obtain ⟨R, hR, hA, hF⟩ := runLe_embed (redirect s) (embeds s) hr (agree_pull s S)
  have he := embedded_output_update s S R
    (delimit (bitEncode (EmitWeightedEdge.edge a b w (side s))) ++ pull s S (.bool .out)) hA hF
  rw [pull_output] at he
  exact ⟨flag, he ▸ hR⟩

private def args (s : Site) (n M P i j c : ℕ) : ℕ × ℕ × ℕ :=
  match s with
  | .e0 => (n, c, P)
  | .e1 => (i, j, M)
  | .e2 => (i, c, M)
  | .e3 => (j, c, M)

private theorem clean_st (s : Site) (n M P : ℕ) (bits : List Bool)
    (i j left c : ℕ) (out : List Bool) :
    EmitWeightedEdge.Clean (pull s (st n M P bits i j left c out)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases s <;> rfl
  · cases s <;> rfl
  · cases s <;> rfl
  · cases s <;> rfl
  · cases s <;> rfl
  · intro b hb
    cases s <;> cases b <;> first | contradiction | rfl

private theorem update_output (n M P : ℕ) (bits : List Bool) (i j left c : ℕ)
    (out out' : List Bool) :
    update (st n M P bits i j left c out) (.we (.bool .out)) out' =
      st n M P bits i j left c out' := by
  funext k
  cases k with
  | we k =>
    cases k with
    | cnt k => rfl
    | code k => rfl
    | bool b => cases b <;> rfl
  | bits | i | j | left | aux | nst | mst | pst => rfl

private theorem call_st (s : Site) (n M P : ℕ) (bits : List Bool)
    (i j left c : ℕ) (out : List Bool) (v : Bool) :
    let p := args s n M P i j c
    ∃ flag, RunLe prog (760 * (p.1 + p.2.1 + p.2.2) + 1100)
      ⟨some (.we s .cpA), v, st n M P bits i j left c out⟩
      ⟨some (redirect s .done), flag, st n M P bits i j left c
        (delimit (bitEncode (EmitWeightedEdge.edge p.1 p.2.1 p.2.2 (side s))) ++ out)⟩ := by
  let S := st n M P bits i j left c out
  let p := args s n M P i j c
  have ha : pull s S (.cnt .ia) = cnt EmitSS.U p.1 := by
    cases s <;> exact List.map_id _
  have hb : pull s S (.cnt .ib) = cnt EmitSS.U p.2.1 := by
    cases s <;> exact List.map_id _
  have hw : pull s S (.cnt .iw) = cnt EmitSS.U p.2.2 := by
    cases s <;> exact List.map_id _
  obtain ⟨flag, hr⟩ := call_run s p.1 p.2.1 p.2.2 v S ha hb hw
    (clean_st s n M P bits i j left c out)
  refine ⟨flag, ?_⟩
  change RunLe prog (760 * (p.1 + p.2.1 + p.2.2) + 1100)
    ⟨some (.we s .cpA), v, st n M P bits i j left c out⟩
    ⟨some (redirect s .done), flag, update (st n M P bits i j left c out) (.we (.bool .out))
      (delimit (bitEncode (EmitWeightedEdge.edge p.1 p.2.1 p.2.2 (side s))) ++ out)⟩ at hr
  rw [update_output] at hr
  exact hr

private theorem gadget_run (n M P : ℕ) (bits : List Bool) (i j left c : ℕ)
    (out : List Bool) (v : Bool) :
    ∃ flag, RunLe prog (3000 * (n + M + P + i + j + c) + 4400)
      ⟨some (.we .e3 .cpA), v, st n M P bits i j left c out⟩
      ⟨some .next, flag, st n M P bits i j left c (block n M P i j c ++ out)⟩ := by
  obtain ⟨f3, r3⟩ := call_st .e3 n M P bits i j left c out v
  obtain ⟨f2, r2⟩ := call_st .e2 n M P bits i j left c
    (delimit (bitEncode (EmitWeightedEdge.edge j c M true)) ++ out) f3
  obtain ⟨f1, r1⟩ := call_st .e1 n M P bits i j left c
    (delimit (bitEncode (EmitWeightedEdge.edge i c M true)) ++
      (delimit (bitEncode (EmitWeightedEdge.edge j c M true)) ++ out)) f2
  obtain ⟨f0, r0⟩ := call_st .e0 n M P bits i j left c
    (delimit (bitEncode (EmitWeightedEdge.edge i j M false)) ++
      (delimit (bitEncode (EmitWeightedEdge.edge i c M true)) ++
        (delimit (bitEncode (EmitWeightedEdge.edge j c M true)) ++ out))) f1
  simp only [args, side, redirect] at r3 r2 r1 r0
  have hr := ((r3.trans r2).trans r1).trans r0
  refine ⟨f0, ?_⟩
  simpa only [block, List.append_assoc] using hr.mono
    (show 760 * (j + c + M) + 1100 + (760 * (i + c + M) + 1100) +
      (760 * (i + j + M) + 1100) + (760 * (n + c + P) + 1100) ≤
        3000 * (n + M + P + i + j + c) + 4400 by omega)

private theorem head_step (n M P : ℕ) (bits : List Bool) (i j left c : ℕ)
    (out : List Bool) (v : Bool) :
    Run prog 1 ⟨some .head, v, st n M P bits i j (left + 1) c out⟩
      ⟨some .bit, true, st n M P bits i j left c out⟩ := by
  have he : update (st n M P bits i j (left + 1) c out) K.left (cnt EmitSS.U left) =
      st n M P bits i j left c out := by
    funext k
    cases k <;> simp [st]
  exact he ▸ decr_run_cnt (M := prog) (self := .head) rfl v
    (S := st n M P bits i j (left + 1) c out) rfl

private theorem bit_step (n M P : ℕ) (i j left c : ℕ) (b : Bool)
    (rest out : List Bool) (v : Bool) :
    Run prog 1 ⟨some .bit, v, st n M P (b :: rest) i j left c out⟩
      ⟨some (if b then .dec else .next), b, st n M P rest i j left c out⟩ := by
  have he : update (st n M P (b :: rest) i j left c out) K.bits rest =
      st n M P rest i j left c out := by
    funext k
    cases k <;> simp [st]
  apply Run.single
  cases b <;> simp [prog, TM2.stepAux, st, he]

private theorem next_step (n M P : ℕ) (bits : List Bool) (i j left c : ℕ)
    (out : List Bool) (v : Bool) :
    Run prog 1 ⟨some .next, v, st n M P bits i j left c out⟩
      ⟨some .head, v, st n M P bits i (j + 1) left c out⟩ := by
  have he : update (st n M P bits i j left c out) K.j (EmitSS.U :: cnt EmitSS.U j) =
      st n M P bits i (j + 1) left c out := by
    funext k
    cases k <;> simp [st, cnt_succ]
  exact he ▸ incr_run (M := prog) (self := .next) rfl v (st n M P bits i j left c out)

private theorem aux_step (n M P : ℕ) (bits : List Bool) (i j left c : ℕ)
    (out : List Bool) (v : Bool) :
    ∃ flag, Run prog 1 ⟨some .dec, v, st n M P bits i j left c out⟩
      ⟨some (.we .e3 .cpA), flag, st n M P bits i j left (c - 1) out⟩ := by
  cases c with
  | zero =>
    refine ⟨Flag.tag false, ?_⟩
    exact decr_run_zero (M := prog) (self := .dec) rfl v
      (S := st n M P bits i j left 0 out) rfl
  | succ c =>
    refine ⟨true, ?_⟩
    have he : update (st n M P bits i j left (c + 1) out) K.aux (cnt EmitSS.U c) =
        st n M P bits i j left c out := by
      funext k
      cases k <;> simp [st]
    simpa only [Nat.add_sub_cancel] using he ▸ decr_run_cnt (M := prog) (self := .dec) rfl v
      (S := st n M P bits i j left (c + 1) out) rfl

/-- Process a physical adjacency prefix, retaining its suffix and all static counters.
The bound is polynomial in the physical row length and the unary parameter lengths.
The auxiliary counter decreases on true bits, with natural subtraction at zero. -/
theorem run (n M P i j c : ℕ) (bs rest out : List Bool) (v : Bool) :
    ∃ flag, RunLe prog
      (bs.length * (3000 * (n + M + P + i + j + c + bs.length) + 4404) + 1)
      ⟨some .head, v, st n M P (bs ++ rest) i j bs.length c out⟩
      ⟨some .done, flag, st n M P rest i (j + bs.length) 0
        (row n M P i j c bs out).1 (row n M P i j c bs out).2⟩ := by
  induction bs generalizing j c out v with
  | nil =>
    refine ⟨Flag.tag false, ?_⟩
    simpa only [List.length_nil, List.nil_append, Nat.zero_mul, Nat.zero_add, Nat.add_zero, row]
      using (decr_run_zero (M := prog) (self := .head) rfl v
        (S := st n M P rest i j 0 c out) rfl).le le_rfl
  | cons b bs ih =>
    have r₁ := (head_step n M P (b :: (bs ++ rest)) i j bs.length c out v).trans
      (bit_step n M P i j bs.length c b (bs ++ rest) out true)
    let c' := if b then c - 1 else c
    let out' := if b then block n M P i j c' ++ out else out
    have hcl : c' ≤ c := by cases b <;> simp [c']
    obtain ⟨f, r₂⟩ : ∃ flag, RunLe prog (3000 * (n + M + P + i + j + c) + 4401)
        ⟨some (if b then .dec else .next), b, st n M P (bs ++ rest) i j bs.length c out⟩
        ⟨some .next, flag, st n M P (bs ++ rest) i j bs.length c' out'⟩ := by
      cases b with
      | false => exact ⟨false, RunLe.refl _ _⟩
      | true =>
        obtain ⟨f, ra⟩ := aux_step n M P (bs ++ rest) i j bs.length c out true
        obtain ⟨flag, rg⟩ := gadget_run n M P (bs ++ rest) i j bs.length (c - 1) out f
        refine ⟨flag, ((ra.le le_rfl).trans rg).mono ?_⟩
        have hsub : c - 1 ≤ c := Nat.sub_le _ _
        omega
    have r₃ := next_step n M P (bs ++ rest) i j bs.length c' out' f
    obtain ⟨flag, last⟩ := ih (j + 1) c' out' f
    have hj : j + 1 + bs.length = j + (b :: bs).length := by simp; omega
    rw [hj] at last
    let B := 3000 * (n + M + P + i + j + c + (b :: bs).length) + 4404
    have hfactor : 3000 * (n + M + P + i + (j + 1) + c' + bs.length) + 4404 ≤ B := by
      dsimp [B]
      omega
    have last' := last.mono
      (Nat.add_le_add_right (Nat.mul_le_mul_left bs.length hfactor) 1)
    refine ⟨flag, ((((r₁.le le_rfl).trans r₂).trans (r₃.le le_rfl)).trans last').mono ?_⟩
    change 2 + (3000 * (n + M + P + i + j + c) + 4401) + 1 + (bs.length * B + 1) ≤
      (bs.length + 1) * B + 1
    rw [Nat.add_mul, Nat.one_mul]
    dsimp [B]
    omega

end CSLibExt.Complexity.NPComplete.PairedMinCut.Row
