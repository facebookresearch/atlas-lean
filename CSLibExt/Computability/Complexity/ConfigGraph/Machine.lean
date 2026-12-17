/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.ConfigGraph.Encode

/-!
# Register-program machinery for the configuration-graph routines

Building blocks over the register programs `Cmd R J P` of
`CSLibExt/Complexity/InteractiveProofs/IPSubsetPSPACE/RegProg.lean` used by
`CSLibExt/Computability/Complexity/ConfigGraph/Routines.lean`: seven scratch registers (`Scr`),
basic commands that move bits between registers, and one generic routine, `runT`, which runs a
finite-state transducer over up to three registers read in lockstep blocks of fixed widths, keeps
its state in a scratch register (coded by `enc`), pushes what it emits onto an output register, and
finally pushes a function of its last state onto a result register. Its effect is computed by the
function `trun` (`exec_runT`).

Register programs without oracle calls or procedures are deterministic (`Exec.det`).
-/

@[expose] public section

namespace Cslib.Complexity.ConfigGraph

open Function _root_.Turing Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

variable {R J P : Type} [DecidableEq R]
variable {body : P → Cmd R J P} {Ret : J → List Bool → List Bool → Prop} {B : ℕ}


/-! ### Scratch registers -/

/-- **Scratch registers.** Seven registers used by the routines: the transducer state `st`, the
save registers `tA`, `tB`, `tC` of the three streams, the output register `out`, and two empty
dummy streams `d1`, `d2`. -/
structure Scr (R : Type) where
  /-- the transducer state -/
  st : R
  /-- the save register of the first stream -/
  tA : R
  /-- the save register of the second stream -/
  tB : R
  /-- the save register of the third stream -/
  tC : R
  /-- the output register -/
  out : R
  /-- an empty dummy stream -/
  d1 : R
  /-- an empty dummy stream -/
  d2 : R

/-- **The scratch registers as a list.** -/
def Scr.regs (z : Scr R) : List R := [z.st, z.tA, z.tB, z.tC, z.out, z.d1, z.d2]

/-- **Clean scratch registers.** `z.Clean s` says that every scratch register is empty in $s$. -/
def Scr.Clean (z : Scr R) (s : Regs R) : Prop := ∀ r ∈ z.regs, s r = []

/-! ### Basic commands -/

/-- **Pushing a list in order.** `pushR r l` pushes the bits of $l$ one after the other, so that
$r \leftarrow \mathrm{rev}(l) \mathbin{+\!\!+} r$. -/
def pushR (r : R) : List Bool → Cmd R J P
  | [] => .skip
  | b :: l => .push r b ;; pushR r l

/-- **Prepending a list.** `pushL r l` sets $r \leftarrow l \mathbin{+\!\!+} r$. -/
def pushL (r : R) (l : List Bool) : Cmd R J P := pushR r l.reverse

/-- **Dispatch on the top bits of a register.** `disp r L f` pops the top $L$ bits of $r$ (reading
`false` from an empty register) and runs `f bs` on the list $bs$ of the popped bits, top first. -/
def disp (r : R) : ℕ → (List Bool → Cmd R J P) → Cmd R J P
  | 0, f => f []
  | L + 1, f => .ifh r (disp r L fun bs => f (false :: bs))
      (.pop r ;; disp r L fun bs => f (false :: bs))
      (.pop r ;; disp r L fun bs => f (true :: bs))

/-- **Reading one bit of a stream.** `rd1 r t st` moves the top bit of $r$, if any, onto $t$ and
pushes its code `optBits` (`[false, false]` for an empty $r$) onto $st$. -/
def rd1 (r t st : R) : Cmd R J P :=
  .ifh r (.push st false ;; .push st false)
    (.pop r ;; .push t false ;; .push st false ;; .push st true)
    (.pop r ;; .push t true ;; .push st true ;; .push st true)

/-- **Reading $w$ bits of a stream.** `readW r t st w` runs `rd1 r t st` $w$ times. -/
def readW (r t st : R) : ℕ → Cmd R J P
  | 0 => .skip
  | w + 1 => rd1 r t st ;; readW r t st w

/-- **Decoding a list of `optBits` codes.** `decOpts (p :: b :: l)` is
`(if p then some b else none) :: decOpts l`, and `decOpts l = []` for $|l| < 2$. -/
def decOpts : List Bool → List (Option Bool)
  | p :: b :: l => (if p then some b else none) :: decOpts l
  | _ => []

/-- Splits the distinctness of an explicit list of registers into pairwise facts, in both
orientations. -/
macro "nodup_facts" h:ident h₂:ident : tactic =>
  `(tactic| (have $h₂:ident := List.nodup_reverse.mpr $h
             simp only [Scr.regs, List.reverse_cons, List.reverse_nil, List.nil_append,
               List.cons_append, List.singleton_append, List.append_assoc, List.nodup_cons,
               List.mem_cons, List.not_mem_nil, not_or, List.nodup_nil, and_true, or_false]
               at $h:ident $h₂:ident))

/-! ### Loop-free evaluation -/

/-- **Pushes onto one register.** `pcr x c` bounds the number of bits that the loop-free command
$c$ pushes onto the register $x$ along any of its branches. -/
def pcr (x : R) : Cmd R J P → ℕ
  | .push t _ => if t = x then 1 else 0
  | .seq c d => pcr x c + pcr x d
  | .ifh _ cn cf ct => max (pcr x cn) (max (pcr x cf) (pcr x ct))
  | _ => 0

/-- **Growth of a loop-free run.** Running a command adds at most `pcr x c` bits to $x$. -/
private theorem length_run1_le_pcr : ∀ (c : Cmd R J P) (s : Regs R) (x : R),
    (run1 c s x).length ≤ (s x).length + pcr x c
  | .skip, s, x => by simp [run1, pcr]
  | .push t b, s, x => by
    by_cases h : t = x
    · subst h; simp [run1, pcr]
    · simp [run1, pcr, h, update_of_ne (Ne.symm h)]
  | .pop t, s, x => by
    by_cases h : x = t
    · subst h; simp [run1, pcr]
    · simp [run1, pcr, update_of_ne h]
  | .seq c d, s, x => by
    have h1 := length_run1_le_pcr c s x
    have h2 := length_run1_le_pcr d (run1 c s) x
    simp only [run1, pcr]
    omega
  | .ifh t cn cf ct, s, x => by
    have h1 := length_run1_le_pcr cn s x
    have h2 := length_run1_le_pcr cf s x
    have h3 := length_run1_le_pcr ct s x
    simp only [run1, pcr]
    rcases (s t).head? with _ | _ | _ <;> simp only <;> omega
  | .whl _ _ _ _, s, x => by simp [run1, pcr]
  | .proc _, s, x => by simp [run1, pcr]
  | .call _ _ _, s, x => by simp [run1, pcr]

/-- **Loop-free commands with per-register bounds.** If $c$ is loop-free, $n + \mathrm{dep}(c) \le
B$ and $|s(x)| + \mathrm{pcr}_x(c) \le B$ for every register $x$, then $c$ runs from $s$ to
`run1 c s` at depth $n$. -/
theorem exec_run1_pcr : ∀ (c : Cmd R J P) {n : ℕ} {s : Regs R}, LoopFree c → n + dep c ≤ B →
    (∀ x, (s x).length + pcr x c ≤ B) → Exec body Ret B n c s (run1 c s)
  | .skip, n, s, _, hn, hs =>
    exec_skip (by simpa [dep] using hn) (fun x => by have := hs x; simp only [pcr] at this; omega)
  | .push t b, n, s, _, hn, hs => by
    refine exec_push t b (by simpa [dep] using hn) fun x => ?_
    have := hs x
    by_cases h : x = t
    · subst h
      have e : pcr x (.push x b : Cmd R J P) = 1 := by simp [pcr]
      rw [e] at this
      simpa using this
    · rw [update_of_ne h]
      omega
  | .pop t, n, s, _, hn, hs =>
    exec_pop t (by simpa [dep] using hn) (fun x => by have := hs x; simp only [pcr] at this; omega)
  | .seq c d, n, s, hl, hn, hs => by
    simp only [dep] at hn
    refine .seq (exec_run1_pcr c hl.1 (by omega) fun x => ?_)
      (exec_run1_pcr d hl.2 (by omega) fun x => ?_)
    · have := hs x
      simp only [pcr] at this
      omega
    · have := hs x
      have := length_run1_le_pcr c s x
      simp only [pcr] at *
      omega
  | .ifh t cn cf ct, n, s, hl, hn, hs => by
    simp only [dep] at hn
    refine .ifh ?_
    simp only [run1]
    rcases h : (s t).head? with _ | _ | _
    · exact exec_run1_pcr cn hl.1 (by omega) fun x => by
        have := hs x; simp only [pcr] at this; omega
    · exact exec_run1_pcr cf hl.2.1 (by omega) fun x => by
        have := hs x; simp only [pcr] at this; omega
    · exact exec_run1_pcr ct hl.2.2 (by omega) fun x => by
        have := hs x; simp only [pcr] at this; omega

/-! ### The basic commands -/

omit [DecidableEq R] in
private theorem lf_pushR (r : R) : ∀ l : List Bool, LoopFree (pushR r l : Cmd R J P)
  | [] => trivial
  | _ :: l => ⟨trivial, lf_pushR r l⟩

omit [DecidableEq R] in
private theorem dep_pushR (r : R) : ∀ l : List Bool, dep (pushR r l : Cmd R J P) ≤ 1
  | [] => by simp [pushR, dep]
  | _ :: l => by
    have := dep_pushR r l
    simp only [pushR, dep]
    omega

private theorem pcr_pushR (x r : R) : ∀ l : List Bool,
    pcr x (pushR r l : Cmd R J P) = if r = x then l.length else 0
  | [] => by simp [pushR, pcr]
  | _ :: l => by
    rw [pushR, pcr, pcr, pcr_pushR x r l]
    split_ifs <;> simp
    omega

private theorem run1_pushR (r : R) : ∀ (l : List Bool) (s : Regs R),
    run1 (pushR r l : Cmd R J P) s = update s r (l.reverse ++ s r)
  | [], s => by simp [pushR, run1]
  | b :: l, s => by
    simp only [pushR, run1]
    rw [run1_pushR r l]
    simp [List.reverse_cons]

private theorem run1_pushL (r : R) (l : List Bool) (s : Regs R) :
    run1 (pushL r l : Cmd R J P) s = update s r (l ++ s r) := by
  rw [pushL, run1_pushR, List.reverse_reverse]

omit [DecidableEq R] in
private theorem lf_disp (r : R) : ∀ (L : ℕ) (f : List Bool → Cmd R J P), (∀ bs, LoopFree (f bs)) →
    LoopFree (disp r L f)
  | 0, _, h => h []
  | L + 1, _, h => ⟨lf_disp r L _ fun _ => h _, ⟨trivial, lf_disp r L _ fun _ => h _⟩,
      ⟨trivial, lf_disp r L _ fun _ => h _⟩⟩

omit [DecidableEq R] in
private theorem dep_disp (r : R) {d : ℕ} : ∀ (L : ℕ) (f : List Bool → Cmd R J P),
    (∀ bs, dep (f bs) ≤ d) →
    dep (disp r L f) ≤ max d 1
  | 0, f, h => le_trans (h []) (le_max_left _ _)
  | L + 1, f, h => by
    have h1 := dep_disp r L (fun bs => f (false :: bs)) fun bs => h _
    have h2 := dep_disp r L (fun bs => f (true :: bs)) fun bs => h _
    simp only [disp, dep]
    omega

private theorem pcr_disp (x r : R) {k : ℕ} : ∀ (L : ℕ) (f : List Bool → Cmd R J P),
    (∀ bs, pcr x (f bs) ≤ k) → pcr x (disp r L f) ≤ k
  | 0, f, h => h []
  | L + 1, f, h => by
    have h1 := pcr_disp x r L (fun bs => f (false :: bs)) fun bs => h _
    have h2 := pcr_disp x r L (fun bs => f (true :: bs)) fun bs => h _
    simp only [disp, pcr]
    omega

private theorem run1_disp (r : R) : ∀ (L : ℕ) (f : List Bool → Cmd R J P) (s : Regs R),
    L ≤ (s r).length →
      run1 (disp r L f) s = run1 (f ((s r).take L)) (update s r ((s r).drop L))
  | 0, f, s, _ => by simp [disp]
  | L + 1, f, s, hL => by
    rcases hst : s r with _ | ⟨b, t⟩
    · rw [hst] at hL
      simp at hL
    · have hL' : L ≤ t.length := by
        rw [hst] at hL
        simp only [List.length_cons] at hL
        omega
      have key : ∀ g : List Bool → Cmd R J P, run1 (disp r L g) (update s r t) =
          run1 (g (t.take L)) (update s r (t.drop L)) := by
        intro g
        rw [run1_disp r L g (update s r t) (by simpa using hL')]
        simp
      cases b
      · simp only [disp, run1, hst, List.head?_cons, List.tail_cons]
        rw [key]
        simp
      · simp only [disp, run1, hst, List.head?_cons, List.tail_cons]
        rw [key]
        simp

/-- **Result of `rd1`.** -/
def rd1Res (r t st : R) (s : Regs R) : Regs R :=
  update (update (update s r (s r).tail) t ((s r).head?.toList ++ s t)) st
    (optBits (s r).head? ++ s st)

omit [DecidableEq R] in
private theorem lf_rd1 (r t st : R) : LoopFree (rd1 r t st : Cmd R J P) :=
  ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial, trivial⟩⟩

omit [DecidableEq R] in
private theorem dep_rd1 (r t st : R) : dep (rd1 r t st : Cmd R J P) ≤ 1 := by
  simp [rd1, dep]

private theorem pcr_rd1 (x r t st : R) :
    pcr x (rd1 r t st : Cmd R J P) ≤ (if t = x then 1 else 0) + (if st = x then 2 else 0) := by
  simp only [rd1, pcr]
  split_ifs <;> omega

private theorem run1_rd1 {r t st : R} (hrt : r ≠ t) (hrs : r ≠ st) (hts : t ≠ st) (s : Regs R) :
    run1 (rd1 r t st : Cmd R J P) s = rd1Res r t st s := by
  unfold rd1Res
  rcases h : s r with _ | ⟨b, l⟩
  · simp only [rd1, run1, h, List.head?_nil]
    funext x
    simp only [update_apply, optBits, Option.toList_none, List.nil_append, List.tail_nil]
    split_ifs <;> simp_all
  · cases b <;>
    · simp only [rd1, run1, h, List.head?_cons]
      funext x
      simp only [update_apply, optBits, Option.toList_some, List.tail_cons, List.singleton_append]
      split_ifs <;> simp_all

/-- **The bits a transducer step reads from a stream.** `heads w l` is the list of the first $w$
entries of $l$, each `none` beyond the end of $l$. -/
def heads (w : ℕ) (l : List Bool) : List (Option Bool) := (List.range w).map (l[·]?)

private theorem heads_succ (w : ℕ) (l : List Bool) : heads (w + 1) l = l.head? :: heads w l.tail
    := by
  unfold heads
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  cases l with
  | nil => simp [Function.comp_def]
  | cons b l => simp [Function.comp_def]

omit [DecidableEq R] in
private theorem lf_readW (r t st : R) : ∀ w : ℕ, LoopFree (readW r t st w : Cmd R J P)
  | 0 => trivial
  | w + 1 => ⟨lf_rd1 r t st, lf_readW r t st w⟩

omit [DecidableEq R] in
private theorem dep_readW (r t st : R) : ∀ w : ℕ, dep (readW r t st w : Cmd R J P) ≤ 2
  | 0 => by simp [readW, dep]
  | w + 1 => by
    have h1 := dep_rd1 (J := J) (P := P) r t st
    have h2 := dep_readW r t st w
    simp only [readW, dep]
    omega

private theorem pcr_readW (x r t st : R) : ∀ w : ℕ,
    pcr x (readW r t st w : Cmd R J P) ≤ (if t = x then w else 0) + (if st = x then 2 * w else 0)
  | 0 => by simp [readW, pcr]
  | w + 1 => by
    have h1 := pcr_rd1 (J := J) (P := P) x r t st
    have h2 := pcr_readW x r t st w
    simp only [readW, pcr]
    split_ifs at h1 h2 ⊢ <;> omega

private theorem run1_readW {r t st : R} (hrt : r ≠ t) (hrs : r ≠ st) (hts : t ≠ st) :
    ∀ (w : ℕ) (s : Regs R), run1 (readW r t st w : Cmd R J P) s =
      update (update (update s r ((s r).drop w)) t (((s r).take w).reverse ++ s t)) st
        (((heads w (s r)).reverse.map optBits).flatten ++ s st)
  | 0, s => by
    funext x
    simp only [readW, run1, List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append,
      heads, List.range_zero, List.map_nil, List.flatten_nil, update_eq_self]
  | w + 1, s => by
    simp only [readW, run1]
    rw [run1_rd1 hrt hrs hts, run1_readW hrt hrs hts w]
    unfold rd1Res
    funext x
    have e1 : ((s r).tail.take w).reverse ++ ((s r).head?.toList ++ s t) =
        ((s r).take (w + 1)).reverse ++ s t := by
      cases s r <;> simp
    have e2 : (s r).tail.drop w = (s r).drop (w + 1) := by
      cases s r <;> simp
    simp only [update_apply, heads_succ, List.reverse_cons, List.map_append, List.flatten_append,
      List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.append_assoc]
    split_ifs <;> simp_all

private theorem decOpts_flatten : ∀ l : List (Option Bool), decOpts (l.map optBits).flatten = l
  | [] => rfl
  | none :: l => by simp [optBits, decOpts, decOpts_flatten l]
  | some b :: l => by simp [optBits, decOpts, decOpts_flatten l]

private theorem length_flatten_optBits : ∀ l : List (Option Bool),
    ((l.map optBits).flatten).length =
    2 * l.length
  | [] => rfl
  | o :: l => by
    have := length_flatten_optBits l
    cases o <;> simp [optBits, this] <;> ring

/-- **Running a dispatch.** `disp r L f` pops $L$ bits $bs$ from $r$ and runs `f bs`. -/
theorem exec_disp {n : ℕ} (r : R) (hn : n + 1 ≤ B) :
    ∀ (L : ℕ) (f : List Bool → Cmd R J P) (s s' : Regs R), L ≤ (s r).length → Bd B s →
      Exec body Ret B n (f ((s r).take L)) (update s r ((s r).drop L)) s' →
      Exec body Ret B n (disp r L f) s s'
  | 0, f, s, s', _, _, h => by
    simp only [List.take_zero, List.drop_zero, update_eq_self] at h
    exact h
  | L + 1, f, s, s', hL, hs, h => by
    rcases hst : s r with _ | ⟨b, t⟩
    · rw [hst] at hL
      simp at hL
    · have hL' : L ≤ t.length := by
        rw [hst] at hL
        simp only [List.length_cons] at hL
        omega
      have hp : Exec body Ret B (n + 1) (.pop r) s (update s r t) := by
        have := exec_pop (body := body) (Ret := Ret) r (show n + 1 ≤ B by omega) hs
        rwa [hst] at this
      have hs1 : Bd B (update s r t) := hs.update r (by
        have := hs r
        rw [hst] at this
        simp only [List.length_cons] at this
        omega)
      rw [hst] at h
      have key : ∀ g : List Bool → Cmd R J P, g (t.take L) = f (b :: t.take L) →
          Exec body Ret B n (disp r L g) (update s r t) s' := by
        intro g hg
        refine exec_disp r hn L g _ s' (by simpa using hL') hs1 ?_
        simp only [update_self, update_idem]
        rw [hg]
        simpa using h
      refine .ifh ?_
      rw [hst]
      cases b
      · exact .seq hp (key _ rfl)
      · exact .seq hp (key _ rfl)

/-! ### Transducers -/

section Transducer

variable {σ : Type}

/-- **The letter read by a transducer.** The first $w_a$ bits of $a$, then the first $w_b$ bits of
$b$, then the first $w_c$ bits of $c$, each `none` beyond the end of its list. -/
def letter (wa wb wc : ℕ) (a b c : List Bool) : List (Option Bool) :=
  (List.range wa).map (a[·]?) ++ (List.range wb).map (b[·]?) ++
    (List.range wc).map (c[·]?)

/-- **A run of a transducer.** `trun δ wa wb wc m q a b c` runs the transducer $\delta$ (from a
state and a letter to a new state and an emitted list) for $m$ steps from state $q$, reading in
each step the next $w_a$, $w_b$ and $w_c$ bits of $a$, $b$ and $c$; it returns the last state and
the concatenation of the emitted lists. -/
def trun (δ : σ → List (Option Bool) → σ × List Bool) (wa wb wc : ℕ) :
    ℕ → σ → List Bool → List Bool → List Bool → σ × List Bool
  | 0, q, _, _, _ => (q, [])
  | m + 1, q, a, b, c =>
    let r := δ q (letter wa wb wc a b c)
    let t := trun δ wa wb wc m r.1 (a.drop wa) (b.drop wb) (c.drop wc)
    (t.1, r.2 ++ t.2)

variable [Fintype σ]

/-- **The leaf of a transducer step.** On the popped bits $bs$ of the state register, whose first
$L$ bits code the letter (latest read bit first) and whose rest codes the state $q$, pushes the
emitted list of $\delta$ reversed onto `out` and the code of the new state onto `st`. -/
noncomputable def leaf (δ : σ → List (Option Bool) → σ × List Bool) (L : ℕ) (st out : R)
    (bs : List Bool) : Cmd R J P :=
  match (dec (bs.drop L) : Option σ) with
  | none => .skip
  | some q =>
    pushR out (δ q (decOpts (bs.take L)).reverse).2 ;;
      pushL st (enc (δ q (decOpts (bs.take L)).reverse).1)

/-- **One transducer step.** Reads $w_a$, $w_b$, $w_c$ bits of the streams $A$, $B$, $C$ (saving
them on $t_A$, $t_B$, $t_C$) and then updates the state register and the output. -/
noncomputable def tBody (δ : σ → List (Option Bool) → σ × List Bool) (wa wb wc : ℕ)
    (A B C tA tB tC st out : R) : Cmd R J P :=
  readW A tA st wa ;; readW B tB st wb ;; readW C tC st wc ;;
    disp st (2 * (wa + wb + wc) + Fintype.card σ) (leaf δ (2 * (wa + wb + wc)) st out)

/-- **A transducer loop.** Runs `tBody` while $A$ is nonempty, then restores the three streams from
their save registers. -/
noncomputable def tdr (δ : σ → List (Option Bool) → σ × List Bool) (wa wb wc : ℕ) (A B C : R)
    (z : Scr R) : Cmd R J P :=
  .whl A true true (tBody δ wa wb wc A B C z.tA z.tB z.tC z.st z.out) ;;
    mv z.tA A ;; mv z.tB B ;; mv z.tC C

/-- **Finishing a transducer.** Pops the code of the state $q$ from `st` and pushes $f(q)$ onto
`res`. -/
noncomputable def finSt (σ : Type) [Fintype σ] (f : σ → List Bool) (st res : R) : Cmd R J P :=
  disp st (Fintype.card σ) fun bs =>
    match (dec bs : Option σ) with
    | none => .skip
    | some q => pushL res (f q)

/-- **Running a transducer.** `runT q₀ δ f wa wb wc A B C res z` writes the code of $q_0$ to the
state register, runs the transducer loop over $A$, $B$, $C$, and pushes $f$ of the last state onto
`res`; the emitted bits are pushed onto `z.out`. -/
noncomputable def runT (q₀ : σ) (δ : σ → List (Option Bool) → σ × List Bool)
    (f : σ → List Bool) (wa wb wc : ℕ) (A B C res : R) (z : Scr R) : Cmd R J P :=
  pushL z.st (enc q₀) ;; tdr δ wa wb wc A B C z ;; finSt σ f z.st res

omit [DecidableEq R] in
private theorem lf_leaf (δ : σ → List (Option Bool) → σ × List Bool) (L : ℕ) (st out : R)
    (bs : List Bool) : LoopFree (leaf δ L st out bs : Cmd R J P) := by
  unfold leaf
  split
  · trivial
  · exact ⟨lf_pushR _ _, lf_pushR _ _⟩

omit [DecidableEq R] in
private theorem dep_leaf (δ : σ → List (Option Bool) → σ × List Bool) (L : ℕ) (st out : R)
    (bs : List Bool) : dep (leaf δ L st out bs : Cmd R J P) ≤ 2 := by
  unfold leaf
  split
  · simp [dep]
  · next q _ =>
    have h1 := dep_pushR (J := J) (P := P) out (δ q (decOpts (bs.take L)).reverse).2
    have h2 := dep_pushR (J := J) (P := P) st (enc (δ q (decOpts (bs.take L)).reverse).1).reverse
    simp only [dep]
    unfold pushL
    omega

private theorem pcr_leaf (x : R) (δ : σ → List (Option Bool) → σ × List Bool) (L : ℕ) (st out : R)
    {E : ℕ} (hE : ∀ q lt, (δ q lt).2.length ≤ E) (bs : List Bool) :
    pcr x (leaf δ L st out bs : Cmd R J P) ≤
      (if out = x then E else 0) + (if st = x then Fintype.card σ else 0) := by
  unfold leaf
  split
  · simp [pcr]
  · next q _ =>
    have := hE q (decOpts (bs.take L)).reverse
    simp only [pcr, pushL, pcr_pushR, List.length_reverse, length_enc]
    split_ifs <;> omega

private theorem run1_leaf (δ : σ → List (Option Bool) → σ × List Bool) (L : ℕ) {st out : R}
    (hso : st ≠ out) (s : Regs R) (bs : List Bool) {q : σ}
    (hq : (dec (bs.drop L) : Option σ) = some q) :
    run1 (leaf δ L st out bs : Cmd R J P) s =
      update (update s out ((δ q (decOpts (bs.take L)).reverse).2.reverse ++ s out)) st
        (enc (δ q (decOpts (bs.take L)).reverse).1 ++ s st) := by
  unfold leaf
  rw [hq]
  simp only [run1, run1_pushR, run1_pushL, update_of_ne hso]

/-- **Letters are heads of the three streams.** -/
theorem letter_eq (wa wb wc : ℕ) (a b c : List Bool) :
    letter wa wb wc a b c = heads wa a ++ heads wb b ++ heads wc c := rfl

/-- **State after the reads of a transducer step.** -/
def rd3 (A B C tA tB tC st : R) (wa wb wc : ℕ) (s : Regs R) : Regs R :=
  update (update (update (update (update (update (update s
    A ((s A).drop wa)) tA (((s A).take wa).reverse ++ s tA))
    B ((s B).drop wb)) tB (((s B).take wb).reverse ++ s tB))
    C ((s C).drop wc)) tC (((s C).take wc).reverse ++ s tC))
    st (((letter wa wb wc (s A) (s B) (s C)).reverse.map optBits).flatten ++ s st)

private theorem run1_reads (wa wb wc : ℕ) {A B C tA tB tC st out : R}
    (hd : [A, B, C, st, tA, tB, tC, out].Nodup) (s : Regs R) :
    run1 (readW C tC st wc : Cmd R J P) (run1 (readW B tB st wb : Cmd R J P)
      (run1 (readW A tA st wa : Cmd R J P) s)) = rd3 A B C tA tB tC st wa wb wc s := by
  nodup_facts hd hd₂
  rw [run1_readW (by rintro rfl; simp_all) (by rintro rfl; simp_all) (by rintro rfl; simp_all),
    run1_readW (by rintro rfl; simp_all) (by rintro rfl; simp_all) (by rintro rfl; simp_all),
    run1_readW (by rintro rfl; simp_all) (by rintro rfl; simp_all) (by rintro rfl; simp_all)]
  funext x
  by_cases hx : x ∈ [A, B, C, tA, tB, tC, st]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [rd3, letter_eq, List.reverse_append, hd, hd₂]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp [rd3, update_apply, hx]

/-- **State after `m` transducer steps.** -/
noncomputable def tEnd (δ : σ → List (Option Bool) → σ × List Bool) (A B C tA tB tC st out : R)
    (wa wb wc m : ℕ) (q : σ) (s : Regs R) : Regs R :=
  update (update (update (update (update (update (update (update s
    A ((s A).drop (wa * m))) tA (((s A).take (wa * m)).reverse ++ s tA))
    B ((s B).drop (wb * m))) tB (((s B).take (wb * m)).reverse ++ s tB))
    C ((s C).drop (wc * m))) tC (((s C).take (wc * m)).reverse ++ s tC))
    st (enc (trun δ wa wb wc m q (s A) (s B) (s C)).1))
    out ((trun δ wa wb wc m q (s A) (s B) (s C)).2.reverse ++ s out)

private theorem run1_tBody (δ : σ → List (Option Bool) → σ × List Bool) (wa wb wc : ℕ)
    {A B C tA tB tC st out : R} (hd : [A, B, C, st, tA, tB, tC, out].Nodup) (s : Regs R)
    {q : σ} (hst : s st = enc q) :
    run1 (tBody δ wa wb wc A B C tA tB tC st out : Cmd R J P) s =
      tEnd δ A B C tA tB tC st out wa wb wc 1 q s := by
  have hreads := run1_reads (J := J) (P := P) wa wb wc hd s
  nodup_facts hd hd₂
  unfold tBody
  simp only [run1]
  rw [hreads]
  obtain ⟨bits, hbits⟩ : ∃ bits,
      bits = ((letter wa wb wc (s A) (s B) (s C)).reverse.map optBits).flatten := ⟨_, rfl⟩
  have hlen : bits.length = 2 * (wa + wb + wc) := by
    rw [hbits, length_flatten_optBits, List.length_reverse, letter_eq, List.length_append,
      List.length_append]
    simp [heads]
  have hS : rd3 A B C tA tB tC st wa wb wc s st = bits ++ enc q := by
    rw [hbits]
    simp only [rd3, update_self, hst]
  rw [run1_disp st _ _ _ (by rw [hS]; simp [hlen])]
  rw [hS]
  have htk : (bits ++ enc q).take (2 * (wa + wb + wc) + Fintype.card σ) = bits ++ enc q :=
    List.take_of_length_le (by simp [hlen])
  have hdr : (bits ++ enc q).drop (2 * (wa + wb + wc) + Fintype.card σ) = [] :=
    List.drop_eq_nil_of_le (by simp [hlen])
  rw [htk, hdr]
  have hq : (dec ((bits ++ enc q).drop (2 * (wa + wb + wc))) : Option σ) = some q := by
    rw [← hlen, List.drop_left]
    exact dec_enc q
  rw [run1_leaf δ _ (by rintro rfl; simp_all) _ _ hq]
  have hlt : (decOpts ((bits ++ enc q).take (2 * (wa + wb + wc)))).reverse =
      letter wa wb wc (s A) (s B) (s C) := by
    rw [← hlen, List.take_left, hbits, decOpts_flatten, List.reverse_reverse]
  rw [hlt]
  funext x
  by_cases hx : x ∈ [A, B, C, tA, tB, tC, st, out]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [tEnd, rd3, trun, hd, hd₂]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp [tEnd, rd3, update_apply, hx]

private theorem tEnd_zero (δ : σ → List (Option Bool) → σ × List Bool) (wa wb wc : ℕ)
    {A B C tA tB tC st out : R} (q : σ) (s : Regs R) (hst : s st = enc q) :
    tEnd δ A B C tA tB tC st out wa wb wc 0 q s = s := by
  funext x
  simp only [tEnd, Nat.mul_zero, List.drop_zero, List.take_zero, List.reverse_nil,
    List.nil_append, trun, ← hst, update_eq_self]

private theorem tEnd_succ (δ : σ → List (Option Bool) → σ × List Bool) (wa wb wc m : ℕ)
    {A B C tA tB tC st out : R} (hd : [A, B, C, st, tA, tB, tC, out].Nodup) (q : σ)
    (s : Regs R) :
    tEnd δ A B C tA tB tC st out wa wb wc m
        (δ q (letter wa wb wc (s A) (s B) (s C))).1 (tEnd δ A B C tA tB tC st out wa wb wc 1 q s) =
      tEnd δ A B C tA tB tC st out wa wb wc (m + 1) q s := by
  nodup_facts hd hd₂
  have ea : ∀ (w : ℕ) (l : List Bool), (l.drop w).drop (w * m) = l.drop (w * (m + 1)) := by
    intro w l
    rw [List.drop_drop]
    congr 1
    ring
  have eb : ∀ (w : ℕ) (l t : List Bool),
      ((l.drop w).take (w * m)).reverse ++ ((l.take w).reverse ++ t) =
        (l.take (w * (m + 1))).reverse ++ t := by
    intro w l t
    rw [show w * (m + 1) = w + w * m by ring, List.take_add, List.reverse_append,
      List.append_assoc]
  funext x
  by_cases hx : x ∈ [A, B, C, tA, tB, tC, st, out]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [tEnd, trun, ea, eb, hd, hd₂]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp [tEnd, update_apply, hx]

private theorem iter_tBody (δ : σ → List (Option Bool) → σ × List Bool) (wa wb wc : ℕ)
    {A B C tA tB tC st out : R} (hd : [A, B, C, st, tA, tB, tC, out].Nodup) :
    ∀ (m : ℕ) (q : σ) (s : Regs R), s st = enc q →
      (run1 (tBody δ wa wb wc A B C tA tB tC st out : Cmd R J P))^[m] s =
        tEnd δ A B C tA tB tC st out wa wb wc m q s
  | 0, q, s, hst => by rw [Function.iterate_zero_apply, tEnd_zero δ wa wb wc q s hst]
  | m + 1, q, s, hst => by
    have hst1 : tEnd δ A B C tA tB tC st out wa wb wc 1 q s st =
        enc (δ q (letter wa wb wc (s A) (s B) (s C))).1 := by
      nodup_facts hd hd₂
      simp [tEnd, trun, hd]
    rw [Function.iterate_succ_apply, run1_tBody δ wa wb wc hd s hst,
      iter_tBody δ wa wb wc hd m _ _ hst1, tEnd_succ δ wa wb wc m hd q s]

private theorem tEnd_at (δ : σ → List (Option Bool) → σ × List Bool) (wa wb wc m : ℕ)
    {A B C tA tB tC st out : R} (hd : [A, B, C, st, tA, tB, tC, out].Nodup) (q : σ)
    (t : Regs R) (x : R) :
    tEnd δ A B C tA tB tC st out wa wb wc m q t x =
      if x = A then (t A).drop (wa * m) else if x = tA then ((t A).take (wa * m)).reverse ++ t tA
      else if x = B then (t B).drop (wb * m)
      else if x = tB then ((t B).take (wb * m)).reverse ++ t tB
      else if x = C then (t C).drop (wc * m)
      else if x = tC then ((t C).take (wc * m)).reverse ++ t tC
      else if x = st then enc (trun δ wa wb wc m q (t A) (t B) (t C)).1
      else if x = out then (trun δ wa wb wc m q (t A) (t B) (t C)).2.reverse ++ t out
      else t x := by
  nodup_facts hd hd₂
  by_cases hx : x ∈ [A, B, C, st, tA, tB, tC, out]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tEnd, hd, hd₂]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp [tEnd, hx]

/-- **Running a loop by an invariant.** If each pass of the body from a state satisfying
`Pr (m + 1)` ends in `F` of it and `Pr m`, and `Pr 0` means the loop condition fails, then the loop
ends in the $m$-fold iterate of `F`. -/
theorem exec_whl_iter {a : R} {c : Cmd R J P} {n : ℕ} (F : Regs R → Regs R)
    (Pr : ℕ → Regs R → Prop)
    (hstep : ∀ m s, Pr (m + 1) s →
      s a ≠ [] ∧ Exec body Ret B (n + 1) c s (F s) ∧ Pr m (F s))
    (hend : ∀ s, Pr 0 s → s a = [] ∧ Fits B n s) :
    ∀ m s, Pr m s → Exec body Ret B n (.whl a true true c) s (F^[m] s)
  | 0, s, h => by
    obtain ⟨ha, hf⟩ := hend s h
    exact .whlF (by rw [ha]; rfl) hf
  | m + 1, s, h => by
    obtain ⟨ha, h1, h2⟩ := hstep m s h
    rw [Function.iterate_succ_apply]
    obtain ⟨b, t, hb⟩ : ∃ b t, s a = b :: t := by
      cases hsa : s a with
      | nil => exact absurd hsa ha
      | cons b t => exact ⟨b, t, rfl⟩
    exact .whlT (by rw [hb]; cases b <;> rfl) h1 (exec_whl_iter F Pr hstep hend m (F s) h2)

private theorem pcr_tBody (x : R) (δ : σ → List (Option Bool) → σ × List Bool) (wa wb wc : ℕ)
    {E : ℕ} (hE : ∀ q lt, (δ q lt).2.length ≤ E) (A B C tA tB tC st out : R) :
    pcr x (tBody δ wa wb wc A B C tA tB tC st out : Cmd R J P) ≤
      (if tA = x then wa else 0) + (if tB = x then wb else 0) + (if tC = x then wc else 0) +
        (if st = x then 2 * (wa + wb + wc) + Fintype.card σ else 0) +
        (if out = x then E else 0) := by
  have h1 := pcr_readW (J := J) (P := P) x A tA st wa
  have h2 := pcr_readW (J := J) (P := P) x B tB st wb
  have h3 := pcr_readW (J := J) (P := P) x C tC st wc
  have h4 := pcr_disp (J := J) (P := P) x st (2 * (wa + wb + wc) + Fintype.card σ)
    (leaf δ (2 * (wa + wb + wc)) st out) (pcr_leaf x δ _ st out hE)
  simp only [tBody, pcr]
  split_ifs at h1 h2 h3 h4 ⊢ <;> omega

omit [DecidableEq R] in
private theorem lf_tBody (δ : σ → List (Option Bool) → σ × List Bool) (wa wb wc : ℕ)
    (A B C tA tB tC st out : R) :
    LoopFree (tBody δ wa wb wc A B C tA tB tC st out : Cmd R J P) :=
  ⟨lf_readW _ _ _ _, lf_readW _ _ _ _, lf_readW _ _ _ _,
    lf_disp _ _ _ fun bs => lf_leaf _ _ _ _ bs⟩

omit [DecidableEq R] in
private theorem dep_tBody (δ : σ → List (Option Bool) → σ × List Bool) (wa wb wc : ℕ)
    (A B C tA tB tC st out : R) :
    dep (tBody δ wa wb wc A B C tA tB tC st out : Cmd R J P) ≤ 3 := by
  have h1 := dep_readW (J := J) (P := P) A tA st wa
  have h2 := dep_readW (J := J) (P := P) B tB st wb
  have h3 := dep_readW (J := J) (P := P) C tC st wc
  have h4 := dep_disp (J := J) (P := P) st (2 * (wa + wb + wc) + Fintype.card σ)
    (leaf δ (2 * (wa + wb + wc)) st out) (fun bs => dep_leaf δ _ st out bs)
  simp only [tBody, dep]
  omega

omit [Fintype σ] in
private theorem length_trun (δ : σ → List (Option Bool) → σ × List Bool) (wa wb wc : ℕ) (m : ℕ)
    (q : σ) (a b c : List Bool) :
    (trun δ wa wb wc (m + 1) q a b c).2.length =
      (δ q (letter wa wb wc a b c)).2.length +
        (trun δ wa wb wc m (δ q (letter wa wb wc a b c)).1 (a.drop wa) (b.drop wb)
          (c.drop wc)).2.length := by
  simp [trun]

/-- **Reading the final state.** `finSt` clears the state register and pushes `f q` onto `res`. -/
theorem exec_finSt {n : ℕ} (f : σ → List Bool) {st res : R} (hsr : st ≠ res) {s : Regs R}
    {q : σ} (hst : s st = enc q) (hn : n + 2 ≤ B) (hs : Bd B s)
    (hres : (s res).length + (f q).length ≤ B) :
    Exec body Ret B n (finSt σ f st res) s (update (update s st []) res (f q ++ s res)) := by
  unfold finSt
  refine exec_disp st (by omega) _ _ s _ (by rw [hst, length_enc]) hs ?_
  rw [hst, List.take_of_length_le (by rw [length_enc]),
    List.drop_eq_nil_of_le (by rw [length_enc]), dec_enc]
  have e : run1 (pushL res (f q) : Cmd R J P) (update s st []) =
      update (update s st []) res (f q ++ s res) := by
    rw [run1_pushL, update_of_ne (Ne.symm hsr)]
  rw [← e]
  refine exec_run1_pcr (pushL res (f q)) (lf_pushR _ _) ?_ fun x => ?_
  · have := dep_pushR (J := J) (P := P) res (f q).reverse
    unfold pushL
    omega
  · unfold pushL
    rw [pcr_pushR, List.length_reverse]
    by_cases hx : res = x
    · subst hx
      simp only [↓reduceIte, update_of_ne (Ne.symm hsr)]
      exact hres
    · simp only [hx, ↓reduceIte, Nat.add_zero]
      by_cases hx' : x = st
      · subst hx'
        simp
      · rw [update_of_ne hx']
        exact hs x

/-- **Effect of `runT`.** Let $A$, $B$, $C$, `res` and the scratch registers other than the
dummies be distinct, those scratch registers empty, $|A| = w_a m$ with $w_a > 0$, $n + 6 \le B$,
every register of $s$ of length at most $B$, and every step emit at most $E$ bits; let the
$(w_a + w_b + w_c) m$ bits read, the emitted bits, twice the width of the state code, three bits
per letter bit and $E$ fit in $B$ together, and the final result fit. Then `runT` runs from $s$ to
$s$ with the reversed emitted list in `z.out` and `res` preceded by $f$ of the last state, where
state and emitted list are `trun δ wa wb wc m q₀ (s A) (s B) (s C)`. -/
theorem exec_runT {n m wa wb wc : ℕ} {s : Regs R} {rA rB rC res : R} {z : Scr R} (q₀ : σ)
    (δ : σ → List (Option Bool) → σ × List Bool) (f : σ → List Bool)
    (hd : [rA, rB, rC, res, z.st, z.tA, z.tB, z.tC, z.out].Nodup)
    (hz : ∀ r ∈ [z.st, z.tA, z.tB, z.tC, z.out], s r = []) (hwa : 0 < wa)
    (hA : (s rA).length = wa * m) (hn : n + 6 ≤ B) (hs : Bd B s) {E : ℕ}
    (hE : ∀ q lt, (δ q lt).2.length ≤ E)
    (hB : (wa + wb + wc) * m + (trun δ wa wb wc m q₀ (s rA) (s rB) (s rC)).2.length +
      2 * Fintype.card σ + 3 * (wa + wb + wc) + E ≤ B)
    (hres : (s res).length + (f (trun δ wa wb wc m q₀ (s rA) (s rB) (s rC)).1).length ≤ B) :
    Exec body Ret B n (runT q₀ δ f wa wb wc rA rB rC res z) s
      (update (update s z.out (trun δ wa wb wc m q₀ (s rA) (s rB) (s rC)).2.reverse) res
        (f (trun δ wa wb wc m q₀ (s rA) (s rB) (s rC)).1 ++ s res)) := by
  have hsub : List.Sublist [rA, rB, rC, z.st, z.tA, z.tB, z.tC, z.out]
      [rA, rB, rC, res, z.st, z.tA, z.tB, z.tC, z.out] :=
    .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
      (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))))))
  have hd8 := List.Nodup.sublist hsub hd
  obtain ⟨hst0, htA0, htB0, htC0, hout0⟩ : s z.st = [] ∧ s z.tA = [] ∧ s z.tB = [] ∧
      s z.tC = [] ∧ s z.out = [] := by
    simpa using hz
  nodup_facts hd hd₂
  obtain ⟨T, hT⟩ : ∃ T, T = (trun δ wa wb wc m q₀ (s rA) (s rB) (s rC)).2.length := ⟨_, rfl⟩
  rw [← hT] at hB
  have hσ : Fintype.card σ ≤ B := by omega
  have hmul : (wa + wb + wc) * m = wa * m + wb * m + wc * m := by ring
  have hwm : wa * m + wb * m + wc * m ≤ B := by omega
  -- writing the initial state
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = update s z.st (enc q₀) := ⟨_, rfl⟩
  have h1 : Exec body Ret B (n + 1) (pushL z.st (enc q₀)) s s₁ := by
    have e : run1 (pushL z.st (enc q₀) : Cmd R J P) s = s₁ := by
      rw [run1_pushL, hst0, List.append_nil, hs₁]
    rw [← e]
    refine exec_run1_pcr _ (lf_pushR _ _) ?_ fun x => ?_
    · have := dep_pushR (J := J) (P := P) z.st (enc q₀).reverse
      unfold pushL
      omega
    · unfold pushL
      rw [pcr_pushR, List.length_reverse, length_enc]
      by_cases hx : z.st = x
      · subst hx
        rw [hst0]
        simp only [↓reduceIte, List.length_nil]
        omega
      · simp only [hx, ↓reduceIte]
        have := hs x
        omega
  have hs₁v : ∀ x, s₁ x = if x = z.st then enc q₀ else s x := by
    intro x
    rw [hs₁, update_apply]
  -- the loop
  let Pr : ℕ → Regs R → Prop := fun j t =>
    Bd B t ∧ (t rA).length = wa * j ∧ (∃ q, t z.st = enc q ∧
      (t z.out).length + (trun δ wa wb wc j q (t rA) (t rB) (t rC)).2.length ≤ T) ∧
      (t z.tA).length + wa * j ≤ wa * m ∧ (t z.tB).length + wb * j ≤ wb * m ∧
      (t z.tC).length + wc * j ≤ wc * m
  have hstep : ∀ j t, Pr (j + 1) t → t rA ≠ [] ∧
      Exec body Ret B (n + 2 + 1) (tBody δ wa wb wc rA rB rC z.tA z.tB z.tC z.st z.out) t
        (run1 (tBody δ wa wb wc rA rB rC z.tA z.tB z.tC z.st z.out : Cmd R J P) t) ∧
      Pr j (run1 (tBody δ wa wb wc rA rB rC z.tA z.tB z.tC z.st z.out : Cmd R J P) t) := by
    rintro j t ⟨hb, hlen, ⟨q, hq, hout⟩, hta, htb, htc⟩
    have hFt : run1 (tBody δ wa wb wc rA rB rC z.tA z.tB z.tC z.st z.out : Cmd R J P) t =
        tEnd δ rA rB rC z.tA z.tB z.tC z.st z.out wa wb wc 1 q t :=
      run1_tBody δ wa wb wc hd8 t hq
    have hl := length_trun δ wa wb wc j q (t rA) (t rB) (t rC)
    rw [Nat.mul_succ] at hlen hta htb htc
    refine ⟨fun h => ?_, ?_, ?_⟩
    · rw [h] at hlen
      simp only [List.length_nil] at hlen
      omega
    · refine exec_run1_pcr _ (lf_tBody _ _ _ _ _ _ _ _ _ _ _ _) ?_ fun x => ?_
      · have := dep_tBody (J := J) (P := P) δ wa wb wc rA rB rC z.tA z.tB z.tC z.st z.out
        omega
      · have hp := pcr_tBody (J := J) (P := P) x δ wa wb wc hE rA rB rC z.tA z.tB z.tC z.st
          z.out
        have hbx := hb x
        by_cases hx : x = z.tA ∨ x = z.tB ∨ x = z.tC ∨ x = z.st ∨ x = z.out
        · have hp' : pcr x (tBody δ wa wb wc rA rB rC z.tA z.tB z.tC z.st z.out : Cmd R J P) ≤
              3 * (wa + wb + wc) + Fintype.card σ + E :=
            hp.trans (by split_ifs <;> omega)
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · rw [hq, length_enc]
            omega
          · omega
        · simp only [not_or] at hx
          have e1 : ¬ z.tA = x := fun h => hx.1 h.symm
          have e2 : ¬ z.tB = x := fun h => hx.2.1 h.symm
          have e3 : ¬ z.tC = x := fun h => hx.2.2.1 h.symm
          have e4 : ¬ z.st = x := fun h => hx.2.2.2.1 h.symm
          have e5 : ¬ z.out = x := fun h => hx.2.2.2.2 h.symm
          simp only [e1, e2, e3, e4, e5, ↓reduceIte, Nat.add_zero] at hp
          omega
    · rw [hFt]
      have hv := tEnd_at δ wa wb wc 1 hd8 q t
      have htrun1 : trun δ wa wb wc 1 q (t rA) (t rB) (t rC) =
          ((δ q (letter wa wb wc (t rA) (t rB) (t rC))).1,
            (δ q (letter wa wb wc (t rA) (t rB) (t rC))).2) := by
        simp [trun]
      refine ⟨fun x => ?_, ?_, ⟨(δ q (letter wa wb wc (t rA) (t rB) (t rC))).1, ?_, ?_⟩, ?_, ?_,
        ?_⟩
      · have hbx := hb x
        rw [hv x, htrun1]
        split_ifs with c1 c2 c3 c4 c5 c6 c7 c8
        · have := hb rA
          simp only [List.length_drop]
          omega
        · simp only [List.length_append, List.length_reverse, List.length_take, Nat.mul_one]
          omega
        · have := hb rB
          simp only [List.length_drop]
          omega
        · simp only [List.length_append, List.length_reverse, List.length_take, Nat.mul_one]
          omega
        · have := hb rC
          simp only [List.length_drop]
          omega
        · simp only [List.length_append, List.length_reverse, List.length_take, Nat.mul_one]
          omega
        · rw [length_enc]
          exact hσ
        · simp only [List.length_append, List.length_reverse]
          omega
        · exact hbx
      · rw [hv]
        simp only [↓reduceIte, List.length_drop, Nat.mul_one]
        omega
      · rw [hv, htrun1]
        simp only [hd, hd₂, ↓reduceIte]
      · rw [hv, hv, hv, hv, htrun1]
        simp only [hd, hd₂, ↓reduceIte, Nat.mul_one, List.length_append, List.length_reverse]
        omega
      · rw [hv]
        simp only [hd₂, ↓reduceIte, Nat.mul_one, List.length_append, List.length_reverse,
          List.length_take]
        omega
      · rw [hv]
        simp only [hd₂, ↓reduceIte, Nat.mul_one, List.length_append, List.length_reverse,
          List.length_take]
        omega
      · rw [hv]
        simp only [hd₂, ↓reduceIte, Nat.mul_one, List.length_append, List.length_reverse,
          List.length_take]
        omega
  have hend : ∀ t, Pr 0 t → t rA = [] ∧ Fits B (n + 2) t := by
    rintro t ⟨hb, hlen, -⟩
    exact ⟨List.length_eq_zero_iff.mp (by simpa using hlen), by omega, hb⟩
  have hP1 : Pr m s₁ := by
    refine ⟨?_, ?_, ⟨q₀, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hs₁]
      exact hs.update _ (by rw [length_enc]; exact hσ)
    · rw [hs₁v]
      simp only [hd, ↓reduceIte]
      exact hA
    · rw [hs₁v]
      simp only [↓reduceIte]
    · rw [hs₁v, hs₁v, hs₁v, hs₁v]
      simp only [hd, hd₂, ↓reduceIte, hout0, List.length_nil, Nat.zero_add]
      omega
    · rw [hs₁v]
      simp only [hd₂, ↓reduceIte, htA0, List.length_nil, Nat.zero_add]
      exact le_refl _
    · rw [hs₁v]
      simp only [hd₂, ↓reduceIte, htB0, List.length_nil, Nat.zero_add]
      exact le_refl _
    · rw [hs₁v]
      simp only [hd₂, ↓reduceIte, htC0, List.length_nil, Nat.zero_add]
      exact le_refl _
  have h2 := exec_whl_iter (body := body) (Ret := Ret) (B := B) (a := rA)
    (run1 (tBody δ wa wb wc rA rB rC z.tA z.tB z.tC z.st z.out : Cmd R J P)) Pr hstep hend m s₁
    hP1
  have hiter : (run1 (tBody δ wa wb wc rA rB rC z.tA z.tB z.tC z.st z.out : Cmd R J P))^[m] s₁ =
      tEnd δ rA rB rC z.tA z.tB z.tC z.st z.out wa wb wc m q₀ s₁ :=
    iter_tBody δ wa wb wc hd8 m q₀ s₁ (by rw [hs₁, update_self])
  rw [hiter] at h2
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = tEnd δ rA rB rC z.tA z.tB z.tC z.st z.out wa wb wc m q₀ s₁ :=
    ⟨_, rfl⟩
  rw [← hs₂] at h2
  have e₁A : s₁ rA = s rA := by rw [hs₁v]; simp only [hd, ↓reduceIte]
  have e₁B : s₁ rB = s rB := by rw [hs₁v]; simp only [hd, ↓reduceIte]
  have e₁C : s₁ rC = s rC := by rw [hs₁v]; simp only [hd, ↓reduceIte]
  have hA' : (s rA).drop (wa * m) = [] := List.drop_eq_nil_of_le (by omega)
  have hA'' : (s rA).take (wa * m) = s rA := List.take_of_length_le (by omega)
  have hs₂v : ∀ x, s₂ x = if x = rA then [] else if x = z.tA then (s rA).reverse else
      if x = rB then (s rB).drop (wb * m) else if x = z.tB then ((s rB).take (wb * m)).reverse
      else if x = rC then (s rC).drop (wc * m) else if x = z.tC then ((s rC).take (wc * m)).reverse
      else if x = z.st then enc (trun δ wa wb wc m q₀ (s rA) (s rB) (s rC)).1
      else if x = z.out then (trun δ wa wb wc m q₀ (s rA) (s rB) (s rC)).2.reverse else s x := by
    intro x
    rw [hs₂, tEnd_at δ wa wb wc m hd8 q₀ s₁ x, e₁A, e₁B, e₁C, hA', hA'']
    by_cases hx : x = z.st
    · subst hx
      simp only [hd, hd₂, ↓reduceIte]
    · rw [hs₁v z.tA, hs₁v z.tB, hs₁v z.tC, hs₁v z.out, hs₁v x]
      simp only [hd₂, hx, ↓reduceIte, htA0, htB0, htC0, hout0, List.append_nil]
  have hb₂ : Bd B s₂ := by
    intro x
    rw [hs₂v x]
    split_ifs
    · simp
    · simp only [List.length_reverse]
      exact hs rA
    · have := hs rB
      simp only [List.length_drop]
      omega
    · simp only [List.length_reverse, List.length_take]
      omega
    · have := hs rC
      simp only [List.length_drop]
      omega
    · simp only [List.length_reverse, List.length_take]
      omega
    · rw [length_enc]
      exact hσ
    · simp only [List.length_reverse]
      omega
    · exact hs x
  -- restoring the streams
  obtain ⟨s₃, hs₃⟩ : ∃ s₃, s₃ = update (update s₂ z.tA []) rA ((s₂ z.tA).reverse ++ s₂ rA) :=
    ⟨_, rfl⟩
  obtain ⟨s₄, hs₄⟩ : ∃ s₄, s₄ = update (update s₃ z.tB []) rB ((s₃ z.tB).reverse ++ s₃ rB) :=
    ⟨_, rfl⟩
  obtain ⟨s₅, hs₅⟩ : ∃ s₅, s₅ = update (update s₄ z.tC []) rC ((s₄ z.tC).reverse ++ s₄ rC) :=
    ⟨_, rfl⟩
  have hs₃v : ∀ x, s₃ x = if x = rA then s rA else if x = z.tA then [] else s₂ x := by
    intro x
    rw [hs₃]
    simp [update_apply, hs₂v, hd₂]
  have hs₄v : ∀ x, s₄ x = if x = rB then s rB else if x = z.tB then [] else s₃ x := by
    intro x
    rw [hs₄]
    simp [update_apply, hs₃v, hs₂v, hd, hd₂]
  have hs₅v : ∀ x, s₅ x = if x = rC then s rC else if x = z.tC then [] else s₄ x := by
    intro x
    rw [hs₅]
    simp [update_apply, hs₄v, hs₃v, hs₂v, hd, hd₂]
  have hfinal : ∀ x, s₅ x = if x = z.st then enc (trun δ wa wb wc m q₀ (s rA) (s rB) (s rC)).1
      else if x = z.out then (trun δ wa wb wc m q₀ (s rA) (s rB) (s rC)).2.reverse else s x := by
    intro x
    rw [hs₅v, hs₄v, hs₃v, hs₂v]
    by_cases hx : x ∈ [rA, rB, rC, z.st, z.tA, z.tB, z.tC, z.out]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hd, hd₂, htA0, htB0, htC0]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp [hx]
  have hb₃ : Bd B s₃ := by
    intro x
    rw [hs₃v]
    split_ifs
    · exact hs rA
    · simp
    · exact hb₂ x
  have hb₄ : Bd B s₄ := by
    intro x
    rw [hs₄v]
    split_ifs
    · exact hs rB
    · simp
    · exact hb₃ x
  have hb₅ : Bd B s₅ := by
    intro x
    rw [hs₅v]
    split_ifs
    · exact hs rC
    · simp
    · exact hb₄ x
  have h3 := exec_mv (body := body) (Ret := Ret) (n := n + 2) (s := s₂) (a := z.tA) (b := rA)
    (fun h => by simp [h] at hd) (by omega) hb₂ (by rw [← hs₃]; exact hb₃)
  rw [← hs₃] at h3
  have h4 := exec_mv (body := body) (Ret := Ret) (n := n + 2) (s := s₃) (a := z.tB) (b := rB)
    (fun h => by simp [h] at hd) (by omega) hb₃ (by rw [← hs₄]; exact hb₄)
  rw [← hs₄] at h4
  have h5 := exec_mv (body := body) (Ret := Ret) (n := n + 1) (s := s₄) (a := z.tC) (b := rC)
    (fun h => by simp [h] at hd) (by omega) hb₄ (by rw [← hs₅]; exact hb₅)
  rw [← hs₅] at h5
  have h6 := exec_finSt (body := body) (Ret := Ret) (n := n) f (st := z.st) (res := res)
    (fun h => by simp [h] at hd) (s := s₅) (q := (trun δ wa wb wc m q₀ (s rA) (s rB) (s rC)).1)
    (by rw [hfinal]; simp) (by omega) hb₅
    (by rw [hfinal]; simp only [hd, ↓reduceIte]; exact hres)
  have hfin : update (update s₅ z.st []) res (f (trun δ wa wb wc m q₀ (s rA) (s rB) (s rC)).1 ++
      s₅ res) = update (update s z.out (trun δ wa wb wc m q₀ (s rA) (s rB) (s rC)).2.reverse) res
        (f (trun δ wa wb wc m q₀ (s rA) (s rB) (s rC)).1 ++ s res) := by
    funext x
    by_cases h1 : x = res
    · subst h1
      simp [hfinal, hd]
    · by_cases h2 : x = z.st
      · subst h2
        simp [hfinal, hd, hd₂, hst0]
      · simp [update_apply, hfinal, h1, h2]
  rw [hfin] at h6
  exact .seq h1 (.seq (.seq h2 (.seq h3 (.seq h4 h5))) h6)

end Transducer

/-! ### Determinism -/

/-- **Commands without oracle calls or procedures.** -/
def NoCall : Cmd R J P → Prop
  | .skip => True
  | .push _ _ => True
  | .pop _ => True
  | .seq c d => NoCall c ∧ NoCall d
  | .ifh _ c d e => NoCall c ∧ NoCall d ∧ NoCall e
  | .whl _ _ _ c => NoCall c
  | .proc _ => False
  | .call _ _ _ => False

omit [DecidableEq R] in
/-- **A choice of calls-free commands is calls-free.** -/
theorem noCall_pick {c d e : Cmd R J P} (h1 : NoCall c) (h2 : NoCall d) (h3 : NoCall e) :
    ∀ o : Option Bool, NoCall (pick c d e o)
  | none => h1
  | some false => h2
  | some true => h3

private theorem Exec.det_aux {n : ℕ} {c : Cmd R J P} {s s₁ : Regs R}
    (h₁ : Exec body Ret B n c s s₁) : ∀ {s₂}, NoCall c → Exec body Ret B n c s s₂ → s₁ = s₂ := by
  induction h₁ with
  | skip _ =>
    intro s₂ _ h₂
    cases h₂
    rfl
  | push _ =>
    intro s₂ _ h₂
    cases h₂
    rfl
  | pop _ =>
    intro s₂ _ h₂
    cases h₂
    rfl
  | seq _ _ ih1 ih2 =>
    intro s₂ hc h₂
    cases h₂ with
    | seq h1 h2 => exact ih2 hc.2 ((ih1 hc.1 h1) ▸ h2)
  | ifh _ ih =>
    intro s₂ hc h₂
    cases h₂ with
    | ifh h => exact ih (noCall_pick hc.1 hc.2.1 hc.2.2 _) h
  | whlT hcond _ _ ih1 ih2 =>
    intro s₂ hc h₂
    cases h₂ with
    | whlT _ h1 h2 => exact ih2 hc ((ih1 hc h1) ▸ h2)
    | whlF hcond' _ =>
      rw [hcond] at hcond'
      cases hcond'
  | whlF hcond _ =>
    intro s₂ _ h₂
    cases h₂ with
    | whlT hcond' _ _ =>
      rw [hcond] at hcond'
      cases hcond'
    | whlF _ _ => rfl
  | proc _ _ =>
    intro s₂ hc _
    exact (hc : False).elim
  | call _ _ =>
    intro s₂ hc _
    exact (hc : False).elim

/-- **Determinism.** A command without oracle calls or procedures has at most one final state from
each initial state and depth. -/
theorem Exec.det {n : ℕ} {c : Cmd R J P} {s s₁ s₂ : Regs R} (hc : NoCall c)
    (h₁ : Exec body Ret B n c s s₁) (h₂ : Exec body Ret B n c s s₂) : s₁ = s₂ :=
  Exec.det_aux h₁ hc h₂

omit [DecidableEq R] in
/-- **Loop-free commands make no calls.** -/
theorem noCall_of_loopFree : ∀ c : Cmd R J P, LoopFree c → NoCall c
  | .skip, _ => trivial
  | .push _ _, _ => trivial
  | .pop _, _ => trivial
  | .seq c d, h => ⟨noCall_of_loopFree c h.1, noCall_of_loopFree d h.2⟩
  | .ifh _ a b c, h =>
    ⟨noCall_of_loopFree a h.1, noCall_of_loopFree b h.2.1, noCall_of_loopFree c h.2.2⟩
  | .whl _ _ _ _, h => (h : False).elim
  | .proc _, h => (h : False).elim
  | .call _ _ _, h => (h : False).elim

omit [DecidableEq R] in
/-- **`pushes` makes no calls.** -/
theorem noCall_pushes (c : Bool) : ∀ ps : List (R × Option Bool), NoCall (pushes ps c : Cmd R J P)
  | [] => trivial
  | (_, _) :: ps => ⟨trivial, noCall_pushes c ps⟩

omit [DecidableEq R] in
/-- **`popPush` makes no calls.** -/
theorem noCall_popPush (a : R) (ps : List (R × Option Bool)) :
    NoCall (popPush a ps : Cmd R J P) :=
  ⟨trivial, ⟨trivial, noCall_pushes false ps⟩, ⟨trivial, noCall_pushes true ps⟩⟩

omit [DecidableEq R] in
/-- **`mv` makes no calls.** -/
theorem noCall_mv (a b : R) : NoCall (mv a b : Cmd R J P) := noCall_popPush a _

omit [DecidableEq R] in
/-- **`clr` makes no calls.** -/
theorem noCall_clr (a : R) : NoCall (clr a : Cmd R J P) := noCall_popPush a _

omit [DecidableEq R] in
/-- **`fill` makes no calls.** -/
theorem noCall_fill (b : Bool) (wid z y : R) : NoCall (fill b wid z y : Cmd R J P) :=
  ⟨noCall_mv _ _, noCall_popPush _ _⟩

omit [DecidableEq R] in
private theorem lf_finSt (σ : Type) [Fintype σ] (f : σ → List Bool) (st res : R) :
    LoopFree (finSt σ f st res : Cmd R J P) := by
  unfold finSt
  refine lf_disp _ _ _ fun bs => ?_
  split
  · trivial
  · exact lf_pushR _ _

omit [DecidableEq R] in
/-- **`runT` makes no calls.** -/
theorem noCall_runT {σ : Type} [Fintype σ] (q₀ : σ) (δ : σ → List (Option Bool) → σ × List Bool)
    (f : σ → List Bool) (wa wb wc : ℕ) (A B C res : R) (z : Scr R) :
    NoCall (runT q₀ δ f wa wb wc A B C res z : Cmd R J P) :=
  ⟨noCall_of_loopFree _ (lf_pushR _ _),
    ⟨noCall_of_loopFree (tBody δ wa wb wc A B C z.tA z.tB z.tC z.st z.out)
        (lf_tBody _ _ _ _ _ _ _ _ _ _ _ _),
      noCall_mv _ _, noCall_mv _ _, noCall_mv _ _⟩,
    noCall_of_loopFree _ (lf_finSt _ _ _ _)⟩

end Cslib.Complexity.ConfigGraph
