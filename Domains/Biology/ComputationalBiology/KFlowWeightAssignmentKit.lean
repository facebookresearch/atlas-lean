/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
public import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify

/-!
# Bit-stack statements for the k-Flow Weight Assignment verifier

Statements on machines whose stacks all hold `Bool` and whose state is a `Bool`, with bounded runs,
complementing the comparisons and moves of the GRAPH COLORING verifier
(`MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification`):

* `Rch M B l S l' S'`: from label `l` and stacks `S` the machine reaches `l'` and `S'` within `B`
  steps, from every state;
* `clr`: empty a stack;
* `peekB`: branch on whether a stack is empty, and on its top bit;
* `incS`: add a carry bit to the binary number (least significant bit first) on a stack, by ripple
  carry (`SSVerify.incB`), writing the reversed result onto a buffer;
* `addS`: add the payload of the frame on top of a stack to the binary number on another stack
  (`SSVerify.addB`), writing the reversed result onto a buffer and the frame onto a second buffer.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.KFlowWeightAssignment.Kit

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification
open Cslib.Complexity.Karp.SSVerify

variable {K Λ : Type} [DecidableEq K] {M : Λ → TM2.Stmt (fun _ : K => Bool) Λ Bool}

/-! ## Reaching -/

/- From label `l` and stacks `S`, the machine reaches label `l'` and stacks `S'` within `B`
steps, from every state. -/
def Rch (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ Bool) (B : ℕ) (l : Λ) (S : Stk K) (l' : Λ)
    (S' : Stk K) : Prop :=
  ∀ v, ∃ v', RunLe M B ⟨some l, v, S⟩ ⟨some l', v', S'⟩

theorem Rch.trans {B₁ B₂ : ℕ} {l₁ l₂ l₃ : Λ} {S₁ S₂ S₃ : Stk K} (h₁ : Rch M B₁ l₁ S₁ l₂ S₂)
    (h₂ : Rch M B₂ l₂ S₂ l₃ S₃) : Rch M (B₁ + B₂) l₁ S₁ l₃ S₃ := fun v => by
  obtain ⟨v₁, r₁⟩ := h₁ v
  obtain ⟨v₂, r₂⟩ := h₂ v₁
  exact ⟨v₂, r₁.trans r₂⟩

theorem Rch.mono {B B' : ℕ} {l l' : Λ} {S S' : Stk K} (h : Rch M B l S l' S') (hB : B ≤ B') :
    Rch M B' l S l' S' := fun v => by
  obtain ⟨v', r⟩ := h v
  exact ⟨v', r.mono hB⟩

theorem Rch.refl (l : Λ) (S : Stk K) : Rch M 0 l S l S := fun v => ⟨v, RunLe.refl 0 _⟩

theorem Rch.of_eq {B : ℕ} {l l' l'' : Λ} {S S' S'' : Stk K} (h : Rch M B l S l' S')
    (hl : l' = l'') (hS : S' = S'') : Rch M B l S l'' S'' := hl ▸ hS ▸ h

theorem Rch.of_run {n : ℕ} {l l' : Λ} {S S' : Stk K}
    (h : ∀ v, ∃ v', Run M n ⟨some l, v, S⟩ ⟨some l', v', S'⟩) : Rch M n l S l' S' := fun v => by
  obtain ⟨v', r⟩ := h v
  exact ⟨v', r.le le_rfl⟩

/-! ## Moves -/

theorem moveAll_rch {self next : Λ} {a b : K} (hp : M self = moveAll a b self next) (hab : a ≠ b)
    (S : Stk K) :
    Rch M ((S a).length + 1) self S next (update (update S a []) b ((S a).reverse ++ S b)) :=
  Rch.of_run fun v => moveAll_run hp hab v S

theorem mvBlk_rch {self next : Λ} {a b : K} (hp : M self = mvBlk a b self next) (hab : a ≠ b)
    {q rest : List Bool} {S : Stk K} (hS : S a = delimit q ++ rest) :
    Rch M (q.length + 1) self S next (update (update S a rest) b ((delimit q).reverse ++ S b)) :=
  Rch.of_run fun v => mvBlk_run hp hab q rest v S hS

/- Read the framed block on top of `a`, pushing its payload, reversed, onto `b`. -/
abbrev readB (a b : K) (self good bad : Λ) : TM2.Stmt (fun _ : K => Bool) Λ Bool :=
  Cslib.Complexity.FramedCNF.Block.read a b (fun x => some x) id self good bad

theorem readB_rch {self good bad : Λ} {a b : K} (hp : M self = readB a b self good bad)
    (hab : a ≠ b) {q rest : List Bool} {S : Stk K} (hS : S a = delimit q ++ rest) :
    Rch M (q.length + 1) self S good (update (update S a rest) b (q.reverse ++ S b)) := by
  intro v
  obtain ⟨S', r, ha, hb, hk⟩ := Cslib.Complexity.FramedCNF.Block.run_delimit (M := M) hp hab id
    (fun _ => rfl) q rest v S (by simpa using hS)
  refine ⟨false, r.le le_rfl |>.mono le_rfl |> fun h => ?_⟩
  have : S' = update (update S a rest) b (q.reverse ++ S b) := by
    funext k
    by_cases hkb : k = b
    · subst hkb; simpa using hb
    · by_cases hka : k = a
      · subst hka; simp [ha, hkb]
      · simp [hk k hka hkb, hka, hkb]
  exact this ▸ h

/-! ## Clearing and peeking -/

/- Pop every symbol of `a`. -/
def clr (a : K) (self next : Λ) : TM2.Stmt (fun _ : K => Bool) Λ Bool :=
  .peek a (fun _ o => o.isSome) <| .branch id
    (.pop a (fun _ _ => false) <| .goto fun _ => self) (.goto fun _ => next)

theorem clr_rch {self next : Λ} {a : K} (hp : M self = clr a self next) :
    ∀ (S : Stk K), Rch M ((S a).length + 1) self S next (update S a []) := by
  intro S
  generalize hl : S a = l
  induction l generalizing S with
  | nil =>
    apply Rch.of_run
    intro v
    refine ⟨S a |>.head?.isSome, Run.single ?_⟩
    have : update S a [] = S := by rw [← hl]; simp
    simp [hp, clr, TM2.stepAux, hl, this]
  | cons x l ih =>
    have h₁ : Rch M 1 self S self (update S a l) := Rch.of_run fun v =>
      ⟨false, Run.single (by simp [hp, clr, TM2.stepAux, hl])⟩
    have h₂ := ih (update S a l) (by simp)
    have := h₁.trans h₂
    simp only [update_idem] at this
    exact this.mono (by simp; omega)

/- Go to `onT` or `onF` by the top bit of `a`, and to `onE` if `a` is empty. -/
def peekB (a : K) (onT onF onE : Λ) : TM2.Stmt (fun _ : K => Bool) Λ Bool :=
  .peek a (fun _ o => o.isSome) <| .branch id
    (.peek a (fun _ o => o.getD false) <| .branch id (.goto fun _ => onT) (.goto fun _ => onF))
    (.goto fun _ => onE)

theorem peekB_rch {self onT onF onE : Λ} {a : K} (hp : M self = peekB a onT onF onE)
    (S : Stk K) :
    Rch M 1 self S (match S a with | [] => onE | b :: _ => if b then onT else onF) S := by
  apply Rch.of_run
  intro v
  cases h : S a with
  | nil => exact ⟨false, Run.single (by simp [hp, peekB, TM2.stepAux, h])⟩
  | cons b l =>
    cases b
    · exact ⟨false, Run.single (by simp [hp, peekB, TM2.stepAux, h])⟩
    · exact ⟨true, Run.single (by simp [hp, peekB, TM2.stepAux, h])⟩

/-! ## Increment and addition -/

/- One round of adding the carry `c` to the number on `a`, writing the reversed result onto `b`;
`back` follows the last round. -/
def incS (a b : K) (self : Bool → Λ) (back : Λ) (c : Bool) :
    TM2.Stmt (fun _ : K => Bool) Λ Bool :=
  .peek a (fun _ o => o.isSome) <| .branch id
    (.pop a (fun _ o => o.getD false) <| .push b (fun x => x ^^ c) <|
      .goto fun x => self (x && c))
    (if c then .push b (fun _ => true) (.goto fun _ => back) else .goto fun _ => back)

theorem incS_rch {self : Bool → Λ} {back : Λ} {a b : K}
    (hp : ∀ c, M (self c) = incS a b self back c) (hab : a ≠ b) :
    ∀ (u : List Bool) (c : Bool) (S : Stk K), S a = u →
      Rch M (u.length + 1) (self c) S back
        (update (update S a []) b ((incB c u).reverse ++ S b)) := by
  intro u
  induction u with
  | nil =>
    intro c S hS
    apply Rch.of_run
    intro v
    refine ⟨false, Run.single ?_⟩
    cases c
    · have e : update (update S a []) b ((incB false []).reverse ++ S b) = S := by
        funext k; by_cases hkb : k = b
        · subst hkb; simp [incB]
        · by_cases hka : k = a
          · subst hka; simp [hS, hkb]
          · simp [hka, hkb]
      simp [hp, incS, TM2.stepAux, hS, e]
    · have e : update (update S a []) b ((incB true []).reverse ++ S b) =
          update S b (true :: S b) := by
        funext k; by_cases hkb : k = b
        · subst hkb; simp [incB]
        · by_cases hka : k = a
          · subst hka; simp [hS, hkb]
          · simp [hka, hkb]
      simp [hp, incS, TM2.stepAux, hS, e]
  | cons x u ih =>
    intro c S hS
    have h₁ : Rch M 1 (self c) S (self (x && c)) (update (update S a u) b ((x ^^ c) :: S b)) :=
      Rch.of_run fun v => ⟨x, Run.single (by simp [hp, incS, TM2.stepAux, hS, hab.symm])⟩
    have h₂ := ih (x && c) (update (update S a u) b ((x ^^ c) :: S b)) (by simp [hab])
    refine (h₁.trans h₂).of_eq rfl ?_ |>.mono (by simp; omega)
    funext k
    by_cases hkb : k = b
    · subst hkb; simp [incB]
    · by_cases hka : k = a
      · subst hka; simp [hkb]
      · simp [hka, hkb]

/- One round of adding the payload of the frame on top of `w` to the number on `a` with carry
`c`: read the frame's marker into `aq`, and for a payload bit continue at `addX c bw`. At the
terminator, add the carry to the rest of `a` (`incS`). -/
def addS (w aq : K) (addX : Bool → Bool → Λ) (inc : Bool → Λ) (c : Bool) :
    TM2.Stmt (fun _ : K => Bool) Λ Bool :=
  .pop w (fun _ o => o.getD false) <| .push aq id <| .branch id
    (.pop w (fun _ o => o.getD false) <| .push aq id <| .branch id
      (.goto fun _ => addX c true) (.goto fun _ => addX c false))
    (.goto fun _ => inc c)

/- With payload bit `bw` and carry `c`, add the next bit of `a`, writing it onto `b`. -/
def addXS (a b : K) (add : Bool → Λ) (c bw : Bool) : TM2.Stmt (fun _ : K => Bool) Λ Bool :=
  .pop a (fun _ o => o.getD false) <| .push b (fun x => x ^^ bw ^^ c) <|
    .goto fun x => add (carry x bw c)

theorem addS_rch {add inc : Bool → Λ} {addX : Bool → Bool → Λ} {back : Λ} {a w b aq : K}
    (hadd : ∀ c, M (add c) = addS w aq addX inc c)
    (hx : ∀ c bw, M (addX c bw) = addXS a b add c bw)
    (hinc : ∀ c, M (inc c) = incS a b inc back c)
    (hab : a ≠ b) (haw : a ≠ w) (haq : a ≠ aq) (hwb : w ≠ b) (hwq : w ≠ aq) (hbq : b ≠ aq) :
    ∀ (q : List Bool) (u rest : List Bool) (c : Bool) (S : Stk K), S a = u →
      S w = delimit q ++ rest →
      Rch M (2 * q.length + u.length + 2) (add c) S back
        (update (update (update (update S a []) w rest) b ((addB c u q).reverse ++ S b)) aq
          ((delimit q).reverse ++ S aq)) := by
  intro q
  induction q with
  | nil =>
    intro u rest c S hu hw
    have h₁ : Rch M 1 (add c) S (inc c) (update (update S w rest) aq (false :: S aq)) :=
      Rch.of_run fun v => ⟨false, Run.single (by simp [hadd, addS, TM2.stepAux, hw, delimit,
        hwq, hwq.symm])⟩
    have h₂ := incS_rch hinc hab u c (update (update S w rest) aq (false :: S aq))
      (by simp [haw, haq, hu])
    refine (h₁.trans h₂).of_eq rfl ?_ |>.mono (by simp; omega)
    funext k
    simp only [update_apply]
    by_cases h₁ : k = aq <;> by_cases h₂ : k = b <;> by_cases h₃ : k = w <;>
      by_cases h₄ : k = a <;> subst_vars <;> simp_all [addB, delimit]
  | cons bw q ih =>
    intro u rest c S hu hw
    let S₁ := update (update S w (delimit q ++ rest)) aq (bw :: true :: S aq)
    have h₁ : Rch M 1 (add c) S (addX c bw) S₁ := Rch.of_run fun v => ⟨bw, Run.single (by
      cases bw <;>
      · simp only [hadd, addS, TM2.stepAux, hw, delimit, List.cons_append, List.head?_cons,
          Option.getD_some, List.tail_cons, id, S₁]
        simp only [update_self, update_of_ne hwq, List.head?_cons, Option.getD_some,
          List.tail_cons, Bool.cond_true, Bool.cond_false,
          TM2.Cfg.mk.injEq, true_and]
        funext k
        simp only [update_apply]
        split_ifs <;> simp_all)⟩
    let S₂ := update (update S₁ a u.tail) b ((u.headD false ^^ bw ^^ c) :: S₁ b)
    have h₂ : Rch M 1 (addX c bw) S₁ (add (carry (u.headD false) bw c)) S₂ :=
      Rch.of_run fun v => ⟨u.headD false, Run.single (by
        cases u <;> simp [hx, addXS, TM2.stepAux, S₁, S₂, haw, haq, hu, hab.symm])⟩
    have h₃ := ih u.tail rest (carry (u.headD false) bw c) S₂
      (by simp [S₂, S₁, hab]) (by simp [S₂, S₁, hwb, haw.symm, hwq])
    refine ((h₁.trans h₂).trans h₃).of_eq rfl ?_ |>.mono (by
      cases u <;> simp <;> omega)
    funext k
    simp only [update_apply, S₂, S₁]
    by_cases h₁ : k = aq <;> by_cases h₂ : k = b <;> by_cases h₃ : k = w <;>
      by_cases h₄ : k = a <;> subst_vars <;> simp_all [addB, delimit]

/-! ## Conditional segments -/

/- From label `l` and stacks `S`, within `B` steps, the machine reaches `l'` with stacks `S'` if
`c` holds, and the rejecting label `no` (with some stacks) otherwise. -/
def Seg (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ Bool) (no : Λ) (B : ℕ) (l : Λ) (S : Stk K)
    (c : Bool) (l' : Λ) (S' : Stk K) : Prop :=
  ∃ S'', Rch M B l S (if c then l' else no) S'' ∧ (c = true → S'' = S')

theorem Seg.of_rch {no : Λ} {B : ℕ} {l l' : Λ} {S S' : Stk K} (h : Rch M B l S l' S') :
    Seg M no B l S true l' S' := ⟨S', by simpa using h, fun _ => rfl⟩

theorem Seg.mono {no : Λ} {B B' : ℕ} {l l' : Λ} {S S' : Stk K} {c : Bool}
    (h : Seg M no B l S c l' S') (hB : B ≤ B') : Seg M no B' l S c l' S' := by
  obtain ⟨S'', r, hS⟩ := h
  exact ⟨S'', r.mono hB, hS⟩

theorem Seg.trans {no : Λ} {B₁ B₂ : ℕ} {l₁ l₂ l₃ : Λ} {S₁ S₂ S₃ : Stk K} {c₁ c₂ : Bool}
    (h₁ : Seg M no B₁ l₁ S₁ c₁ l₂ S₂) (h₂ : c₁ = true → Seg M no B₂ l₂ S₂ c₂ l₃ S₃) :
    Seg M no (B₁ + B₂) l₁ S₁ (c₁ && c₂) l₃ S₃ := by
  obtain ⟨S', r₁, hS₁⟩ := h₁
  cases c₁ with
  | false => exact ⟨S', by simpa using r₁.mono (Nat.le_add_right B₁ B₂), by simp⟩
  | true =>
    obtain ⟨S'', r₂, hS₂⟩ := h₂ rfl
    rw [hS₁ rfl] at r₁
    simp only [ite_true] at r₁
    exact ⟨S'', by simpa using r₁.trans r₂, by simpa using hS₂⟩

theorem Seg.of_eq {no : Λ} {B : ℕ} {l l' : Λ} {S S' : Stk K} {c c' : Bool}
    (h : Seg M no B l S c l' S') (hc : c = c') : Seg M no B l S c' l' S' := hc ▸ h

theorem Seg.stk {no : Λ} {B : ℕ} {l l' : Λ} {S S' S'' : Stk K} {c : Bool}
    (h : Seg M no B l S c l' S') (hS : S' = S'') : Seg M no B l S c l' S'' := hS ▸ h

/- A test that leads to `next` exactly when `c` holds and to `no` otherwise, stacks unchanged. -/
theorem Seg.of_test {no next : Λ} {B : ℕ} {l : Λ} {S : Stk K} {c : Bool}
    (h : Rch M B l S (if c then next else no) S) : Seg M no B l S c next S :=
  ⟨S, h, fun _ => rfl⟩

/- Read the frame on top of `c` into the empty stack `h` through the empty buffer `q`. -/
theorem take_rch {l₁ l₂ next bad : Λ} {c h q : K} (hp₁ : M l₁ = readB c q l₁ l₂ bad)
    (hp₂ : M l₂ = moveAll q h l₂ next) (hcq : c ≠ q) (hqh : q ≠ h) (hch : c ≠ h)
    {p rest : List Bool} {S : Stk K} (hS : S c = delimit p ++ rest) (hq : S q = [])
    (hh : S h = []) : Rch M (2 * p.length + 2) l₁ S next (update (update S c rest) h p) := by
  have h₁ := readB_rch hp₁ hcq hS
  have h₂ := moveAll_rch hp₂ hqh (update (update S c rest) q (p.reverse ++ S q))
  refine (h₁.trans h₂).of_eq rfl ?_ |>.mono (by simp [hq]; omega)
  funext k
  simp only [update_apply]
  by_cases h₁ : k = h <;> by_cases h₂ : k = q <;> by_cases h₃ : k = c <;> subst_vars <;>
    simp_all

theorem eqHB_seg {self next no : Λ} {r₁ r₂ : Bool → Λ} {h u sh su : K}
    (hp : M self = eqHB h u sh su self (r₁ true) (r₁ false))
    (h₁ : ∀ o, M (r₁ o) = moveAll sh h (r₁ o) (r₂ o))
    (h₂ : ∀ o, M (r₂ o) = moveAll su u (r₂ o) (if o then next else no))
    (hd : Distinct4 h u sh su) {q p rest : List Bool} {S : Stk K} (hu : S u = delimit q ++ rest)
    (hh : S h = p) (hsh : S sh = []) (hsu : S su = []) :
    Seg M no (4 * q.length + 5) self S (decide (p = q)) next S := by
  apply Seg.of_test
  intro v
  exact eqHB_test (out := fun o => if o then next else no) hp h₁ h₂ hd hu hh hsh hsu v

theorem eqHB_ne_seg {self next no : Λ} {r₁ r₂ : Bool → Λ} {h u sh su : K}
    (hp : M self = eqHB h u sh su self (r₁ true) (r₁ false))
    (h₁ : ∀ o, M (r₁ o) = moveAll sh h (r₁ o) (r₂ o))
    (h₂ : ∀ o, M (r₂ o) = moveAll su u (r₂ o) (if o then no else next))
    (hd : Distinct4 h u sh su) {q p rest : List Bool} {S : Stk K} (hu : S u = delimit q ++ rest)
    (hh : S h = p) (hsh : S sh = []) (hsu : S su = []) :
    Seg M no (4 * q.length + 5) self S (!decide (p = q)) next S := by
  apply Seg.of_test
  intro v
  obtain ⟨v', r⟩ := eqHB_test (out := fun o => if o then no else next) hp h₁ h₂ hd hu hh hsh hsu v
  exact ⟨v', by by_cases hpq : p = q <;> simpa [hpq] using r⟩

theorem ltRaw_seg {next no : Λ} {self r₁ r₂ : Bool → Λ} {h u sh su : K}
    (hp : ∀ f, M (self f) = ltRaw h u sh su self r₁ f)
    (h₁ : ∀ o, M (r₁ o) = moveAll sh h (r₁ o) (r₂ o))
    (h₂ : ∀ o, M (r₂ o) = moveAll su u (r₂ o) (if o then next else no))
    (hd : Distinct4 h u sh su) {p q : List Bool} {S : Stk K} (hh : S h = p) (hu : S u = q)
    (hsh : S sh = []) (hsu : S su = []) :
    Seg M no (3 * p.length + 5) (self false) S (ltSer false p q) next S := by
  apply Seg.of_test
  intro v
  exact ltRaw_test (out := fun o => if o then next else no) hp h₁ h₂ hd hh hu hsh hsu v

theorem eqRaw_seg {self next no : Λ} {r₁ r₂ : Bool → Λ} {h u sh su : K}
    (hp : M self = eqRaw h u sh su self (r₁ true) (r₁ false))
    (h₁ : ∀ o, M (r₁ o) = moveAll sh h (r₁ o) (r₂ o))
    (h₂ : ∀ o, M (r₂ o) = moveAll su u (r₂ o) (if o then next else no))
    (hd : Distinct4 h u sh su) {p q : List Bool} {S : Stk K} (hh : S h = p) (hu : S u = q)
    (hsh : S sh = []) (hsu : S su = []) :
    Seg M no (3 * p.length + 5) self S (decide (p = q)) next S := by
  apply Seg.of_test
  intro v
  exact eqRaw_test (out := fun o => if o then next else no) hp h₁ h₂ hd hh hu hsh hsu v

theorem encodeNat_eq_iff (a b : ℕ) :
    Computability.encodeNat a = Computability.encodeNat b ↔ a = b :=
  ⟨fun h => by simpa using congrArg Computability.decodeNat h, fun h => h ▸ rfl⟩

theorem decide_encodeNat (a b : ℕ) :
    decide (Computability.encodeNat a = Computability.encodeNat b) = (a == b) := by
  by_cases h : a = b <;> simp [h, encodeNat_eq_iff]

/- The top bit of the frame of `n` is set exactly when `n` is not zero. -/
theorem delimit_encodeNat_head (n : ℕ) (rest : List Bool) :
    ∃ r, delimit (Computability.encodeNat n) ++ rest = (n != 0) :: r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨rest, rfl⟩
  · obtain ⟨b, l, hl⟩ := List.exists_cons_of_ne_nil (show Computability.encodeNat n ≠ [] by
      intro h
      have h' := congrArg Computability.decodeNat h
      rw [Computability.decode_encodeNat] at h'
      have : Computability.decodeNat [] = 0 := rfl
      omega)
    exact ⟨b :: (delimit l ++ rest), by simp [hl, delimit, Nat.pos_iff_ne_zero.1 hn]⟩

end Domains.Biology.ComputationalBiology.KFlowWeightAssignment.Kit
