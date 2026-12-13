/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Sublists
import Mathlib.Tactic

/-! # Recovering the previous-occurrence chain behind a distorted prefix meter -/

@[expose] public section
namespace SubseqMeter
open Finset

/-- **A previous-occurrence code has one outgoing continuation per old position.**
At step i, just before reading position i plus one, a zero code means a new
letter. A positive code is the one-based position of its most recent previous
occurrence. Thus each positive code is used at most once in the finite row.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed words. The anonymous code convention is local. Defined here. -/
def valid (p : Nat → Nat) (n : Nat) := (∀ i < n,p i ≤ i) ∧
  ∀ i < n, ∀ j < n, 0 < p i → p i = p j → i = j

/-- **The length-weighted prefix meter makes one addition and removes the duplicate bucket.**
An empty word has total one. For a new letter, append it to every previous
subsequence with the known length weight. For a repeated letter remove the
same weighted bucket from just before its preceding occurrence. Prefix totals
are rational and the finite code uses zero for a first occurrence.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
words and subsequences. The weighted meter is local. Defined here. -/
def clock (q : ℚ) (p : Nat → Nat) (D : Nat → ℚ) (n : Nat) := D 0 = 1 ∧
  ∀ i < n,D (i+1) = (1+q)*D i-q*(if p i = 0 then 0 else D (p i-1))

private theorem increasing {p D n q} (pos : 0 < q) (h : valid p n) (c : clock q p D n) :
    ∀ j ≤ n, 0 < D j ∧ ∀ i < j,D i < D j := by
  intro j; induction j with
  | zero => simp [c.1]
  | succ j ih =>
    intro le; have bound:=h.1 j (by omega); obtain ⟨positive,grow⟩:=ih (by omega)
    have step:=c.2 j (by omega); have rise : D j < D (j+1) := by
      by_cases new : p j = 0
      · simp only [new,ite_true] at step; nlinarith [mul_pos pos positive]
      · simp only [new,ite_false] at step; have u:=grow (p j-1) (by omega)
        nlinarith [mul_pos pos (sub_pos.mpr u)]
    exact ⟨positive.trans rise,fun i l => by rcases Nat.lt_succ_iff_lt_or_eq.mp l with l|rfl
                                             · exact (grow i l).trans rise
                                             · exact rise⟩

/-- **At most one choice at the second letter can obstruct affine recovery of the whole code.**
At least two positions are observed. Both finite anonymous previous-occurrence
codes follow the weighted update at the same strictly positive rational length
weight. Each instrument has its own strictly positive rational gain and its
own unrestricted floor. Only nonempty prefix totals are measured, position by
position. If both second letters have the same novelty status, all codes and
both calibrations agree. Otherwise one code reuses its first position and the
other starts a fresh letter at the second position; thereafter both always
repeat the immediately preceding letter. Thus a constant word and a distinct
singleton first letter followed by a constant suffix are the only rival
partitions of positions, up to renaming letters.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word positions. The affine-prefix alias classification is local. Proved here. -/
theorem identify (n : Nat) (length : 2 ≤ n) (q f g F G : ℚ) (qp : 0 < q)
    (gp : 0 < g) (Gp : 0 < G) (p P : Nat → Nat) (D E : Nat → ℚ)
    (pv : valid p n) (Pv : valid P n) (d : clock q p D n) (e : clock q P E n)
    (obs : ∀ i, 0 < i → i ≤ n → f + g * D i = F + G * E i) :
    (p 1 = P 1 → f = F ∧ g = G ∧ ∀ i < n,p i = P i) ∧
      (p 1 ≠ P 1 → ((p 1 = 0 ∧ P 1 = 1) ∨ (p 1 = 1 ∧ P 1 = 0)) ∧
        ∀ i, 2 ≤ i → i < n → p i = i ∧ P i = i) := by
  have bounds := pv.1; have bounds' := Pv.1
  have up:=increasing qp pv d; have up':=increasing qp Pv e
  have z : p 0 = 0 := by have :=bounds 0 (by omega); omega
  have z' : P 0 = 0 := by have :=bounds' 0 (by omega); omega
  have v := d.2 0 (by omega); have V := e.2 0 (by omega)
  simp only [z,z',ite_true,d.1,e.1,mul_zero,sub_zero,mul_one] at v V
  have first:=obs 1 (by omega) (by omega); rw [v,V] at first
  let tag:=fun (f g : ℚ) (D : Nat → ℚ) (j : Nat) => if j = 0 then f else f+g*D (j-1)
  have previous i (l : 0 < i) (r : i < n) : tag f g D (p i) = tag F G E (P i) := by
    have a:=d.2 i r; have b:=e.2 i r; have c:=obs i l (by omega)
    have k:=obs (i+1) (by omega) (by omega)
    dsimp [tag]; split_ifs at a b ⊢ <;> apply mul_left_cancel₀ qp.ne' <;>
      linear_combination ((1+q)*c - k + g*a - G*b)
  have t1:=previous 1 (by omega) (by omega); have u1:=bounds 1 (by omega)
  have v1:=bounds' 1 (by omega)
  have separate (A B : Nat) (a : A ≤ n) (b : B ≤ n) (eq : tag f g D A = tag f g D B) : A = B := by
    by_contra ne
    have aPos:=mul_pos gp (up (A-1) (by omega)).1
    have bPos:=mul_pos gp (up (B-1) (by omega)).1
    by_cases za : A=0
    · have nz : B≠0 := by omega
      simp only [tag,za,nz,ite_true,ite_false] at eq; linarith
    by_cases zb : B=0
    · simp only [tag,za,zb,ite_true,ite_false] at eq; linarith
    simp only [tag,za,zb,ite_false] at eq
    rcases lt_or_gt_of_ne ne with l|l
    · have r:=(up (B-1) (by omega)).2 (A-1) (by omega); nlinarith [mul_pos gp (sub_pos.mpr r)]
    · have r:=(up (A-1) (by omega)).2 (B-1) (by omega); nlinarith [mul_pos gp (sub_pos.mpr r)]
  constructor
  · intro eq; have cal : f = F ∧ g = G := by
      have either : p 1 = 0 ∨ p 1 = 1 := by omega
      rcases either with h|h <;> have k:=eq.symm.trans h <;>
        simp only [tag,h,k,ite_true,ite_false,Nat.one_ne_zero,Nat.sub_self,d.1,e.1,mul_one] at t1
      · subst F; have s:=mul_left_cancel₀ (by linarith : 1+q ≠ 0) (by linarith : (1+q)*g = (1+q)*G)
        exact ⟨rfl,s⟩
      · have s:=mul_left_cancel₀ qp.ne' (by linarith : q*g = q*G); exact ⟨by linarith,s⟩
    obtain ⟨rfl,rfl⟩:=cal; refine ⟨rfl,rfl,?_⟩; intro i im
    by_cases empty : i = 0; · subst i; omega
    apply separate _ _ ((bounds i im).trans im.le) ((bounds' i im).trans im.le)
    rw [previous i (by omega) im]; dsimp [tag]; split_ifs with new; · rfl
    by_cases base : P i = 1
    · rw [base]; simp [d.1,e.1]
    · exact (obs (P i-1) (by omega) (by have :=bounds' i im; omega)).symm
  · intro ne; have diff : (p 1 = 0 ∧ P 1 = 1) ∨ (p 1 = 1 ∧ P 1 = 0) := by omega
    refine ⟨diff,?_⟩
    have low (i : Nat) (l : 2 ≤ i) (r : i < n) : 2 ≤ p i ∧ 2 ≤ P i := by
      have tagEq:=previous i (by omega) r
      let Y:=f+g*D 1; have YE : Y = F+G*E 1 := obs 1 (by omega) (by omega)
      have upperA (k : Nat) (kl : 2 ≤ k) (ku : k ≤ n) : Y ≤ tag f g D k := by
        have h : D 1 ≤ D (k-1) := by rcases (show 1 ≤ k-1 by omega).eq_or_lt with a|a
                                     · exact le_of_eq (congrArg D a)
                                     · exact ((up _ (by omega)).2 _ a).le
        simpa [Y,tag,show k ≠ 0 by omega] using
          add_le_add_left (mul_le_mul_of_nonneg_left h gp.le) f
      have upperB (k : Nat) (kl : 2 ≤ k) (ku : k ≤ n) : Y ≤ tag F G E k := by
        have h : E 1 ≤ E (k-1) := by rcases (show 1 ≤ k-1 by omega).eq_or_lt with a|a
                                     · exact le_of_eq (congrArg E a)
                                     · exact ((up' _ (by omega)).2 _ a).le
        rw [YE]; simpa [tag,show k ≠ 0 by omega] using
          add_le_add_left (mul_le_mul_of_nonneg_left h Gp.le) F
      have a0 : tag f g D 0 = f := rfl; have a1 : tag f g D 1 = f+g := by simp [tag,d.1]
      have b0 : tag F G E 0 = F := rfl; have b1 : tag F G E 1 = F+G := by simp [tag,e.1]
      have aa : f+g < Y := by dsimp [Y]; rw [v]; nlinarith [mul_pos gp qp]
      have bb : F+G < Y := by rw [YE,V]; nlinarith [mul_pos Gp qp]
      have pi:=bounds i r; have Pi:=bounds' i r
      have noA : p 1 = 1 → p i ≠ 1 := by
        intro u k; have :=pv.2 i r 1 (by omega) (by omega) (k.trans u.symm); omega
      have noB : P 1 = 1 → P i ≠ 1 := by
        intro u k; have :=Pv.2 i r 1 (by omega) (by omega) (k.trans u.symm); omega
      rcases diff with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at t1 <;>
        rcases le_or_gt 2 (p i) with l₁|l₁ <;> rcases le_or_gt 2 (P i) with l₂|l₂ <;>
        first | exact ⟨l₁,l₂⟩ | (have ax:=upperA (p i); have bx:=upperB (P i); grind)
    intro i l r; induction i using Nat.strong_induction_on with
    | ind i ih =>
      have force (v : Nat → Nat) (val : valid v n) (lower : 2 ≤ v i)
          (earlier : ∀ j, 2 ≤ j → j < i → v j = j) : v i = i := by
        have ub:=val.1 i r; by_contra neq; let j:=v i; have e:=earlier j lower (by dsimp [j]; omega)
        have h:=val.2 i r j (by dsimp [j]; omega) (by omega) (by change j = v j; omega)
        dsimp [j] at h; omega
      exact ⟨force p pv (low i l r).1 (fun j l₁ l₂ => (ih j l₂ l₁ (by omega)).1),
        force P Pv (low i l r).2 (fun j l₁ l₂ => (ih j l₂ l₁ (by omega)).2)⟩

/-- **The prefix of a word is stored with the newest position first.**
A word supplies a letter at every natural index. Take only the first specified
number of positions, reversing their order so a new letter can be prepended.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
word positions. The reversed prefix is local. Defined here. -/
def before {A : Type*} (w : Nat → A) : Nat → List A
  | 0 => []
  | i+1 => w i::before w i

/-- **The occurrence register is zero until its letter first appears.**
On a finite prefix, return the one-based position of the most recent occurrence
of a named letter, or zero if it has not occurred. The alphabet need not be finite.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
letter positions. The prefix occurrence register is local. Defined here. -/
def last {A : Type*} [DecidableEq A] (w : Nat → A) : Nat → A → Nat
  | 0,_ => 0
  | i+1,a => if a = w i then i+1 else last w i a

private theorem history {A : Type*} [DecidableEq A] (w : Nat → A) (t : Nat) (a : A) :
    last w t a ≤ t ∧ (0 < last w t a → w (last w t a-1) = a) ∧
      ∀ j < t, w j = a → j+1 ≤ last w t a := by
  induction t with
  | zero => simp [last]
  | succ t ih =>
    dsimp only [last]; split_ifs with h
    · simp [h]; omega
    · refine ⟨by omega,ih.2.1,?_⟩; intro j lt eq; by_cases e : j = t
      · exact False.elim (h (by simpa [e] using eq.symm))
      · exact ih.2.2 j (by omega) eq

private def deck {A : Type*} [DecidableEq A] (l : List A) := l.sublists.toFinset
private def wt {A : Type*} (q : ℚ) (S : Finset (List A)) := ∑ s ∈ S,q ^ s.length
private def headed {A : Type*} [DecidableEq A] (l : List A) (a : A) :=
  (deck l).filter (fun s => s.head?=some a)

/-- **The actual finite set of distinct scattered subwords obeys the anonymous meter.**
Read the first n positions of any word on an alphabet with decidable equality.
At each prefix count each distinct subsequence once with weight q to its
length, including the empty subsequence with weight one. The finite deck can
be stored in reverse order because reversing all selected positions is a
bijection. The actual previous-occurrence codes are valid and these weighted
values satisfy the clock for every rational weight, including zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes give
positions in a word. The link from actual subword sets to the calibrated trace is local.
Proved here. -/
theorem subwords {A : Type*} [DecidableEq A] (w : Nat → A) (q : ℚ) (n : Nat) :
    let p:=fun i => last w i (w i)
    let D:=fun i => ∑ s ∈ (before w i).sublists.toFinset,q ^ s.length
    valid p n ∧ clock q p D n := by
  intro p D
  have seen (l : List A) (a : A) : headed (a::l) a = (deck l).image (a::·) := by
    ext s; cases s with
    | nil => simp [headed]
    | cons b s =>
      simp only [headed, deck, mem_filter, List.mem_toFinset, List.mem_sublists,
        List.sublist_cons_iff, List.cons.injEq, ↓existsAndEq, and_true, List.head?_cons,
        Option.some.injEq, mem_image, exists_eq_right_right]; constructor
      · rintro ⟨h,rfl⟩; rcases h with old|⟨e,h⟩
        · exact ⟨(List.sublist_cons_self _ _).trans old,rfl⟩
        · exact ⟨h,rfl⟩
      · rintro ⟨h,rfl⟩; exact ⟨Or.inr ⟨rfl,h⟩,rfl⟩
  have other (l : List A) (a b : A) (ne : a ≠ b) : headed (a::l) b = headed l b := by
    ext s; cases s with
    | nil => simp [headed]
    | cons c s => simp [headed,deck,List.mem_sublists,List.sublist_cons_iff]; aesop
  have outside (l : List A) (a : A) : (deck (a::l)).filter (fun s => s.head?≠some a)=
      (deck l).filter (fun s => s.head?≠some a) := by
    ext s; cases s with
    | nil => simp [deck,List.mem_sublists]
    | cons c s => simp [deck,List.mem_sublists,List.sublist_cons_iff]; tauto
  have bucket (l : List A) (a : A) : wt q (headed (a::l) a) = q*wt q (deck l) := by
    rw [seen]; dsimp [wt]; rw [sum_image (fun _ _ _ _ h => (List.cons.inj h).2),mul_sum]
    apply sum_congr rfl; intro s _; simp [pow_succ,mul_comm]
  have atClock i a : wt q (headed (before w i) a) =
      q*(if last w i a = 0 then 0 else D (last w i a-1)) := by
    induction i with
    | zero =>
      have nil : headed ([] : List A) a=∅ := by ext s; cases s <;> simp [headed,deck]
      rw [before,nil]; simp [wt,last]
    | succ i ih =>
      by_cases eq : a = w i
      · subst a; rw [before,bucket]; simp [last,D,wt,deck]
      · rw [before,other _ _ _ (Ne.symm eq),ih]; simp [last,eq]
  have code : valid p n := by
    refine ⟨fun i _ => (history w i (w i)).1,?_⟩; intro i _ j _ pos eq
    have ch : w i = w j := by
      have pos' : 0 < p j := eq ▸ pos
      have a:=(history w i (w i)).2.1 pos; have b:=(history w j (w j)).2.1 pos'
      change p i = p j at eq; change w (p i-1) = w i at a; change w (p j-1) = w j at b; grind
    rcases lt_trichotomy i j with l|l|l
    · have h:=(history w j (w j)).2.2 i l ch; have b : p i ≤ i := (history w i (w i)).1
      change i+1 ≤ p j at h; omega
    · exact l
    · have h:=(history w i (w i)).2.2 j l ch.symm; have b:=(history w j (w j)).1
      change j+1 ≤ p i at h; change p j ≤ j at b; omega
  refine ⟨code,by simp [D,before],?_⟩; intro i _
  let l:=before w i; let a:=w i
  let remainder:=fun V : Finset (List A) => V.filter (fun s => s.head?≠some a)
  have split (v : List A) : wt q (headed v a)+wt q (remainder (deck v)) = wt q (deck v) :=
    sum_filter_add_sum_filter_not ..
  have old:=split l; have new:=split (a::l); rw [bucket] at new
  have same : remainder (deck (a::l)) = remainder (deck l) := outside l a
  rw [same] at new; have dup:=atClock i a
  change wt q (deck (a::l)) = (1+q)*wt q (deck l)-q*(if p i = 0 then 0 else D (p i-1))
  change wt q (headed l a) = q*(if p i = 0 then 0 else D (p i-1)) at dup
  linear_combination new.symm+old-dup

private def name (p : Nat → Nat) (i : Nat) : Nat :=
  if h : 0 < p i ∧ p i ≤ i then name p (p i-1) else i
termination_by i
decreasing_by omega

/-- **Every valid previous-occurrence chain is realized by an actual word on natural labels.**
On a finite row with the stated pointer bounds, no positive predecessor can
be used twice. Assigning fresh letters as needed realizes every such code,
without making a second assumption about the order of its chains.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies letters and indices. The realizing word is local. Proved here. -/
theorem realize (p : Nat → Nat) (n : Nat) (ok : valid p n) :
    ∃ w : Nat → Nat, ∀ i < n, last w i (w i) = p i := by
  let w:=name p; have le i : w i ≤ i := by
    induction i using Nat.strong_induction_on with
    | ind i ih => dsimp [w]; rw [name]; split_ifs with h; · exact (ih _ (by omega)).trans (by omega)
                  · rfl
  have both (i : Nat) (lim : i ≤ n) : (∀ j < i,last w j (w j) = p j) ∧
      ∀ j < i,(∀ u < i,p u ≠ j+1) → last w i (w j) = j+1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨old,live⟩:=ih (by omega); have bound:=ok.1 i (by omega)
      have here : last w i (w i) = p i := by
        by_cases z : p i = 0
        · have e : w i = i := by dsimp [w]; rw [name]; simp [z]
          rw [z,e]; by_contra! ne; have hist:=history w i i; have eq:=hist.2.1 (by omega)
          have b:=le (last w i i-1); omega
        · have eq : w i = w (p i-1) := by
            change name p i = _; rw [name]; simp [Nat.pos_of_ne_zero z,bound,w]
          rw [eq,live _ (by omega)]; · omega
          intro u ui hit; have h:=ok.2 i (by omega) u (by omega) (by omega) (by omega); omega
      constructor
      · intro j l; rcases Nat.lt_succ_iff_lt_or_eq.mp l with h|rfl; · exact old j h
        exact here
      · intro j l no; rcases Nat.lt_succ_iff_lt_or_eq.mp l with h|rfl
        · have e:=live j h (fun u l => no u (by omega)); rw [last]
          split_ifs with same; · rw [same,here] at e; exact False.elim (no i (by omega) e)
          exact e
        · simp [last]
  exact ⟨w,(both n le_rfl).1⟩

/-- **Testing two normalizations and bounded integer pointers decides prefix-meter feasibility.**
At least two nonempty prefix readings are supplied, with a known positive
rational length weight. Choose whether the second letter is new. The first
increment fixes the trial gain and the first reading then fixes the floor.
The empty prefix has normalized value one. Check positivity of the gain and
try only finite tables of pointer values between zero and the row length.
These two finite tests decide exact feasibility with unknown rational floor
and positive gain. No bound on the number of different letter names is imposed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
finite prefixes. The two-normalization feasibility test is local. Proved here. -/
theorem check (n : Nat) (size : 2 ≤ n) (q : ℚ) (qp : 0 < q) (Y : Nat → ℚ) :
    let G:=fun b : Bool => (Y 2-Y 1)/(if b then q*(1+q) else q*q)
    let F:=fun b => Y 1-G b*(1+q)
    let E:=fun b i => if i = 0 then 1 else (Y i-F b)/G b
    let extend:=fun (v : Fin n → Fin (n+1)) (i : Nat) => if h : i < n then (v ⟨i,h⟩).val else 0
    (∃ p D f g, 0 < g ∧ valid p n ∧ clock q p D n ∧ ∀ i,0 < i → i ≤ n → Y i = f+g*D i) ↔
      ∃ b : Bool, 0 < G b ∧ ∃ v : Fin n → Fin (n+1),
        valid (extend v) n ∧ clock q (extend v) (E b) n := by
  intro G F E extend; constructor
  · rintro ⟨p,D,f,g,gp,val,raw,read⟩
    let b:=decide (p 1 = 0); have z : p 0 = 0 := by have :=val.1 0 (by omega); omega
    have d1 : D 1=1+q := by simpa [z,raw.1] using raw.2 0 (by omega)
    have d2:=raw.2 1 (by omega); have h1:=read 1 (by omega) (by omega)
    have h2:=read 2 (by omega) (by omega)
    have gfit : G b = g := by
      dsimp [G,b]; by_cases zero : p 1 = 0
      · simp only [zero,decide_true,ite_true] at *; apply (div_eq_iff (by positivity)).mpr
        linear_combination h2-h1+g*d2+g*q*d1
      · have one : p 1 = 1 := by have :=val.1 1 (by omega); omega
        simp only [one,Nat.one_ne_zero,decide_false,Bool.false_eq_true,ite_false,
          Nat.sub_self,raw.1,mul_one] at d2 ⊢
        apply (div_eq_iff (by positivity)).mpr
        linear_combination h2-h1+g*d2+g*q*d1
    have fee : F b = f := by dsimp [F]; rw [gfit,h1,d1]; ring
    have norm (i : Nat) (l : i ≤ n) : E b i = D i := by
      dsimp [E]; split_ifs with zero
      · subst i; exact raw.1.symm
      · rw [fee,gfit,read i (by omega) l]; field_simp; ring
    let v:=fun i : Fin n => (⟨p i,by have :=val.1 i i.isLt; omega⟩ : Fin (n+1))
    have same i (l : i < n) : extend v i = p i := by simp [extend,v,l]
    refine ⟨b,gfit ▸ gp,v,⟨fun i l => same i l ▸ val.1 i l,?_⟩,norm 0 (by omega) |>.trans raw.1,?_⟩
    · intro i l j t pz eq; rw [same i l] at pz eq; rw [same j t] at eq; exact val.2 _ l _ t pz eq
    · intro i l; rw [same i l,norm _ (by omega),norm _ (by omega),
        norm _ (by have :=val.1 i l; omega)]
      exact raw.2 i l
  · rintro ⟨b,gp,v,val,c⟩; refine ⟨_,_,F b,G b,gp,val,c,?_⟩; intro i pos _
    simp [E,pos.ne']; field_simp; ring

end SubseqMeter
