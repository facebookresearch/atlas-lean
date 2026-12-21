/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # Persistent live memory for a type-fair bit reader -/

@[expose] public section
namespace ExtractorClock
open Finset Matrix Polynomial

private def pay (b : Bool) (x : Option Bool) := x.or (some b)
private def merge (z o : List (Option Bool)) :=
  if none ∈ z ∧ none ∈ o then z.map (pay false) ++ o.map (pay true) else z ++ o

/-- **One prefix bank reuses all previously emitted bits when passing to a longer clock.**
Within a length and a Hamming weight, list the zero-last continuations before the one-last
continuations, starting with one unresolved empty input. If both predecessor groups have an
unresolved input, resolve those two groups' live entries to opposite labels. Otherwise carry
the entries over. A previously emitted label remains fixed. Impossible weight classes are empty.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies successive random
bits. The coherent typewise bank is local. Defined here. -/
def bank : ℕ → ℕ → List (Option Bool)
  | 0,k => if k = 0 then [none] else []
  | n + 1,0 => bank n 0
  | n + 1,k + 1 =>
    let z:=bank n (k + 1); let o:=bank n k
    if none ∈ z ∧ none ∈ o then
      z.map (fun x => x.or (some false)) ++ o.map (fun x => x.or (some true))
    else z ++ o

private theorem paid (b v : Bool) (l : List (Option Bool)) :
    (l.map (pay b)).count (some v) = l.count (some v) + (if b = v then l.count none else 0) ∧
    (l.map (pay b)).count none = 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases x with
    | none => cases b <;> cases v <;> simp_all [pay] <;> omega
    | some u => cases b <;> cases v <;> cases u <;> simp_all [pay] <;> omega

private theorem bucket (n k : ℕ) :
    (bank n k).length = n.choose k ∧ (bank n k).count none ≤ 1 ∧
      (bank n k).count (some false) = (bank n k).count (some true) := by
  induction n generalizing k with
  | zero => cases k <;> simp [bank]
  | succ n ih =>
    cases k with
    | zero => simpa [bank] using ih 0
    | succ k =>
      let z:=bank n (k + 1); let o:=bank n k
      obtain ⟨zl,zu,ze⟩:=ih (k + 1); obtain ⟨ol,ou,oe⟩:=ih k
      change z.length= _ at zl; change o.length = _ at ol
      change z.count none ≤ 1 at zu; change o.count none ≤ 1 at ou
      change z.count _ = z.count _ at ze; change o.count _ = o.count _ at oe
      change (merge z o).length = _ ∧ (merge z o).count none ≤ 1 ∧
        (merge z o).count (some false) = (merge z o).count (some true)
      dsimp only [merge]; split_ifs with live
      · have zp:=List.count_pos_iff.mpr live.1; have op:=List.count_pos_iff.mpr live.2
        have a:=paid false false z; have b:=paid false true z
        have c:=paid true false o; have d:=paid true true o
        simp only [List.length_append,List.length_map,List.count_append,
          Nat.choose_succ_succ,Nat.succ_eq_add_one]
        simp only [Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,add_zero] at a b c d
        omega
      · have zero : z.count none = 0 ∨ o.count none = 0 := by
          by_cases hz : none ∈ z
          · exact Or.inr (List.count_eq_zero.mpr (fun ho => live ⟨hz,ho⟩))
          · exact Or.inl (List.count_eq_zero.mpr hz)
        simp only [List.length_append,List.count_append,
          Nat.choose_succ_succ,Nat.succ_eq_add_one]; omega

private theorem three (l : List (Option Bool)) :
    l.count none + l.count (some false) + l.count (some true) = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x with
    | none => simp; omega
    | some v => cases v <;> simp <;> omega

/-- **A fair labelling of a class leaves at least the parity of its size unresolved.** If a list
of optional bits has as many entries `some false` as `some true`, then its number of entries
`none` has the parity of its length, and so is at least its length modulo two.

Source: proved here. -/
theorem fair_count_none_ge (l : List (Option Bool))
    (fair : l.count (some false) = l.count (some true)) :
    l.count none % 2 = l.length % 2 ∧ l.length % 2 ≤ l.count none := by
  have h := three l
  omega

/-- **The one growing bank attains the typewise fairness and live minima at every deadline.**
Among all prefixes of a given length with exactly the given number of ones, the bank reports
equally many zeros and ones and leaves exactly the parity of the class size unresolved; by
`fair_count_none_ge`, no fair labelling of the class leaves fewer. The
bank is shared by all lengths. In a child group, an already resolved entry at a given offset
in its parent is retained at the corresponding child offset. No separate resampling or choice
of a new fixed-length allocation is needed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite random
inputs. The coherent attainment statement is local. Proved here. -/
theorem coherent (n k : ℕ) :
    (bank n k).length = n.choose k ∧ (bank n k).count (some false) = (bank n k).count (some true) ∧
    (bank n k).count none = n.choose k % 2 ∧
    let z:=bank n (k + 1); let o:=bank n k; let next:=bank (n + 1) (k + 1)
    (∀ i (hi : i < z.length) b, z[i]=some b → next[i]?=some (some b)) ∧
    (∀ i (hi : i < o.length) b, o[i]=some b → next[z.length + i]?=some (some b)) := by
  obtain ⟨len,small,eq⟩:=bucket n k; have total:=three (bank n k)
  refine ⟨len,eq,by omega,?_⟩
  let z:=bank n (k + 1); let o:=bank n k
  change (∀ i (hi : i < z.length) b, z[i]=some b → (merge z o)[i]?=some (some b)) ∧ _
  constructor
  · intro i hi b h; dsimp only [merge]; split_ifs <;>
      simp [List.getElem?_append,hi,h,pay]
  · intro i hi b h
    change (merge z o)[z.length + i]?=some (some b)
    have get : o[i]?=some (some b) := (List.getElem?_eq_getElem (l:=o) hi).trans (congrArg some h)
    dsimp only [merge]; split_ifs <;> simp [List.getElem?_append,get,pay]

/-- **The live-count benchmark sums the unavoidable odd Hamming layers.**
At the stated clock, each layer of input words having the same number of ones must contain
identical cumulative counts of the two resolved outputs. The benchmark counts one live input
for each odd layer; by `fair_count_none_ge`, an odd layer labelled fairly always leaves at least
one input unresolved. It counts input words, not their probabilities at a particular coin bias.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite bit
histories. The clock benchmark is local. Defined here. -/
def stock (n : ℕ) := ∑ k ∈ range (n + 1), n.choose k % 2

private theorem pairs (f : ℕ → ℕ) (m : ℕ) :
    (∑ j ∈ range (2 * m), f j)=∑ j ∈ range m,(f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ]; omega

private theorem parity (n k a b : ℕ) (a2 : a < 2) (b2 : b < 2) :
    (2 * n + a).choose (2 * k + b) % 2 = (a.choose b * n.choose k) % 2 := by
  have e:=Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=2 * n + a) (k:=2 * k + b)
  change _ % 2 = _ % 2 at e
  rwa [show (2 * n + a) % 2 = a by omega,show (2 * k + b) % 2 = b by omega,
    show (2 * n + a) / 2 = n by omega,show (2 * k + b) / 2 = k by omega] at e

private theorem doubleRow (n : ℕ) : stock (2 * n) = stock n ∧ stock (2 * n + 1) = 2 * stock n := by
  have even k := parity n k 0 0 (by decide) (by decide)
  have off k := parity n k 0 1 (by decide) (by decide)
  have a k := parity n k 1 0 (by decide) (by decide)
  have b k := parity n k 1 1 (by decide) (by decide)
  simp only [Nat.add_zero,Nat.choose_zero_right,Nat.choose_self,one_mul] at even off a b
  have no : (0:ℕ).choose 1 = 0 := rfl
  simp only [no,zero_mul,Nat.zero_mod] at off
  have edge : (∑ k ∈ range (2 * (n + 1)), (2 * n).choose k % 2) = stock (2 * n) := by
    rw [Nat.mul_succ,sum_range_succ]; simp [stock]
  constructor
  · rw [←edge,pairs]; simp [even,off,stock]
  · dsimp only [stock]; rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega,pairs]
    simp_rw [a,b,←two_mul]; rw [mul_sum]

private theorem high (m i : ℕ) (bound : i < 2 ^ m) : stock (2 ^ m + i) = 2 * stock i := by
  induction m generalizing i with
  | zero =>
    have e : i = 0 := by simpa using bound
    subst i; decide
  | succ m ih =>
    rw [pow_succ] at bound ⊢; have lt : i / 2 < 2 ^ m := by omega
    have e:=ih (i / 2) lt
    by_cases even : i % 2 = 0
    · rw [show 2 ^ m * 2 + i = 2 * (2 ^ m + i / 2) by omega,(doubleRow _).1,e,
        show i = 2 * (i / 2) by omega,(doubleRow _).1]; congr 2; omega
    · have u : i = 2 * (i / 2) + 1 := by omega
      rw [show 2 ^ m * 2 + i = 2 * (2 ^ m + i / 2) + 1 by omega,(doubleRow _).2,e];
      have w:= (doubleRow (i / 2)).2; rw [←u] at w; rw [w]

private def count {s : ℕ} (M : Matrix (Fin s) (Fin s) ℚ) (v : Fin s → ℚ) (q : Fin s) (n : ℕ) :=
  ((M ^ n).mulVec v) q

private theorem recurrence {s : ℕ} (M : Matrix (Fin s) (Fin s) ℚ) (v : Fin s → ℚ)
    (q : Fin s) (n : ℕ) :
    (∑ j ∈ range s, M.charpoly.coeff j * count M v q (n + j)) + count M v q (n + s) = 0 := by
  have h:=congrArg (fun m : Matrix (Fin s) (Fin s) ℚ => ((M ^ n * m).mulVec v) q)
    M.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range] at h
  simp only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,Matrix.mul_sum,mul_smul_comm,
    ←pow_add,Matrix.sum_mulVec,Finset.sum_apply,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,
    mul_zero,Matrix.zero_mulVec,Pi.zero_apply] at h
  have lead : M.charpoly.coeff s = 1 := by simpa using M.charpoly_monic.coeff_natDegree
  simpa only [count,sum_range_succ,lead,one_mul] using h

/-- **A stationary count representation must exceed the dyadic half-horizon.**
A clockless reader starts at a fixed live state. Its rational matrix and final live-count vector
are reused at every step; their matrix-power read gives the unresolved prefix count. This even
allows signed linear representations of the counts. Suppose those counts attain the type-fair
benchmark at every deadline from zero through twice a power of two. The number of live states
must strictly exceed that power of two. A new transition table at each clock would not meet
the stationarity premise.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite-state
randomized runs. The clockless memory obstruction is local. Proved here. -/
theorem memory (s m : ℕ) (M : Matrix (Fin s) (Fin s) ℚ) (v : Fin s → ℚ) (q : Fin s)
    (fit : ∀ n ≤ 2 * 2 ^ m, ((M ^ n).mulVec v) q = (stock n : ℚ)) : 2 ^ m < s := by
  by_contra! small; let B:=2 ^ m; have bp : 0 < B := pow_pos (by decide) _
  have a:=recurrence M v q (B - s); have b:=recurrence M v q (2 * B - s)
  have same (i : ℕ) (hi : i ∈ range s) :
      count M v q (2 * B - s + i) = 2 * count M v q (B - s + i) := by
    have lt:=mem_range.mp hi; dsimp only [count]; rw [fit _ (by dsimp only [B] at *; omega),
      fit _ (by dsimp only [B] at *; omega)]
    have eq:=high m (B - s + i) (by dsimp only [B] at *; omega)
    rw [show 2 * B - s + i = 2 ^ m + (B - s + i) by dsimp only [B] at *; omega,eq]; norm_num
  have row : (∑ j ∈ range s,M.charpoly.coeff j * count M v q (2 * B - s + j))=
      2 * (∑ j ∈ range s,M.charpoly.coeff j * count M v q (B - s + j)) := by
    rw [mul_sum]; apply sum_congr rfl; intro i hi; rw [same i hi]; ring
  have last (e : ℕ) : stock (2 ^ e) = 2 := by simpa [stock] using high e 0 (pow_pos (by decide) _)
  rw [row] at b
  have c1 : count M v q (B - s + s) = 2 := by
    dsimp only [count]
    rw [fit _ (by dsimp only [B] at *; omega),Nat.sub_add_cancel small,last]; norm_num
  have c2 : count M v q (2 * B - s + s) = 2 := by
    have eq : 2 * B - s + s = 2 ^ (m + 1) := by rw [pow_succ]; dsimp only [B] at *; omega
    dsimp only [count]; rw [fit _ (by dsimp only [B] at *; omega),eq,last]; norm_num
  rw [c1] at a; rw [c2] at b; linarith


/-- **A clockless two-branch reader counts its live input words by the next unresolved state.**
From one live state each bit either names another live state or stops. Once a branch has
stopped, no continuation of it counts as unresolved. A state is live on the empty input.
The same two successors of a named state are used at every clock.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies random bit
transitions. The live-word count is local. Defined here. -/
def live {Q : Type*} (step : Q → Bool → Option Q) : ℕ → Q → ℕ
  | 0,_ => 1
  | n + 1,q => ((step q false).map (live step n)).getD 0 + ((step q true).map (live step n)).getD 0

/-- **A time-homogeneous bit reader needs more live states than the dyadic half-horizon.**
Start in one designated state of a finite live roster. Every input bit either stops the read
or follows its fixed named successor. At every length through twice a power of two the reader
leaves exactly one unresolved input per odd Hamming layer in total. Its live-state roster must
have more states than that power of two, even if the emitted labels do not have to be stored
as live states. No clock, new per-level states or external counter is supplied.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies bit-driven machines.
The finite-reader lower bound is local. Proved here. -/
theorem reader (s m : ℕ) (q : Fin s) (step : Fin s → Bool → Option (Fin s))
    (attain : ∀ t ≤ 2 * 2 ^ m, live step t q = stock t) : 2 ^ m < s := by
  classical
  let W:=fun (b : Bool) (i j : Fin s) => if step i b = some j then (1 : ℚ) else 0
  let M : Matrix (Fin s) (Fin s) ℚ:=fun i j => W false i j + W true i j
  have one (b : Bool) (n : ℕ) (i : Fin s) :
      (∑ j, W b i j * (live step n j : ℚ)) = (((step i b).map (live step n)).getD 0 : ℕ) := by
    cases e:step i b with
    | none => simp [W,e]
    | some h => simp [W,e,ite_mul,sum_ite_eq]
  have words (n : ℕ) : (M ^ n).mulVec (fun _ => (1 : ℚ)) = fun i => (live step n i : ℚ) := by
    induction n with
    | zero => simp [live]
    | succ n ih =>
      rw [pow_succ',←Matrix.mulVec_mulVec,ih]; funext i
      change (∑ j, (W false i j + W true i j) * (live step n j : ℚ)) = _
      simp_rw [add_mul]; rw [sum_add_distrib,one,one]; simp [live]
  apply memory s m M (fun _ => 1) q; intro n hn; rw [words]
  exact congrArg (fun z : ℕ => (z : ℚ)) (attain n hn)

end ExtractorClock
