/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Infix
import Mathlib.Data.List.Basic

/-!
# Tribonacci canonization and zero padding

These definitions implement leftmost carrying and the two boundary updates on words written
most significant digit first. If a bounded run succeeds, appending zeros to its input appends
the same zeros to the output. A successful step uses only positions of the working word already
available before zero padding (including its leading zero). Appending zeros also preserves
whether the word is canonical.

## References

- [E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
  Tribonacci Numbers*](https://cs.uwaterloo.ca/journals/JIS/VOL28/Khovanova/khova43.pdf),
  Section 6.1 and Corollary 17 (p. 23).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Leftmost carrying.** Let $w = w_0 w_1 \cdots w_{\ell-1}$ be a word of natural-number digits,
written most significant digit first with positions numbered from $0$, and let $k$ be the least
index with $k + 3 < \ell$ and $w_{k+1}, w_{k+2}, w_{k+3} > 0$. Leftmost carrying replaces the
block $w_k w_{k+1} w_{k+2} w_{k+3}$ by $(w_k + 1)(w_{k+1} - 1)(w_{k+2} - 1)(w_{k+3} - 1)$ and
leaves the other digits unchanged; it is undefined when there is no such $k$.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Section 6.1. -/
public def tribonacciLeftmostCarry : List ℕ → Option (List ℕ)
  | [] => none
  | d :: tl =>
    match tl with
    | a :: b :: c :: rest =>
      if 0 < a ∧ 0 < b ∧ 0 < c then some ((d + 1) :: (a - 1) :: (b - 1) :: (c - 1) :: rest)
      else (tribonacciLeftmostCarry tl).map (d :: ·)
    | _ => none

/-- **Leftmost carrying of $0111$.** Leftmost carrying takes the word $0111$, written most
significant digit first, to $1000$.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Section 5. -/
public theorem tribonacciLeftmostCarry_zero_one_one_one :
    tribonacciLeftmostCarry [0, 1, 1, 1] = some [1, 0, 0, 0] := by
  decide

/-- **One step of Tribonacci canonization.** Let $w$ be a word of natural-number digits, written
most significant digit first, and let $v = 0w$ be $w$ padded with a $0$ on the left, with
positions numbered from $0$. If leftmost carrying applies to $v$, the step returns its result
(Step 1). Otherwise let $p$ be the position of the leftmost digit $\ge 2$ of $v$ (the improper
boundary), or the length of $v$ if there is no such digit. If $v$ has no position $p + 3$, the
step is undefined. Otherwise, if $v_{p-1} = 0$, the step (Step 2a) sets $v_{p-1}$ to $1$,
decreases $v_p$ by $2$ and increases $v_{p+3}$ by $1$, as in $0abcd \mapsto 1(a-2)bc(d+1)$; if
$v_{p-1} \ne 0$, the step (Step 2b) sets $v_{p-2}$ to $1$ and $v_{p-1}$ to $0$, decreases $v_p$
by $2$ and increases $v_{p+2}$ and $v_{p+3}$ by $1$, as in
$01a0cd \mapsto 10(a-2)0(c+1)(d+1)$. All other digits of $v$ are unchanged.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Section 6.1. -/
public def tribonacciCanonizationStep (w : List ℕ) : Option (List ℕ) :=
  let v := 0 :: w
  match tribonacciLeftmostCarry v with
  | some u => some u
  | none =>
    let p := v.findIdx (fun d => 2 ≤ d)
    if p + 3 < v.length then
      if v.getD (p - 1) 0 = 0 then
        some (((v.set (p - 1) 1).set p (v.getD p 0 - 2)).set (p + 3) (v.getD (p + 3) 0 + 1))
      else
        some (((((v.set (p - 2) 1).set (p - 1) 0).set p (v.getD p 0 - 2)).set (p + 2)
          (v.getD (p + 2) 0 + 1)).set (p + 3) (v.getD (p + 3) 0 + 1))
    else none

/-- **Canonization run.** Words are written most significant digit first. The run of at most
$n$ canonization steps on a word $w$ of natural numbers is defined by recursion on $n$: it
returns $w$ if $n = 0$ or if $w$ is canonical (every digit is $0$ or $1$ and there are no
three consecutive $1$s); otherwise it applies one canonization step to $w$ and returns the
run of at most $n - 1$ steps on the result, and it is undefined when that step is undefined.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Section 6.1. -/
public def tribonacciCanonizationRun : ℕ → List ℕ → Option (List ℕ)
  | 0, w => some w
  | n + 1, w =>
    if (∀ d ∈ w, d ≤ 1) ∧ ¬ [1, 1, 1] <:+: w then some w
    else (tribonacciCanonizationStep w).bind (tribonacciCanonizationRun n)

/-- **Canonizing $2000000$.** Words are written most significant digit first. Running at most
two steps of the canonization procedure on the word $2000000$ yields $10001000$.

Both words have value $88$: with $T_n$ the Tribonacci numbers ($T_0 = T_1 = 0$, $T_2 = 1$)
and the digit in position $i$ from the right (starting at $0$) weighted by $T_{i+3}$, they
are $2 T_9 = 2 \cdot 44$ and $T_{10} + T_6 = 81 + 7$. A single Step 2a of the procedure
produces the result.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Section 6.1. -/
public theorem tribonacciCanonizationRun_example :
    tribonacciCanonizationRun 2 [2, 0, 0, 0, 0, 0, 0] = some [1, 0, 0, 0, 1, 0, 0, 0] := by
  decide

namespace tribonacciCanonizationRun_append_zeros

private theorem carry_all_zero (w : List ℕ) (hw : ∀ a ∈ w, a = 0) :
    tribonacciLeftmostCarry w = none := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · have ha : a = 0 := hw _ (by simp)
      have htail := ih (fun x hx => hw x (List.mem_cons_of_mem d hx))
      rw [tribonacciLeftmostCarry]
      simp [ha, show tribonacciLeftmostCarry (0 :: b :: c :: t) = none from ha ▸ htail]

private theorem carry_append (w : List ℕ) (k : ℕ) :
    tribonacciLeftmostCarry (w ++ List.replicate k 0) =
      (tribonacciLeftmostCarry w).map (· ++ List.replicate k 0) := by
  induction w with
  | nil =>
    simpa only [List.nil_append, tribonacciLeftmostCarry, Option.map_none] using
      (carry_all_zero (List.replicate k 0) (fun x hx => (List.mem_replicate.mp hx).2))
  | cons d w ih =>
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · rcases k with _ | ⟨_ | ⟨_ | k⟩⟩
      all_goals simp only [List.cons_append, List.nil_append, List.replicate_succ,
        List.replicate_zero] at ih ⊢
      · rfl
      · rfl
      · rfl
      · change tribonacciLeftmostCarry (d :: 0 :: 0 :: 0 :: List.replicate k 0) = none
        change tribonacciLeftmostCarry (0 :: 0 :: 0 :: List.replicate k 0) = none at ih
        rw [tribonacciLeftmostCarry]
        simp only [Nat.lt_irrefl, false_and, ite_false, ih, Option.map_none]
    · rcases k with _ | ⟨_ | k⟩
      all_goals simp only [List.cons_append, List.nil_append, List.replicate_succ,
        List.replicate_zero] at ih ⊢
      · rfl
      · rfl
      · change tribonacciLeftmostCarry (d :: a :: 0 :: 0 :: List.replicate k 0) = none
        change tribonacciLeftmostCarry (a :: 0 :: 0 :: List.replicate k 0) = none at ih
        rw [tribonacciLeftmostCarry]
        simp only [Nat.lt_irrefl, and_false, ite_false, ih, Option.map_none]
    · cases k with
      | zero => rfl
      | succ k =>
        simp only [List.cons_append, List.nil_append, List.replicate_succ] at ih ⊢
        change tribonacciLeftmostCarry (d :: a :: b :: 0 :: List.replicate k 0) = none
        change tribonacciLeftmostCarry (a :: b :: 0 :: List.replicate k 0) = none at ih
        rw [tribonacciLeftmostCarry]
        simp only [Nat.lt_irrefl, and_false, ite_false, ih, Option.map_none]
    · simp only [List.cons_append] at ih ⊢
      rw [tribonacciLeftmostCarry, tribonacciLeftmostCarry]
      split
      · simp_all only [Option.map_some, List.cons_append]
      · simp_all only [Option.map_map, Function.comp_def, List.cons_append]

private theorem getD_append_lt (s t : List ℕ) (i : ℕ) (hi : i < s.length) :
    (s ++ t).getD i 0 = s.getD i 0 := by
  have hj : i < (s ++ t).length := by rw [List.length_append]; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, List.getElem_append_left hi]

private theorem step_append (w v : List ℕ) (k : ℕ)
    (h : tribonacciCanonizationStep w = some v) :
    tribonacciCanonizationStep (w ++ List.replicate k 0) = some (v ++ List.replicate k 0) := by
  unfold tribonacciCanonizationStep at h ⊢
  simp only [← List.cons_append, carry_append]
  cases hc : tribonacciLeftmostCarry (0 :: w) with
  | some u =>
    simp only [hc, Option.some.injEq] at h
    subst v
    rfl
  | none =>
    simp only [hc, Option.map_none] at h ⊢
    let s := 0 :: w
    let t := List.replicate k 0
    let p := s.findIdx (fun d => 2 ≤ d)
    change (if p + 3 < s.length then _ else none) = some v at h
    by_cases hp : p + 3 < s.length
    · have hp' : p < s.length := by omega
      have hidx : (s ++ t).findIdx (fun d => 2 ≤ d) = p :=
        List.findIdx_append.trans (ite_eq_left hp')
      have hlt : p + 3 < (s ++ t).length := by rw [List.length_append]; omega
      rw [ite_eq_left hp] at h
      change (if (s ++ t).findIdx (fun d => 2 ≤ d) + 3 < (s ++ t).length then _ else none) = _
      have hp₁ : p - 1 < s.length := by omega
      have hp₂ : p - 2 < s.length := by omega
      have hpadd : p + 2 < s.length := by omega
      rw [hidx, ite_eq_left hlt, getD_append_lt s t (p - 1) hp₁]
      split at h
      · rename_i hz
        rw [ite_eq_left hz, getD_append_lt s t p hp', getD_append_lt s t (p + 3) hp]
        let u := s.set (p - 1) 1
        let z := u.set p (s.getD p 0 - 2)
        have hu : p < u.length := by simpa only [u, List.length_set] using hp'
        have hz' : p + 3 < z.length := by simpa only [z, u, List.length_set] using hp
        rw [List.set_append_left (s := s) (t := t) (p - 1) 1 hp₁,
          List.set_append_left (s := u) (t := t) p (s.getD p 0 - 2) hu,
          List.set_append_left (s := z) (t := t) (p + 3) (s.getD (p + 3) 0 + 1) hz',
          Option.some.inj h]
      · rename_i hz
        rw [ite_eq_right hz, getD_append_lt s t p hp', getD_append_lt s t (p + 2) hpadd,
          getD_append_lt s t (p + 3) hp]
        let u := s.set (p - 2) 1
        let y := u.set (p - 1) 0
        let z := y.set p (s.getD p 0 - 2)
        let a := z.set (p + 2) (s.getD (p + 2) 0 + 1)
        have hu : p - 1 < u.length := by simpa only [u, List.length_set] using hp₁
        have hy : p < y.length := by simpa only [y, u, List.length_set] using hp'
        have hz' : p + 2 < z.length := by simpa only [z, y, u, List.length_set] using hpadd
        have ha : p + 3 < a.length := by simpa only [a, z, y, u, List.length_set] using hp
        rw [List.set_append_left (s := s) (t := t) (p - 2) 1 hp₂,
          List.set_append_left (s := u) (t := t) (p - 1) 0 hu,
          List.set_append_left (s := y) (t := t) p (s.getD p 0 - 2) hy,
          List.set_append_left (s := z) (t := t) (p + 2) (s.getD (p + 2) 0 + 1) hz',
          List.set_append_left (s := a) (t := t) (p + 3) (s.getD (p + 3) 0 + 1) ha,
          Option.some.inj h]
    · simp [hp] at h

private theorem canonical_append_iff (w : List ℕ) (k : ℕ) :
    ((∀ d ∈ w ++ List.replicate k 0, d ≤ 1) ∧ ¬ [1, 1, 1] <:+: w ++ List.replicate k 0) ↔
      ((∀ d ∈ w, d ≤ 1) ∧ ¬ [1, 1, 1] <:+: w) := by
  constructor
  · rintro ⟨h, hi⟩
    exact ⟨fun d hd => h d (List.mem_append_left _ hd),
      fun hf => hi (List.infix_append_of_infix_left hf)⟩
  · rintro ⟨h, hi⟩
    constructor
    · intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact h d hd
      · simp [(List.mem_replicate.mp hd).2]
    · intro hf
      rcases List.infix_append_iff.mp hf with h₁ | h₂ | ⟨x, y, he, hx, hy⟩
      · exact hi h₁
      · have hm : 1 ∈ List.replicate k 0 := h₂.subset (by simp)
        have := (List.mem_replicate.mp hm).2
        omega
      · cases y with
        | nil => simp only [List.append_nil] at he; exact hi (he ▸ hx.isInfix)
        | cons a y =>
          have hm : a ∈ List.replicate k 0 := hy.subset (by simp)
          have ha : a ∈ [1, 1, 1] := he ▸ List.mem_append_right x (by simp)
          simp [(List.mem_replicate.mp hm).2] at ha

private theorem run_append (n : ℕ) (w v : List ℕ) (k : ℕ)
    (h : tribonacciCanonizationRun n w = some v) :
    tribonacciCanonizationRun n (w ++ List.replicate k 0) = some (v ++ List.replicate k 0) := by
  induction n generalizing w with
  | zero =>
    simp only [tribonacciCanonizationRun, Option.some.injEq] at h ⊢
    rw [h]
  | succ n ih =>
    rw [tribonacciCanonizationRun] at h ⊢
    by_cases hc : (∀ d ∈ w, d ≤ 1) ∧ ¬ [1, 1, 1] <:+: w
    · rw [ite_eq_left hc] at h
      rw [ite_eq_left ((canonical_append_iff w k).mpr hc), Option.some.inj h]
    · rw [ite_eq_right hc] at h
      rw [ite_eq_right (fun h' => hc ((canonical_append_iff w k).mp h'))]
      cases hs : tribonacciCanonizationStep w with
      | none => simp [hs] at h
      | some u =>
        rw [step_append w u k hs]
        rw [hs] at h
        exact ih u h

end tribonacciCanonizationRun_append_zeros

/-- **Canonizing a word followed by zeros.** Words are written most significant digit first.
Let $w$ be a word of natural numbers with some digit at least $2$, and suppose that running at
most $n$ steps of the canonization procedure on $w$ yields a word $v$ whose digits are all $0$
or $1$ and which has no three consecutive $1$s. Then for every $k$, running at most $n$ steps
of the canonization procedure on $w 0^k$ ($w$ followed by $k$ zeros) yields $v 0^k$.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Corollary 17 (`jis-2025-25.5.4-cor-17`). -/
public theorem tribonacciCanonizationRun_append_zeros (w v : List ℕ) (n k : ℕ)
    (hw : ∃ d ∈ w, 2 ≤ d) (hv : tribonacciCanonizationRun n w = some v)
    (hcan : (∀ d ∈ v, d ≤ 1) ∧ ¬ [1, 1, 1] <:+: v) :
    tribonacciCanonizationRun n (w ++ List.replicate k 0) = some (v ++ List.replicate k 0) := by
  -- A successful run commutes with padding even without the historical input and output conditions.
  have _ := hw
  have _ := hcan
  exact tribonacciCanonizationRun_append_zeros.run_append n w v k hv

end

end MetaMathlibExt
