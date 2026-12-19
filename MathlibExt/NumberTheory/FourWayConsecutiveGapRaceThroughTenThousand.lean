/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Leaders and ties among four consecutive prime-gap counts -/

namespace MetaMathlibExt
open Finset
private abbrev C :=
  ℕ × ℕ × ℕ × ℕ

private def addGap (v : C) (g : ℕ) : C :=
  (v.1 + (if g = 2 then 1 else 0), v.2.1 + (if g = 4 then 1 else 0),
    v.2.2.1 + (if g = 6 then 1 else 0), v.2.2.2 + (if g = 8 then 1 else 0))

private def count (l : List ℕ) : C :=
  (l.count 2, l.count 4, l.count 6, l.count 8)

private def seen (x : ℕ) :=
  ((List.range x).filter fun n ↦ decide n.Prime)

private def gaps (l : List ℕ) :=
  l.zipWith (fun a b ↦ b - a) l.tail

private def counts (x : ℕ) :=
  count (gaps (seen x))

private theorem append (l : List ℕ) (a b : ℕ) :
    gaps (l ++ [a, b]) = gaps (l ++ [a]) ++ [b - a] := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases l with
    | nil => rfl
    | cons d l =>
      change
        (d - c) :: gaps ((d :: l) ++ [a, b]) = (d - c) :: (gaps ((d :: l) ++ [a]) ++ [b - a]);
      rw [ih]

private theorem endgap (l : List ℕ) (x : ℕ) (ne : l ≠ []) :
    gaps (l ++ [x]) = gaps l ++ [x - l.getLastD 0] := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton t a _ => simpa [List.append_assoc] using append t a x

private theorem cnt (l : List ℕ) (g : ℕ) : count (l ++ [g]) = addGap (count l) g := by
  simp only [count, addGap, List.count_append, List.count_singleton, beq_iff_eq]

private def step (pred : ℕ → Bool) (s : ℕ × C) (x : ℕ) : ℕ × C :=
  if pred x then (x, if s.1 = 0 then s.2 else addGap s.2 (x - s.1)) else s

private def state (x : ℕ) : ℕ × C :=
  ((seen x).getLastD 0, counts x)

private theorem update (x : ℕ) : state (x + 1) = step (fun n ↦ decide n.Prime) (state x) x := by
  have e : seen (x + 1) = seen x ++ (if x.Prime then [x] else []) := by
    simp [seen, List.range_succ, List.filter_append]; split_ifs <;> simp_all
  unfold state counts; rw [e]; by_cases q : x.Prime
  · simp only [step, decide_eq_true_eq, ite_eq_left q, List.getLastD_concat]; congr 1
    by_cases z : seen x = []
    · simp [z, gaps]
    · have pos : 0 < (seen x).getLastD 0 := by
        have h : (seen x).getLastD 0 ∈ seen x := by
          generalize e : seen x = l at z ⊢
          cases l with
          | nil => contradiction
          | cons a l =>
            rw [List.getLastD_cons, ← List.getLast_eq_getLastD (List.cons_ne_nil a l)];
            exact List.getLast_mem _
        exact (of_decide_eq_true (List.mem_filter.mp h).2).pos
      rw [ite_eq_right (by omega), endgap _ _ z, cnt]
  · simp [step, q]

private def maxC (c : C) :=
  max (max c.1 c.2.1) (max c.2.2.1 c.2.2.2)

private def mask (c : C) :=
  (if c.1 = maxC c then 1 else 0) + (if c.2.1 = maxC c then 2 else 0) +
      (if c.2.2.1 = maxC c then 4 else 0) +
    (if c.2.2.2 = maxC c then 8 else 0)

private def margin (c : C) : ℤ :=
  (c.2.2.1 : ℤ) - max c.1 (max c.2.1 c.2.2.2)

private def scan (pred : ℕ → Bool) (s : ℕ × C) (x : ℕ) : ℕ → List C
  | 0 => []
  | n + 1 => s.2 :: scan pred (step pred s x) (x + 1) n

private theorem exactScan (pred : ℕ → Bool) (hp : ∀ n, pred n = decide n.Prime) (x n : ℕ) :
    scan pred (state x) x n = (List.range' x n).map counts := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [scan, List.range'_succ, List.map_cons,
      show step pred (state x) x = state (x + 1) by rw [update]; unfold step; rw [hp]];
    exact congrArg (counts x :: ·) (ih _)

private def changes (l : List C) :=
  ((l.foldl
          (fun (s : ℕ × ℕ × List (ℕ × ℕ)) c ↦
            let w := mask c
            if w ∈ [1, 2, 4, 8] ∧ w ≠ s.2.1 then
              (s.1 + 1, w,
                (s.1, if w = 1 then 2 else if w = 2 then 4 else if w = 4 then 6 else 8) ::
                  s.2.2)
            else (s.1 + 1, s.2.1, s.2.2))
          (2, 0, [])).2.2.reverse)

private def trial : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97]

private def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial.all (fun p ↦ p == n || n % p != 0)

private theorem small_spec {n : ℕ} (bound : n ≤ 10000) : smallPrime n = true ↔ n.Prime := by
  have table : ∀ p : Fin 101, p.val.Prime → p.val ∈ trial := by decide +kernel
  have primeTable : ∀ p ∈ trial, Nat.Prime p := by decide +kernel
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨hn, h⟩; by_contra notPrime
    have sq := Nat.minFac_sq_le_self (by omega : 0 < n) notPrime
    have lt : n.minFac < 101 := by nlinarith
    have prm := Nat.minFac_prime (by omega : n ≠ 1)
    rcases h _ (table ⟨_, lt⟩ prm) with e | e
    · exact notPrime (e ▸ prm)
    · exact e (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n))
  · intro h; refine ⟨h.two_le, ?_⟩; intro p hp
    by_cases eq : p ∣ n
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (primeTable p hp) h).mp eq)
    · exact Or.inr (Nat.dvd_iff_mod_eq_zero.not.mp eq)

private def testPrime (n : ℕ) : Bool :=
  if n ≤ 10000 then smallPrime n else decide n.Prime

private theorem test_spec (n : ℕ) : testPrime n = true ↔ n.Prime := by
  unfold testPrime; split <;> rename_i h
  · exact small_spec h
  · simp

set_option maxRecDepth 32768
private def winners : Fin 8 → ℕ :=
  ![1, 2, 4, 3, 5, 6, 7, 15]

private def times : Fin 8 → ℕ :=
  ![324, 64, 9477, 46, 36, 22, 26, 4]

private def expected : List (ℕ × ℕ) :=
  [(6, 2), (132, 4), (152, 2), (390, 6), (434, 2), (450, 6), (492, 4), (564, 6)]

private def marks : Fin 4 → ℕ :=
  ![10, 100, 1000, 10000]

private def data : Fin 4 → C :=
  ![(2, 0, 0, 0), (8, 7, 7, 1), (35, 40, 44, 15), (205, 202, 299, 101)]

private def N :=
  9999

private def race :=
  scan testPrime (0, (0, 0, 0, 0)) 2 N

private theorem tableEq : race = (List.range' 2 N).map counts := by
  have e : state 2 = (0, (0, 0, 0, 0)) := by decide +kernel
  unfold race; rw [← e];
  exact exactScan testPrime (by intro n; exact Bool.eq_iff_iff.mpr (by simp [test_spec])) 2 N

private def atX (l : List C) (x : ℕ) :=
  l[x - 2]?.getD (0, 0, 0, 0)

private theorem index (x : ℕ) (hx : 2 ≤ x) (hi : x ≤ 10000) : atX race x = counts x := by
  have lt : x - 2 < N := by unfold N; omega
  rw [tableEq, atX, List.getElem?_map, List.getElem?_range' lt];
  simp only [one_mul, Option.map_some, Option.getD_some, show 2 + (x - 2) = x by omega]

private def stats (l : List C) :=
  (l.map mask, l.map margin)

private def selectX (l : List C) (pred : C → Bool) :=
  ((List.range' 2 N).zip l).filterMap fun v ↦ if pred v.2 then some v.1 else none

private theorem init : ∀ i : Fin 4, atX race (marks i) = data i := by decide +kernel

private theorem freq : ∀ i : Fin 8, (race.map mask).count (winners i) = times i := by
  decide +kernel

private theorem support :
    (race.map mask).all (fun w ↦ decide (w ∈ [1, 2, 4, 3, 5, 6, 7, 15])) = true := by
  decide +kernel

private theorem transitions : changes race = expected := by decide +kernel

private theorem persist : (selectX race (fun c ↦ mask c != 4)).getLast? = some 947 := by
  decide +kernel

private theorem limit :
    (race.map margin).max? = some 94 ∧
      (selectX race (fun c ↦ decide (margin c = 94))).head? = some 9930 :=
  by decide +kernel

private def gPairs :=
  let l := (List.range 10000).filter testPrime;
  l.zip l.tail

private theorem gapData :
    gPairs.all (fun v ↦ decide (v.2 - v.1 ≤ 36)) = true ∧
      gPairs.filter (fun v ↦ v.2 - v.1 == 36) = [(9551, 9587)] :=
  by decide +kernel

private def Check (l : List C) :=
  (∀ i : Fin 8, (l.map mask).count (winners i) = times i) ∧
    (∀ w ∈ l.map mask, w ∈ [1, 2, 4, 3, 5, 6, 7, 15]) ∧
      changes l = expected ∧
        (selectX l (fun c ↦ mask c != 4)).getLast? = some 947 ∧
          (l.map margin).max? = some 94 ∧
            (selectX l (fun c ↦ decide (margin c = 94))).head? = some 9930

private theorem cert : Check race :=
  ⟨freq, fun w hw ↦ of_decide_eq_true (List.all_eq_true.mp support w hw), transitions,
    persist, limit⟩

private theorem finalRace : Check ((List.range' 2 N).map counts) :=
  Eq.mp (congrArg Check tableEq) cert

private def GapOk (l : List ℕ) :=
  let v := l.zip l.tail
  (∀ t ∈ v, t.2 - t.1 ≤ 36) ∧ v.filter (fun t ↦ t.2 - t.1 == 36) = [(9551, 9587)]

private theorem actualGaps : GapOk (seen 10000) := by
  have h : ∀ n, seen n = (List.range n).filter testPrime := by
    intro n
    apply List.filter_congr; intro _ _; exact Bool.eq_iff_iff.mpr (by simp [test_spec])
  have e : GapOk ((List.range 10000).filter testPrime) :=
    ⟨fun t ht ↦ of_decide_eq_true (List.all_eq_true.mp gapData.1 t ht), gapData.2⟩
  exact Eq.mpr (congrArg GapOk (h 10000)) e

private theorem marks_ok (i : Fin 4) : counts (marks i) = data i := by
  have h : 2 ≤ marks i ∧ marks i ≤ 10000 :=
    (by decide +kernel : ∀ j : Fin 4, 2 ≤ marks j ∧ marks j ≤ 10000) i
  exact (index _ h.1 h.2).symm.trans (init i)

/-- **The four-way consecutive prime-gap race through ten thousand**

For integers $2\le X\le10000$ count consecutive primes $p<q<X$ with $q-p=2,4,6,8$.
At $10,100,1000,10000$ the counts are $(2,0,0,0),(8,7,7,1),(35,40,44,15)$ and
$(205,202,299,101)$. The sole leaders $2,4,6$ occur at $324,64,9477$ endpoints.
Ties $\{2,4\},\{2,6\},\{4,6\},\{2,4,6\},\{2,4,6,8\}$ occur at $46,36,22,26,4$ endpoints;
there are no other leader sets. Ignoring ties, the first sole leader and successive
changes are $(6,2),(132,4),(152,2),(390,6),(434,2),(450,6),(492,4),(564,6)$, with
endpoint first. From 948 on, gap 6 leads alone. Its largest lead over the other three
is 94, first at 9930. The unique largest individual gap here is $9587-9551=36$.
These counts do not predict any eventual leader.

Source: Barry Mazur and William Stein, [Prime Numbers and the Riemann Hypothesis](https://github.com/williamstein/rh/blob/6f31aafa5bfb3f52ba1ae4b39c4ba409bdc01a34/rh/rh.tex#L1195-L1256),
“Further questions about primes”, the consecutive-gap table and four-gap comparison. -/
public theorem four_way_consecutive_gap_race_through_ten_thousand :
    let ps (x : ℕ) := (List.range x).filter fun q ↦ decide q.Prime
    let gs (x : ℕ) := (ps x).zipWith (fun p q ↦ q - p) (ps x).tail
    let c (x : ℕ) := ((gs x).count 2, (gs x).count 4, (gs x).count 6, (gs x).count 8)
    let lead (v : ℕ × ℕ × ℕ × ℕ) :=
      let t := max (max v.1 v.2.1) (max v.2.2.1 v.2.2.2)
      (if v.1 = t then 1 else 0) + (if v.2.1 = t then 2 else 0) +
          (if v.2.2.1 = t then 4 else 0) +
        (if v.2.2.2 = t then 8 else 0)
    let m (v : ℕ × ℕ × ℕ × ℕ) : ℤ := (v.2.2.1 : ℤ) - max v.1 (max v.2.1 v.2.2.2)
    let xs := List.range' 2 9999
    let audit (l : List (ℕ × ℕ × ℕ × ℕ)) :=
      let points (pred : (ℕ × ℕ × ℕ × ℕ) → Bool) :=
        (xs.zip l).filterMap fun v ↦ if pred v.2 then some v.1 else none
      let wins : Fin 8 → ℕ := ![1, 2, 4, 3, 5, 6, 7, 15]
      let changeLog :=
        (l.foldl
                (fun (s : ℕ × ℕ × List (ℕ × ℕ)) v ↦
                  let w := lead v
                  if w ∈ [1, 2, 4, 8] ∧ w ≠ s.2.1 then
                    (s.1 + 1, w,
                      (s.1,
                          if w = 1 then 2 else if w = 2 then 4 else if w = 4 then 6 else 8) ::
                        s.2.2)
                  else (s.1 + 1, s.2.1, s.2.2))
                (2, 0, [])).2.2.reverse
      (∀ i : Fin 8, (l.map lead).count (wins i) = ![324, 64, 9477, 46, 36, 22, 26, 4] i) ∧
        (∀ w ∈ l.map lead, w ∈ [1, 2, 4, 3, 5, 6, 7, 15]) ∧
          changeLog =
              [(6, 2), (132, 4), (152, 2), (390, 6), (434, 2), (450, 6), (492, 4), (564, 6)] ∧
            (points (fun v ↦ lead v != 4)).getLast? = some 947 ∧
              (l.map m).max? = some 94 ∧
                (points (fun v ↦ decide (m v = 94))).head? = some 9930
    let gapAudit (z : List ℕ) :=
      let pairs := z.zip z.tail;
      (∀ v ∈ pairs, v.2 - v.1 ≤ 36) ∧ pairs.filter (fun v ↦ v.2 - v.1 == 36) = [(9551, 9587)]
    (∀ i : Fin 4,
        c (![10, 100, 1000, 10000] i) =
          ![(2, 0, 0, 0), (8, 7, 7, 1), (35, 40, 44, 15), (205, 202, 299, 101)] i) ∧
      audit (xs.map c) ∧ gapAudit (ps 10000) := by
  intro ps gs c lead m xs au ga
  have ac : au = Check := by funext l; rfl
  have gc : ga = GapOk := by funext l; rfl
  have ce : c = counts := by funext x; rfl
  have se : ps = seen := rfl
  rw [ac, gc, ce, se]; exact ⟨marks_ok, finalRace, actualGaps⟩

end MetaMathlibExt
