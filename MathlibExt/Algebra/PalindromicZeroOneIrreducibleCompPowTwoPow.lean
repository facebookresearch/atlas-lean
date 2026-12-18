/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.ReciprocalZeroOneFirstOddExponent
import MathlibExt.Algebra.PalindromicZeroOneNotIrreducibleCompPowIff
import MathlibExt.Algebra.Polynomial.ZeroOneFourthComposition
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic

/-!
# Repeated square substitution in reciprocal zero - one polynomials

Under a reducible square substitution, Banerjee–Kundu’s congruence modulo four forces
collisions among the pairwise sums of the support exponents. With at most seven reflected
pairs, a finite linear calculation classifies the possible gaps, without bounding the degree.
Each surviving pattern has a nonconstant geometric sum as a factor.
-/

set_option maxRecDepth 16384

open Polynomial

namespace MathlibExt.Algebra.PalindromicZeroOneWanted

private theorem monic_of_zeroOne {f : ℤ[X]} (h01 : IsZeroOnePoly f) (hirr : Irreducible f) :
    f.Monic :=
  (h01 _).resolve_left (leadingCoeff_ne_zero.mpr hirr.ne_zero)

private theorem constant_of_reciprocal {f : ℤ[X]} (hm : f.Monic) (hr : IsReciprocalPoly f) :
    f.coeff 0 = 1 := by
  rw [← (isReciprocalPoly_iff f).mp hr, coeff_zero_reverse]
  exact hm.leadingCoeff

private theorem eval_one_eq_card {f : ℤ[X]} (h01 : IsZeroOnePoly f) :
    f.eval 1 = (f.support.card : ℤ) := by
  classical
  rw [eval_eq_sum]
  change (∑ i ∈ f.support, f.coeff i * 1 ^ i) = _
  simpa using Finset.sum_congr (s₂ := f.support) (g := fun _ => (1 : ℤ)) rfl
    (fun i hi => (h01 i).resolve_left (mem_support_iff.mp hi))

private theorem neg_one_not_root {f : ℤ[X]} (hm : f.Monic) (hirr : Irreducible f)
    (hnc : IsNoncyclotomic f) : f.eval (-1) ≠ 0 := by
  intro he
  have hd : cyclotomic 2 ℤ ∣ f := by
    simpa [cyclotomic_two] using (dvd_iff_isRoot.mpr (show f.IsRoot (-1) from he))
  exact hnc 2 (by decide) (eq_of_monic_of_associated hm (cyclotomic.monic 2 ℤ)
    ((cyclotomic.irreducible (by decide : 0 < 2)).associated_of_dvd hirr hd).symm)

private theorem tower_of_square {f : ℤ[X]} (h01 : IsZeroOnePoly f) (hirr : Irreducible f)
    (hf0 : f.coeff 0 = 1) (hsq : Irreducible (f.comp (X ^ 2))) (n : ℕ) :
    Irreducible (f.comp (X ^ (2 ^ n))) := by
  cases n with
  | zero => simpa using hirr
  | succ n =>
    by_contra hred
    have hpow : 0 < 2 ^ n := pow_pos (by decide) _
    have htwo : 2 ≤ 2 ^ (n + 1) := by rw [pow_succ]; omega
    rcases (not_irreducible_comp_pow_iff f _ hirr htwo).mp hred with
      ⟨p, hp, hd, h⟩ | ⟨_, h⟩
    · have heq := (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
      rcases heq with heq | rfl
      · exact hp.ne_one heq
      · exact h hsq
    · exact ((not_irreducible_comp_four_iff f h01 hirr hf0
        ((monic_of_zeroOne h01 hirr).natDegree_pos_of_not_isUnit hirr.not_isUnit)).mp h) hsq

-- A strict homogeneous system in n variables. Fourier elimination is used only to
-- certify impossibility: every real solution would survive every elimination step.
private abbrev Vec (n : ℕ) := Fin n → ℤ
private def dot {n : ℕ} (v x : Vec n) : ℤ := ∑ i, v i * x i
private def fm : {n : ℕ} → List (Vec n) → Bool
  | 0, cs => cs.isEmpty
  | n + 1, cs =>
    if cs.any (fun v => decide (v = 0)) then false else
    let z := cs.filter (fun v => v 0 == 0)
    let p := cs.filter (fun v => 0 < v 0)
    let m := cs.filter (fun v => v 0 < 0)
    let next : List (Vec n) := z.map (fun v i => v i.succ) ++ p.flatMap (fun u =>
      m.map (fun v i => u 0 * v i.succ - v 0 * u i.succ))
    fm next.eraseDups

private theorem fm_sound {n : ℕ} (cs : List (Vec n)) (x : Vec n)
    (h : ∀ v ∈ cs, 0 < dot v x) : fm cs = true := by
  induction n with
  | zero =>
    cases cs with
    | nil => rfl
    | cons a cs => simpa [dot] using h a (by simp)
  | succ n ih =>
    have hn : cs.any (fun v => decide (v = 0)) = false := by
      apply List.any_eq_false.mpr
      intro v hv
      have hh := h v hv
      by_cases hz : v = 0
      · simp [hz, dot] at hh
      · simp [hz]
    simp only [fm, hn, Bool.false_eq_true, ite_false]
    apply ih _ (fun i => x i.succ)
    intro v hv
    simp only [List.mem_eraseDups, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
      beq_iff_eq, decide_eq_true_eq] at hv
    rcases hv with ⟨u, ⟨hu, hu0⟩, rfl⟩ | ⟨u, ⟨hu, hu0⟩, v, ⟨hv, hv0⟩, rfl⟩
    · simpa [dot, Fin.sum_univ_succ, hu0] using h u hu
    · have h1 := h u hu
      have h2 := h v hv
      have he : dot (fun i : Fin n => u 0 * v i.succ - v 0 * u i.succ)
          (fun i => x i.succ) = u 0 * dot v x - v 0 * dot u x := by
        simp only [dot, Fin.sum_univ_succ (f := fun i => v i * x i),
          Fin.sum_univ_succ (f := fun i => u i * x i), sub_mul, Finset.sum_sub_distrib,
          mul_assoc, ← Finset.mul_sum]
        ring
      rw [he]
      exact sub_pos.mpr ((mul_neg_of_neg_of_pos hv0 h1).trans (mul_pos hu0 h2))

-- Quotient the linear forms by a collision d·x = 0. The chosen coordinate vanishes
-- from all resulting forms, and evaluations are all scaled by the same positive integer.
private def project {n : ℕ} (d : Vec n) (i : Fin n) (v : Vec n) : Vec n :=
  fun j => if d i < 0 then v i * d j - d i * v j else d i * v j - v i * d j

private theorem dot_project {n : ℕ} (d v x : Vec n) (i : Fin n) (hd : dot d x = 0) :
    dot (project d i v) x = |d i| * dot v x := by
  by_cases hi : d i < 0
  · simp [dot, project, hi, abs_of_neg hi, sub_mul, mul_assoc, Finset.sum_sub_distrib,
      ← Finset.mul_sum, show (∑ j, d j * x j) = 0 from hd]
  · simp [dot, project, hi, abs_of_nonneg (le_of_not_gt hi), sub_mul, mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum, show (∑ j, d j * x j) = 0 from hd]

private def weight {α : Type} (l : List (α × ℤ)) (w : α → ℤ) : ℤ :=
  (l.map (fun p => p.2 * w p.1)).sum

private def insertRow {α : Type} [DecidableEq α] (a : α × ℤ) :
    List (α × ℤ) → List (α × ℤ)
  | [] => [a]
  | b :: bs => if a.1 = b.1 then (b.1, a.2 + b.2) :: bs else b :: insertRow a bs

private def collect {α : Type} [DecidableEq α] (l : List (α × ℤ)) := l.foldr insertRow []

private theorem weight_insert {α : Type} [DecidableEq α] (a : α × ℤ) (bs : List (α × ℤ))
    (w : α → ℤ) : weight (insertRow a bs) w = a.2 * w a.1 + weight bs w := by
  induction bs with
  | nil => simp [weight, insertRow]
  | cons b bs ih =>
    by_cases h : a.1 = b.1
    · simp [insertRow, h, weight, add_mul, add_assoc]
    · simp [insertRow, h, weight] at ih ⊢
      linarith

private theorem weight_collect {α : Type} [DecidableEq α] (l : List (α × ℤ)) (w : α → ℤ) :
    weight (collect l) w = weight l w := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change weight (insertRow a (collect l)) w = a.2 * w a.1 + weight l w
    rw [weight_insert, ih]

private def pushRows {α β : Type} (f : α → β) (l : List (α × ℤ)) :=
  l.map (fun a => (f a.1, a.2))

private theorem weight_push {α β : Type} (f : α → β) (l : List (α × ℤ)) (w : β → ℤ) :
    weight (pushRows f l) w = weight l (w ∘ f) := by simp [weight, pushRows, List.map_map,
      Function.comp_def]

private def congruent {n : ℕ} (l : List (Vec n × ℤ)) (x : Vec n) :=
  ∀ w : ℤ → ℤ, 4 ∣ weight l (fun v => w (dot v x))

private def trim {α : Type} (l : List (α × ℤ)) := l.filter (fun p => p.2 % 4 != 0)

private theorem trim_dvd {α : Type} (l : List (α × ℤ)) (w : α → ℤ)
    (h : 4 ∣ weight l w) : 4 ∣ weight (trim l) w := by
  have diff (u : List (α × ℤ)) : 4 ∣ weight u w - weight (trim u) w := by
    induction u with
    | nil => simp [weight, trim]
    | cons a u ih =>
      by_cases ha : a.2 % 4 = 0
      · have hmul : 4 ∣ a.2 * w a.1 := dvd_mul_of_dvd_left (by omega) _
        simpa [trim, ha, weight, add_sub_assoc] using dvd_add hmul ih
      · simpa [trim, ha, weight] using ih
  have := diff l
  omega

-- Store a linear form by its coefficient list before collecting equal exponents. This avoids
-- comparing functions built up by successive projections. Rows zero modulo four can be dropped.
private def unpack {n : ℕ} (v : List ℤ) : Vec n := fun i => v[i.val]?.getD 0

private theorem unpack_ofFn {n : ℕ} (v : Vec n) : unpack (List.ofFn v) = v := by
  funext i
  simp [unpack]

private def sparse {n : ℕ} (rows : List (Vec n × ℤ)) : List (Vec n × ℤ) :=
  pushRows unpack (trim (collect (pushRows List.ofFn rows)))

private theorem congruent_sparse {n : ℕ} {rows : List (Vec n × ℤ)} {x : Vec n}
    (h : congruent rows x) : congruent (sparse rows) x := by
  intro w
  rw [sparse, weight_push]
  apply trim_dvd
  rw [weight_collect, weight_push]
  simpa only [Function.comp_def, unpack_ofFn] using h w

private theorem must_collide {n : ℕ} {l : List (Vec n × ℤ)} {a : Vec n × ℤ} {x : Vec n}
    (h : congruent l x) (ha : a ∈ l) (hodd : ¬ (4 : ℤ) ∣ a.2) :
    ∃ b ∈ l.erase a, ¬ (4 : ℤ) ∣ b.2 ∧ dot b.1 x = dot a.1 x := by
  classical
  by_contra! hn
  let w (v : Vec n) : ℤ := if dot v x = dot a.1 x then 1 else 0
  have hall : 4 ∣ weight l w := h (fun t => if t = dot a.1 x then 1 else 0)
  have hrest : 4 ∣ weight (l.erase a) w := by
    unfold weight
    apply List.dvd_sum
    intro c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    by_cases he : dot b.1 x = dot a.1 x
    · simp only [w, he, ite_true, mul_one]
      exact not_not.mp (fun hodd => hn b hb hodd he)
    · simp [w, he]
  have heq : weight (a :: l.erase a) w = weight l w :=
    ((List.perm_cons_erase ha).symm.map (fun p : Vec n × ℤ => p.2 * w p.1)).sum_eq
  change a.2 * w a.1 + weight (l.erase a) w = _ at heq
  have ha1 : w a.1 = 1 := by simp [w]
  rw [ha1, mul_one] at heq
  omega

private def sep {n : ℕ} (a b : Vec n) := fun i => a i - b i

private def cutIndex {n : ℕ} (d : Vec n) := (List.finRange n).find? (fun i => d i != 0)

private def pivotAt : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (key, pivot) :: rest, path => if key = path then pivot else pivotAt rest path

private def check {n : ℕ} (guide : List (ℕ × ℕ)) :
    ℕ → ℕ → List (Vec n) → List (List (Vec n)) → List (Vec n × ℤ) → Bool
  | 0, _, _, shapes, _ => shapes.any (fun s => s.all (fun v => decide (v = 0)))
  | k + 1, path, cs, shapes, rows =>
    if shapes.any (fun s => s.all (fun v => decide (v = 0))) then true else
    if weight rows (fun _ => 1) % 4 ≠ 0 then true else
    let l := sparse rows
    match l[pivotAt guide path]? with
    | none => false
    | some a =>
      if a ∈ l ∧ a.2 % 4 ≠ 0 then
        (l.erase a).all fun b =>
          if b.2 % 4 = 0 then true else
          let d := sep a.1 b.1
          match cutIndex d with
          | none => false
          | some i =>
            let p := project d i
            let cs' := cs.map p
            !fm cs' || check guide k (64 * (path + 1) + l.idxOf b) cs'
              (shapes.map (List.map p)) (pushRows p l)
      else false

private theorem zero_shape {n : ℕ} {shapes : List (List (Vec n))} (x : Vec n)
    (hs : shapes.any (fun s => s.all (fun v => decide (v = 0))) = true) :
    ∃ s ∈ shapes, ∀ v ∈ s, dot v x = 0 := by
  simp only [List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  obtain ⟨s, hs, h⟩ := hs
  exact ⟨s, hs, fun v hv => by simp [h v hv, dot]⟩

private theorem shape_of_check {guide : List (ℕ × ℕ)} {path n k : ℕ} {cs : List (Vec n)}
    {shapes : List (List (Vec n))}
    {rows : List (Vec n × ℤ)} (pass : check guide k path cs shapes rows = true) (x : Vec n)
    (hc : ∀ v ∈ cs, 0 < dot v x) (hm : congruent rows x) :
    ∃ s ∈ shapes, ∀ v ∈ s, dot v x = 0 := by
  induction k generalizing cs shapes rows path with
  | zero => exact zero_shape x pass
  | succ k ih =>
    rw [check] at pass
    split at pass
    · exact zero_shape x (by assumption)
    split at pass
    · have hw : 4 ∣ weight rows (fun _ => 1) := hm (fun _ => 1)
      omega
    cases hfind : (sparse rows)[pivotAt guide path]? with
    | none => simp only [hfind, Bool.false_eq_true] at pass
    | some a =>
      simp only [hfind] at pass
      have hvalid : a ∈ sparse rows ∧ a.2 % 4 ≠ 0 := by
        by_contra hn
        simp only [ite_eq_right hn, Bool.false_eq_true] at pass
      rw [ite_eq_left hvalid] at pass
      have hodd : ¬ (4 : ℤ) ∣ a.2 := by have := hvalid.2; omega
      have hmc : congruent (sparse rows) x := congruent_sparse hm
      obtain ⟨b, hb, hbad, heq⟩ := must_collide hmc hvalid.1 hodd
      have hb' := List.all_eq_true.mp pass b hb
      simp only [show b.2 % 4 ≠ 0 by omega, ite_false] at hb'
      cases hi : cutIndex (sep a.1 b.1) with
      | none => simp [hi] at hb'
      | some i =>
        let d := sep a.1 b.1
        let p := project d i
        have hd : dot d x = 0 := by
          simp only [d, sep, dot, sub_mul, Finset.sum_sub_distrib]
          exact sub_eq_zero.mpr heq.symm
        have hn : d i ≠ 0 := by
          have := List.find?_some hi
          simpa [d] using this
        have hpv (v : Vec n) : dot (p v) x = |d i| * dot v x := dot_project d v x i hd
        have hc' : ∀ v ∈ cs.map p, 0 < dot v x := by
          intro v hv
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
          rw [hpv]; exact mul_pos (abs_pos.mpr hn) (hc u hu)
        have hf := fm_sound (cs.map p) x hc'
        let child := 64 * (path + 1) + (sparse rows).idxOf b
        have pass' : check guide k child (cs.map p) (shapes.map (List.map p))
            (pushRows p (sparse rows)) = true := by
          rw [hi] at hb'
          change (!fm (cs.map p) || check guide k child _ _ _) = true at hb'
          simpa only [hf, Bool.not_true, Bool.false_or] using hb'
        have hm' : congruent (pushRows p (sparse rows)) x := by
          intro w
          rw [weight_push]
          change 4 ∣ weight (sparse rows) (fun v => w (dot (p v) x))
          simp_rw [hpv]
          exact hmc (fun t => w (|d i| * t))
        obtain ⟨s, hs, hzero⟩ := ih pass' hc' hm'
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
        exact ⟨u, hu, fun v hv => by
          have hv' := hzero (p v) (List.mem_map.mpr ⟨v, hv, rfl⟩)
          rw [hpv, mul_eq_zero] at hv'
          exact hv'.resolve_left (abs_pos.mpr hn).ne'⟩

private def coord (k j : ℕ) : Vec k := fun i => if i.val + 1 = j then 1 else 0
private def gap (k j : ℕ) : Vec k := sep (coord k (j + 1)) (coord k j)

-- The table records homogeneous relations between consecutive positive gaps.
private def ratios (k : ℕ) (r : List ℕ) (unit : ℕ) : List (Vec k) :=
  (List.range k).map fun j i => gap k j i - (r[j]! : ℤ) * gap k unit i

private def shapes (k : ℕ) (c : Bool) : List (List (Vec k)) :=
  let equal := ratios k (List.replicate k 1) 0
  if c then
    if k ≤ 3 then [equal] else
    if k = 4 then [[sep (gap k 1) (gap k 3), fun i => gap k 0 i - gap k 1 i - gap k 2 i],
      [sep (gap k 0) (gap k 1), sep (gap k 1) (gap k 3)]] else
    if k = 5 then [equal, ratios k [3, 2, 1, 2, 1] 2] else
    if k = 6 then [equal, ratios k [3, 3, 1, 2, 1, 2] 2, ratios k [3, 2, 1, 2, 1, 1] 2] else []
  else if k = 6 then [ratios k [1, 1, 3, 1, 2, 3] 0] else []

-- Each label is an exponent and the parity of that exponent. Reflection about the
-- middle exponent preserves its parity because the polynomial's degree is even.
private def labels (k : ℕ) (c : Bool) (b : Fin (k + 1) → Bool) : List (Vec k × Bool) :=
  let ls := (List.finRange k).map fun i =>
    (coord k i.val, if i.val = 0 then false else b i.castSucc)
  ls ++ (if c then [(coord k k, b (Fin.last k))] else []) ++
    ls.reverse.map (fun t => (fun i => 2 * coord k k i - t.1 i, t.2))

private def normRows {k : ℕ} (s : List (Vec k × Bool)) : List (Vec k × ℤ) :=
  (s.flatMap fun a => s.map fun b => (fun i => a.1 i + b.1 i, if b.2 then -1 else 1)) ++
    s.map (fun a => (fun i => a.1 i + a.1 i, -1))

-- Pivot indices guide the finite calculation. The checker verifies every candidate
-- collision regardless of these indices; the table contains no assumed exclusions.
private def guide3C : Array (List (ℕ × ℕ)) := #[
  [], [], [], [(0, 2)], [], [(0, 2)], [], []]

private def guide4P : Array (List (ℕ × ℕ)) := #[
  [], [(0, 2)], [(0, 2)], [(0, 4)], [(0, 2)], [(0, 4)], [(0, 7)], []]

private def guide4C : Array (List (ℕ × ℕ)) := #[
  [], [], [(0, 2)], [], [(0, 2)], [], [(0, 4)], [], [(0, 2)], [], [(0, 4), (4164, 2)], [],
  [(0, 8), (65, 3)], [], [], []]

private def guide5C : Array (List (ℕ × ℕ)) := #[
  [], [], [], [(0, 2)], [], [(0, 2)], [], [(0, 4)], [], [(0, 2)], [], [(0, 4)], [], [(0, 4)], [],
  [(0, 6)], [], [(0, 2)], [], [(0, 4)], [], [(0, 4), (64, 1), (4160, 3), (266309, 1), (4178, 2)],
  [], [(0, 6)], [], [(0, 14), (71, 2), (74, 1)], [], [(4553, 4)], [], [(4550, 4)], [], []]

private def guide6P : Array (List (ℕ × ℕ)) := #[
  [], [(0, 2)], [(0, 2)], [(0, 4)], [(0, 2)], [(0, 4)], [(0, 4)], [(0, 6)], [(0, 2)], [(0, 4)],
  [(0, 4)], [(0, 6)], [(0, 4)], [(0, 6)], [(0, 6)], [(0, 8)], [(0, 2)], [(0, 4)], [(0, 4)],
  [(0, 6)], [(0, 4), (64, 1), (4160, 2), (266310, 1), (4186, 4)],
  [(0, 6), (64, 1), (4160, 6), (266304, 3), (17043532, 1), (4182, 4)],
  [(0, 6), (4163, 6), (4165, 4), (4172, 4)], [(0, 8)],
  [(0, 4), (64, 1), (4160, 2), (266304, 5), (266310, 6), (4186, 4), (74, 24)],
  [(0, 6), (64, 1), (266308, 12), (4182, 4), (74, 20)],
  [(0, 6), (266502, 4), (4165, 4), (4169, 4), (74, 20)], [(4685, 6)],
  [(291078, 6), (4549, 4), (4551, 4), (71, 3), (72, 3)], [(4681, 6), (299648, 3)],
  [(4678, 6), (19165249, 4)], []]

private def guide6C : Array (List (ℕ × ℕ)) := #[
  [], [], [(0, 2)], [], [(0, 2)], [], [(0, 4)], [], [(0, 2)], [], [(0, 4)], [], [(0, 4)], [],
  [(0, 6)], [], [(0, 2)], [], [(0, 4)], [], [(0, 4)], [], [(0, 6)], [], [(0, 4)], [], [(0, 6)],
  [], [(0, 6)], [], [(0, 8)], [], [(0, 2)], [], [(0, 4)], [], [(0, 4)], [], [(0, 6)], [],
  [(0, 4), (64, 1), (4160, 2), (266311, 4), (17043974, 3), (4194, 5)], [],
  [(0, 6), (64, 1), (4160, 7), (266304, 2), (17043520, 3), (17043521, 2), (17043538, 3),
    (266313, 3), (17044105, 2), (4188, 5)],
  [], [(0, 6), (4163, 7), (4165, 2), (4168, 4), (4176, 4)], [], [(0, 8), (4166, 4), (4180, 6)],
  [], [(0, 4), (64, 1), (4160, 2), (266304, 9), (266311, 14), (4194, 5), (75, 32)], [],
  [(0, 6), (64, 1), (266308, 3), (266309, 3), (4188, 5), (75, 26)], [],
  [(0, 6), (266500, 4), (266501, 1), (17056137, 2), (266503, 8), (4165, 2), (4168, 4),
    (4173, 4), (75, 26)],
  [], [(4678, 4), (4687, 6), (73, 1)], [],
  [(291076, 4), (291077, 1), (291079, 11), (4549, 2), (4552, 4), (4555, 4), (71, 3), (72, 3),
    (73, 3)],
  [], [(4678, 4), (4683, 6), (73, 3)], [], [(4678, 4), (4680, 6), (73, 6)], [], [], []]

private def hints (k : ℕ) (c : Bool) (b : Fin (k + 1) → Bool) : List (ℕ × ℕ) :=
  let bits := (List.ofFn b).tail
  let used := if c then bits else bits.dropLast
  let i := used.foldl (fun i bit => 2 * i + bit.toNat) 0
  let table := match k, c with
    | 3, true => guide3C
    | 4, false => guide4P
    | 4, true => guide4C
    | 5, true => guide5C
    | 6, false => guide6P
    | 6, true => guide6C
    | _, _ => #[]
  table[i]?.getD []

private def checkMask (k : ℕ) (c : Bool) (b : Fin (k + 1) → Bool) :=
  check (hints k c b) (k + 1) 0 ((List.range k).map (gap k)) (shapes k c) (normRows (labels k c b))

private noncomputable def polyOf (s : List ℕ) : ℤ[X] := (s.map (fun i => (X : ℤ[X]) ^ i)).sum

private theorem weight_from_singletons {α : Type} [DecidableEq α] (l : List (α × ℤ))
    (h : ∀ t, (4 : ℤ) ∣ weight l (fun z => if z = t then 1 else 0)) (w : α → ℤ) :
    4 ∣ weight l w := by
  classical
  let s := (l.map Prod.fst).toFinset
  have key (u : List (α × ℤ)) (hu : ∀ p ∈ u, p.1 ∈ s) : weight u w =
      ∑ t ∈ s, w t * weight u (fun z => if z = t then 1 else 0) := by
    induction u with
    | nil => simp [weight]
    | cons p u ih =>
      simp only [weight, List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib] at *
      rw [← ih (fun q hq => hu q (by simp [hq]))]
      simp [mul_ite, Finset.sum_ite_eq, hu p (by simp), mul_comm]
  rw [key l (fun p hp => List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))]
  exact Finset.dvd_sum fun t _ => dvd_mul_of_dvd_right (h t) _

private theorem even_degree {f : ℤ[X]} (h01 : IsZeroOnePoly f) (hr : IsReciprocalPoly f)
    (hnz : f.eval (-1) ≠ 0) : Even f.natDegree := by
  rcases Nat.even_or_odd f.natDegree with he | ho
  · exact he
  exfalso
  apply hnz
  let d := f.natDegree
  have refl (i : ℕ) (hi : i ≤ d) : f.coeff (d - i) = f.coeff i := by
    conv_rhs => rw [← show f.reverse = f from hr]
    rw [coeff_reverse, revAt_le hi]
  have hmem (i : ℕ) (hi : i ∈ f.support) : d - i ∈ f.support :=
    mem_support_iff.mpr (by rw [refl _ (le_natDegree_of_ne_zero (mem_support_iff.mp hi))];
                            exact mem_support_iff.mp hi)
  have hsign (i : ℕ) (hi : i ≤ d) : (-1 : ℤ) ^ (d - i) = -(-1) ^ i := by
    rcases Nat.even_or_odd i with he | he
    · obtain ⟨u, hu⟩ := ho
      obtain ⟨v, hv⟩ := he
      have h : Odd (d - i) := ⟨u - v, by change i ≤ f.natDegree at hi; dsimp [d]; omega⟩
      simp [h.neg_one_pow, (show Even i from ⟨v, hv⟩).neg_one_pow]
    · obtain ⟨u, hu⟩ := ho
      obtain ⟨v, hv⟩ := he
      have h : Even (d - i) := ⟨u - v, by change i ≤ f.natDegree at hi; dsimp [d]; omega⟩
      simp [h.neg_one_pow, (show Odd i from ⟨v, hv⟩).neg_one_pow]
  have heval : f.eval (-1) = ∑ i ∈ f.support, (-1 : ℤ) ^ i := by
    rw [eval_eq_sum]
    exact Finset.sum_congr rfl fun i hi => by simp [(h01 i).resolve_left (mem_support_iff.mp hi)]
  have heq : (∑ i ∈ f.support, (-1 : ℤ) ^ i) = ∑ i ∈ f.support, -(-1 : ℤ) ^ i := by
    apply Finset.sum_bij (fun i _ => d - i)
    · exact hmem
    · intro i hi j hj hij
      have := le_natDegree_of_ne_zero (mem_support_iff.mp hi)
      have := le_natDegree_of_ne_zero (mem_support_iff.mp hj)
      dsimp [d] at hij; omega
    · intro i hi
      exact ⟨_, hmem i hi, Nat.sub_sub_self (le_natDegree_of_ne_zero (mem_support_iff.mp hi))⟩
    · intro i hi
      rw [hsign i (le_natDegree_of_ne_zero (mem_support_iff.mp hi)), neg_neg]
  rw [Finset.sum_neg_distrib] at heq
  omega

private def palList (m : ℕ) (c : Bool) (l : List ℕ) :=
  l ++ (if c then [m] else []) ++ (l.reverse.map fun j => 2 * m - j)

private theorem support_list {f : ℤ[X]} (h01 : IsZeroOnePoly f) (hrec : IsReciprocalPoly f)
    (m : ℕ) (hm : f.natDegree = 2 * m) (hm0 : 0 < m) (h0 : f.coeff 0 = 1) :
    ∃ (l : List ℕ) (c : Bool), l.Pairwise (· < ·) ∧ l.head? = some 0 ∧
      (∀ j ∈ l, j < m) ∧ (palList m c l).length = f.support.card ∧
      f = polyOf (palList m c l) := by
  classical
  let s := f.support.filter (· < m)
  let l := s.sort (· ≤ ·)
  let c := decide (m ∈ f.support)
  have hl (i : ℕ) : i ∈ l ↔ i ∈ f.support ∧ i < m := by simp [l, s]
  have hmono : l.Pairwise (· < ·) := by
    have hn : l.Nodup := s.sort_nodup _
    have hw : l.Pairwise (· ≤ ·) := by
      dsimp [l]
      exact s.pairwise_sort _
    exact (hw.and hn).imp fun h => lt_of_le_of_ne h.1 h.2
  have hl0 : 0 ∈ l := (hl 0).mpr ⟨mem_support_iff.mpr (by rw [h0]; decide), hm0⟩
  have hhead : l.head? = some 0 := by
    cases hh : l with
    | nil => simp [hh] at hl0
    | cons a t =>
      rw [hh, List.pairwise_cons] at hmono
      rw [hh, List.mem_cons] at hl0
      have ha := hl0.elim Eq.symm (fun h => False.elim ((Nat.not_lt_zero _) (hmono.1 _ h)))
      simp [ha]
  have low (j : ℕ) (hj : j ∈ l) := (hl j).mp hj |>.2
  have flip (j : ℕ) (hj : j ≤ 2 * m) : 2 * m - j ∈ f.support ↔ j ∈ f.support := by
    simp only [mem_support_iff]
    have href : f.coeff (2 * m - j) = f.coeff j := by
      conv_rhs => rw [← show f.reverse = f from hrec]
      rw [coeff_reverse, hm, revAt_le hj]
    rw [href]
  let L := palList m c l
  have hmid : ∀ j ∈ (if c then [m] else [] : List ℕ), j = m := by
    cases c <;> simp +contextual
  have htop : ∀ j ∈ l.reverse.map (fun i => 2 * m - i), m < j := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    have := low i (List.mem_reverse.mp hi); omega
  have hn : L.Nodup := by
    have hln : l.Nodup := hmono.imp (fun h => ne_of_lt h)
    have hup : (l.reverse.map (fun i => 2 * m - i)).Nodup := by
      apply List.Nodup.map_on _ (show l.reverse.Nodup by simpa using hln)
      intro a ha b hb h
      have := low a (List.mem_reverse.mp ha)
      have := low b (List.mem_reverse.mp hb)
      omega
    have hmn : (if c then [m] else [] : List ℕ).Nodup := by cases c <;> simp
    dsimp [L, palList]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hln, hmn, ?_⟩, hup, ?_⟩
    · intro i hi j hj he
      have := low i hi
      have := hmid j hj
      omega
    · intro i hi j hj he
      have := htop j hj
      rcases List.mem_append.mp hi with hi | hi
      · have := low i hi; omega
      · have := hmid i hi; omega
  have hset : L.toFinset = f.support := by
    ext i
    simp only [List.mem_toFinset, L, palList, List.mem_append, List.mem_map, List.mem_reverse]
    constructor
    · rintro ((hi | hi) | ⟨a, ha, rfl⟩)
      · exact ((hl i).mp hi).1
      · have hi' := hmid i hi
        subst i
        simpa [c] using hi
      · have ha' := (hl a).mp ha
        exact (flip a (by omega)).mpr ha'.1
    · intro hi
      rcases lt_trichotomy i m with hl' | rfl | hg
      · exact Or.inl (Or.inl ((hl i).mpr ⟨hi, hl'⟩))
      · exact Or.inl (Or.inr (by simp [c, hi]))
      · have hbound := (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans_eq hm
        exact Or.inr ⟨2 * m - i, (hl _).mpr ⟨(flip i hbound).mpr hi, by omega⟩,
          Nat.sub_sub_self hbound⟩
  refine ⟨l, c, hmono, hhead, low, ?_, ?_⟩
  · change L.length = _
    rw [← hset, List.toFinset_card_of_nodup hn]
  · change f = polyOf L
    calc
      f = ∑ i ∈ f.support, X ^ i := by
        conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
        exact Finset.sum_congr rfl fun i hi => by
          simp [(h01 i).resolve_left (mem_support_iff.mp hi)]
      _ = _ := by rw [← hset]; exact List.sum_toFinset _ hn

private noncomputable def atomSum (l : List (ℤ × ℤ)) : ℤ[X] :=
  (l.map (fun p => (monomial p.1.toNat p.2 : ℤ[X]))).sum

private theorem coeff_atomSum (l : List (ℤ × ℤ)) (hl : ∀ p ∈ l, 0 ≤ p.1) (n : ℕ) :
    (atomSum l).coeff n = weight l (fun j => if j = (n : ℤ) then 1 else 0) := by
  induction l with
  | nil => simp [atomSum, weight]
  | cons p l ih =>
    have hp := hl p (by simp)
    have hh := ih (fun q hq => hl q (by simp [hq]))
    simp only [atomSum, weight, List.map_cons, List.sum_cons, coeff_add] at hh ⊢
    rw [hh, coeff_monomial, Finsupp.single_apply]
    by_cases he : p.1 = (n : ℤ)
    · simp [he]
    · have hn : p.1.toNat ≠ n := by omega
      simp [he, hn]

private theorem prod_atoms (a b : List ℕ) :
    polyOf a * (polyOf b).comp (-X) = atomSum (a.flatMap fun (i : ℕ) => b.map fun (j : ℕ) =>
      ((i : ℤ) + j, (-1 : ℤ) ^ j)) := by
  have row (i : ℕ) : (X : ℤ[X]) ^ i * (polyOf b).comp (-X) =
      atomSum (b.map fun (j : ℕ) => ((i : ℤ) + j, (-1 : ℤ) ^ j)) := by
    induction b with
    | nil => simp [polyOf, atomSum]
    | cons j b ih =>
      simp only [polyOf, atomSum, List.map_cons, List.sum_cons, add_comp, pow_comp,
        X_comp, mul_add] at ih ⊢
      rw [ih, ← C_mul_X_pow_eq_monomial, show (-X : ℤ[X]) = C (-1) * X by simp, mul_pow,
        ← map_pow, show ((i : ℤ) + j).toNat = i + j by omega, pow_add]
      ring
  induction a with
  | nil => simp [polyOf, atomSum]
  | cons i a ih =>
    simp only [polyOf, atomSum, List.map_cons, List.sum_cons, add_mul, List.flatMap_cons,
      List.map_append, List.sum_append] at *
    rw [ih, row]

private theorem square_atoms (l : List ℕ) :
    -(polyOf l).comp (X ^ 2) = atomSum (l.map fun (i : ℕ) => ((i : ℤ) + i, -1)) := by
  induction l with
  | nil => simp [polyOf, atomSum]
  | cons i l ih =>
    simp only [polyOf, atomSum, List.map_cons, List.sum_cons, add_comp, pow_comp, X_comp,
      neg_add] at ih ⊢
    rw [ih, ← C_mul_X_pow_eq_monomial, show ((i : ℤ) + i).toNat = 2 * i by omega, pow_mul]
    simp

private theorem norm_congruent {k : ℕ} (x : Vec k) (labs : List (Vec k × Bool)) (l : List ℕ)
    (he : labs.map (fun t => (dot t.1 x, if t.2 then (-1 : ℤ) else 1)) =
      l.map (fun (j : ℕ) => ((j : ℤ), (-1 : ℤ) ^ j)))
    (hm : ((polyOf l).comp (X ^ 2)).map (Int.castRingHom (ZMod 4)) =
      ((polyOf l) * (polyOf l).comp (-X)).map (Int.castRingHom (ZMod 4))) :
    congruent (normRows labs) x := by
  let A := (l.flatMap fun (i : ℕ) => l.map fun (j : ℕ) => ((i : ℤ) + j, (-1 : ℤ) ^ j)) ++
    l.map (fun (i : ℕ) => ((i : ℤ) + i, (-1 : ℤ)))
  have hdvd (t : ℤ) : (4 : ℤ) ∣ weight A (fun j => if j=t then 1 else 0) := by
    have hnon : ∀ p ∈ A, 0 ≤ p.1 := by
      simp only [A, List.mem_append, List.mem_flatMap, List.mem_map]
      rintro p (⟨i, _, j, _, rfl⟩ | ⟨i, _, rfl⟩) <;> positivity
    by_cases ht : 0 ≤ t
    · have ht' : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht
      rw [← ht', ← coeff_atomSum _ hnon]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
      have heq : atomSum A = polyOf l * (polyOf l).comp (-X) - (polyOf l).comp (X ^ 2) := by
        rw [sub_eq_add_neg, prod_atoms, square_atoms]
        simp [A, atomSum]
      have hz : (atomSum A).map (Int.castRingHom (ZMod 4)) = 0 := by
        rw [heq, Polynomial.map_sub, hm, sub_self]
      simpa only [coeff_map, eq_intCast, coeff_zero] using congrArg (fun p => p.coeff t.toNat) hz
    · have hz : weight A (fun j => if j = t then 1 else 0) = 0 := by
        unfold weight
        apply List.sum_eq_zero
        intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        simp [show p.1 ≠ t by have := hnon p hp; omega]
      simp [hz]
  have bridge : pushRows (fun v => dot v x) (normRows labs) = A := by
    let raw (s : List (ℤ × ℤ)) := (s.flatMap fun a => s.map fun b => (a.1 + b.1, b.2)) ++
      s.map (fun a => (a.1 + a.1, (-1 : ℤ)))
    have add (a b : Vec k) : dot (fun i => a i + b i) x = dot a x + dot b x := by
      simp [dot, add_mul, Finset.sum_add_distrib]
    calc
      _ = raw (labs.map (fun t => (dot t.1 x, if t.2 then (-1 : ℤ) else 1))) := by
        simp [normRows, pushRows, raw, List.map_flatMap, List.flatMap_map, List.map_map,
          Function.comp_def, add]
      _ = A := by rw [he]; simp [raw, A, List.flatMap_map, List.map_map, Function.comp_def]
  intro w
  have h := weight_from_singletons A hdvd w
  rw [← bridge, weight_push] at h
  exact h

private theorem dot_coord {k : ℕ} (a : ℕ → ℕ) (ha : a 0 = 0) {j : ℕ} (hj : j ≤ k) :
    dot (coord k j) (fun i => (a (i.val + 1) : ℤ)) = a j := by
  cases j with
  | zero => simp [dot, coord, ha]
  | succ j =>
    let t : Fin k := ⟨j, by omega⟩
    rw [dot, Finset.sum_eq_single t]
    · simp [coord, t]
    · intro b _ hb
      have hh : b.val + 1 ≠ j + 1 := fun h => hb (Fin.ext (by dsimp [t]; omega))
      simp only [coord, ite_eq_right hh, zero_mul]
    · simp

private theorem dot_sub {k : ℕ} (v w x : Vec k) : dot (sep v w) x = dot v x - dot w x := by
  simp [sep, dot, sub_mul, Finset.sum_sub_distrib]

private theorem dot_gap {k : ℕ} (a : ℕ → ℕ) (ha : a 0 = 0) {j : ℕ} (hj : j < k) :
    dot (gap k j) (fun i => (a (i.val + 1) : ℤ)) = (a (j + 1) : ℤ) - a j := by
  rw [gap, dot_sub, dot_coord a ha (by omega), dot_coord a ha (by omega)]

private theorem ratio_eq {k u : ℕ} (r : List ℕ) (a : ℕ → ℕ) (ha : a 0 = 0) (hu : u < k)
    (h : ∀ v ∈ ratios k r u, dot v (fun i => (a (i.val + 1) : ℤ)) = 0) {j : ℕ} (hj : j < k) :
    (a (j + 1) : ℤ) - a j = r[j]! * ((a (u + 1) : ℤ) - a u) := by
  have hv := h _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have hs : dot (fun i => gap k j i - (r[j]! : ℤ) * gap k u i) (fun i => (a (i.val + 1) : ℤ)) =
      dot (gap k j) (fun i => (a (i.val + 1) : ℤ)) -
      (r[j]! : ℤ) * dot (gap k u) (fun i => (a (i.val + 1) : ℤ)) := by
    simp [dot, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hs, dot_gap a ha hj, dot_gap a ha hu] at hv
  exact sub_eq_zero.mp hv

private noncomputable def geomP (d r : ℕ) : ℤ[X] := ∑ j ∈ Finset.range r, (X ^ d) ^ j

private theorem no_geom {f : ℤ[X]} (hm : f.Monic) (hi : Irreducible f)
    (hnc : IsNoncyclotomic f) {d r : ℕ} (hd : 0 < d) (hr : 1 < r) : ¬geomP d r ∣ f := by
  rintro ⟨q, hq⟩
  have hnu : ¬ IsUnit (geomP d r) := by
    intro hu
    have he := hu.map (evalRingHom (1 : ℤ))
    have hv : (geomP d r).eval 1 = (r : ℤ) := by simp [geomP, eval_finsetSum]
    change IsUnit ((geomP d r).eval 1) at he
    rw [hv, Int.isUnit_iff] at he
    omega
  have hqu := (hi.isUnit_or_isUnit hq).resolve_left hnu
  have hdvd : geomP d r ∣ X ^ (d * r) - 1 := by
    refine ⟨X ^ d - 1, ?_⟩
    rw [geomP, pow_mul, geom_sum_mul]
  have hfg : f ∣ geomP d r := by
    rw [hq]
    simpa only [IsUnit.mul_right_dvd hqu] using (dvd_refl (geomP d r))
  have hd' := hfg.trans hdvd
  rw [← prod_cyclotomic_eq_X_pow_sub_one (Nat.mul_pos hd (by omega : 0 < r))] at hd'
  obtain ⟨e, he, hdv⟩ := (hi.prime.dvd_finsetProd_iff _).mp hd'
  have he0 := Nat.pos_of_mem_divisors he
  exact hnc e he0 (eq_of_monic_of_associated hm (cyclotomic.monic e ℤ)
    (hi.associated_of_dvd (cyclotomic.irreducible he0) hdv))

private theorem polyOf_scale (l : List ℕ) (d : ℕ) :
    polyOf (l.map fun j => d * j) = (polyOf l).comp (X ^ d) := by
  induction l with
  | nil => simp [polyOf]
  | cons j l ih =>
    simp only [polyOf, List.map_cons, List.sum_cons, add_comp, pow_comp, X_comp] at *
    rw [pow_mul, ih]

private theorem geom_comp_pow (d t r : ℕ) : (geomP t r).comp (X ^ d) = geomP (d * t) r := by
  induction r with
  | zero => simp [geomP]
  | succ r ih =>
    unfold geomP at ih ⊢
    simp only [Finset.sum_range_succ, add_comp, pow_comp, X_comp, ih, pow_mul]

private theorem scaled_factor {f : ℤ[X]} (hm : f.Monic) (hi : Irreducible f)
    (hnc : IsNoncyclotomic f) {l : List ℕ} {d t r : ℕ} (hd : 0 < d) (ht : 0 < t)
    (hr : 1 < r) (hf : f = polyOf (l.map fun j => d * j)) (hdiv : geomP t r ∣ polyOf l) :
    False := by
  apply no_geom hm hi hnc (d := d * t) (Nat.mul_pos hd ht) hr
  obtain ⟨q, hq⟩ := hdiv
  refine ⟨q.comp (X ^ d), ?_⟩
  rw [hf, polyOf_scale, hq, mul_comp]
  congr 1
  exact geom_comp_pow d t r

private theorem pattern0 {f : ℤ[X]} (hm : f.Monic) (hi : Irreducible f)
    (hnc : IsNoncyclotomic f) (a : ℕ → ℕ) (ha : a 0 = 0)
    (hpos : ∀ j < 1, a j < a (j + 1))
    (hf : f = polyOf (palList (a 1) true ((List.range 1).map a)))
    (hs : ∀ v ∈ ratios 1 [1] 0,
      dot v (fun i => (a (i.val + 1) : ℤ)) = 0) : False := by
  let d := a 1 - a 0
  have hdu := hpos 0 (by decide)
  have hd : 0 < d := Nat.sub_pos_of_lt hdu
  have h0 := ratio_eq _ a ha (by decide) hs (j := 0) (by decide)
  norm_num at h0
  apply scaled_factor hm hi hnc (l := [0, 1, 2]) hd (by decide : 0 < 1)
    (by decide : 1 < 3)
  · rw [hf]
    congr 1
    change [a 0, a 1, 2 * a 1 - a 0] = [d * 0, d * 1, d * 2]
    simp only [List.cons.injEq, and_true]
    dsimp [d]
    omega
  · refine ⟨1, ?_⟩
    norm_num [polyOf, geomP, Finset.sum_range_succ]
    ring

private theorem pattern1 {f : ℤ[X]} (hm : f.Monic) (hi : Irreducible f)
    (hnc : IsNoncyclotomic f) (a : ℕ → ℕ) (ha : a 0 = 0)
    (hpos : ∀ j < 2, a j < a (j + 1))
    (hf : f = polyOf (palList (a 2) true ((List.range 2).map a)))
    (hs : ∀ v ∈ ratios 2 [1, 1] 0,
      dot v (fun i => (a (i.val + 1) : ℤ)) = 0) : False := by
  let d := a 1 - a 0
  have hdu := hpos 0 (by decide)
  have hd : 0 < d := Nat.sub_pos_of_lt hdu
  have h0 := ratio_eq _ a ha (by decide) hs (j := 0) (by decide)
  have h1 := ratio_eq _ a ha (by decide) hs (j := 1) (by decide)
  norm_num at h0 h1
  apply scaled_factor hm hi hnc (l := [0, 1, 2, 3, 4]) hd (by decide : 0 < 1)
    (by decide : 1 < 5)
  · rw [hf]
    congr 1
    change [a 0, a 1, a 2, 2 * a 2 - a 1, 2 * a 2 - a 0] = [d * 0, d * 1, d * 2, d * 3, d * 4]
    simp only [List.cons.injEq, and_true]
    dsimp [d]
    omega
  · refine ⟨1, ?_⟩
    norm_num [polyOf, geomP, Finset.sum_range_succ]
    ring

private theorem pattern2 {f : ℤ[X]} (hm : f.Monic) (hi : Irreducible f)
    (hnc : IsNoncyclotomic f) (a : ℕ → ℕ) (ha : a 0 = 0)
    (hpos : ∀ j < 3, a j < a (j + 1))
    (hf : f = polyOf (palList (a 3) true ((List.range 3).map a)))
    (hs : ∀ v ∈ ratios 3 [1, 1, 1] 0,
      dot v (fun i => (a (i.val + 1) : ℤ)) = 0) : False := by
  let d := a 1 - a 0
  have hdu := hpos 0 (by decide)
  have hd : 0 < d := Nat.sub_pos_of_lt hdu
  have h0 := ratio_eq _ a ha (by decide) hs (j := 0) (by decide)
  have h1 := ratio_eq _ a ha (by decide) hs (j := 1) (by decide)
  have h2 := ratio_eq _ a ha (by decide) hs (j := 2) (by decide)
  norm_num at h0 h1 h2
  apply scaled_factor hm hi hnc (l := [0, 1, 2, 3, 4, 5, 6]) hd (by decide : 0 < 1)
    (by decide : 1 < 7)
  · rw [hf]
    congr 1
    change [a 0, a 1, a 2, a 3, 2 * a 3 - a 2, 2 * a 3 - a 1, 2 * a 3 - a 0] = [d * 0, d * 1,
      d * 2, d * 3, d * 4, d * 5, d * 6]
    simp only [List.cons.injEq, and_true]
    dsimp [d]
    omega
  · refine ⟨1, ?_⟩
    norm_num [polyOf, geomP, Finset.sum_range_succ]
    ring

private theorem pattern3 {f : ℤ[X]} (hm : f.Monic) (hi : Irreducible f)
    (hnc : IsNoncyclotomic f) (a : ℕ → ℕ) (ha : a 0 = 0)
    (hpos : ∀ j < 5, a j < a (j + 1))
    (hf : f = polyOf (palList (a 5) true ((List.range 5).map a)))
    (hs : ∀ v ∈ ratios 5 [1, 1, 1, 1, 1] 0,
      dot v (fun i => (a (i.val + 1) : ℤ)) = 0) : False := by
  let d := a 1 - a 0
  have hdu := hpos 0 (by decide)
  have hd : 0 < d := Nat.sub_pos_of_lt hdu
  have h0 := ratio_eq _ a ha (by decide) hs (j := 0) (by decide)
  have h1 := ratio_eq _ a ha (by decide) hs (j := 1) (by decide)
  have h2 := ratio_eq _ a ha (by decide) hs (j := 2) (by decide)
  have h3 := ratio_eq _ a ha (by decide) hs (j := 3) (by decide)
  have h4 := ratio_eq _ a ha (by decide) hs (j := 4) (by decide)
  norm_num at h0 h1 h2 h3 h4
  apply scaled_factor hm hi hnc (l := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) hd (by decide : 0 < 1)
    (by decide : 1 < 11)
  · rw [hf]
    congr 1
    change [a 0, a 1, a 2, a 3, a 4, a 5, 2 * a 5 - a 4, 2 * a 5 - a 3, 2 * a 5 - a 2, 2 * a 5 -
      a 1, 2 * a 5 - a 0] = [d * 0, d * 1, d * 2, d * 3, d * 4, d * 5, d * 6, d * 7, d * 8,
      d * 9, d * 10]
    simp only [List.cons.injEq, and_true]
    dsimp [d]
    omega
  · refine ⟨1, ?_⟩
    norm_num [polyOf, geomP, Finset.sum_range_succ]
    ring

private theorem pattern4 {f : ℤ[X]} (hm : f.Monic) (hi : Irreducible f)
    (hnc : IsNoncyclotomic f) (a : ℕ → ℕ) (ha : a 0 = 0)
    (hpos : ∀ j < 6, a j < a (j + 1))
    (hf : f = polyOf (palList (a 6) true ((List.range 6).map a)))
    (hs : ∀ v ∈ ratios 6 [1, 1, 1, 1, 1, 1] 0,
      dot v (fun i => (a (i.val + 1) : ℤ)) = 0) : False := by
  let d := a 1 - a 0
  have hdu := hpos 0 (by decide)
  have hd : 0 < d := Nat.sub_pos_of_lt hdu
  have h0 := ratio_eq _ a ha (by decide) hs (j := 0) (by decide)
  have h1 := ratio_eq _ a ha (by decide) hs (j := 1) (by decide)
  have h2 := ratio_eq _ a ha (by decide) hs (j := 2) (by decide)
  have h3 := ratio_eq _ a ha (by decide) hs (j := 3) (by decide)
  have h4 := ratio_eq _ a ha (by decide) hs (j := 4) (by decide)
  have h5 := ratio_eq _ a ha (by decide) hs (j := 5) (by decide)
  norm_num at h0 h1 h2 h3 h4 h5
  apply scaled_factor hm hi hnc (l := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11,
    12]) hd (by decide : 0 < 1)
    (by decide : 1 < 13)
  · rw [hf]
    congr 1
    change [a 0, a 1, a 2, a 3, a 4, a 5, a 6, 2 * a 6 - a 5, 2 * a 6 - a 4, 2 * a 6 - a 3,
      2 * a 6 - a 2, 2 * a 6 - a 1, 2 * a 6 - a 0] = [d * 0, d * 1, d * 2, d * 3, d * 4, d * 5,
      d * 6, d * 7, d * 8, d * 9, d * 10, d * 11, d * 12]
    simp only [List.cons.injEq, and_true]
    dsimp [d]
    omega
  · refine ⟨1, ?_⟩
    norm_num [polyOf, geomP, Finset.sum_range_succ]
    ring

private theorem pattern5 {f : ℤ[X]} (hm : f.Monic) (hi : Irreducible f)
    (hnc : IsNoncyclotomic f) (a : ℕ → ℕ) (ha : a 0 = 0)
    (hpos : ∀ j < 5, a j < a (j + 1))
    (hf : f = polyOf (palList (a 5) true ((List.range 5).map a)))
    (hs : ∀ v ∈ ratios 5 [3, 2, 1, 2, 1] 2,
      dot v (fun i => (a (i.val + 1) : ℤ)) = 0) : False := by
  let d := a 3 - a 2
  have hdu := hpos 2 (by decide)
  have hd : 0 < d := Nat.sub_pos_of_lt hdu
  have h0 := ratio_eq _ a ha (by decide) hs (j := 0) (by decide)
  have h1 := ratio_eq _ a ha (by decide) hs (j := 1) (by decide)
  have h2 := ratio_eq _ a ha (by decide) hs (j := 2) (by decide)
  have h3 := ratio_eq _ a ha (by decide) hs (j := 3) (by decide)
  have h4 := ratio_eq _ a ha (by decide) hs (j := 4) (by decide)
  norm_num at h0 h1 h2 h3 h4
  apply scaled_factor hm hi hnc (l := [0, 3, 5, 6, 8, 9, 10, 12, 13, 15, 18]) hd (by decide : 0 < 1)
    (by decide : 1 < 11)
  · rw [hf]
    congr 1
    change [a 0, a 1, a 2, a 3, a 4, a 5, 2 * a 5 - a 4, 2 * a 5 - a 3, 2 * a 5 - a 2, 2 * a 5 -
      a 1, 2 * a 5 - a 0] = [d * 0, d * 3, d * 5, d * 6, d * 8, d * 9, d * 10, d * 12, d * 13,
      d * 15, d * 18]
    simp only [List.cons.injEq, and_true]
    dsimp [d]
    omega
  · refine ⟨1 - X ^ 1 + X ^ 3 - X ^ 4 + X ^ 5 - X ^ 7 + X ^ 8, ?_⟩
    norm_num [polyOf, geomP, Finset.sum_range_succ]
    ring

private theorem pattern6 {f : ℤ[X]} (hm : f.Monic) (hi : Irreducible f)
    (hnc : IsNoncyclotomic f) (a : ℕ → ℕ) (ha : a 0 = 0)
    (hpos : ∀ j < 6, a j < a (j + 1))
    (hf : f = polyOf (palList (a 6) true ((List.range 6).map a)))
    (hs : ∀ v ∈ ratios 6 [3, 3, 1, 2, 1, 2] 2,
      dot v (fun i => (a (i.val + 1) : ℤ)) = 0) : False := by
  let d := a 3 - a 2
  have hdu := hpos 2 (by decide)
  have hd : 0 < d := Nat.sub_pos_of_lt hdu
  have h0 := ratio_eq _ a ha (by decide) hs (j := 0) (by decide)
  have h1 := ratio_eq _ a ha (by decide) hs (j := 1) (by decide)
  have h2 := ratio_eq _ a ha (by decide) hs (j := 2) (by decide)
  have h3 := ratio_eq _ a ha (by decide) hs (j := 3) (by decide)
  have h4 := ratio_eq _ a ha (by decide) hs (j := 4) (by decide)
  have h5 := ratio_eq _ a ha (by decide) hs (j := 5) (by decide)
  norm_num at h0 h1 h2 h3 h4 h5
  apply scaled_factor hm hi hnc (l := [0, 3, 6, 7, 9, 10, 12, 14, 15, 17, 18, 21,
    24]) hd (by decide : 0 < 1)
    (by decide : 1 < 13)
  · rw [hf]
    congr 1
    change [a 0, a 1, a 2, a 3, a 4, a 5, a 6, 2 * a 6 - a 5, 2 * a 6 - a 4, 2 * a 6 - a 3,
      2 * a 6 - a 2, 2 * a 6 - a 1, 2 * a 6 - a 0] = [d * 0, d * 3, d * 6, d * 7, d * 9, d * 10,
      d * 12, d * 14, d * 15, d * 17, d * 18, d * 21, d * 24]
    simp only [List.cons.injEq, and_true]
    dsimp [d]
    omega
  · refine ⟨1 - X ^ 1 + X ^ 3 - X ^ 4 + X ^ 6 - X ^ 8 + X ^ 9 - X ^ 11 + X ^ 12, ?_⟩
    norm_num [polyOf, geomP, Finset.sum_range_succ]
    ring

private theorem pattern7 {f : ℤ[X]} (hm : f.Monic) (hi : Irreducible f)
    (hnc : IsNoncyclotomic f) (a : ℕ → ℕ) (ha : a 0 = 0)
    (hpos : ∀ j < 6, a j < a (j + 1))
    (hf : f = polyOf (palList (a 6) true ((List.range 6).map a)))
    (hs : ∀ v ∈ ratios 6 [3, 2, 1, 2, 1, 1] 2,
      dot v (fun i => (a (i.val + 1) : ℤ)) = 0) : False := by
  let d := a 3 - a 2
  have hdu := hpos 2 (by decide)
  have hd : 0 < d := Nat.sub_pos_of_lt hdu
  have h0 := ratio_eq _ a ha (by decide) hs (j := 0) (by decide)
  have h1 := ratio_eq _ a ha (by decide) hs (j := 1) (by decide)
  have h2 := ratio_eq _ a ha (by decide) hs (j := 2) (by decide)
  have h3 := ratio_eq _ a ha (by decide) hs (j := 3) (by decide)
  have h4 := ratio_eq _ a ha (by decide) hs (j := 4) (by decide)
  have h5 := ratio_eq _ a ha (by decide) hs (j := 5) (by decide)
  norm_num at h0 h1 h2 h3 h4 h5
  apply scaled_factor hm hi hnc (l := [0, 3, 5, 6, 8, 9, 10, 11, 12, 14, 15, 17,
    20]) hd (by decide : 0 < 1)
    (by decide : 1 < 13)
  · rw [hf]
    congr 1
    change [a 0, a 1, a 2, a 3, a 4, a 5, a 6, 2 * a 6 - a 5, 2 * a 6 - a 4, 2 * a 6 - a 3,
      2 * a 6 - a 2, 2 * a 6 - a 1, 2 * a 6 - a 0] = [d * 0, d * 3, d * 5, d * 6, d * 8, d * 9,
      d * 10, d * 11, d * 12, d * 14, d * 15, d * 17, d * 20]
    simp only [List.cons.injEq, and_true]
    dsimp [d]
    omega
  · refine ⟨1 - X ^ 1 + X ^ 3 - X ^ 4 + X ^ 5 - X ^ 7 + X ^ 8, ?_⟩
    norm_num [polyOf, geomP, Finset.sum_range_succ]
    ring

private theorem pattern8 {f : ℤ[X]} (hm : f.Monic) (hi : Irreducible f)
    (hnc : IsNoncyclotomic f) (a : ℕ → ℕ) (ha : a 0 = 0)
    (hpos : ∀ j < 6, a j < a (j + 1))
    (hf : f = polyOf (palList (a 6) false ((List.range 6).map a)))
    (hs : ∀ v ∈ ratios 6 [1, 1, 3, 1, 2, 3] 0,
      dot v (fun i => (a (i.val + 1) : ℤ)) = 0) : False := by
  let d := a 1 - a 0
  have hdu := hpos 0 (by decide)
  have hd : 0 < d := Nat.sub_pos_of_lt hdu
  have h0 := ratio_eq _ a ha (by decide) hs (j := 0) (by decide)
  have h1 := ratio_eq _ a ha (by decide) hs (j := 1) (by decide)
  have h2 := ratio_eq _ a ha (by decide) hs (j := 2) (by decide)
  have h3 := ratio_eq _ a ha (by decide) hs (j := 3) (by decide)
  have h4 := ratio_eq _ a ha (by decide) hs (j := 4) (by decide)
  have h5 := ratio_eq _ a ha (by decide) hs (j := 5) (by decide)
  norm_num at h0 h1 h2 h3 h4 h5
  apply scaled_factor hm hi hnc (l := [0, 1, 2, 5, 6, 8, 14, 16, 17, 20, 21,
    22]) hd (by decide : 0 < 3)
    (by decide : 1 < 3)
  · rw [hf]
    congr 1
    change [a 0, a 1, a 2, a 3, a 4, a 5, 2 * a 6 - a 5, 2 * a 6 - a 4, 2 * a 6 - a 3, 2 * a 6 -
      a 2, 2 * a 6 - a 1, 2 * a 6 - a 0] = [d * 0, d * 1, d * 2, d * 5, d * 6, d * 8, d * 14,
      d * 16, d * 17, d * 20, d * 21, d * 22]
    simp only [List.cons.injEq, and_true]
    dsimp [d]
    omega
  · refine ⟨1 + X ^ 1 + X ^ 2 - X ^ 3 - X ^ 4 + X ^ 6 + X ^ 10 - X ^ 12 - X ^ 13 + X ^ 14 +
    X ^ 15 + X ^ 16, ?_⟩
    norm_num [polyOf, geomP, Finset.sum_range_succ]
    ring

private theorem nine0 {f : ℤ[X]} (hm : f.Monic) (hi : Irreducible f)
    (hnc : IsNoncyclotomic f) (a : ℕ → ℕ) (ha : a 0 = 0)
    (hp : ∀ j < 4, a j < a (j + 1))
    (hf : f = polyOf (palList (a 4) true ((List.range 4).map a)))
    (hs : ∀ v ∈ [sep (gap 4 1) (gap 4 3), fun i => gap 4 0 i - gap 4 1 i - gap 4 2 i],
      dot v (fun i => (a (i.val + 1) : ℤ)) = 0) : False := by
  have h1 := hs _ (List.Mem.head _)
  have h2 := hs _ (List.Mem.tail _ (List.Mem.head _))
  change dot (sep _ _) _ = 0 at h1
  rw [dot_sub, dot_gap a ha (by decide), dot_gap a ha (by decide)] at h1
  change dot (sep (sep (gap 4 0) (gap 4 1)) (gap 4 2)) _ = 0 at h2
  rw [dot_sub, dot_sub, dot_gap a ha (by decide), dot_gap a ha (by decide),
    dot_gap a ha (by decide)] at h2
  change ((a 2 : ℤ) - a 1) - ((a 4 : ℤ) - a 3) = 0 at h1
  change (((a 1 : ℤ) - a 0) - ((a 2 : ℤ) - a 1)) - ((a 3 : ℤ) - a 2) = 0 at h2
  have h01 : a 0 < a 1 := hp 0 (by decide)
  have h12 : a 1 < a 2 := hp 1 (by decide)
  have h23 : a 2 < a 3 := hp 2 (by decide)
  have h34 : a 3 < a 4 := hp 3 (by decide)
  have e3 : a 3 = 2 * a 1 := by omega
  have e4 : a 4 = a 1 + a 2 := by omega
  apply no_geom hm hi hnc (d := a 1) (by omega) (by decide : 1 < 3)
  refine ⟨geomP (a 2) 3, ?_⟩
  have he : palList (a 4) true ((List.range 4).map a) = [0, a 1, a 2, a 1 + a 1, a 1 + a 2, a 2 +
    a 2, a 1 + a 1 + a 2, a 1 + a 2 + a 2, a 1 + a 1 + a 2 + a 2] := by
    change [a 0, a 1, a 2, a 3, a 4, 2 * a 4 - a 3, 2 * a 4 - a 2, 2 * a 4 - a 1, 2 * a 4 - a 0] = _
    rw [ha, e3, e4]
    simp only [List.cons.injEq, and_true, true_and]
    repeat' constructor <;> omega
  rw [hf, he]
  norm_num [polyOf, geomP, Finset.sum_range_succ, pow_add]
  ring

private theorem nine1 {f : ℤ[X]} (hm : f.Monic) (hi : Irreducible f)
    (hnc : IsNoncyclotomic f) (a : ℕ → ℕ) (ha : a 0 = 0)
    (hp : ∀ j < 4, a j < a (j + 1))
    (hf : f = polyOf (palList (a 4) true ((List.range 4).map a)))
    (hs : ∀ v ∈ [sep (gap 4 0) (gap 4 1), sep (gap 4 1) (gap 4 3)],
      dot v (fun i => (a (i.val + 1) : ℤ)) = 0) : False := by
  have h1 := hs _ (List.Mem.head _)
  have h2 := hs _ (List.Mem.tail _ (List.Mem.head _))
  change dot (sep _ _) _ = 0 at h1
  rw [dot_sub, dot_gap a ha (by decide), dot_gap a ha (by decide)] at h1
  rw [dot_sub, dot_gap a ha (by decide), dot_gap a ha (by decide)] at h2
  change ((a 1 : ℤ) - a 0) - ((a 2 : ℤ) - a 1) = 0 at h1
  change ((a 2 : ℤ) - a 1) - ((a 4 : ℤ) - a 3) = 0 at h2
  have h01 : a 0 < a 1 := hp 0 (by decide)
  have h12 : a 1 < a 2 := hp 1 (by decide)
  have h23 : a 2 < a 3 := hp 2 (by decide)
  have h34 : a 3 < a 4 := hp 3 (by decide)
  have e2 : a 2 = 2 * a 1 := by omega
  have e4 : a 4 = a 1 + a 3 := by omega
  apply no_geom hm hi hnc (d := a 1) (by omega) (by decide : 1 < 3)
  refine ⟨geomP (a 3) 3, ?_⟩
  have he : palList (a 4) true ((List.range 4).map a) = [0, a 1, a 1 + a 1, a 3, a 1 + a 3, a 1 +
    a 1 + a 3, a 3 + a 3, a 1 + a 3 + a 3, a 1 + a 1 + a 3 + a 3] := by
    change [a 0, a 1, a 2, a 3, a 4, 2 * a 4 - a 3, 2 * a 4 - a 2, 2 * a 4 - a 1, 2 * a 4 - a 0] = _
    rw [ha, e2, e4]
    simp only [List.cons.injEq, and_true, true_and]
    repeat' constructor <;> omega
  rw [hf, he]
  norm_num [polyOf, geomP, Finset.sum_range_succ, pow_add]
  ring

private theorem impossible_shape {f : ℤ[X]} (hm : f.Monic) (hi : Irreducible f)
    (hnc : IsNoncyclotomic f) (k : ℕ) (c : Bool) (a : ℕ → ℕ) (ha : a 0 = 0)
    (hp : ∀ j < k, a j < a (j + 1))
    (hf : f = polyOf (palList (a k) c ((List.range k).map a))) (hk : 1 ≤ k) (hk' : k ≤ 7)
    (hs : ∃ s ∈ shapes k c, ∀ v ∈ s, dot v (fun i => (a (i.val + 1) : ℤ)) = 0) : False := by
  obtain ⟨s, hmem, hs⟩ := hs
  interval_cases k <;> cases c <;>
    norm_num [shapes, List.mem_cons] at hmem <;>
    repeat' rcases hmem with hmem | hmem
  all_goals first
    | exact pattern0 hm hi hnc a ha hp hf hs
    | exact pattern1 hm hi hnc a ha hp hf hs
    | exact pattern2 hm hi hnc a ha hp hf hs
    | exact pattern3 hm hi hnc a ha hp hf hs
    | exact pattern4 hm hi hnc a ha hp hf hs
    | exact pattern5 hm hi hnc a ha hp hf hs
    | exact pattern6 hm hi hnc a ha hp hf hs
    | exact pattern7 hm hi hnc a ha hp hf hs
    | exact pattern8 hm hi hnc a ha hp hf hs
    | exact nine0 hm hi hnc a ha hp hf hs
    | exact nine1 hm hi hnc a ha hp hf hs

private theorem small_square (checked : ∀ (k : ℕ) (c : Bool), 1 ≤ k → 2 * k + c.toNat < 15 →
    ∀ b, checkMask k c b = true) (f : ℤ[X]) (h01 : IsZeroOnePoly f) (hi : Irreducible f)
    (hr : IsReciprocalPoly f) (hnc : IsNoncyclotomic f) (hc : f.support.card < 15) :
    Irreducible (f.comp (X ^ 2)) := by
  classical
  by_contra hred
  have hm := monic_of_zeroOne h01 hi
  have hf0 := constant_of_reciprocal hm hr
  have hdeg := hm.natDegree_pos_of_not_isUnit hi.not_isUnit
  obtain ⟨m, hdeg'⟩ := even_degree h01 hr (neg_one_not_root hm hi hnc)
  have hdm : f.natDegree = 2 * m := by omega
  obtain ⟨l, c, horder, hhead, hlt, hlen, hpoly⟩ := support_list h01 hr m hdm (by omega) hf0
  let k := l.length
  let a (j : ℕ) := l[j]?.getD m
  have ha : a 0 = 0 := by
    simpa [a, ← List.head?_eq_getElem?] using congrArg (fun o => o.getD m) hhead
  have hk : 1 ≤ k := by cases h : l <;> simp_all [k]
  have hlast : a k = m := by simp [a, k]
  have hget {j : ℕ} (hj : j < k) : a j = l[j]'hj := by simp [a, List.getElem?_eq_getElem hj]
  have hp : ∀ j < k, a j < a (j + 1) := by
    intro j hj
    by_cases hh : j + 1 < k
    · rw [hget hj, hget hh]
      exact (List.pairwise_iff_getElem.mp horder) j (j + 1) hj hh (by omega)
    · rw [show j + 1=k by omega, hlast, hget hj]
      exact hlt _ (List.getElem_mem _)
  have hl : (List.range k).map a = l := by
    apply List.ext_getElem <;> simp +contextual [k, a]
  have card : 2 * k + c.toNat < 15 := by
    cases c <;> simp [palList, k] at hlen ⊢ <;> omega
  let x : Vec k := fun i => (a (i.val + 1) : ℤ)
  let b : Fin (k + 1) → Bool := fun i => decide (Odd (a i.val))
  have cpos : ∀ v ∈ (List.range k).map (gap k), 0 < dot v x := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    have hj' := List.mem_range.mp hj
    rw [show dot (gap k j) x = _ from dot_gap a ha hj']
    exact sub_pos.mpr (by exact_mod_cast hp j hj')
  let enc (j : ℕ) : ℤ × ℤ := (j, (-1 : ℤ) ^ j)
  let phys (v : Vec k × Bool) : ℤ × ℤ := (dot v.1 x, if v.2 then -1 else 1)
  let ls := (List.finRange k).map fun i =>
    (coord k i.val, if i.val=0 then false else b i.castSucc)
  have hsign (j : ℕ) : (if Odd j then (-1 : ℤ) else 1) = (-1 : ℤ) ^ j := by
    rcases Nat.even_or_odd j with h|h
    · simp [Nat.not_odd_iff_even.mpr h, h.neg_one_pow]
    · simp [h, h.neg_one_pow]
  have hls : ls.map phys = l.map enc := by
    rw [← hl]
    apply List.ext_getElem
    · simp [ls]
    · intro j hj hj'
      have h : j < k := by simpa [ls] using hj
      simp only [ls, List.getElem_map, List.getElem_finRange, List.getElem_range, phys, enc]
      change (dot (coord k j) x, if (if j = 0 then false else b ⟨j, by omega⟩)
          then -1 else 1) = ((a j : ℤ), (-1 : ℤ) ^ a j)
      rw [show dot (coord k j) x = _ from dot_coord a ha h.le]
      by_cases j0 : j=0
      · simp [j0, ha]
      · simp [j0, b, hsign]
  have hrfl (v : Vec k) : dot (fun i => 2 * coord k k i - v i) x = 2 * (m : ℤ) - dot v x := by
    have h := dot_coord a ha (j := k) le_rfl
    rw [hlast] at h
    simp only [dot, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at h ⊢
    rw [h]
  have hmirror (j : ℕ) (hj : j ∈ l) : enc (2 * m - j) = (2 * (m : ℤ) - j, (enc j).2) := by
    have := hlt j hj
    have sign : (-1 : ℤ) ^ (2 * m - j) = (-1 : ℤ) ^ j := by
      rw [show 2 * m - j = j + 2 * (m - j) by omega, pow_add, pow_mul]; simp
    simp [enc, sign, Nat.cast_sub (by omega : j ≤ 2 * m)]
  have hlabs : (labels k c b).map phys = (palList m c l).map enc := by
    change (ls ++ _ ++ _).map phys = _
    simp only [List.map_append, palList, hls]
    congr 1
    · congr 1
      cases c <;> simp [phys, enc, b, dot_coord a ha le_rfl, x, hlast, hsign]
    · let reflect (p : ℤ × ℤ) := (2 * (m : ℤ) - p.1, p.2)
      calc
        _ = (ls.map phys).reverse.map reflect := by simp [List.map_map, List.map_reverse,
              Function.comp_def, phys, reflect, hrfl, ls]
        _ = _ := by
          rw [hls, ← List.map_reverse, List.map_map, List.map_map]
          apply List.map_congr_left
          intro j hj
          exact (hmirror j (List.mem_reverse.mp hj)).symm
  have hmod := map_comp_sq_eq_mul f h01 hi hf0 hred
  rw [hpoly] at hmod
  have congr := norm_congruent x (labels k c b) _ hlabs hmod
  have result := shape_of_check (checked k c hk card b) x cpos congr
  exact impossible_shape hm hi hnc k c a ha hp (by rwa [hlast, hl]) hk (by omega) result

-- Only genuine support parities are enumerated: the first exponent is zero, and
-- the parity at the reflection center matters only if that exponent is present.
private theorem masks1PairsPrefixAll :
    checkMask 1 false ![false, false] = true := by
  decide +kernel

private theorem masks1Pairs (b : Fin 2 → Bool) : checkMask 1 false b = true := by
  let canonical : Fin 2 → Bool := ![false, false]
  have hl : labels 1 false b = labels 1 false canonical := rfl
  have hh : hints 1 false b = hints 1 false canonical := rfl
  unfold checkMask
  rw [hl, hh]
  change checkMask 1 false ![false, false] = true
  exact masks1PairsPrefixAll

private theorem masks1CenterPrefixAll (p1 : Bool) :
    checkMask 1 true ![false, p1] = true := by
  cases p1
  all_goals as_aux_lemma => decide +kernel

private theorem masks1Center (b : Fin 2 → Bool) : checkMask 1 true b = true := by
  let canonical : Fin 2 → Bool := ![false, b 1]
  have hl : labels 1 true b = labels 1 true canonical := rfl
  have hh : hints 1 true b = hints 1 true canonical := rfl
  unfold checkMask
  rw [hl, hh]
  change checkMask 1 true ![false, b 1] = true
  exact masks1CenterPrefixAll (b 1)

private theorem masks2PairsPrefixAll (p1 : Bool) :
    checkMask 2 false ![false, p1, false] = true := by
  cases p1
  all_goals as_aux_lemma => decide +kernel

private theorem masks2Pairs (b : Fin 3 → Bool) : checkMask 2 false b = true := by
  let canonical : Fin 3 → Bool := ![false, b 1, false]
  have hl : labels 2 false b = labels 2 false canonical := rfl
  have hh : hints 2 false b = hints 2 false canonical := rfl
  unfold checkMask
  rw [hl, hh]
  change checkMask 2 false ![false, b 1, false] = true
  exact masks2PairsPrefixAll (b 1)

private theorem masks2CenterPrefixAll (p1 p2 : Bool) :
    checkMask 2 true ![false, p1, p2] = true := by
  cases p1 <;> cases p2
  all_goals as_aux_lemma => decide +kernel

private theorem masks2Center (b : Fin 3 → Bool) : checkMask 2 true b = true := by
  let canonical : Fin 3 → Bool := ![false, b 1, b 2]
  have hl : labels 2 true b = labels 2 true canonical := rfl
  have hh : hints 2 true b = hints 2 true canonical := rfl
  unfold checkMask
  rw [hl, hh]
  change checkMask 2 true ![false, b 1, b 2] = true
  exact masks2CenterPrefixAll (b 1) (b 2)

private theorem masks3PairsPrefixAll (p1 p2 : Bool) :
    checkMask 3 false ![false, p1, p2, false] = true := by
  cases p1 <;> cases p2
  all_goals as_aux_lemma => decide +kernel

private theorem masks3Pairs (b : Fin 4 → Bool) : checkMask 3 false b = true := by
  let canonical : Fin 4 → Bool := ![false, b 1, b 2, false]
  have hl : labels 3 false b = labels 3 false canonical := rfl
  have hh : hints 3 false b = hints 3 false canonical := rfl
  unfold checkMask
  rw [hl, hh]
  change checkMask 3 false ![false, b 1, b 2, false] = true
  exact masks3PairsPrefixAll (b 1) (b 2)

private theorem masks3CenterPrefixAll (p1 p2 p3 : Bool) :
    checkMask 3 true ![false, p1, p2, p3] = true := by
  cases p1 <;> cases p2 <;> cases p3
  all_goals as_aux_lemma => decide +kernel

private theorem masks3Center (b : Fin 4 → Bool) : checkMask 3 true b = true := by
  let canonical : Fin 4 → Bool := ![false, b 1, b 2, b 3]
  have hl : labels 3 true b = labels 3 true canonical := rfl
  have hh : hints 3 true b = hints 3 true canonical := rfl
  unfold checkMask
  rw [hl, hh]
  change checkMask 3 true ![false, b 1, b 2, b 3] = true
  exact masks3CenterPrefixAll (b 1) (b 2) (b 3)

private theorem masks4PairsPrefix0 (p2 p3 : Bool) :
    checkMask 4 false ![false, false, p2, p3, false] = true := by
  cases p2 <;> cases p3
  all_goals as_aux_lemma => decide +kernel

private theorem masks4PairsPrefix1 (p2 p3 : Bool) :
    checkMask 4 false ![false, true, p2, p3, false] = true := by
  cases p2 <;> cases p3
  all_goals as_aux_lemma => decide +kernel

private theorem masks4Pairs (b : Fin 5 → Bool) : checkMask 4 false b = true := by
  let canonical : Fin 5 → Bool := ![false, b 1, b 2, b 3, false]
  have hl : labels 4 false b = labels 4 false canonical := rfl
  have hh : hints 4 false b = hints 4 false canonical := rfl
  unfold checkMask
  rw [hl, hh]
  change checkMask 4 false ![false, b 1, b 2, b 3, false] = true
  cases b 1
  · exact masks4PairsPrefix0 (b 2) (b 3)
  · exact masks4PairsPrefix1 (b 2) (b 3)

private theorem masks4CenterPrefix0 (p2 p3 p4 : Bool) :
    checkMask 4 true ![false, false, p2, p3, p4] = true := by
  cases p2 <;> cases p3 <;> cases p4
  all_goals as_aux_lemma => decide +kernel

private theorem masks4CenterPrefix1 (p2 p3 p4 : Bool) :
    checkMask 4 true ![false, true, p2, p3, p4] = true := by
  cases p2 <;> cases p3 <;> cases p4
  all_goals as_aux_lemma => decide +kernel

private theorem masks4Center (b : Fin 5 → Bool) : checkMask 4 true b = true := by
  let canonical : Fin 5 → Bool := ![false, b 1, b 2, b 3, b 4]
  have hl : labels 4 true b = labels 4 true canonical := rfl
  have hh : hints 4 true b = hints 4 true canonical := rfl
  unfold checkMask
  rw [hl, hh]
  change checkMask 4 true ![false, b 1, b 2, b 3, b 4] = true
  cases b 1
  · exact masks4CenterPrefix0 (b 2) (b 3) (b 4)
  · exact masks4CenterPrefix1 (b 2) (b 3) (b 4)

private theorem masks5PairsPrefixAll (p1 p2 p3 p4 : Bool) :
    checkMask 5 false ![false, p1, p2, p3, p4, false] = true := by
  cases p1 <;> cases p2 <;> cases p3 <;> cases p4
  all_goals as_aux_lemma => decide +kernel

private theorem masks5Pairs (b : Fin 6 → Bool) : checkMask 5 false b = true := by
  let canonical : Fin 6 → Bool := ![false, b 1, b 2, b 3, b 4, false]
  have hl : labels 5 false b = labels 5 false canonical := rfl
  have hh : hints 5 false b = hints 5 false canonical := rfl
  unfold checkMask
  rw [hl, hh]
  change checkMask 5 false ![false, b 1, b 2, b 3, b 4, false] = true
  exact masks5PairsPrefixAll (b 1) (b 2) (b 3) (b 4)

private theorem masks5CenterPrefix00 (p3 p4 p5 : Bool) :
    checkMask 5 true ![false, false, false, p3, p4, p5] = true := by
  cases p3 <;> cases p4 <;> cases p5
  all_goals as_aux_lemma => decide +kernel

private theorem masks5CenterPrefix01 (p3 p4 p5 : Bool) :
    checkMask 5 true ![false, false, true, p3, p4, p5] = true := by
  cases p3 <;> cases p4 <;> cases p5
  all_goals as_aux_lemma => decide +kernel

private theorem masks5CenterPrefix10 (p3 p4 p5 : Bool) :
    checkMask 5 true ![false, true, false, p3, p4, p5] = true := by
  cases p3 <;> cases p4 <;> cases p5
  all_goals as_aux_lemma => decide +kernel

private theorem masks5CenterPrefix11 (p3 p4 p5 : Bool) :
    checkMask 5 true ![false, true, true, p3, p4, p5] = true := by
  cases p3 <;> cases p4 <;> cases p5
  all_goals as_aux_lemma => decide +kernel

private theorem masks5Center (b : Fin 6 → Bool) : checkMask 5 true b = true := by
  let canonical : Fin 6 → Bool := ![false, b 1, b 2, b 3, b 4, b 5]
  have hl : labels 5 true b = labels 5 true canonical := rfl
  have hh : hints 5 true b = hints 5 true canonical := rfl
  unfold checkMask
  rw [hl, hh]
  change checkMask 5 true ![false, b 1, b 2, b 3, b 4, b 5] = true
  cases b 1
  all_goals cases b 2
  · exact masks5CenterPrefix00 (b 3) (b 4) (b 5)
  · exact masks5CenterPrefix01 (b 3) (b 4) (b 5)
  · exact masks5CenterPrefix10 (b 3) (b 4) (b 5)
  · exact masks5CenterPrefix11 (b 3) (b 4) (b 5)

private theorem masks6PairsPrefix000 (p4 p5 : Bool) :
    checkMask 6 false ![false, false, false, false, p4, p5, false] = true := by
  cases p4 <;> cases p5
  all_goals as_aux_lemma => decide +kernel

private theorem masks6PairsPrefix001 (p4 p5 : Bool) :
    checkMask 6 false ![false, false, false, true, p4, p5, false] = true := by
  cases p4 <;> cases p5
  all_goals as_aux_lemma => decide +kernel

private theorem masks6PairsPrefix010 (p4 p5 : Bool) :
    checkMask 6 false ![false, false, true, false, p4, p5, false] = true := by
  cases p4 <;> cases p5
  all_goals as_aux_lemma => decide +kernel

private theorem masks6PairsPrefix011 (p4 p5 : Bool) :
    checkMask 6 false ![false, false, true, true, p4, p5, false] = true := by
  cases p4 <;> cases p5
  all_goals as_aux_lemma => decide +kernel

private theorem masks6PairsPrefix100 (p4 p5 : Bool) :
    checkMask 6 false ![false, true, false, false, p4, p5, false] = true := by
  cases p4 <;> cases p5
  all_goals as_aux_lemma => decide +kernel

private theorem masks6PairsPrefix101 (p4 p5 : Bool) :
    checkMask 6 false ![false, true, false, true, p4, p5, false] = true := by
  cases p4 <;> cases p5
  all_goals as_aux_lemma => decide +kernel

private theorem masks6PairsPrefix110Leaf00 :
    checkMask 6 false ![false, true, true, false, false, false, false] = true := by decide +kernel

private theorem masks6PairsPrefix110Leaf01 :
    checkMask 6 false ![false, true, true, false, false, true, false] = true := by decide +kernel

set_option maxHeartbeats 400000 in
-- This single parity assignment has 195 possible collisions to check.
private theorem masks6PairsPrefix110Leaf10 :
    checkMask 6 false ![false, true, true, false, true, false, false] = true := by decide +kernel

private theorem masks6PairsPrefix110Leaf11 :
    checkMask 6 false ![false, true, true, false, true, true, false] = true := by decide +kernel

private theorem masks6PairsPrefix110 (p4 p5 : Bool) :
    checkMask 6 false ![false, true, true, false, p4, p5, false] = true := by
  cases p4 <;> cases p5
  · exact masks6PairsPrefix110Leaf00
  · exact masks6PairsPrefix110Leaf01
  · exact masks6PairsPrefix110Leaf10
  · exact masks6PairsPrefix110Leaf11

set_option maxHeartbeats 400000 in
-- This single parity assignment has 215 possible collisions to check.
private theorem masks6PairsPrefix111Leaf00 :
    checkMask 6 false ![false, true, true, true, false, false, false] = true := by decide +kernel

private theorem masks6PairsPrefix111Leaf01 :
    checkMask 6 false ![false, true, true, true, false, true, false] = true := by decide +kernel

private theorem masks6PairsPrefix111Leaf10 :
    checkMask 6 false ![false, true, true, true, true, false, false] = true := by decide +kernel

private theorem masks6PairsPrefix111Leaf11 :
    checkMask 6 false ![false, true, true, true, true, true, false] = true := by decide +kernel

private theorem masks6PairsPrefix111 (p4 p5 : Bool) :
    checkMask 6 false ![false, true, true, true, p4, p5, false] = true := by
  cases p4 <;> cases p5
  · exact masks6PairsPrefix111Leaf00
  · exact masks6PairsPrefix111Leaf01
  · exact masks6PairsPrefix111Leaf10
  · exact masks6PairsPrefix111Leaf11

private theorem masks6Pairs (b : Fin 7 → Bool) : checkMask 6 false b = true := by
  let canonical : Fin 7 → Bool := ![false, b 1, b 2, b 3, b 4, b 5, false]
  have hl : labels 6 false b = labels 6 false canonical := rfl
  have hh : hints 6 false b = hints 6 false canonical := rfl
  unfold checkMask
  rw [hl, hh]
  change checkMask 6 false ![false, b 1, b 2, b 3, b 4, b 5, false] = true
  cases b 1
  all_goals cases b 2
  all_goals cases b 3
  · exact masks6PairsPrefix000 (b 4) (b 5)
  · exact masks6PairsPrefix001 (b 4) (b 5)
  · exact masks6PairsPrefix010 (b 4) (b 5)
  · exact masks6PairsPrefix011 (b 4) (b 5)
  · exact masks6PairsPrefix100 (b 4) (b 5)
  · exact masks6PairsPrefix101 (b 4) (b 5)
  · exact masks6PairsPrefix110 (b 4) (b 5)
  · exact masks6PairsPrefix111 (b 4) (b 5)

private theorem masks6CenterPrefix0000 (p5 p6 : Bool) :
    checkMask 6 true ![false, false, false, false, false, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

private theorem masks6CenterPrefix0001 (p5 p6 : Bool) :
    checkMask 6 true ![false, false, false, false, true, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

private theorem masks6CenterPrefix0010 (p5 p6 : Bool) :
    checkMask 6 true ![false, false, false, true, false, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

private theorem masks6CenterPrefix0011 (p5 p6 : Bool) :
    checkMask 6 true ![false, false, false, true, true, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

private theorem masks6CenterPrefix0100 (p5 p6 : Bool) :
    checkMask 6 true ![false, false, true, false, false, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

private theorem masks6CenterPrefix0101 (p5 p6 : Bool) :
    checkMask 6 true ![false, false, true, false, true, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

private theorem masks6CenterPrefix0110 (p5 p6 : Bool) :
    checkMask 6 true ![false, false, true, true, false, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

private theorem masks6CenterPrefix0111 (p5 p6 : Bool) :
    checkMask 6 true ![false, false, true, true, true, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

private theorem masks6CenterPrefix1000 (p5 p6 : Bool) :
    checkMask 6 true ![false, true, false, false, false, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

private theorem masks6CenterPrefix1001 (p5 p6 : Bool) :
    checkMask 6 true ![false, true, false, false, true, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 400000 in
-- This single parity assignment has 199 possible collisions to check.
private theorem masks6CenterPrefix1010Leaf00 :
    checkMask 6 true ![false, true, false, true, false, false, false] = true := by decide +kernel

private theorem masks6CenterPrefix1010Leaf01 :
    checkMask 6 true ![false, true, false, true, false, false, true] = true := by decide +kernel

set_option maxHeartbeats 400000 in
-- This single parity assignment has 207 possible collisions to check.
private theorem masks6CenterPrefix1010Leaf10 :
    checkMask 6 true ![false, true, false, true, false, true, false] = true := by decide +kernel

private theorem masks6CenterPrefix1010Leaf11 :
    checkMask 6 true ![false, true, false, true, false, true, true] = true := by decide +kernel

private theorem masks6CenterPrefix1010 (p5 p6 : Bool) :
    checkMask 6 true ![false, true, false, true, false, p5, p6] = true := by
  cases p5 <;> cases p6
  · exact masks6CenterPrefix1010Leaf00
  · exact masks6CenterPrefix1010Leaf01
  · exact masks6CenterPrefix1010Leaf10
  · exact masks6CenterPrefix1010Leaf11

private theorem masks6CenterPrefix1011 (p5 p6 : Bool) :
    checkMask 6 true ![false, true, false, true, true, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 400000 in
-- This single parity assignment has 251 possible collisions to check.
private theorem masks6CenterPrefix1100Leaf00 :
    checkMask 6 true ![false, true, true, false, false, false, false] = true := by decide +kernel

private theorem masks6CenterPrefix1100Leaf01 :
    checkMask 6 true ![false, true, true, false, false, false, true] = true := by decide +kernel

set_option maxHeartbeats 400000 in
-- This single parity assignment has 219 possible collisions to check.
private theorem masks6CenterPrefix1100Leaf10 :
    checkMask 6 true ![false, true, true, false, false, true, false] = true := by decide +kernel

private theorem masks6CenterPrefix1100Leaf11 :
    checkMask 6 true ![false, true, true, false, false, true, true] = true := by decide +kernel

private theorem masks6CenterPrefix1100 (p5 p6 : Bool) :
    checkMask 6 true ![false, true, true, false, false, p5, p6] = true := by
  cases p5 <;> cases p6
  · exact masks6CenterPrefix1100Leaf00
  · exact masks6CenterPrefix1100Leaf01
  · exact masks6CenterPrefix1100Leaf10
  · exact masks6CenterPrefix1100Leaf11

set_option maxHeartbeats 600000 in
-- This single parity assignment has 305 possible collisions to check.
private theorem masks6CenterPrefix1101Leaf00 :
    checkMask 6 true ![false, true, true, false, true, false, false] = true := by decide +kernel

private theorem masks6CenterPrefix1101Leaf01 :
    checkMask 6 true ![false, true, true, false, true, false, true] = true := by decide +kernel

set_option maxHeartbeats 400000 in
-- This single parity assignment has 198 possible collisions to check.
private theorem masks6CenterPrefix1101Leaf10 :
    checkMask 6 true ![false, true, true, false, true, true, false] = true := by decide +kernel

private theorem masks6CenterPrefix1101Leaf11 :
    checkMask 6 true ![false, true, true, false, true, true, true] = true := by decide +kernel

private theorem masks6CenterPrefix1101 (p5 p6 : Bool) :
    checkMask 6 true ![false, true, true, false, true, p5, p6] = true := by
  cases p5 <;> cases p6
  · exact masks6CenterPrefix1101Leaf00
  · exact masks6CenterPrefix1101Leaf01
  · exact masks6CenterPrefix1101Leaf10
  · exact masks6CenterPrefix1101Leaf11

set_option maxHeartbeats 600000 in
-- This single parity assignment has 356 possible collisions to check.
private theorem masks6CenterPrefix1110Leaf00 :
    checkMask 6 true ![false, true, true, true, false, false, false] = true := by decide +kernel

private theorem masks6CenterPrefix1110Leaf01 :
    checkMask 6 true ![false, true, true, true, false, false, true] = true := by decide +kernel

set_option maxHeartbeats 400000 in
-- This single parity assignment has 198 possible collisions to check.
private theorem masks6CenterPrefix1110Leaf10 :
    checkMask 6 true ![false, true, true, true, false, true, false] = true := by decide +kernel

private theorem masks6CenterPrefix1110Leaf11 :
    checkMask 6 true ![false, true, true, true, false, true, true] = true := by decide +kernel

private theorem masks6CenterPrefix1110 (p5 p6 : Bool) :
    checkMask 6 true ![false, true, true, true, false, p5, p6] = true := by
  cases p5 <;> cases p6
  · exact masks6CenterPrefix1110Leaf00
  · exact masks6CenterPrefix1110Leaf01
  · exact masks6CenterPrefix1110Leaf10
  · exact masks6CenterPrefix1110Leaf11

private theorem masks6CenterPrefix1111 (p5 p6 : Bool) :
    checkMask 6 true ![false, true, true, true, true, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

private theorem masks6Center (b : Fin 7 → Bool) : checkMask 6 true b = true := by
  let canonical : Fin 7 → Bool := ![false, b 1, b 2, b 3, b 4, b 5, b 6]
  have hl : labels 6 true b = labels 6 true canonical := rfl
  have hh : hints 6 true b = hints 6 true canonical := rfl
  unfold checkMask
  rw [hl, hh]
  change checkMask 6 true ![false, b 1, b 2, b 3, b 4, b 5, b 6] = true
  cases b 1
  all_goals cases b 2
  all_goals cases b 3
  all_goals cases b 4
  · exact masks6CenterPrefix0000 (b 5) (b 6)
  · exact masks6CenterPrefix0001 (b 5) (b 6)
  · exact masks6CenterPrefix0010 (b 5) (b 6)
  · exact masks6CenterPrefix0011 (b 5) (b 6)
  · exact masks6CenterPrefix0100 (b 5) (b 6)
  · exact masks6CenterPrefix0101 (b 5) (b 6)
  · exact masks6CenterPrefix0110 (b 5) (b 6)
  · exact masks6CenterPrefix0111 (b 5) (b 6)
  · exact masks6CenterPrefix1000 (b 5) (b 6)
  · exact masks6CenterPrefix1001 (b 5) (b 6)
  · exact masks6CenterPrefix1010 (b 5) (b 6)
  · exact masks6CenterPrefix1011 (b 5) (b 6)
  · exact masks6CenterPrefix1100 (b 5) (b 6)
  · exact masks6CenterPrefix1101 (b 5) (b 6)
  · exact masks6CenterPrefix1110 (b 5) (b 6)
  · exact masks6CenterPrefix1111 (b 5) (b 6)

private theorem masks7PairsPrefix0 (p2 p3 p4 p5 p6 : Bool) :
    checkMask 7 false ![false, false, p2, p3, p4, p5, p6, false] = true := by
  cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

private theorem masks7PairsPrefix1 (p2 p3 p4 p5 p6 : Bool) :
    checkMask 7 false ![false, true, p2, p3, p4, p5, p6, false] = true := by
  cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

private theorem masks7Pairs (b : Fin 8 → Bool) : checkMask 7 false b = true := by
  let canonical : Fin 8 → Bool := ![false, b 1, b 2, b 3, b 4, b 5, b 6, false]
  have hl : labels 7 false b = labels 7 false canonical := rfl
  have hh : hints 7 false b = hints 7 false canonical := rfl
  unfold checkMask
  rw [hl, hh]
  change checkMask 7 false ![false, b 1, b 2, b 3, b 4, b 5, b 6, false] = true
  cases b 1
  · exact masks7PairsPrefix0 (b 2) (b 3) (b 4) (b 5) (b 6)
  · exact masks7PairsPrefix1 (b 2) (b 3) (b 4) (b 5) (b 6)

private theorem checkedMasks (k : ℕ) (c : Bool) (hk : 1 ≤ k) (hc : 2 * k + c.toNat < 15)
    (b : Fin (k + 1) → Bool) : checkMask k c b = true := by
  have hk' : k ≤ 7 := by omega
  cases c
  · interval_cases k
    · exact masks1Pairs b
    · exact masks2Pairs b
    · exact masks3Pairs b
    · exact masks4Pairs b
    · exact masks5Pairs b
    · exact masks6Pairs b
    · exact masks7Pairs b
  · have hk'' : k ≤ 6 := by simp only [Bool.toNat_true] at hc; omega
    interval_cases k
    · exact masks1Center b
    · exact masks2Center b
    · exact masks3Center b
    · exact masks4Center b
    · exact masks5Center b
    · exact masks6Center b

/-- **Irreducibility under repeated squaring of the variable.** Let $f \in \mathbb{Z}[x]$ be
an irreducible, reciprocal, non-cyclotomic $0,1$-polynomial with fewer than $15$ nonzero
coefficients. Then $f(x^{2^n})$ is irreducible in $\mathbb{Z}[x]$ for every natural
number $n$.

Source: Pradipto Banerjee and Amit Kundu, "On an
Irreducibility Question Concerning Palindromic
Non-cyclotomic 0,1-Polynomials", Theorem 1.1. -/
public theorem irreducible_comp_pow_two_pow_of_card_lt (f : ℤ[X])
    (h01 : IsZeroOnePoly f) (hirr : Irreducible f)
    (hrec : IsReciprocalPoly f) (hnc : IsNoncyclotomic f)
    (hcard : f.support.card < 15) (n : ℕ) :
    Irreducible (f.comp (X ^ (2 ^ n))) := by
  exact tower_of_square h01 hirr (constant_of_reciprocal (monic_of_zeroOne h01 hirr) hrec)
    (small_square checkedMasks f h01 hirr hrec hnc hcard) n

end MathlibExt.Algebra.PalindromicZeroOneWanted
