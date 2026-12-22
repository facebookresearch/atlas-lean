/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# The two reductions of the Hecke triangle generators modulo eleven
-/
namespace HeckeTriangleSplitEleven
open Matrix Finset
private abbrev K :=
  ZMod 11

private instance instSplitElevenPrime : Fact (Nat.Prime 11) :=
  ⟨by decide⟩

private abbrev G :=
  Matrix (Fin 2) (Fin 2) K

private abbrev J :=
  Fin 660

private abbrev L :=
  Fin 3

private def mat (a b c d : K) : G :=
  !![a, b; c, d]

private def gen (t : K) (i : L) : G :=
  ![mat 0 (-1) 1 0, mat 1 t 0 1, mat 1 (-t) 0 1] i

private def W (t : K) (w : List L) : G :=
  (w.map (gen t)).prod

private lemma app (a b : List L) (t : K) : W t (a ++ b) = W t a * W t b := by simp [W]

private lemma detW (w : List L) (t : K) : (W t w).det = 1 := by
  induction w with
  | nil => simp [W]
  | cons a w ih =>
    change (gen t a * W t w).det = 1; rw [det_mul, ih, mul_one]
    fin_cases a <;> simp [gen, mat, det_fin_two]

private def rel (a b : G) : Prop :=
  a = b ∨ a = -b

private instance instSplitProjectiveComparison (a b : G) : Decidable (rel a b) := by
  unfold rel; infer_instance

private lemma refl (a : G) : rel a a :=
  Or.inl rfl

private lemma symm {a b : G} (h : rel a b) : rel b a := by
  rcases h with rfl | rfl
  · exact refl _
  · exact Or.inr (neg_neg _).symm

private lemma trans {a b c : G} (h : rel a b) (g : rel b c) : rel a c := by
  rcases h with rfl | rfl
  · exact g
  · rcases g with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)

private lemma mulRel {a b c d : G} (h : rel a b) (g : rel c d) : rel (a * c) (b * d) := by
  rcases h with rfl | rfl <;> rcases g with rfl | rfl <;> simp [rel, neg_mul, mul_neg]

private def rep (i : J) : G :=
  let k := i.val
  if k < 605 then
    let a : K := (k / 121 + 1 : ℕ)
    let b : K := (k / 11 % 11 : ℕ)
    let c : K := (k % 11 : ℕ)
    mat a b c ((1 + b * c) / a)
  else
    let b : K := ((k - 605) / 11 + 1 : ℕ)
    mat 0 b (-b⁻¹) ((k - 605) % 11 : ℕ)

private def index (m : G) : J :=
  let a := m 0 0
  let b := m 0 1
  let c := m 1 0
  let d := m 1 1
  let sg : K := if (if a = 0 then b else a).val ≤ 5 then 1 else -1
  let k :=
    if a = 0 then 605 + ((sg * b).val - 1) * 11 + (sg * d).val
    else ((sg * a).val - 1) * 121 + (sg * b).val * 11 + (sg * c).val
  Fin.ofNat 660 k

private lemma repOK : (∀ i : J, index (rep i) = i ∧ (rep i).det = 1) ∧ rep 0 = 1 := by
  refine ⟨?_, by decide +kernel⟩; intro i; rw [det_fin_two]
  exact
    (by decide +kernel :
        ∀ i : J, index (rep i) = i ∧ rep i 0 0 * rep i 1 1 - rep i 0 1 * rep i 1 0 = 1)
      i

private lemma canonical (a : K) :
    ∀ b c d : K,
      a * d - b * c = 1 →
        rel (mat a b c d) (rep (index (mat a b c d))) ∧
          index (-mat a b c d) = index (mat a b c d) :=
  by fin_cases a <;> decide +kernel

private lemma eta (m : G) : m = mat (m 0 0) (m 0 1) (m 1 0) (m 1 1) := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl

private lemma canon (m : G) (h : m.det = 1) :
    rel m (rep (index m)) ∧ index (-m) = index m := by
  rw [det_fin_two] at h; rw [eta m]
  exact canonical _ _ _ _ h

private lemma eqIndex {a b : G} (ha : a.det = 1) (hb : b.det = 1) :
    index a = index b ↔ rel a b := by
  constructor
  · intro h; have p := (canon a ha).1; rw [h] at p; exact trans p (symm (canon b hb).1)
  · rintro (rfl | rfl)
    · rfl
    · exact (canon _ hb).2

private def reach (a b : G) : Prop :=
  ∃ w : List L, rel (W 4 w) a ∧ rel (W 8 w) b

private lemma join {a b c d : G} (p : reach a b) (q : reach c d) :
    reach (a * c) (b * d) := by
  obtain ⟨v, x, y⟩ := p; obtain ⟨w, z, t⟩ := q
  exact ⟨v ++ w, app v w 4 ▸ mulRel x z, app v w 8 ▸ mulRel y t⟩

private def up (x : K) : G :=
  mat 1 x 0 1

private def lo (x : K) : G :=
  mat 1 0 x 1

private def pairWord : Fin 4 → List L :=
  ![[0, 2, 0, 1, 0, 2, 2, 0, 1, 0, 2, 2, 0, 1, 0, 2, 0, 1, 1, 1],
    [0, 1, 1, 1, 0, 1, 1, 0, 2, 0, 1, 1, 1, 1, 1, 0, 2, 0, 1, 1],
    [0, 1, 1, 0, 1, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 2, 0],
    [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 2, 0, 2, 2]]

private lemma pureOK :
    reach (up 1) 1 ∧ reach (lo 1) 1 ∧ reach 1 (up 1) ∧ reach 1 (lo 1) := by
  refine ⟨⟨pairWord 0, ?_⟩, ⟨pairWord 1, ?_⟩, ⟨pairWord 2, ?_⟩, ⟨pairWord 3, ?_⟩⟩ <;>
    decide +kernel

private def isolate (b : Bool) (a : G) : Prop :=
  if b then reach 1 a else reach a 1

private lemma isoMul (b : Bool) {a c : G} (u : isolate b a) (v : isolate b c) :
    isolate b (a * c) := by
  cases b <;> simpa only [isolate, Bool.false_eq_true, ↓reduceIte, one_mul] using join u v

private lemma iso1 (b : Bool) : isolate b 1 := by
  have e : reach 1 1 := ⟨[], refl _, refl _⟩; cases b <;> exact e

private lemma isoGen (b : Bool) (x : K) : isolate b (up x) ∧ isolate b (lo x) := by
  have base : isolate b (up 1) ∧ isolate b (lo 1) := by
    cases b
    · exact ⟨pureOK.1, pureOK.2.1⟩
    · exact pureOK.2.2
  have add : ∀ x : K, up x * up 1 = up (x + 1) ∧ lo x * lo 1 = lo (x + 1) := by
    decide +kernel
  have e0 : up 0 = 1 ∧ lo 0 = 1 := by decide +kernel
  have each (n : ℕ) : isolate b (up (n : K)) ∧ isolate b (lo (n : K)) := by
    induction n with
    | zero => rw [Nat.cast_zero, e0.1, e0.2]; exact ⟨iso1 b, iso1 b⟩
    | succ n ih =>
      rw [Nat.cast_succ, ← (add _).1, ← (add _).2]
      exact ⟨isoMul b ih.1 base.1, isoMul b ih.2 base.2⟩
  simpa only [ZMod.natCast_zmod_val] using each x.val

private def gaussian (m : G) : K × K × K × K :=
  let q : K := if m 1 0 = 0 then 1 else 0
  let v := m * lo q
  ((v 0 0 - 1) / v 1 0, v 1 0, (v 1 1 - 1) / v 1 0, -q)

private lemma gaussianOK (i : J) :
    let (a, b, c, d) := gaussian (rep i)
    up a * lo b * up c * lo d = rep i :=
  (by decide +kernel :
      ∀ i : J,
        let (a, b, c, d) := gaussian (rep i)
        up a * lo b * up c * lo d = rep i)
    i

private lemma full (i j : J) : reach (rep i) (rep j) := by
  have single (b : Bool) (s : J) : isolate b (rep s) := by
    obtain ⟨a, x, c, d, h⟩ :=
      (show ∃ a x c d : K, up a * lo x * up c * lo d = rep s from
        ⟨_, _, _, _, gaussianOK s⟩)
    rw [← h]
    exact
      isoMul b (isoMul b (isoMul b (isoGen b a).1 (isoGen b x).2) (isoGen b c).1)
        (isoGen b d).2
  simpa only [mul_one, one_mul] using
    join (show reach (rep i) 1 from single false i)
      (show reach 1 (rep j) from single true j)

private abbrev Pair :=
  J × J

private def idx (w : List L) : Pair :=
  (index (W 4 w), index (W 8 w))

private def times (a b : J) : J :=
  index (rep a * rep b)

private def both (a b : Pair) : Pair :=
  (times a.1 b.1, times a.2 b.2)

private lemma mulIdx {x y : G} (hx : x.det = 1) (hy : y.det = 1) :
    index (x * y) = times (index x) (index y) := by
  apply
    (eqIndex (by rw [det_mul, hx, hy, mul_one])
        (by rw [det_mul, (repOK.1 _).2, (repOK.1 _).2, mul_one])).mpr
  exact mulRel (canon x hx).1 (canon y hy).1

private lemma appendIdx (u v : List L) : idx (u ++ v) = both (idx u) (idx v) := by
  apply Prod.ext <;> simp only [idx, both, app, mulIdx (detW ..) (detW ..)]

private def letter (i : L) : Pair :=
  idx [i]

private def expand (s : Finset Pair) : Finset Pair :=
  s ∪ ((univ : Finset L).biUnion fun i => s.image fun a => both a (letter i))

private def readPair (k : ℕ) : Pair :=
  (Fin.ofNat 660 (k / 660), Fin.ofNat 660 k)

private def halfLists : Fin 7 → List ℕ :=
  ![[0], [0, 29128, 50853, 399905],
    [0, 21846, 29128, 50853, 58135, 253793, 313103, 399905, 402553, 404528],
    [0, 2648, 4623, 7282, 21846, 29128, 50853, 58135, 72699, 174175, 233485, 253793,
      269565, 276902, 289994, 297331, 313103, 399905, 401891, 402553, 404528, 405190],
    [0, 1986, 2648, 4623, 5285, 7282, 14002, 21846, 29128, 31776, 33751, 36410, 43571,
      50853, 53501, 55476, 58135, 72699, 73492, 160962, 166838, 174175, 181391, 226269,
      233485, 240580, 246456, 253793, 261009, 269565, 273523, 276902, 289994, 293373,
      297331, 305887, 313103, 351216, 374916, 399905, 400567, 401891, 402553, 404528,
      405190, 406514],
    [0, 662, 1986, 2648, 4623, 5285, 6609, 7282, 14002, 14564, 21846, 22606, 24494, 26469,
      29128, 31114, 31776, 33751, 34413, 36410, 43097, 43571, 44397, 50853, 52839, 53501,
      55476, 56138, 58135, 60783, 62758, 64888, 65417, 72699, 73492, 104838, 111458,
      136482, 143102, 160962, 166838, 168178, 174175, 181391, 188607, 219053, 226269,
      233485, 239482, 240580, 246456, 249835, 250502, 253793, 257051, 261009, 262349,
      269565, 273523, 276902, 282778, 284118, 289994, 293373, 297331, 304547, 305887,
      309845, 313103, 316394, 317061, 333411, 336663, 351216, 360363, 365648, 374916,
      389469, 392721, 399905, 400567, 401891, 402553, 403215, 403866, 404528, 405190,
      406514, 414785, 420731, 422021, 428015],
    [0, 662, 1986, 2648, 3310, 3961, 4623, 5285, 6609, 7282, 9930, 11905, 14002, 14564,
      15302, 21846, 22606, 23832, 24183, 24494, 26469, 27131, 29128, 29790, 31114, 31776,
      33751, 34413, 35737, 35793, 36410, 43097, 43571, 44397, 50853, 51515, 51701, 52839,
      53501, 55476, 56138, 57462, 58135, 60121, 60783, 62758, 63420, 63795, 64888, 65417,
      72071, 72699, 73492, 75347, 77322, 83014, 85066, 89634, 94104, 104838, 111458,
      113442, 114779, 121278, 126662, 133161, 134498, 136482, 143102, 153594, 158306,
      160962, 166838, 167582, 168178, 171988, 173519, 174175, 175394, 181391, 186962,
      188607, 195820, 195944, 211598, 211716, 219053, 219972, 226269, 232145, 232818,
      233485, 234141, 235430, 239482, 240580, 246456, 247200, 247796, 249835, 250502,
      253137, 253793, 257051, 261009, 262349, 266307, 268225, 269565, 272856, 273523,
      276902, 280193, 280860, 282778, 284118, 286036, 286703, 289994, 293373, 294040,
      297331, 298671, 300589, 304547, 305887, 309845, 312436, 313103, 313759, 316394,
      317061, 319100, 322110, 324162, 327414, 329926, 333411, 336663, 345931, 347843,
      349666, 351216, 360313, 360363, 365648, 366908, 374916, 377434, 378289, 380201,
      389469, 392721, 397174, 398718, 399905, 400567, 401229, 401891, 402553, 403215,
      403866, 404528, 405190, 405852, 406514, 414785, 416749, 417453, 418063, 418767,
      420731, 421383, 421393, 422021, 422659, 427377, 428015]]

private def ball (n : Fin 7) : Finset Pair :=
  ((halfLists n).map readPair).toFinset

private lemma halves :
    ball 0 = {idx []} ∧
      ∀ n : Fin 6, ball ⟨n.val + 1, by omega⟩ = expand (ball ⟨n.val, by omega⟩) :=
  by refine ⟨by decide +kernel, ?_⟩; intro n; fin_cases n <;> decide +kernel

private lemma stepReach (n : ℕ) (s : Finset Pair)
    (h : ∀ x : Pair, x ∈ s ↔ ∃ w : List L, w.length ≤ n ∧ idx w = x) (x : Pair) :
    x ∈ expand s ↔ ∃ w : List L, w.length ≤ n + 1 ∧ idx w = x := by
  simp only [expand, mem_union, mem_biUnion, mem_univ, true_and, mem_image]; constructor
  · rintro (hx | ⟨i, u, hu, rfl⟩)
    · obtain ⟨w, hw, rfl⟩ := (h x).mp hx; exact ⟨w, by omega, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := (h u).mp hu; exact ⟨w ++ [i], by simp; omega, appendIdx ..⟩
  · rintro ⟨w, hw, rfl⟩
    induction w using List.reverseRecOn with
    | nil => exact Or.inl ((h _).mpr ⟨[], by simp, rfl⟩)
    | append_singleton w a _ =>
      apply Or.inr
      refine ⟨a, idx w, (h _).mpr ⟨w, ?_, rfl⟩, (appendIdx w [a]).symm⟩; simpa using hw

private lemma boundedReach (n : ℕ) (hn : n < 7) (x : Pair) :
    x ∈ ball ⟨n, hn⟩ ↔ ∃ w : List L, w.length ≤ n ∧ idx w = x := by
  induction n generalizing x with
  | zero =>
    rw [show (⟨0, hn⟩ : Fin 7) = 0 from rfl, halves.1, mem_singleton]; constructor
    · rintro rfl; exact ⟨[], by simp, rfl⟩
    · rintro ⟨w, hw, rfl⟩; have e : w = [] := List.length_eq_zero_iff.mp (by omega)
      rw [e]
  | succ n ih =>
    rw [show ball ⟨n + 1, hn⟩ = expand (ball ⟨n, by omega⟩) from halves.2 ⟨n, by omega⟩]
    exact stepReach n _ (ih (by omega)) x

private def proj (b : Bool) (x : Pair) : J :=
  if b then x.2 else x.1

private def reciprocal (j : J) : J :=
  let m := rep j
  index (mat (m 1 1) (-m 0 1) (-m 1 0) (m 0 0))

private def adj (a : G) : G :=
  mat (a 1 1) (-a 0 1) (-a 1 0) (a 0 0)

private lemma inverse (i : J) :
    (adj (rep i)).det = 1 ∧ rep i * adj (rep i) = 1 ∧ adj (rep i) * rep i = 1 := by
  rw [det_fin_two]
  exact
    (by decide +kernel :
        ∀ i : J,
          let m := adj (rep i)
          m 0 0 * m 1 1 - m 0 1 * m 1 0 = 1 ∧ rep i * m = 1 ∧ m * rep i = 1)
      i

private lemma timesZero (i j : J) : times i j = 0 ↔ j = reciprocal i := by
  have hr : (rep i * rep j).det = 1 := by
    rw [det_mul, (repOK.1 _).2, (repOK.1 _).2, mul_one]
  have e0 : index (1 : G) = 0 := by decide +kernel
  change index (rep i * rep j) = 0 ↔ j = index (adj (rep i))
  nth_rw 1 [← e0]; rw [eqIndex hr (by simp)]; nth_rw 2 [← (repOK.1 j).1]
  rw [eqIndex (repOK.1 j).2 (inverse i).1]; constructor
  · intro h; have z := mulRel (refl (adj (rep i))) h
    simpa only [← mul_assoc, (inverse i).2.2, one_mul, mul_one] using z
  · intro h; have z := mulRel (refl (rep i)) h; simpa only [(inverse i).2.1] using z

private lemma pairZero (b : Bool) (u v : Pair) :
    proj b (both u v) = 0 ↔ proj b v = reciprocal (proj b u) := by
  cases b <;> exact timesZero ..

private def hits (b : Bool) (u : Pair) (s : Finset Pair) : Finset J :=
  (((s.filter fun v => proj b v = reciprocal (proj b u) ∧ proj (!b) (both u v) ≠ 0)).image
    fun v => proj (!b) (both u v))

private def ends (b : Bool) (a c : Fin 7) : Finset J :=
  (ball a).biUnion fun u => hits b u (ball c)

private lemma ends_spec (b : Bool) (a c : Fin 7) (j : J) :
    j ∈ ends b a c ↔
      j ≠ 0 ∧
        ∃ w : List L,
          w.length ≤ a.val + c.val ∧ proj b (idx w) = 0 ∧ proj (!b) (idx w) = j := by
  simp only [ends, hits, mem_biUnion, mem_image, mem_filter, ← pairZero]; constructor
  · rintro ⟨u, hu, v, ⟨hv, h0, hn⟩, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (boundedReach _ a.isLt u).mp hu
    obtain ⟨q, hq, rfl⟩ := (boundedReach _ c.isLt v).mp hv
    exact
      ⟨hn, p ++ q, by rw [List.length_append]; omega, by rw [appendIdx]; exact h0, by
        rw [appendIdx]⟩
  · rintro ⟨hn, w, hw, h0, hj⟩; let p := w.take a.val; let q := w.drop a.val
    have eq : p ++ q = w := List.take_append_drop ..
    have he : both (idx p) (idx q) = idx w := (appendIdx p q).symm.trans (congrArg idx eq)
    refine
      ⟨idx p, (boundedReach _ a.isLt _).mpr ⟨p, by simp [p], rfl⟩, idx q,
        ⟨(boundedReach _ c.isLt _).mpr ⟨q, by simp [q]; omega, rfl⟩, by rw [he]; exact h0,
          by rw [he, hj]; exact hn⟩,
        by rw [he, hj]⟩

private def side0 : Finset J :=
  ([] : List J).toFinset

private def part0 (k : ℕ) : Finset J :=
  hits true (readPair ((halfLists 3).getD k 0)) (ball 4)

private def known0 : Fin 22 → List J :=
  ![[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    []]

private lemma part0x0 :
    ∀ j : Fin 4, part0 (0 + j.val) = (known0 (Fin.ofNat 22 (0 + j.val))).toFinset := by
  decide +kernel

private lemma part0x1 :
    ∀ j : Fin 4, part0 (4 + j.val) = (known0 (Fin.ofNat 22 (4 + j.val))).toFinset := by
  decide +kernel

private lemma part0x2 :
    ∀ j : Fin 4, part0 (8 + j.val) = (known0 (Fin.ofNat 22 (8 + j.val))).toFinset := by
  decide +kernel

private lemma part0x3 :
    ∀ j : Fin 4, part0 (12 + j.val) = (known0 (Fin.ofNat 22 (12 + j.val))).toFinset := by
  decide +kernel

private lemma part0x4 :
    ∀ j : Fin 4, part0 (16 + j.val) = (known0 (Fin.ofNat 22 (16 + j.val))).toFinset := by
  decide +kernel

private lemma part0x5 :
    ∀ j : Fin 2, part0 (20 + j.val) = (known0 (Fin.ofNat 22 (20 + j.val))).toFinset := by
  decide +kernel

private lemma parts0 (k : Fin 22) : part0 k.val = (known0 k).toFinset := by
  have h (g : Fin 6) (j : Fin (min 4 (22 - 4 * g.val))) :
    part0 (4 * g.val + j.val) = (known0 (Fin.ofNat 22 (4 * g.val + j.val))).toFinset := by
    fin_cases g
    · exact part0x0 j
    · exact part0x1 j
    · exact part0x2 j
    · exact part0x3 j
    · exact part0x4 j
    · exact part0x5 j
  have hk := k.isLt; let g : Fin 6 := ⟨k.val / 4, by omega⟩
  let j : Fin (min 4 (22 - 4 * g.val)) := ⟨k.val % 4, by dsimp [g]; omega⟩
  have e := h g j; rw [show 4 * g.val + j.val = k.val by
  dsimp [g, j]; omega] at e
  simpa only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self] using e

private lemma counts0 : ends true 3 4 = side0 := by
  have e :
    ball 3 =
      (univ : Finset (Fin 22)).image (fun j => readPair ((halfLists 3).getD j.val 0)) :=
    by decide +kernel
  unfold ends
  conv_lhs => lhs; rw [e]
  rw [Finset.image_biUnion]; change (univ.biUnion (fun j : Fin 22 => part0 j.val)) = _
  simp only [parts0]; decide +kernel

private def side1 : Finset J :=
  ([302, 314, 544, 556] : List J).toFinset

private def part1 (k : ℕ) : Finset J :=
  hits true (readPair ((halfLists 4).getD k 0)) (ball 4)

private def known1 : Fin 46 → List J :=
  ![[], [], [], [], [], [], [], [], [], [544], [], [], [], [], [], [556], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [314], [302], [],
    [], [], [], [], [], []]

private lemma part1x0 :
    ∀ j : Fin 4, part1 (0 + j.val) = (known1 (Fin.ofNat 46 (0 + j.val))).toFinset := by
  decide +kernel

private lemma part1x1 :
    ∀ j : Fin 4, part1 (4 + j.val) = (known1 (Fin.ofNat 46 (4 + j.val))).toFinset := by
  decide +kernel

private lemma part1x2 :
    ∀ j : Fin 4, part1 (8 + j.val) = (known1 (Fin.ofNat 46 (8 + j.val))).toFinset := by
  decide +kernel

private lemma part1x3 :
    ∀ j : Fin 4, part1 (12 + j.val) = (known1 (Fin.ofNat 46 (12 + j.val))).toFinset := by
  decide +kernel

private lemma part1x4 :
    ∀ j : Fin 4, part1 (16 + j.val) = (known1 (Fin.ofNat 46 (16 + j.val))).toFinset := by
  decide +kernel

private lemma part1x5 :
    ∀ j : Fin 4, part1 (20 + j.val) = (known1 (Fin.ofNat 46 (20 + j.val))).toFinset := by
  decide +kernel

private lemma part1x6 :
    ∀ j : Fin 4, part1 (24 + j.val) = (known1 (Fin.ofNat 46 (24 + j.val))).toFinset := by
  decide +kernel

private lemma part1x7 :
    ∀ j : Fin 4, part1 (28 + j.val) = (known1 (Fin.ofNat 46 (28 + j.val))).toFinset := by
  decide +kernel

private lemma part1x8 :
    ∀ j : Fin 4, part1 (32 + j.val) = (known1 (Fin.ofNat 46 (32 + j.val))).toFinset := by
  decide +kernel

private lemma part1x9 :
    ∀ j : Fin 4, part1 (36 + j.val) = (known1 (Fin.ofNat 46 (36 + j.val))).toFinset := by
  decide +kernel

private lemma part1x10 :
    ∀ j : Fin 4, part1 (40 + j.val) = (known1 (Fin.ofNat 46 (40 + j.val))).toFinset := by
  decide +kernel

private lemma part1x11 :
    ∀ j : Fin 2, part1 (44 + j.val) = (known1 (Fin.ofNat 46 (44 + j.val))).toFinset := by
  decide +kernel

private lemma parts1 (k : Fin 46) : part1 k.val = (known1 k).toFinset := by
  have h (g : Fin 12) (j : Fin (min 4 (46 - 4 * g.val))) :
    part1 (4 * g.val + j.val) = (known1 (Fin.ofNat 46 (4 * g.val + j.val))).toFinset := by
    fin_cases g
    · exact part1x0 j
    · exact part1x1 j
    · exact part1x2 j
    · exact part1x3 j
    · exact part1x4 j
    · exact part1x5 j
    · exact part1x6 j
    · exact part1x7 j
    · exact part1x8 j
    · exact part1x9 j
    · exact part1x10 j
    · exact part1x11 j
  have hk := k.isLt; let g : Fin 12 := ⟨k.val / 4, by omega⟩
  let j : Fin (min 4 (46 - 4 * g.val)) := ⟨k.val % 4, by dsimp [g]; omega⟩
  have e := h g j; rw [show 4 * g.val + j.val = k.val by
  dsimp [g, j]; omega] at e
  simpa only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self] using e

private lemma counts1 : ends true 4 4 = side1 := by
  have e :
    ball 4 =
      (univ : Finset (Fin 46)).image (fun j => readPair ((halfLists 4).getD j.val 0)) :=
    by decide +kernel
  unfold ends
  conv_lhs => lhs; rw [e]
  rw [Finset.image_biUnion]; change (univ.biUnion (fun j : Fin 46 => part1 j.val)) = _
  simp only [parts1]; decide +kernel

private def side2 : Finset J :=
  ([] : List J).toFinset

private def part2 (k : ℕ) : Finset J :=
  hits false (readPair ((halfLists 5).getD k 0)) (ball 6)

private def known2 : Fin 92 → List J :=
  ![[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], []]

private lemma part2x0 :
    ∀ j : Fin 4, part2 (0 + j.val) = (known2 (Fin.ofNat 92 (0 + j.val))).toFinset := by
  decide +kernel

private lemma part2x1 :
    ∀ j : Fin 4, part2 (4 + j.val) = (known2 (Fin.ofNat 92 (4 + j.val))).toFinset := by
  decide +kernel

private lemma part2x2 :
    ∀ j : Fin 4, part2 (8 + j.val) = (known2 (Fin.ofNat 92 (8 + j.val))).toFinset := by
  decide +kernel

private lemma part2x3 :
    ∀ j : Fin 4, part2 (12 + j.val) = (known2 (Fin.ofNat 92 (12 + j.val))).toFinset := by
  decide +kernel

private lemma part2x4 :
    ∀ j : Fin 4, part2 (16 + j.val) = (known2 (Fin.ofNat 92 (16 + j.val))).toFinset := by
  decide +kernel

private lemma part2x5 :
    ∀ j : Fin 4, part2 (20 + j.val) = (known2 (Fin.ofNat 92 (20 + j.val))).toFinset := by
  decide +kernel

private lemma part2x6 :
    ∀ j : Fin 4, part2 (24 + j.val) = (known2 (Fin.ofNat 92 (24 + j.val))).toFinset := by
  decide +kernel

private lemma part2x7 :
    ∀ j : Fin 4, part2 (28 + j.val) = (known2 (Fin.ofNat 92 (28 + j.val))).toFinset := by
  decide +kernel

private lemma part2x8 :
    ∀ j : Fin 4, part2 (32 + j.val) = (known2 (Fin.ofNat 92 (32 + j.val))).toFinset := by
  decide +kernel

private lemma part2x9 :
    ∀ j : Fin 4, part2 (36 + j.val) = (known2 (Fin.ofNat 92 (36 + j.val))).toFinset := by
  decide +kernel

private lemma part2x10 :
    ∀ j : Fin 4, part2 (40 + j.val) = (known2 (Fin.ofNat 92 (40 + j.val))).toFinset := by
  decide +kernel

private lemma part2x11 :
    ∀ j : Fin 4, part2 (44 + j.val) = (known2 (Fin.ofNat 92 (44 + j.val))).toFinset := by
  decide +kernel

private lemma part2x12 :
    ∀ j : Fin 4, part2 (48 + j.val) = (known2 (Fin.ofNat 92 (48 + j.val))).toFinset := by
  decide +kernel

private lemma part2x13 :
    ∀ j : Fin 4, part2 (52 + j.val) = (known2 (Fin.ofNat 92 (52 + j.val))).toFinset := by
  decide +kernel

private lemma part2x14 :
    ∀ j : Fin 4, part2 (56 + j.val) = (known2 (Fin.ofNat 92 (56 + j.val))).toFinset := by
  decide +kernel

private lemma part2x15 :
    ∀ j : Fin 4, part2 (60 + j.val) = (known2 (Fin.ofNat 92 (60 + j.val))).toFinset := by
  decide +kernel

private lemma part2x16 :
    ∀ j : Fin 4, part2 (64 + j.val) = (known2 (Fin.ofNat 92 (64 + j.val))).toFinset := by
  decide +kernel

private lemma part2x17 :
    ∀ j : Fin 4, part2 (68 + j.val) = (known2 (Fin.ofNat 92 (68 + j.val))).toFinset := by
  decide +kernel

private lemma part2x18 :
    ∀ j : Fin 4, part2 (72 + j.val) = (known2 (Fin.ofNat 92 (72 + j.val))).toFinset := by
  decide +kernel

private lemma part2x19 :
    ∀ j : Fin 4, part2 (76 + j.val) = (known2 (Fin.ofNat 92 (76 + j.val))).toFinset := by
  decide +kernel

private lemma part2x20 :
    ∀ j : Fin 4, part2 (80 + j.val) = (known2 (Fin.ofNat 92 (80 + j.val))).toFinset := by
  decide +kernel

private lemma part2x21 :
    ∀ j : Fin 4, part2 (84 + j.val) = (known2 (Fin.ofNat 92 (84 + j.val))).toFinset := by
  decide +kernel

private lemma part2x22 :
    ∀ j : Fin 4, part2 (88 + j.val) = (known2 (Fin.ofNat 92 (88 + j.val))).toFinset := by
  decide +kernel

private lemma parts2 (k : Fin 92) : part2 k.val = (known2 k).toFinset := by
  have h (g : Fin 23) (j : Fin (min 4 (92 - 4 * g.val))) :
    part2 (4 * g.val + j.val) = (known2 (Fin.ofNat 92 (4 * g.val + j.val))).toFinset := by
    fin_cases g
    · exact part2x0 j
    · exact part2x1 j
    · exact part2x2 j
    · exact part2x3 j
    · exact part2x4 j
    · exact part2x5 j
    · exact part2x6 j
    · exact part2x7 j
    · exact part2x8 j
    · exact part2x9 j
    · exact part2x10 j
    · exact part2x11 j
    · exact part2x12 j
    · exact part2x13 j
    · exact part2x14 j
    · exact part2x15 j
    · exact part2x16 j
    · exact part2x17 j
    · exact part2x18 j
    · exact part2x19 j
    · exact part2x20 j
    · exact part2x21 j
    · exact part2x22 j
  have hk := k.isLt; let g : Fin 23 := ⟨k.val / 4, by omega⟩
  let j : Fin (min 4 (92 - 4 * g.val)) := ⟨k.val % 4, by dsimp [g]; omega⟩
  have e := h g j; rw [show 4 * g.val + j.val = k.val by
  dsimp [g, j]; omega] at e
  simpa only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self] using e

private lemma counts2 : ends false 5 6 = side2 := by
  have e :
    ball 5 =
      (univ : Finset (Fin 92)).image (fun j => readPair ((halfLists 5).getD j.val 0)) :=
    by decide +kernel
  unfold ends
  conv_lhs => lhs; rw [e]
  rw [Finset.image_biUnion]; change (univ.biUnion (fun j : Fin 92 => part2 j.val)) = _
  simp only [parts2]; decide +kernel

private def side3 : Finset J :=
  ([162, 173, 201, 212, 278, 338, 399, 404, 454, 459, 525, 575, 640, 647] :
      List J).toFinset

private def part3 (k : ℕ) : Finset J :=
  hits false (readPair ((halfLists 6).getD k 0)) (ball 6)

private def known3 : Fin 178 → List J :=
  ![[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [459], [338], [],
    [], [], [], [], [], [], [], [], [162], [404], [], [], [], [], [], [212], [454], [],
    [], [], [], [], [], [], [], [], [399], [278], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [640], [201], [647], [173], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [525], [575], [], [], [], []]

private lemma part3x0 :
    ∀ j : Fin 4, part3 (0 + j.val) = (known3 (Fin.ofNat 178 (0 + j.val))).toFinset := by
  decide +kernel

private lemma part3x1 :
    ∀ j : Fin 4, part3 (4 + j.val) = (known3 (Fin.ofNat 178 (4 + j.val))).toFinset := by
  decide +kernel

private lemma part3x2 :
    ∀ j : Fin 4, part3 (8 + j.val) = (known3 (Fin.ofNat 178 (8 + j.val))).toFinset := by
  decide +kernel

private lemma part3x3 :
    ∀ j : Fin 4, part3 (12 + j.val) = (known3 (Fin.ofNat 178 (12 + j.val))).toFinset := by
  decide +kernel

private lemma part3x4 :
    ∀ j : Fin 4, part3 (16 + j.val) = (known3 (Fin.ofNat 178 (16 + j.val))).toFinset := by
  decide +kernel

private lemma part3x5 :
    ∀ j : Fin 4, part3 (20 + j.val) = (known3 (Fin.ofNat 178 (20 + j.val))).toFinset := by
  decide +kernel

private lemma part3x6 :
    ∀ j : Fin 4, part3 (24 + j.val) = (known3 (Fin.ofNat 178 (24 + j.val))).toFinset := by
  decide +kernel

private lemma part3x7 :
    ∀ j : Fin 4, part3 (28 + j.val) = (known3 (Fin.ofNat 178 (28 + j.val))).toFinset := by
  decide +kernel

private lemma part3x8 :
    ∀ j : Fin 4, part3 (32 + j.val) = (known3 (Fin.ofNat 178 (32 + j.val))).toFinset := by
  decide +kernel

private lemma part3x9 :
    ∀ j : Fin 4, part3 (36 + j.val) = (known3 (Fin.ofNat 178 (36 + j.val))).toFinset := by
  decide +kernel

private lemma part3x10 :
    ∀ j : Fin 4, part3 (40 + j.val) = (known3 (Fin.ofNat 178 (40 + j.val))).toFinset := by
  decide +kernel

private lemma part3x11 :
    ∀ j : Fin 4, part3 (44 + j.val) = (known3 (Fin.ofNat 178 (44 + j.val))).toFinset := by
  decide +kernel

private lemma part3x12 :
    ∀ j : Fin 4, part3 (48 + j.val) = (known3 (Fin.ofNat 178 (48 + j.val))).toFinset := by
  decide +kernel

private lemma part3x13 :
    ∀ j : Fin 4, part3 (52 + j.val) = (known3 (Fin.ofNat 178 (52 + j.val))).toFinset := by
  decide +kernel

private lemma part3x14 :
    ∀ j : Fin 4, part3 (56 + j.val) = (known3 (Fin.ofNat 178 (56 + j.val))).toFinset := by
  decide +kernel

private lemma part3x15 :
    ∀ j : Fin 4, part3 (60 + j.val) = (known3 (Fin.ofNat 178 (60 + j.val))).toFinset := by
  decide +kernel

private lemma part3x16 :
    ∀ j : Fin 4, part3 (64 + j.val) = (known3 (Fin.ofNat 178 (64 + j.val))).toFinset := by
  decide +kernel

private lemma part3x17 :
    ∀ j : Fin 4, part3 (68 + j.val) = (known3 (Fin.ofNat 178 (68 + j.val))).toFinset := by
  decide +kernel

private lemma part3x18 :
    ∀ j : Fin 4, part3 (72 + j.val) = (known3 (Fin.ofNat 178 (72 + j.val))).toFinset := by
  decide +kernel

private lemma part3x19 :
    ∀ j : Fin 4, part3 (76 + j.val) = (known3 (Fin.ofNat 178 (76 + j.val))).toFinset := by
  decide +kernel

private lemma part3x20 :
    ∀ j : Fin 4, part3 (80 + j.val) = (known3 (Fin.ofNat 178 (80 + j.val))).toFinset := by
  decide +kernel

private lemma part3x21 :
    ∀ j : Fin 4, part3 (84 + j.val) = (known3 (Fin.ofNat 178 (84 + j.val))).toFinset := by
  decide +kernel

private lemma part3x22 :
    ∀ j : Fin 4, part3 (88 + j.val) = (known3 (Fin.ofNat 178 (88 + j.val))).toFinset := by
  decide +kernel

private lemma part3x23 :
    ∀ j : Fin 4, part3 (92 + j.val) = (known3 (Fin.ofNat 178 (92 + j.val))).toFinset := by
  decide +kernel

private lemma part3x24 :
    ∀ j : Fin 4, part3 (96 + j.val) = (known3 (Fin.ofNat 178 (96 + j.val))).toFinset := by
  decide +kernel

private lemma part3x25 :
    ∀ j : Fin 4, part3 (100 + j.val) = (known3 (Fin.ofNat 178 (100 + j.val))).toFinset :=
  by decide +kernel

private lemma part3x26 :
    ∀ j : Fin 4, part3 (104 + j.val) = (known3 (Fin.ofNat 178 (104 + j.val))).toFinset :=
  by decide +kernel

private lemma part3x27 :
    ∀ j : Fin 4, part3 (108 + j.val) = (known3 (Fin.ofNat 178 (108 + j.val))).toFinset :=
  by decide +kernel

private lemma part3x28 :
    ∀ j : Fin 4, part3 (112 + j.val) = (known3 (Fin.ofNat 178 (112 + j.val))).toFinset :=
  by decide +kernel

private lemma part3x29 :
    ∀ j : Fin 4, part3 (116 + j.val) = (known3 (Fin.ofNat 178 (116 + j.val))).toFinset :=
  by decide +kernel

private lemma part3x30 :
    ∀ j : Fin 4, part3 (120 + j.val) = (known3 (Fin.ofNat 178 (120 + j.val))).toFinset :=
  by decide +kernel

private lemma part3x31 :
    ∀ j : Fin 4, part3 (124 + j.val) = (known3 (Fin.ofNat 178 (124 + j.val))).toFinset :=
  by decide +kernel

private lemma part3x32 :
    ∀ j : Fin 4, part3 (128 + j.val) = (known3 (Fin.ofNat 178 (128 + j.val))).toFinset :=
  by decide +kernel

private lemma part3x33 :
    ∀ j : Fin 4, part3 (132 + j.val) = (known3 (Fin.ofNat 178 (132 + j.val))).toFinset :=
  by decide +kernel

private lemma part3x34 :
    ∀ j : Fin 4, part3 (136 + j.val) = (known3 (Fin.ofNat 178 (136 + j.val))).toFinset :=
  by decide +kernel

private lemma part3x35 :
    ∀ j : Fin 4, part3 (140 + j.val) = (known3 (Fin.ofNat 178 (140 + j.val))).toFinset :=
  by decide +kernel

private lemma part3x36 :
    ∀ j : Fin 4, part3 (144 + j.val) = (known3 (Fin.ofNat 178 (144 + j.val))).toFinset :=
  by decide +kernel

private lemma part3x37 :
    ∀ j : Fin 4, part3 (148 + j.val) = (known3 (Fin.ofNat 178 (148 + j.val))).toFinset :=
  by decide +kernel

private lemma part3x38 :
    ∀ j : Fin 4, part3 (152 + j.val) = (known3 (Fin.ofNat 178 (152 + j.val))).toFinset :=
  by decide +kernel

private lemma part3x39 :
    ∀ j : Fin 4, part3 (156 + j.val) = (known3 (Fin.ofNat 178 (156 + j.val))).toFinset :=
  by decide +kernel

private lemma part3x40 :
    ∀ j : Fin 4, part3 (160 + j.val) = (known3 (Fin.ofNat 178 (160 + j.val))).toFinset :=
  by decide +kernel

private lemma part3x41 :
    ∀ j : Fin 4, part3 (164 + j.val) = (known3 (Fin.ofNat 178 (164 + j.val))).toFinset :=
  by decide +kernel

private lemma part3x42 :
    ∀ j : Fin 4, part3 (168 + j.val) = (known3 (Fin.ofNat 178 (168 + j.val))).toFinset :=
  by decide +kernel

private lemma part3x43 :
    ∀ j : Fin 4, part3 (172 + j.val) = (known3 (Fin.ofNat 178 (172 + j.val))).toFinset :=
  by decide +kernel

private lemma part3x44 :
    ∀ j : Fin 2, part3 (176 + j.val) = (known3 (Fin.ofNat 178 (176 + j.val))).toFinset :=
  by decide +kernel

private lemma parts3 (k : Fin 178) : part3 k.val = (known3 k).toFinset := by
  have h (g : Fin 45) (j : Fin (min 4 (178 - 4 * g.val))) :
    part3 (4 * g.val + j.val) = (known3 (Fin.ofNat 178 (4 * g.val + j.val))).toFinset := by
    fin_cases g
    · exact part3x0 j
    · exact part3x1 j
    · exact part3x2 j
    · exact part3x3 j
    · exact part3x4 j
    · exact part3x5 j
    · exact part3x6 j
    · exact part3x7 j
    · exact part3x8 j
    · exact part3x9 j
    · exact part3x10 j
    · exact part3x11 j
    · exact part3x12 j
    · exact part3x13 j
    · exact part3x14 j
    · exact part3x15 j
    · exact part3x16 j
    · exact part3x17 j
    · exact part3x18 j
    · exact part3x19 j
    · exact part3x20 j
    · exact part3x21 j
    · exact part3x22 j
    · exact part3x23 j
    · exact part3x24 j
    · exact part3x25 j
    · exact part3x26 j
    · exact part3x27 j
    · exact part3x28 j
    · exact part3x29 j
    · exact part3x30 j
    · exact part3x31 j
    · exact part3x32 j
    · exact part3x33 j
    · exact part3x34 j
    · exact part3x35 j
    · exact part3x36 j
    · exact part3x37 j
    · exact part3x38 j
    · exact part3x39 j
    · exact part3x40 j
    · exact part3x41 j
    · exact part3x42 j
    · exact part3x43 j
    · exact part3x44 j
  have hk := k.isLt; let g : Fin 45 := ⟨k.val / 4, by omega⟩
  let j : Fin (min 4 (178 - 4 * g.val)) := ⟨k.val % 4, by dsimp [g]; omega⟩
  have e := h g j; rw [show 4 * g.val + j.val = k.val by
  dsimp [g, j]; omega] at e
  simpa only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self] using e

private lemma counts3 : ends false 6 6 = side3 := by
  have e :
    ball 6 =
      (univ : Finset (Fin 178)).image (fun j => readPair ((halfLists 6).getD j.val 0)) :=
    by decide +kernel
  unfold ends
  conv_lhs => lhs; rw [e]
  rw [Finset.image_biUnion]; change (univ.biUnion (fun j : Fin 178 => part3 j.val)) = _
  simp only [parts3]; decide +kernel

private def param (b : Bool) : K :=
  if b then 8 else 4

private lemma label (w : List L) (b : Bool) (j : J) :
    proj b (idx w) = j ↔ rel (W (param b) w) (rep j) := by
  have e (t : K) : index (W t w) = j ↔ rel (W t w) (rep j) := by
    rw [← eqIndex (detW ..) (repOK.1 _).2, (repOK.1 j).1]
  cases b <;> exact e _

private def depth (b : Bool) : ℕ :=
  if b then 8 else 12

private def num (b : Bool) : ℕ :=
  if b then 4 else 14

private def top (b : Bool) : Finset J :=
  if b then side1 else side3

private lemma census (b : Bool) :
    (top b).card = num b ∧
      (∀ w : List L,
          w.length < depth b → rel (W (param b) w) 1 → rel (W (param (!b)) w) 1) ∧
        ∀ j : J,
          j ∈ top b ↔
            j ≠ 0 ∧
              ∃ w : List L,
                w.length = depth b ∧
                  rel (W (param b) w) 1 ∧ rel (W (param (!b)) w) (rep j) := by
  let a : Fin 7 := if b then 4 else 6; let a' : Fin 7 := if b then 3 else 5
  have p : ends b a a = top b := by
    cases b
    · exact counts3
    · exact counts1
  have q : ends b a' a = ∅ := by
    cases b
    · exact counts2
    · exact counts0
  have eq : a.val + a.val = depth b := by cases b <;> rfl
  have ep : a'.val + a.val + 1 = depth b := by cases b <;> rfl
  have low (w : List L) (hw : w.length < depth b) (h : proj b (idx w) = 0) :
    proj (!b) (idx w) = 0 := by
    by_contra ne
    have e : proj (!b) (idx w) ∈ ends b a' a :=
      (ends_spec b a' a _).mpr ⟨ne, w, by omega, h, rfl⟩
    rw [q] at e; exact Finset.notMem_empty _ e
  refine ⟨by cases b <;> decide +kernel, ?_, ?_⟩
  · intro w hw h; rw [← repOK.2] at h ⊢
    exact (label w _ _).mp (low w hw ((label w _ _).mpr h))
  · intro j; rw [← p, ends_spec, eq]; constructor
    · rintro ⟨ne, w, hn, h, k⟩
      have l : w.length = depth b := by
        by_contra he
        have z := low w (by omega) h
        exact ne (k.symm.trans z)
      exact ⟨ne, w, l, repOK.2 ▸ (label w b 0).mp h, (label w _ _).mp k⟩
    · rintro ⟨ne, w, he, h, k⟩
      exact ⟨ne, w, he.le, (label w b 0).mpr (repOK.2.symm ▸ h), (label w _ _).mpr k⟩

private def witness : Bool → List L := fun b =>
  if b then [0, 1, 0, 2, 0, 1, 0, 2] else [0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 2, 2]

private lemma firstWords (b : Bool) :
    let w := witness b
    w.length = depth b ∧ rel (W (param b) w) 1 ∧ ¬rel (W (param (!b)) w) 1 :=
  by cases b <;> decide +kernel

/-- **First separating relations for two Hecke triangle reductions at eleven.**
Let $S=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ and
$T=\begin{pmatrix}1&\tau\\0&1\end{pmatrix}$, where $\tau=(1+\sqrt5)/2$.
Modulo eleven the two values of $\tau$ are four and eight. Identifying a
determinant-one matrix with its negative, the simultaneous image is the full
product $\mathrm{PSL}_2(\mathbf F_{11})^2$, of order $435600$.

Measure word length in $S,T,T^{-1}$, each with cost one. A word trivial at
eight but nontrivial at four has length at least eight, and $(STST^{-1})^2$
attains eight. At this length there are four distinct nonidentity endpoints
at four. A word trivial at four but nontrivial at eight has length at least
twelve. The word $(ST^2ST^{-2})^2$ attains twelve, with fourteen distinct
nonidentity endpoints at eight among all words of this first length.

Upper and lower elementary matrices occur independently in each factor, and
together they generate it. The sharp lengths follow by splitting a word
into two shorter words and comparing the two projective products. These
are finite reduction statements, not an arithmeticity criterion.

Source: Paula Tretkoff, [Transcendence of special values of modular and hypergeometric functions](https://swc-math.github.io/aws/2008/08TretkoffNotes.pdf#page=19),
Lecture III, Part 5, Example (i), p. 19. The generators are from the lecture.
The simultaneous image and the two sharp separation lengths are derived here. -/
public theorem
  first_separating_relations_for_the_two_hecke_triangle_reductions_at_eleven :
    let K := ZMod 11
    let G := Matrix (Fin 2) (Fin 2) K
    let eqv (a b : G) : Prop := a = b ∨ a = -b
    let W (t : K) (w : List (Fin 3)) : G :=
      (w.map fun j =>
          (![!![0, -1; 1, 0], !![1, t; 0, 1], !![1, -t; 0, 1]] : Fin 3 → G) j).prod
    (∀ t : K, t ^ 2 = t + 1 ↔ t = 4 ∨ t = 8) ∧
      ∃ m : Fin 660 → G, m 0 = 1 ∧
        (∀ j, (m j).det = 1) ∧
          (∀ a : G, a.det = 1 → ∃! j, eqv a (m j)) ∧
            (∀ i j, ∃ w : List (Fin 3), eqv (W 4 w) (m i) ∧ eqv (W 8 w) (m j)) ∧
              ∀ b : Bool,
                let t : K := if b then 8 else 4
                let u : K := if b then 4 else 8
                let d : ℕ := if b then 8 else 12
                let w : List (Fin 3) :=
                  if b then [0, 1, 0, 2, 0, 1, 0, 2]
                  else [0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 2, 2]
                w.length = d ∧
                  eqv (W t w) 1 ∧
                    ¬eqv (W u w) 1 ∧
                      (∀ v : List (Fin 3), v.length < d → eqv (W t v) 1 → eqv (W u v) 1) ∧
                        ∃ S : Finset (Fin 660),
                          S.card = (if b then 4 else 14) ∧
                            ∀ j,
                              j ∈ S ↔
                                j ≠ 0 ∧
                                  ∃ v : List (Fin 3),
                                    v.length = d ∧ eqv (W t v) 1 ∧ eqv (W u v) (m j) := by
  intro K G eqv W; refine ⟨by decide +kernel, rep, repOK.2, fun j => (repOK.1 j).2, ?_, full, ?_⟩
  · intro a ha; refine ⟨index a, (canon a ha).1, ?_⟩; intro j hj
    have e := (eqIndex ha (repOK.1 j).2).mpr hj; rw [(repOK.1 j).1] at e; exact e.symm
  · intro b t u d w; have e : param (!b) = u := by cases b <;> rfl
    have f := firstWords b
    change
      (witness b).length = depth b ∧
        rel (HeckeTriangleSplitEleven.W (param b) (witness b)) 1 ∧
          ¬rel (HeckeTriangleSplitEleven.W (param (!b)) (witness b)) 1 at f
    have c := census b; rw [e] at f c; exact ⟨f.1, f.2.1, f.2.2, c.2.1, top b, c.1, c.2.2⟩


end HeckeTriangleSplitEleven
