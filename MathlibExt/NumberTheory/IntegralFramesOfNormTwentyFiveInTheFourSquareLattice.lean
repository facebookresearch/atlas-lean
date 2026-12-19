/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.Lemmas
import Mathlib.Tactic

/-!
# Orthogonal frames of norm twenty-five in the four-square lattice
-/

namespace FourSquareFrames
open Finset
private abbrev I :=
  Fin 4

private abbrev V :=
  I → ℤ

private abbrev W :=
  V × V

private abbrev G :=
  (I → Bool) × Equiv.Perm I

private def act (g : G) (v : V) (i : I) : ℤ :=
  if g.1 i then -v (g.2 i) else v (g.2 i)

private def both (g : G) (w : W) : W :=
  (act g w.1, act g w.2)

private def dot (x y : V) : ℤ :=
  ∑ i, x i * y i

private lemma preserve (g : G) (v w : V) : dot (act g v) (act g w) = dot v w := by
  calc
    _ = ∑ i, v (g.2 i) * w (g.2 i) := by
      unfold dot; apply sum_congr rfl; intro i _
      dsimp [act]; split_ifs <;> ring
    _ = _ := Equiv.sum_comp g.2 (fun i => v i * w i)

private def comp (g h : G) : G :=
  (fun i => g.1 i ^^ h.1 (g.2 i), g.2.trans h.2)

private def inv (g : G) : G :=
  (fun i => g.1 (g.2.symm i), g.2.symm)

private lemma compose (g h : G) (v : V) : act g (act h v) = act (comp g h) v := by
  have flip (b c : Bool) (t : ℤ) :
    (if b then -(if c then -t else t) else (if c then -t else t)) =
      (if b ^^ c then -t else t) :=
    by cases b <;> cases c <;> simp
  funext i; exact flip ..

private lemma undo (g : G) (v : V) :
    act (inv g) (act g v) = v ∧ act g (act (inv g) v) = v := by
  constructor <;> funext i <;> simp [act, inv] <;> split_ifs <;> simp

private def orbit (w : W) : Finset W :=
  univ.image fun g : G => both g w

private lemma invariant (g : G) (v : W) : orbit (both g v) = orbit v := by
  have full (h : G) (x : W) : orbit (both h x) ⊆ orbit x := by
    intro y hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hy
    exact
      mem_image.mpr ⟨comp a h, mem_univ _, Prod.ext (compose ..).symm (compose ..).symm⟩
  apply Subset.antisymm (full ..); have z := full (inv g) (both g v)
  have eq : both (inv g) (both g v) = v := Prod.ext (undo ..).1 (undo ..).1; rw [eq] at z
  exact z

private def vs : Fin 3 → V :=
  ![![5, 0, 0, 0], ![4, 3, 0, 0], ![4, 2, 2, 1]]

private def sh : Finset V :=
  univ.biUnion fun a : Fin 3 => univ.image fun g : G => act g (vs a)

private lemma shell (v : V) : v ∈ sh ↔ dot v v = 25 := by
  constructor
  · intro h
    obtain ⟨i, _, g, _, e⟩ :=
      mem_biUnion.mp h |>.imp (fun i h => And.intro h.1 (mem_image.mp h.2))
    rw [← e, preserve]; exact (by decide +kernel : ∀ i : Fin 3, dot (vs i) (vs i) = 25) i
  · intro h
    have lim (i : I) : v i * v i ≤ 25 := by
      rw [← h]
      exact single_le_sum (fun j _ => mul_self_nonneg (v j)) (mem_univ i)
    let f (i : I) : Fin 6 :=
      ⟨(v i).natAbs, by
        have b := lim i
        have n := Int.natAbs_le_iff_sq_le (a := v i) (b := 5)
        have t := n.mpr (by nlinarith); omega⟩
    have cert :
      ∀ u : I → Fin 6,
        (∑ i, (u i).val ^ 2) = 25 →
          ∃ a : Fin 3, ∃ p : Equiv.Perm I, ∀ i, (u i).val = (vs a (p i)).natAbs :=
      by decide +kernel
    obtain ⟨a, p, eq⟩ :=
      cert f
        (by
          dsimp [f]
          exact_mod_cast
            (by
              simp only [Int.natCast_natAbs, sq_abs]
              simpa only [dot, pow_two] using h : (∑ i, ((v i).natAbs : ℤ) ^ 2) = 25))
    refine
      mem_biUnion.mpr
        ⟨a, mem_univ _, mem_image.mpr ⟨(fun i => decide (v i < 0), p), mem_univ _, ?_⟩⟩
    funext i
    have pos : 0 ≤ vs a (p i) :=
      (by decide +kernel : ∀ a : Fin 3, ∀ i : I, 0 ≤ vs a i) a (p i)
    have z : |v i| = vs a (p i) := by
      simpa only [f, Int.natCast_natAbs, abs_of_nonneg pos] using
        congrArg (fun n : ℕ => (n : ℤ)) (eq i)
    change (if decide (v i < 0) then -vs a (p i) else vs a (p i)) = v i; rw [← z]
    by_cases n : v i < 0
    · simp [n, abs_of_neg n]
    · simp [n, abs_of_nonneg (le_of_not_gt n)]

private def rep : Fin 14 → W :=
  ![(![-5, 0, 0, 0], ![0, -5, 0, 0]), (![-5, 0, 0, 0], ![0, -4, -3, 0]),
    (![-4, -3, 0, 0], ![-3, 4, 0, 0]), (![-4, -3, 0, 0], ![0, 0, -5, 0]),
    (![-4, -3, 0, 0], ![0, 0, -4, -3]), (![-4, -3, 0, 0], ![3, -4, 0, 0]),
    (![-4, -2, -2, -1], ![-2, -1, 4, 2]), (![-4, -2, -2, -1], ![-2, 1, 4, -2]),
    (![-4, -2, -2, -1], ![-1, -2, 2, 4]), (![-4, -2, -2, -1], ![-1, 2, 2, -4]),
    (![-4, -2, -2, -1], ![1, -2, -2, 4]), (![-4, -2, -2, -1], ![1, -2, 2, -4]),
    (![-4, -2, -2, -1], ![2, -4, -1, 2]), (![-4, -2, -2, -1], ![2, -4, 1, -2])]

private def fixed (a : Fin 3) : Finset V :=
  sh.filter fun w => dot (vs a) w = 0

private def norms (w : W) : Prop :=
  dot w.1 w.1 = 25 ∧ dot w.2 w.2 = 25 ∧ dot w.1 w.2 = 0

private def correct (i : Fin 14) : Bool :=
  decide
    (dot (rep i).1 (rep i).1 = 25 ∧
      dot (rep i).2 (rep i).2 = 25 ∧ dot (rep i).1 (rep i).2 = 0)

private def smith (v : W) : ℕ × ℕ :=
  let d : ℕ := univ.gcd fun i : I => (v.1 i).natAbs.gcd (v.2 i).natAbs
  let m : ℕ :=
    (univ : Finset (I × I)).gcd fun ij =>
      (v.1 ij.1 * v.2 ij.2 - v.1 ij.2 * v.2 ij.1).natAbs
  (d, m / d)

private def column (x y : ℤ) : ℕ :=
  min ((x + 5).toNat * 11 + (y + 5).toNat) ((-x + 5).toNat * 11 + (-y + 5).toNat)

private def key (w : W) : ℕ :=
  ∑ i, 5 ^ column (w.1 i) (w.2 i)

private lemma sameKey (g : G) (w : W) : key (both g w) = key w := by
  change (∑ i, 5 ^ column (act g w.1 i) (act g w.2 i)) = key w
  calc
    _ = ∑ i, 5 ^ column (w.1 (g.2 i)) (w.2 (g.2 i)) := by
      apply sum_congr rfl; intro i _
      dsimp [act]; by_cases h : g.1 i = true <;> simp [h, column, min_comm]
    _ = _ := Equiv.sum_comp g.2 (fun i => 5 ^ column (w.1 i) (w.2 i))

private def who (a : Fin 3) (v : V) : Fin 14 :=
  if h : ∃ i : Fin 14, key (vs a, v) = key (rep i) then Fin.find _ h else 0

private lemma distinct : Function.Injective (fun i => key (rep i)) := by
  intro i j
  exact (by decide +kernel : ∀ i j : Fin 14, key (rep i) = key (rep j) → i = j) i j

private def mat (b : Fin 14) : Finset W :=
  orbit (rep b)

private lemma disjoint {i j : Fin 14} (h : i ≠ j) : Disjoint (mat i) (mat j) := by
  apply disjoint_left.mpr; intro w hi hj; obtain ⟨g, _, rfl⟩ := mem_image.mp hi
  obtain ⟨f, _, e⟩ := mem_image.mp hj; apply h; apply distinct
  exact (sameKey g _).symm.trans ((congrArg key e.symm).trans (sameKey f _))

private def dims : Fin 14 → ℕ × ℕ :=
  ![(5, 5), (1, 5), (1, 25), (1, 5), (1, 1), (1, 25), (1, 5), (1, 1), (1, 1), (1, 5),
    (1, 5), (1, 1), (1, 1), (1, 5)]

private def sizes : Fin 14 → ℕ :=
  ![48, 192, 48, 192, 384, 48, 384, 384, 384, 192, 192, 384, 384, 384]

private def stab (w : W) : Finset G :=
  univ.filter fun g => both g w = w

private def actionTable : Fin 24 → I → I :=
  ![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![0, 2, 3, 1], ![0, 3, 1, 2],
    ![0, 3, 2, 1], ![1, 0, 2, 3], ![1, 0, 3, 2], ![1, 2, 0, 3], ![1, 2, 3, 0],
    ![1, 3, 0, 2], ![1, 3, 2, 0], ![2, 0, 1, 3], ![2, 0, 3, 1], ![2, 1, 0, 3],
    ![2, 1, 3, 0], ![2, 3, 0, 1], ![2, 3, 1, 0], ![3, 0, 1, 2], ![3, 0, 2, 1],
    ![3, 1, 0, 2], ![3, 1, 2, 0], ![3, 2, 0, 1], ![3, 2, 1, 0]]

private noncomputable def actionPerm (i : Fin 24) : Equiv.Perm I :=
  Equiv.ofBijective (actionTable i)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨by
        intro x y
        exact
          (by decide +kernel :
              ∀ i : Fin 24, ∀ x y : I, actionTable i x = actionTable i y → x = y)
            i x y,
        rfl⟩)

private abbrev Ticket :=
  Fin 14 × Fin 24 × Fin 16

private def actT (t : Ticket) (v : V) : V := fun i =>
  if t.2.2.val.testBit i.val then -v (actionTable t.2.1 i) else v (actionTable t.2.1 i)

private def tickets (i : Fin 3) : Finset Ticket :=
  ![{(0, 0, 1), (0, 0, 3), (0, 2, 1), (0, 2, 5), (0, 3, 1), (0, 3, 9), (1, 0, 1),
        (1, 0, 3), (1, 0, 5), (1, 0, 7), (1, 1, 1), (1, 1, 3), (1, 1, 9), (1, 1, 11),
        (1, 2, 1), (1, 2, 3), (1, 2, 5), (1, 2, 7), (1, 3, 1), (1, 3, 3), (1, 3, 9),
        (1, 3, 11), (1, 4, 1), (1, 4, 5), (1, 4, 9), (1, 4, 13), (1, 5, 1), (1, 5, 5),
        (1, 5, 9), (1, 5, 13)},
      {(2, 0, 3), (3, 0, 3), (3, 0, 7), (3, 1, 3), (3, 1, 11), (4, 0, 3), (4, 0, 7),
        (4, 0, 11), (4, 0, 15), (4, 1, 3), (4, 1, 7), (4, 1, 11), (4, 1, 15), (5, 0, 3)},
      {(6, 0, 15), (6, 2, 15), (7, 0, 15), (7, 2, 15), (8, 0, 15), (8, 2, 15), (9, 0, 15),
        (10, 0, 15), (11, 0, 15), (11, 2, 15), (12, 0, 15), (12, 2, 15), (13, 0, 15),
        (13, 2, 15)}]
    i

private def sgn (n : Fin 16) (i : I) : Bool :=
  n.val.testBit i.val

private noncomputable def numbered : Fin 24 ≃ Equiv.Perm I :=
  Equiv.ofBijective actionPerm
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨by
        intro i j eq
        apply
          (by decide +kernel :
              ∀ i j : Fin 24, (∀ a : I, actionTable i a = actionTable j a) → i = j)
            i j
        intro k; exact congrArg (fun p : Equiv.Perm I => p k) eq, by
        rw [Fintype.card_perm]; decide⟩)

private noncomputable def signs : Fin 16 ≃ (I → Bool) :=
  Equiv.ofBijective sgn
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨by
        intro i j
        exact (by decide +kernel : ∀ i j : Fin 16, sgn i = sgn j → i = j) i j, rfl⟩)

private lemma selectable (a b : Fin 3) (p : Fin 24) (s : Fin 16) :
    let w := actT (0, p, s) (vs b)
    dot (vs a) w = 0 → w ∈ (tickets a).image (fun t => actT t (rep t.1).2) := by
  have test (a b : Fin 3) :
    ∀ p : Fin 24,
      ∀ s : Fin 16,
        let w := actT (0, p, s) (vs b)
        dot (vs a) w = 0 → ∃ t ∈ tickets a, actT t (rep t.1).2 = w :=
    by fin_cases a <;> fin_cases b <;> decide +kernel
  intro w h; exact mem_image.mpr (test a b p s h)

set_option maxRecDepth 8192 in
private lemma getOrbit {a : Fin 3} {v : V} (h : v ∈ fixed a) :
    ∃ i : Fin 14, (vs a, v) ∈ mat i := by
  obtain ⟨h, q⟩ := mem_filter.mp h; obtain ⟨b, _, hb⟩ := mem_biUnion.mp h
  obtain ⟨⟨s, p⟩, _, rfl⟩ := mem_image.mp hb; obtain ⟨u, rfl⟩ := signs.surjective s
  obtain ⟨j, rfl⟩ := numbered.surjective p
  obtain ⟨t, ht, hv⟩ := mem_image.mp (selectable a b j u q)
  have good (a : Fin 3) : (tickets a).filter (fun w => actT w (rep w.1).1 ≠ vs a) = ∅ :=
    by fin_cases a <;> decide +kernel
  have check : actT t (rep t.1).1 = vs a := by
    by_contra ne
    have hh : t ∈ (tickets a).filter (fun w => actT w (rep w.1).1 ≠ vs a) :=
      mem_filter.mpr ⟨ht, ne⟩
    rw [good] at hh; exact notMem_empty _ hh
  exact
    ⟨t.1, mem_image.mpr ⟨(sgn t.2.2, actionPerm t.2.1), mem_univ _, Prod.ext check hv⟩⟩

private def left (g : G) : G ≃ G where
  toFun := comp g
  invFun := comp (inv g)
  left_inv := by
    rintro ⟨s, p⟩; apply Prod.ext
    · funext i; simp [comp, inv]
    · ext i; simp [comp, inv]
  right_inv := by
    rintro ⟨s, p⟩; apply Prod.ext
    · funext i; simp [comp, inv]
    · ext i; simp [comp, inv]

private lemma mass (v : W) : (orbit v).card * (stab v).card = 384 := by
  have sz (w : W) (hw : w ∈ orbit v) :
    ((univ : Finset G).filter fun g => both g v = w).card = (stab v).card := by
    obtain ⟨g, _, rfl⟩ := mem_image.mp hw; let e := left g
    have eq : (stab v).map e.toEmbedding = univ.filter fun a => both a v = both g v := by
      ext a; simp only [mem_map_equiv, mem_filter, mem_univ, true_and]
      change e.symm a ∈ univ.filter (fun x => both x v = v) ↔ _
      simp only [mem_filter, mem_univ, true_and]
      have c (x y : G) : both x (both y v) = both (comp x y) v :=
        Prod.ext (compose ..) (compose ..)
      have rev (u : W) : both (inv g) (both g u) = u := Prod.ext (undo ..).1 (undo ..).1
      have fw (u : W) : both g (both (inv g) u) = u := Prod.ext (undo ..).2 (undo ..).2
      constructor
      · intro h; change both (comp (inv g) a) v = v at h; rw [← c] at h
        simpa only [fw] using congrArg (both g) h
      · intro h; change both (comp (inv g) a) v = v; rw [← c, h, rev]
    rw [← eq, card_map]
  have ct :=
    card_eq_sum_card_fiberwise (f := fun g : G => both g v) (s := univ) (t := orbit v)
      (fun g _ => mem_image.mpr ⟨g, mem_univ _, rfl⟩)
  rw [sum_congr rfl sz, sum_const, smul_eq_mul, card_univ] at ct
  rw [← ct, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm]; decide

private lemma coordInv (g : G) (v : W) : smith (both g v) = smith v := by
  let ent (v : W) (i : I) : ℕ := (v.1 i).natAbs.gcd (v.2 i).natAbs
  let minor (v : W) (a : I × I) : ℕ := (v.1 a.1 * v.2 a.2 - v.1 a.2 * v.2 a.1).natAbs
  have e (i : I) : ent (both g v) i = ent v (g.2 i) := by
    dsimp [ent, both, act]
    split_ifs <;> simp
  have m (i : I × I) : minor (both g v) i = minor v (g.2 i.1, g.2 i.2) := by
    dsimp [minor, both, act]
    split_ifs <;>
      first
      | rfl
      | (apply congrArg Int.natAbs; ring1)
      | rw [← Int.natAbs_neg
            (v.1 (g.2 i.1) * v.2 (g.2 i.2) - v.1 (g.2 i.2) * v.2 (g.2 i.1))]
        apply congrArg Int.natAbs
        ring
  have permute {α : Type} [Fintype α] (f : α → ℕ) (p : Equiv.Perm α) :
    univ.gcd (fun i => f (p i)) = univ.gcd f := by
    apply Nat.dvd_antisymm <;> rw [Finset.dvd_gcd_iff] <;> intro i _
    · simpa using Finset.gcd_dvd (mem_univ (p.symm i)) (f := fun j => f (p j))
    · exact Finset.gcd_dvd (mem_univ (p i))
  change
    (univ.gcd (ent (both g v)), univ.gcd (minor (both g v)) / univ.gcd (ent (both g v))) =
      _
  rw [funext e, permute]
  have mm : univ.gcd (minor (both g v)) = univ.gcd (minor v) := by
    rw [funext m]
    exact permute _ (g.2.prodCongr g.2)
  rw [mm]; rfl

private lemma burn (i : Fin 14) :
    (mat i).card = sizes i ∧
      (stab (rep i)).card * sizes i = 384 ∧ ∀ w ∈ mat i, smith w = dims i := by
  have z : ∀ j : Fin 14, smith (rep j) = dims j := by decide +kernel
  have c (j : Fin 14) : (stab (rep j)).card * sizes j = 384 := by
    fin_cases j <;> decide +kernel
  have pos : 0 < (stab (rep i)).card := by
    have t := c i; by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at t; contradiction
  refine
    ⟨Nat.eq_of_mul_eq_mul_right pos
        ((mass (rep i)).trans ((mul_comm ..).trans (c i)).symm),
      c i, ?_⟩
  intro w h; obtain ⟨g, _, rfl⟩ := mem_image.mp h; exact (coordInv ..).trans (z i)

private def frames :=
  univ.biUnion mat

private lemma frmem (x : W) : x ∈ frames ↔ norms x := by
  constructor
  · intro h; obtain ⟨i, _, h⟩ := mem_biUnion.mp h; obtain ⟨g, _, rfl⟩ := mem_image.mp h
    have z : correct i = true := (by decide +kernel : ∀ i : Fin 14, correct i = true) i
    simpa only [norms, both, preserve] using of_decide_eq_true z
  · rintro ⟨v, w, h⟩; obtain ⟨a, _, u⟩ := mem_biUnion.mp ((shell _).mpr v)
    obtain ⟨g, _, z⟩ := mem_image.mp u
    have e : act (inv g) x.2 ∈ fixed a := by
      apply mem_filter.mpr
      refine ⟨(shell _).mpr ((preserve ..).trans w), ?_⟩
      rw [← (undo g (vs a)).1, z, preserve]; exact h
    obtain ⟨i, hi⟩ := getOrbit e; obtain ⟨f, _, ef⟩ := mem_image.mp hi
    apply mem_biUnion.mpr
    refine ⟨i, mem_univ _, mem_image.mpr ⟨comp g f, mem_univ _, ?_⟩⟩
    have eq := congrArg (both g) ef
    exact
      Prod.ext ((compose ..).symm.trans ((congrArg Prod.fst eq).trans z))
        ((compose ..).symm.trans ((congrArg Prod.snd eq).trans (undo g x.2).2))

private def types : Fin 4 → ℕ × ℕ :=
  ![(1, 1), (1, 5), (1, 25), (5, 5)]

private lemma totals :
    Nat.card { w : W // norms w } = 3600 ∧
      ∀ a : Fin 4,
        Nat.card { w : W // norms w ∧ smith w = types a } = ![1920, 1536, 96, 48] a := by
  have uni (S : Finset (Fin 14)) : (S.biUnion mat).card = ∑ i ∈ S, sizes i := by
    rw [card_biUnion (fun _ _ _ _ h => disjoint h), sum_congr rfl (fun i _ => (burn i).1)]
  have card {α : Type} {p : α → Prop} {s : Finset α} (h : ∀ x, p x ↔ x ∈ s) :
    Nat.card { x // p x } = s.card :=
    (Nat.card_congr (Equiv.subtypeEquivRight h)).trans
      (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])
  refine
    ⟨(card (fun w => (frmem w).symm)).trans ((uni univ).trans (by decide +kernel)), ?_⟩
  intro a; let S := univ.filter fun i => dims i = types a
  have e (w : W) : norms w ∧ smith w = types a ↔ w ∈ S.biUnion mat := by
    rw [← frmem]; constructor
    · rintro ⟨h, t⟩; obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
      exact
        mem_biUnion.mpr
          ⟨i, mem_filter.mpr ⟨mem_univ _, ((burn i).2.2 w hi).symm.trans t⟩, hi⟩
    · intro h; obtain ⟨i, t, hi⟩ := mem_biUnion.mp h
      exact
        ⟨mem_biUnion.mpr ⟨i, mem_univ _, hi⟩,
          ((burn i).2.2 w hi).trans (mem_filter.mp t).2⟩
  rw [card e, uni]; fin_cases a <;> decide +kernel

private lemma unitV (v : V) (n : dot v v = 1) :
    ∃ i : I, ∃ s : Bool, v = Pi.single i (if s then -1 else 1) := by
  have b (i : I) : v i * v i ≤ 1 := by
    rw [← n]
    exact single_le_sum (fun _ _ => mul_self_nonneg _) (mem_univ _)
  let x : I → Fin 3 := fun i =>
    ⟨(v i + 1).toNat, by
      have h := b i; have h' : v i ≤ 1 := by nlinarith
      omega⟩
  let dec (u : I → Fin 3) (i : I) : ℤ := (u i).val - 1
  have eq : dec x = v := by
    funext i; have h := b i; have h' : -1 ≤ v i := by nlinarith
    dsimp [dec, x]; omega
  have test :
    ∀ u : I → Fin 3,
      dot (dec u) (dec u) = 1 →
        ∃ i : I, ∃ s : Bool, dec u = Pi.single i (if s then -1 else 1) :=
    by decide +kernel
  rw [← eq] at n ⊢; exact test x n

private lemma allIso (f : V →ₗ[ℤ] V) (h : ∀ x y, dot (f x) (f y) = dot x y) :
    ∃ g : G, ∀ x, f x = act g x := by
  let e (i : I) : V := Pi.single i 1
  have de : ∀ i j : I, dot (e i) (e j) = if i = j then 1 else 0 := by decide +kernel
  have col (i : I) : ∃ j : I, ∃ s : Bool, f (e i) = Pi.single j (if s then -1 else 1) :=
    unitV _ ((h ..).trans (by simp [de]))
  choose p s hp using col
  have inj : Function.Injective p := by
    intro i j eq; by_contra! n; have z := h (e i) (e j); rw [de, hp, hp, eq] at z
    have same (a b : ℤ) : dot (Pi.single (p j) a) (Pi.single (p j) b) = a * b := by
      unfold dot; rw [sum_eq_single (p j)]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · simp
    rw [same] at z; cases a : s i <;> cases b : s j <;> simp [a, b, n] at z
  let P :=
    Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨inj, rfl⟩)
  refine ⟨(fun j => s (P.symm j), P.symm), ?_⟩; intro v
  have expand : v = ∑ i : I, v i • e i := by
    funext j; rw [Finset.sum_apply, sum_eq_single j]
    · simp [e]
    · intro i _ ne; simp [e, Pi.single_eq_of_ne ne.symm]
    · simp
  funext j
  conv_lhs => rw [expand, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, hp, smul_eq_mul]; rw [sum_eq_single (P.symm j)]
  · have eq : p (P.symm j) = j := P.apply_symm_apply j; rw [eq, Pi.single_eq_same]
    change _ = (if s (P.symm j) then -v (P.symm j) else v (P.symm j)); split_ifs <;> ring
  · intro i _ n
    have ne : j ≠ p i := fun e =>
      n (P.injective (e.symm.trans (P.apply_symm_apply _).symm))
    simp [Pi.single_eq_of_ne ne]
  · simp

private lemma indexClasses :
    (∀ i : Fin 4,
        ((univ : Finset (Fin 14)).filter fun j => dims j = types i).card =
          ![5, 6, 2, 1] i) ∧
      (∀ i : Fin 3,
        ((univ : Finset (Fin 14)).filter fun j =>
              384 / sizes j = (![1, 2, 8] : Fin 3 → ℕ) i).card =
          ![7, 4, 3] i) :=
  by decide +kernel

/-- **Ordered orthogonal frames of norm twenty-five.**
In $\mathbf Z^4$ with its ordinary dot product there are $3600$ ordered
pairs $(v,w)$ with $v\cdot v=w\cdot w=25$ and $v\cdot w=0$. These are
the integral isometric embeddings of the lattice with Gram matrix $25I_2$.
Only ambient isometries act; the two source basis vectors are fixed.
The pairs form $14$ orbits. The invariant factors of their spans inside
their saturations are $(1,1),(1,5),(1,25),(5,5)$, with $1920,1536,96,48$
embeddings and $5,6,2,1$ orbits, respectively. Seven orbits have one
stabilizing isometry, four have two and three have eight.

Every ambient integral isometry is a signed permutation: its basis
images are orthogonal integral vectors of norm one. Up to these
permutations the first vector is $(5,0,0,0)$, $(4,3,0,0)$ or $(4,2,2,1)$.
Use the Smith determinantal divisors: the first invariant is the gcd of
all entries and the product of the two is the gcd of the minors
$v_iw_j-v_jw_i$. This refines the degree-two theta coefficient; the
single-vector four-square coefficient does not count orthogonal frames.

Source: J. Hanke, [Quadratic Forms and Automorphic Forms](https://swc-math.github.io/aws/2009/09HankeNotes.pdf#page=34),
§§2.5–2.6, pp. 33–34. The interpretation by lattice embeddings is from
the notes. The coefficient and its orbit refinements are derived here. -/
public theorem integral_frames_of_norm_twenty_five_in_the_four_square_lattice :
    let I := Fin 4
    let V := I → ℤ
    let W := V × V
    let G := (I → Bool) × Equiv.Perm I
    let dot (x y : V) : ℤ := ∑ i, x i * y i
    let ok (w : W) := dot w.1 w.1 = 25 ∧ dot w.2 w.2 = 25 ∧ dot w.1 w.2 = 0
    let act (g : G) (v : V) (i : I) : ℤ := if g.1 i then -v (g.2 i) else v (g.2 i)
    let move (g : G) (w : W) : W := (act g w.1, act g w.2)
    let O (w : W) := (univ : Finset G).image fun g => move g w
    let A (w : W) := ((univ : Finset G).filter fun g => move g w = w).card
    let D (w : W) :=
      let a := univ.gcd fun i : I => (w.1 i).natAbs.gcd (w.2 i).natAbs
      let m :=
        (univ : Finset (I × I)).gcd fun ij =>
          (w.1 ij.1 * w.2 ij.2 - w.1 ij.2 * w.2 ij.1).natAbs
      (a, m / a)
    let T : Fin 4 → ℕ × ℕ := ![(1, 1), (1, 5), (1, 25), (5, 5)]
    (∀ g : G, ∀ x y : V, dot (act g x) (act g y) = dot x y) ∧
      (∀ f : V →ₗ[ℤ] V,
          (∀ x y, dot (f x) (f y) = dot x y) → ∃ g : G, ∀ x, f x = act g x) ∧
        Nat.card { w : W // ok w } = 3600 ∧
          (∀ i : Fin 4,
              Nat.card { w : W // ok w ∧ D w = T i } = ![1920, 1536, 96, 48] i) ∧
            ∃ r : Fin 14 → W,
              (∀ i, ok (r i)) ∧
                (∀ w, ok w → ∃! i : Fin 14, w ∈ O (r i)) ∧
                  (∀ i : Fin 4,
                      ((univ : Finset (Fin 14)).filter fun j => D (r j) = T i).card =
                        ![5, 6, 2, 1] i) ∧
                    (∀ i : Fin 3,
                      ((univ : Finset (Fin 14)).filter fun j =>
                            A (r j) = (![1, 2, 8] : Fin 3 → ℕ) i).card =
                        ![7, 4, 3] i) := by
  intro I V W G dot ok act move O A D T
  refine ⟨preserve, allIso, totals.1, totals.2, rep, ?_, ?_, ?_, ?_⟩
  · intro i; exact of_decide_eq_true ((by decide +kernel : ∀ i, correct i = true) i)
  · intro w h; obtain ⟨i, _, hi⟩ := mem_biUnion.mp ((frmem w).mpr h); refine ⟨i, hi, ?_⟩
    intro j hj; by_contra! ne; exact (Finset.disjoint_left.mp (disjoint ne)) hj hi
  · have own (i : Fin 14) : rep i ∈ mat i :=
      mem_image.mpr ⟨(fun _ => false, Equiv.refl _), mem_univ _, rfl⟩
    have eq (j : Fin 14) : D (rep j) = dims j := (burn j).2.2 _ (own j); simp_rw [eq]
    exact indexClasses.1
  · have eq (j : Fin 14) : A (rep j) = 384 / sizes j := by
      have h := (burn j).2.1
      change (stab (rep j)).card = _
      rw [← h,
        Nat.mul_div_cancel _
          (show 0 < sizes j from (by decide +kernel : ∀ j, 0 < sizes j) j)]
    simp_rw [eq]; exact indexClasses.2


end FourSquareFrames
