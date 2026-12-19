/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-!
# Neighbors of two index-four ternary lattices
-/

namespace TernaryNeighbors
open Finset
private abbrev V (K : Type*) :=
  K × K × K

private def dot {K : Type*} [CommRing K] (v w : V K) : K :=
  v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2

private def vsub {K : Type*} [CommRing K] (c : K) (x y : V K) : V K :=
  (x.1 - c * y.1, x.2.1 - c * y.2.1, x.2.2 - c * y.2.2)

private def reflect {K : Type*} [Field K] (w v : V K) : V K :=
  vsub (2 * dot w v / dot w w) v w

private lemma isometry {K : Type*} [Field K] (w u v : V K) (hw : dot w w ≠ 0) :
    dot (reflect w u) (reflect w v) = dot u v := by
  have expand (a b : K) :
    dot (vsub a u w) (vsub b v w) =
      dot u v - a * dot w v - b * dot w u + a * b * dot w w :=
    by dsimp [dot, vsub]; ring
  unfold reflect; rw [expand]; field_simp [hw]; ring

private abbrev N :=
  V (ZMod 4)

private def normal (b : Bool) : N :=
  if b then (2, 2, 1) else (0, 0, 1)

private def z4 (z : V ℤ) : N :=
  (z.1, z.2.1, z.2.2)

private def member (b : Bool) (v : V ℤ) : Prop :=
  dot (normal b) (z4 v) = 0

private def embed (b : Bool) (x y t : ℤ) : V ℤ :=
  (x, y, (if b then 2 * x + 2 * y else 0) + 4 * t)

private lemma lat (b : Bool) (v : V ℤ) : member b v ↔ ∃ t : ℤ, v = embed b v.1 v.2.1 t := by
  obtain ⟨x, y, z⟩ := v; cases b
  · change
      ((0 : ZMod 4) * x + 0 * y + 1 * z = 0) ↔ ∃ t : ℤ, (x, y, z) = (x, y, 0 + 4 * t)
    simp only [zero_mul, zero_add, one_mul, Prod.mk.injEq, true_and]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  · change
      ((2 : ZMod 4) * x + 2 * y + 1 * z = 0) ↔
        ∃ t : ℤ, (x, y, z) = (x, y, 2 * x + 2 * y + 4 * t)
    simp only [one_mul, Prod.mk.injEq, true_and]
    have h :
      (2 * (x : ZMod 4) + 2 * (y : ZMod 4) + (z : ZMod 4)) = 0 ↔
        (4 : ℤ) ∣ 2 * x + 2 * y + z :=
      by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * x + 2 * y + z) 4)
    constructor
    · intro e; obtain ⟨a, ha⟩ := h.mp e; exact ⟨a - x - y, by linarith⟩
    · rintro ⟨a, ha⟩; apply h.mpr; exact ⟨a + x + y, by linarith⟩

private def vals (t : N) : V ℤ :=
  (t.1.val, t.2.1.val, t.2.2.val)

private def residue (t : N) : ℤ :=
  (dot (vals t) (vals t)) % 8

private def perm {K : Type*} (u : Fin 6) (v : V K) : V K :=
  let (x, y, z) := v
  ![(x, y, z), (y, x, z), (z, y, x), (x, z, y), (y, z, x), (z, x, y)] u

private def changeSign {K : Type*} [CommRing K] (s : Fin 8) (u : Fin 6) (v : V K) : V K :=
  let (a, b, c) := perm u v
  ((if s.val.testBit 0 then -a else a), (if s.val.testBit 1 then -b else b),
    (if s.val.testBit 2 then -c else c))

private def same (a b : N) : Bool :=
  decide (∃ i : Fin 8, ∃ j : Fin 6, changeSign i j a = b)

private lemma classTest :
    ∀ a : N,
      residue a = 1 ↔ (same a (normal false) = true ∨ same a (normal true) = true) :=
  by decide +kernel

private lemma separate :
    same (normal true) (normal false) = false ∧
      same (normal false) (normal true) = false :=
  by decide +kernel

private lemma actual (s : Fin 8) (u : Fin 6) (a : N) (v : V ℤ) :
    dot (changeSign s u a) (z4 (changeSign s u v)) = dot a (z4 v) ∧
      dot (changeSign s u v) (changeSign s u v) = dot v v := by
  obtain ⟨x, y, z⟩ := v
  fin_cases u <;> dsimp [changeSign, perm, z4, dot] <;> split_ifs <;> push_cast <;>
      constructor <;>
    ring

private lemma normLift (v : V ℤ) : dot v v ≡ dot (vals (z4 v)) (vals (z4 v)) [ZMOD 8] := by
  have sq (x : ℤ) : x ^ 2 ≡ ((x : ZMod 4).val : ℤ) ^ 2 [ZMOD 8] := by
    rw [ZMod.val_intCast]; push_cast; have h := Int.emod_add_mul_ediv x 4
    apply Int.modEq_iff_dvd.mpr; refine ⟨-(x / 4) * (x % 4 + 2 * (x / 4)), ?_⟩
    linear_combination -(x + x % 4 + 4 * (x / 4)) * h.symm
  obtain ⟨x, y, z⟩ := v
  simpa [dot, z4, vals, pow_two] using ((sq x).add (sq y)).add (sq z)

private def lifts (p : Bool) : Finset (V ℤ) :=
  if p then {(0, -2, 1), (0, -2, -1), (-2, 0, 1), (-2, 0, -1), (-2, 1, 0), (-2, -1, 0)}
  else {(-1, -1, -1), (-1, -1, 1), (-1, 1, -1), (-1, 1, 1)}

private def num (b : Bool) : ℕ :=
  if b then 5 else 3

private def transported (p : Bool) (a : N) (w : V ℤ) : N :=
  vsub (2 * (num p : ZMod 4) * dot a (z4 w)) a (z4 w)

private def ecount (p b c : Bool) : ℕ :=
  ((lifts p).filter fun w => same (transported p (normal b) w) (normal c)).card

private def project (m : ℕ) [Fact m.Prime] (v : V ℤ) : V (ZMod m) :=
  let a : ZMod m := v.1
  let b : ZMod m := v.2.1
  let c : ZMod m := v.2.2
  let t := if a ≠ 0 then a else if b ≠ 0 then b else c
  (a / t, b / t, c / t)

private def lines (m : ℕ) [NeZero m] : Finset (V (ZMod m)) :=
  univ.filter fun v =>
    dot v v = 0 ∧ (v.1 = 1 ∨ v.1 = 0 ∧ (v.2.1 = 1 ∨ v.2.1 = 0 ∧ v.2.2 = 1))

private lemma reps :
    ∀ p : Bool,
      (lifts p).card = num p + 1 ∧
        (∀ w ∈ lifts p, dot w w = num p) ∧
          (let instPrimeFlag : Fact (num p).Prime := ⟨by cases p <;> decide⟩;
            (lifts p).image (project (num p)) = lines (num p) ∧
              (lines (num p)).card = num p + 1) ∧
            ∀ b c : Bool,
              ecount p b c =
                (if p then (if b = c then 6 else 0) else (if b = c then 0 else 4)) :=
  by intro p; cases p <;> decide +kernel

private lemma transfer (p : Bool) (w v : V ℤ) (a : N) :
    dot a (vsub (2 * (num p : ZMod 4) * dot (z4 w) (z4 v)) (z4 v) (z4 w)) =
      dot (transported p a w) (z4 v) :=
  by unfold transported dot vsub; ring

private def unitVectors : Finset (V ℤ) :=
  let s := Icc (-1 : ℤ) 1
  (s ×ˢ s ×ˢ s).filter fun v => dot v v = 1

private lemma oneMem (v : V ℤ) : v ∈ unitVectors ↔ dot v v = 1 := by
  obtain ⟨x, y, z⟩ := v
  simp only [unitVectors, mem_filter, mem_product, mem_Icc, and_iff_right_iff_imp]
  intro h; dsimp [dot] at h
  have ub (t : ℤ) (e : t * t ≤ 1) : -1 ≤ t ∧ t ≤ 1 := by constructor <;> nlinarith
  exact
    ⟨ub x (by nlinarith [sq_nonneg y, sq_nonneg z]),
      ub y (by nlinarith [sq_nonneg x, sq_nonneg z]),
      ub z (by nlinarith [sq_nonneg x, sq_nonneg y])⟩

private lemma units (b : Bool) :
    Nat.card { v : V ℤ // member b v ∧ dot v v = 1 } = if b then 0 else 4 := by
  let S := unitVectors.filter fun v => dot (normal b) (z4 v) = 0
  have e : { v : V ℤ // member b v ∧ dot v v = 1 } ≃ ↥S :=
    Equiv.subtypeEquivRight
      (fun v => by
        rw [show v ∈ S ↔ v ∈ unitVectors ∧ dot (normal b) (z4 v) = 0 from mem_filter]
        rw [oneMem]; exact and_comm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  cases b <;> decide +kernel

private lemma onlyGenera {G : Type*} (name : N → G) (genus spin : G → G → Prop)
    (hom : ∀ a b, same a b = true → name a = name b)
    (norm1 : ∀ b, Nat.card { v : V ℤ // member b v ∧ dot v v = 1 } = if b then 0 else 4)
    (separate :
      name (normal false) = name (normal true) →
        Nat.card { v : V ℤ // member false v ∧ dot v v = 1 } =
          Nat.card { v : V ℤ // member true v ∧ dot v v = 1 })
    (red : ∀ x, genus (name (normal false)) x → ∃ a : N, residue a = 1 ∧ name a = x)
    (refl : ∀ x, genus x x) (sp : ∀ x, spin x x)
    (edge : ∀ b c, 0 < ecount false b c → genus (name (normal b)) (name (normal c)))
    (reach :
      ∀ b x,
        spin (name (normal b)) x →
          Relation.ReflTransGen
            (fun u v =>
              ∃ a : N, ∃ w ∈ lifts true, u = name a ∧ name (transported true a w) = v)
            (name (normal b)) x)
    (compat :
      ∀ a b w,
        w ∈ lifts true →
          name a = name (normal b) →
            ∃ w' ∈ lifts true,
              name (transported true a w) = name (transported true (normal b) w')) :
    name (normal false) ≠ name (normal true) ∧
      (∀ x,
          genus (name (normal false)) x ↔
            x = name (normal false) ∨ x = name (normal true)) ∧
        ∀ b x, spin (name (normal b)) x ↔ x = name (normal b) := by
  have tab (p b c : Bool) :
    ecount p b c = (if p then (if b = c then 6 else 0) else (if b = c then 0 else 4)) :=
    (reps p).2.2.2 b c
  have loops (b : Bool) (w : V ℤ) (h : w ∈ lifts true) :
    name (transported true (normal b) w) = name (normal b) := by
    have c :
      ((lifts true).filter fun v =>
            same (transported true (normal b) v) (normal b)).card =
        (lifts true).card :=
      by change ecount true b b = _; rw [tab, (reps true).1]; simp [num]
    have e := Finset.eq_of_subset_of_card_le (filter_subset ..) c.ge; apply hom
    have hv :
      w ∈
        (lifts true).filter (fun v => same (transported true (normal b) v) (normal b)) :=
      e.symm ▸ h
    exact (mem_filter.mp hv).2
  refine ⟨fun h => by have z := separate h; rw [norm1, norm1] at z; contradiction, ?_, ?_⟩
  · intro x; constructor
    · intro h; obtain ⟨a, rv, rfl⟩ := red x h
      exact ((classTest _).mp rv).imp (hom _ _) (hom _ _)
    · rintro (rfl | rfl)
      · exact refl _
      · exact edge _ _ (by rw [tab]; decide)
  · intro b x; constructor
    · intro h; have r := reach b x h; clear h
      induction r with
      | refl => rfl
      | tail _ e ih =>
        obtain ⟨a, w, hw, h1, h2⟩ := e
        obtain ⟨w', hw', z⟩ := compat a b w hw (h1.symm.trans ih)
        exact h2.symm.trans (z.trans (loops b w' hw'))
    · rintro rfl; exact sp _

/-- **The three- and five-neighbors of a two-class ternary genus.**
Use the dot product on $\mathbf Z^3$ and the lattices $L_0=\{(x,y,z):z\equiv0\pmod4\}$
and $L_1=\{(x,y,z):z\equiv2x+2y\pmod4\}$. In their own integral coordinates
the forms are $x^2+y^2+16t^2$ and $x^2+y^2+(2x+2y+4t)^2$, respectively.
The genus of $L_0$ has precisely these two classes. At three each has four
neighbors in the other class and none in its own; at five each has six in
its own and none in the other. Each proper spinor genus has one proper class.

Use the discriminant-group correspondence for integral extensions. The cyclic
group of order sixteen has a unique subgroup of order four, so an isometry
transports the distinguished unimodular extension. Use the classification
of positive integral unimodular ternary lattices as the dot-product lattice.
Thus each genus member is the kernel modulo four of a primitive normal in
that lattice. Its local isometry at two preserves the squared norm of the
normal modulo eight: changing a lift by four or multiplying the normal by
an odd unit does not change this residue. The residue must therefore be one.
Signed coordinate permutations identify equivalent kernels. The two surviving
classes are distinguished by their four and zero vectors of norm one.

Use the correspondence of good-prime neighbors with isotropic lines, its
compatibility with isometry and the reachability of every proper spinor
class by repeated neighbors at a fixed good prime. At $p=3,5$ the lines are
spanned by signed permutations of $w=(1,1,1)$ and $w=(2,1,0)$, respectively.
Reflection $v\mapsto v-2(v\cdot w)w/p$ carries the unimodular extension to
its neighbor and transports the normal by the same formula modulo four.
The three-neighbors show that the second lattice is in the genus. The
five-neighbors cannot leave either class. In odd rank $-I$ allows a change
of determinant sign, so ordinary and proper integral classes coincide.

Source: J. Hanke, [Quadratic Forms and Automorphic Forms](https://swc-math.github.io/aws/2009/09HankeNotes.pdf#page=23),
§§1.9–1.10, Theorems 1.10.2–4, pp. 20–23. The neighbor and reachability
criteria are from the notes. The two forms and multiplicities are derived here. -/
public theorem three_and_five_neighbors_in_the_genus_of_one_one_sixteen :
    let N := (ZMod 4) × (ZMod 4) × (ZMod 4)
    let V := ℤ × ℤ × ℤ
    let n (b : Bool) : N := if b then (2, 2, 1) else (0, 0, 1)
    let dot {K : Type} [CommRing K] (v w : K × K × K) : K :=
      v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2
    let cast (v : V) : N := (v.1, v.2.1, v.2.2)
    let d (a : N) : ℤ :=
      let v : V := (a.1.val, a.2.1.val, a.2.2.val)
      dot v v % 8
    let ch (a : N) (s : Fin 8) (i : Fin 6) : N :=
      let (x, y, z) := a
      let (u, v, w) :=
        ![(x, y, z), (y, x, z), (z, y, x), (x, z, y), (y, z, x), (z, x, y)] i
      ((if s.val.testBit 0 then -u else u), (if s.val.testBit 1 then -v else v),
        (if s.val.testBit 2 then -w else w))
    let eqv (a b : N) := ∃ s : Fin 8, ∃ i : Fin 6, ch a s i = b
    let W (p : Bool) : Finset V :=
      if p then
        {(0, -2, 1), (0, -2, -1), (-2, 0, 1), (-2, 0, -1), (-2, 1, 0), (-2, -1, 0)}
      else {(-1, -1, -1), (-1, -1, 1), (-1, 1, -1), (-1, 1, 1)}
    let tr (p : Bool) (a : N) (w : V) : N :=
      let v := cast w
      let c : ZMod 4 := 2 * ((if p then 5 else 3 : ℕ) : ZMod 4) * dot a v
      (a.1 - c * v.1, a.2.1 - c * v.2.1, a.2.2 - c * v.2.2)
    let m (p b c : Bool) := ((W p).filter fun w => eqv (tr p (n b) w) (n c)).card
    let r (b : Bool) := Nat.card { v : V // dot (n b) (cast v) = 0 ∧ dot v v = 1 }
    (∀ b : Bool,
        ∀ x y z : ℤ,
          dot (n b) (cast (x, y, z)) = 0 ↔
            ∃ t : ℤ, z = (if b then 2 * x + 2 * y else 0) + 4 * t) ∧
      (∀ v : V, dot v v ≡ d (cast v) [ZMOD 8]) ∧
        (∀ a : N, d a = 1 ↔ eqv a (n false) ∨ eqv a (n true)) ∧
          (∀ b : Bool, r b = if b then 0 else 4) ∧
            (∀ p : Bool,
                (∀ w ∈ W p, dot w w = (if p then 5 else 3)) ∧
                  ∀ b c : Bool,
                    m p b c =
                      (if p then (if b = c then 6 else 0)
                      else (if b = c then 0 else 4))) ∧
              (∀ (G : Type) (name : N → G) (genus spin : G → G → Prop),
                (∀ a b, eqv a b → name a = name b) →
                  (name (n false) = name (n true) → r false = r true) →
                    (∀ x, genus (name (n false)) x → ∃ a : N, d a = 1 ∧ name a = x) →
                      (∀ x, genus x x) →
                        (∀ x, spin x x) →
                          (∀ b c, 0 < m false b c → genus (name (n b)) (name (n c))) →
                            (∀ b x,
                                spin (name (n b)) x →
                                  Relation.ReflTransGen
                                    (fun u v =>
                                      ∃ a : N,
                                        ∃ w ∈ W true, u = name a ∧ name (tr true a w) = v)
                                    (name (n b)) x) →
                              (∀ a b w,
                                  w ∈ W true →
                                    name a = name (n b) →
                                      ∃ w' ∈ W true,
                                        name (tr true a w) = name (tr true (n b) w')) →
                                name (n false) ≠ name (n true) ∧
                                  (∀ x,
                                      genus (name (n false)) x ↔
                                        x = name (n false) ∨ x = name (n true)) ∧
                                    ∀ b x, spin (name (n b)) x ↔ x = name (n b)) := by
  intro N V n dot cast d ch eqv W tr m r
  have eq (a b : N) : eqv a b ↔ same a b = true := decide_eq_true_iff.symm
  have mul (p b c : Bool) : m p b c = ecount p b c := by
    apply congrArg Finset.card
    apply filter_congr; intro w _; exact eq (tr p (n b) w) (n c)
  refine ⟨?_, ?_, ?_, units, ?_, ?_⟩
  · intro b x y z; exact (lat b (x, y, z)).trans (exists_congr (fun t => by simp [embed]))
  · intro v; exact (normLift v).trans (Int.mod_modEq _ _).symm
  · intro a; rw [eq, eq]; exact classTest _
  · intro p; refine ⟨by cases p <;> exact (reps _).2.1, ?_⟩; intro b c; rw [mul]
    exact (reps p).2.2.2 b c
  · intro G name genus spin hom sep red refl sp edge reach compat
    exact
      onlyGenera name genus spin (fun a b h => hom a b ((eq a b).mpr h)) units sep red
        refl sp (fun b c h => edge b c (by rwa [mul])) reach compat


end TernaryNeighbors
