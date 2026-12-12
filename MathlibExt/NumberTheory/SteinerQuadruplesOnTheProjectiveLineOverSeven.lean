/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Two quadruple systems on the projective line over seven -/

namespace MetaMathlibExt
open Matrix
private abbrev k :=
  ZMod 7

private instance primeSeven : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

private abbrev pt :=
  Fin 8

private def xx (u : pt) : k :=
  if u = 7 then 1 else u.val

private def yy (u : pt) : k :=
  if u = 7 then 0 else 1

private def detp (u v : pt) :=
  xx u * yy v - xx v * yy u

private def orient (u v w : pt) :=
  detp u v * detp v w * detp w u

private abbrev quad :=
  k × k × k × k

private def detq (p : quad) : k :=
  p.1 * p.2.2.2 - p.2.1 * p.2.2.1

private def point (a b : k) : pt :=
  if b = 0 then 7 else ⟨(a * b⁻¹).val, by have h := (a * b⁻¹ : ZMod 7).val_lt; omega⟩

private def act (p : quad) (u : pt) :=
  point (p.1 * xx u + p.2.1 * yy u) (p.2.2.1 * xx u + p.2.2.2 * yy u)

private def rep (i : Fin 3) : Finset pt :=
  ![{7, 0, 1, 2}, {7, 0, 1, 3}, {7, 0, 2, 3}] i

private def rows : Finset quad :=
  Finset.univ.filter (fun t ↦ detq t = 1)

private def blocks (i : Fin 3) : Finset (Finset pt) :=
  rows.image (fun g ↦ (rep i).image (act g))

private def toSL (g : quad) (h : detq g = 1) : Matrix.SpecialLinearGroup (Fin 2) k :=
  ⟨!![g.1, g.2.1; g.2.2.1, g.2.2.2], by simpa [detq, det_fin_two] using h⟩

private def fromSL (g : Matrix.SpecialLinearGroup (Fin 2) k) : quad :=
  (g 0 0, g 0 1, g 1 0, g 1 1)

private lemma fromSL_det (g : Matrix.SpecialLinearGroup (Fin 2) k) : detq (fromSL g) = 1 := by
  exact (det_fin_two g.val).symm.trans g.property

private lemma sl_range (i : Fin 3) (S : Finset pt) :
    S ∈ blocks i ↔
      ∃ g : Matrix.SpecialLinearGroup (Fin 2) k, S = (rep i).image (act (fromSL g)) := by
  constructor
  · intro H; obtain ⟨g, G, E⟩ := Finset.mem_image.mp H;
    have h : detq g = 1 := (Finset.mem_filter.mp G).2
    exact ⟨toSL g h, E.symm⟩
  · rintro ⟨g, rfl⟩;
    exact
      Finset.mem_image.mpr
        ⟨fromSL g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fromSL_det g⟩, rfl⟩

private def timesThree (u : pt) :=
  if u = 7 then 7
  else (⟨(3 * (u.val : k)).val, by have h := (3 * (u.val : k)).val_lt; omega⟩ : pt)

-- The orbits and one determinant-one transporter to each block, in corresponding order.
private def lists (j : Fin 3) : List (Finset pt) :=
  ![[({0, 1, 2, 3} : Finset pt), ({0, 1, 2, 6} : Finset pt), ({0, 1, 2, 7} : Finset pt),
        ({0, 1, 3, 4} : Finset pt), ({0, 1, 3, 5} : Finset pt), ({0, 1, 4, 5} : Finset pt),
        ({0, 1, 4, 7} : Finset pt), ({0, 1, 5, 6} : Finset pt), ({0, 1, 6, 7} : Finset pt),
        ({0, 2, 3, 5} : Finset pt), ({0, 2, 3, 6} : Finset pt), ({0, 2, 4, 5} : Finset pt),
        ({0, 2, 4, 6} : Finset pt), ({0, 2, 4, 7} : Finset pt), ({0, 2, 5, 7} : Finset pt),
        ({0, 3, 4, 6} : Finset pt), ({0, 3, 4, 7} : Finset pt), ({0, 3, 5, 7} : Finset pt),
        ({0, 3, 6, 7} : Finset pt), ({0, 4, 5, 6} : Finset pt), ({0, 5, 6, 7} : Finset pt),
        ({ 1, 2, 3, 4 } : Finset pt), ({ 1, 2, 3, 7 } : Finset pt),
        ({ 1, 2, 4, 5 } : Finset pt), ({ 1, 2, 4, 6 } : Finset pt),
        ({ 1, 2, 5, 6 } : Finset pt), ({ 1, 2, 5, 7 } : Finset pt),
        ({ 1, 3, 4, 6 } : Finset pt), ({ 1, 3, 5, 6 } : Finset pt),
        ({ 1, 3, 5, 7 } : Finset pt), ({ 1, 3, 6, 7 } : Finset pt),
        ({ 1, 4, 5, 7 } : Finset pt), ({ 1, 4, 6, 7 } : Finset pt),
        ({ 2, 3, 4, 5 } : Finset pt), ({ 2, 3, 4, 7 } : Finset pt),
        ({ 2, 3, 5, 6 } : Finset pt), ({ 2, 3, 6, 7 } : Finset pt),
        ({ 2, 4, 6, 7 } : Finset pt), ({ 2, 5, 6, 7 } : Finset pt),
        ({ 3, 4, 5, 6 } : Finset pt), ({ 3, 4, 5, 7 } : Finset pt),
        ({ 4, 5, 6, 7 } : Finset pt)],
      [({0, 1, 2, 5} : Finset pt), ({0, 1, 3, 7} : Finset pt), ({0, 1, 4, 6} : Finset pt),
        ({0, 2, 3, 4} : Finset pt), ({0, 2, 6, 7} : Finset pt), ({0, 3, 5, 6} : Finset pt),
        ({0, 4, 5, 7} : Finset pt), ({ 1, 2, 3, 6 } : Finset pt),
        ({ 1, 2, 4, 7 } : Finset pt), ({ 1, 3, 4, 5 } : Finset pt),
        ({ 1, 5, 6, 7 } : Finset pt), ({ 2, 3, 5, 7 } : Finset pt),
        ({ 2, 4, 5, 6 } : Finset pt), ({ 3, 4, 6, 7 } : Finset pt)],
      [({0, 1, 2, 4} : Finset pt), ({0, 1, 3, 6} : Finset pt), ({0, 1, 5, 7} : Finset pt),
        ({0, 2, 3, 7} : Finset pt), ({0, 2, 5, 6} : Finset pt), ({0, 3, 4, 5} : Finset pt),
        ({0, 4, 6, 7} : Finset pt), ({ 1, 2, 3, 5 } : Finset pt),
        ({ 1, 2, 6, 7 } : Finset pt), ({ 1, 3, 4, 7 } : Finset pt),
        ({ 1, 4, 5, 6 } : Finset pt), ({ 2, 3, 4, 6 } : Finset pt),
        ({ 2, 4, 5, 7 } : Finset pt), ({ 3, 5, 6, 7 } : Finset pt)]]
    j

private def witnesses (j : Fin 3) : List quad :=
  ![[(6, 2, 2, 2), (5, 2, 2, 1), (6, 2, 6, 1), (6, 2, 5, 3), (5, 2, 1, 2), (6, 1, 5, 1),
        (6, 1, 6, 0), (5, 2, 5, 5), (6, 1, 0, 6), (6, 1, 3, 3), (6, 1, 2, 4), (6, 1, 4, 2),
        (5, 2, 6, 4), (5, 2, 3, 0), (6, 2, 3, 0), (6, 2, 1, 4), (5, 2, 0, 3), (5, 2, 4, 6),
        (6, 1, 1, 5), (6, 2, 4, 5), (6, 2, 0, 6), (6, 6, 3, 2), (6, 6, 0, 6), (5, 6, 6, 6),
        (6, 5, 3, 5), (6, 5, 1, 1), (6, 6, 4, 3), (6, 6, 6, 5), (6, 5, 6, 4), (6, 5, 4, 0),
        (5, 6, 5, 2), (5, 6, 1, 0), (5, 6, 3, 1), (5, 6, 4, 5), (6, 5, 0, 6), (5, 6, 2, 4),
        (5, 6, 0, 3), (6, 5, 5, 2), (6, 6, 1, 0), (6, 6, 2, 1), (6, 5, 2, 3), (6, 6, 5, 4)],
      [(6, 3, 6, 2), (6, 3, 2, 0), (6, 3, 1, 3), (6, 3, 5, 5), (6, 3, 3, 4), (6, 3, 4, 1),
        (6, 3, 0, 6), (6, 6, 3, 2), (6, 6, 0, 6), (6, 6, 6, 5), (6, 6, 1, 0), (6, 6, 4, 3),
        (6, 6, 5, 4), (6, 6, 2, 1)],
      [(6, 3, 5, 5), (6, 3, 1, 3), (6, 3, 6, 2), (6, 3, 2, 0), (6, 3, 3, 4), (6, 3, 4, 1),
        (6, 3, 0, 6), (6, 6, 4, 3), (6, 6, 1, 0), (6, 6, 0, 6), (6, 6, 6, 5), (6, 6, 3, 2),
        (6, 6, 5, 4), (6, 6, 2, 1)]]
    j

private lemma orbitRows (j : Fin 3) : blocks j = (lists j).toFinset := by
  have cert :
    ∀ (i : Fin 3) (a b c d : k),
      detq (a, b, c, d) = 1 → (rep i).image (act (a, b, c, d)) ∈ lists i :=
    by decide +kernel
  have lifts :
    ∀ i : Fin 3,
      (witnesses i).map (fun g ↦ (rep i).image (act g)) = lists i ∧
        (∀ g ∈ witnesses i, detq g = 1) :=
    by decide +kernel
  ext t; rw [List.mem_toFinset]; constructor
  · intro h; obtain ⟨⟨a, b, c, d⟩, H, rfl⟩ := Finset.mem_image.mp h;
    exact cert _ _ _ _ _ (Finset.mem_filter.mp H).2
  · intro h; rw [← (lifts j).1, List.mem_map] at h; obtain ⟨g, G, rfl⟩ := h;
    exact
      Finset.mem_image.mpr
        ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (lifts j).2 g G⟩, rfl⟩

private lemma designs :
    (∀ i, (blocks i).card = (![42, 14, 14] : Fin 3 → ℕ) i) ∧
      (∀ t : Finset pt, t.card = 4 → (Finset.univ.filter (fun i ↦ t ∈ blocks i)).card = 1) ∧
        (∀ t : Finset pt,
            t.card = 3 → ∀ i, ((blocks i).filter (t ⊆ ·)).card = (![3, 1, 1] : Fin 3 → ℕ) i) ∧
          (blocks 1).image (fun s ↦ s.image timesThree) = blocks 2 ∧
            (blocks 2).image (fun s ↦ s.image timesThree) = blocks 1 :=
  by simp only [orbitRows]; decide +kernel

private def mark (v : Bool) : pt :=
  if v then 3 else 1

private def sign (u v w : pt) : Bool :=
  decide (orient u v w ∈ ({ 1, 2, 4 } : Finset k))

private def tri (v : Bool) : Finset (pt × pt × pt) :=
  rows.image (fun g ↦ (act g 7, act g 0, act g (mark v)))

private lemma triRows (v : Bool) :
    tri v =
      Finset.univ.filter
        (fun z ↦
          z.1 ≠ z.2.1 ∧
            z.1 ≠ z.2.2 ∧ z.2.1 ≠ z.2.2 ∧ sign z.1 z.2.1 z.2.2 = sign 7 0 (mark v)) :=
  by revert v; decide +kernel

private lemma signs : sign 7 0 (mark false) ≠ sign 7 0 (mark true) := by decide

private lemma triple_orbit (v : Bool) (a b c : pt) :
    (∃ g : Matrix.SpecialLinearGroup (Fin 2) k,
        act (fromSL g) 7 = a ∧ act (fromSL g) 0 = b ∧ act (fromSL g) (mark v) = c) ↔
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ sign a b c = sign 7 0 (mark v) := by
  have eq : (a, b, c) ∈ tri v ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ sign a b c = sign 7 0 (mark v) := by
    rw [triRows, Finset.mem_filter]; simp
  rw [← eq]; constructor
  · rintro ⟨g, A, B, C⟩;
    exact
      Finset.mem_image.mpr
        ⟨fromSL g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fromSL_det _⟩,
          Prod.ext A (Prod.ext B C)⟩
  · intro h; obtain ⟨g, G, E⟩ := Finset.mem_image.mp h; use toSL g (Finset.mem_filter.mp G).2
    exact ⟨congrArg Prod.fst E, congrArg (fun z ↦ z.2.1) E, congrArg (fun z ↦ z.2.2) E⟩

open Classical in
/-- **Two Steiner quadruple systems on the projective line over seven.**
On the eight points of the projective line over the field of seven elements there are three
orbits of four-element subsets under determinant-one projectivities. The orbits of
$\{∞,0,1,2\}$, $\{∞,0,1,3\}$ and $\{∞,0,2,3\}$ have sizes 42, 14 and 14.
Every triple occurs in three blocks of the first orbit and one block in each of the last two.
Multiplication by 3 fixes infinity and interchanges the last two systems. For ordered triples
of distinct lines, the square class of the product of their three cyclic determinants
distinguishes the two orbits.

Source: K. Conrad, [*Simplicity of PSLₙ(F)*](https://kconrad.math.uconn.edu/blurbs/grouptheory/PSLnsimple.pdf),
§3, proof of Theorem 3.1 and Theorem 3.2, pp. 3–4. The finite-field classification and the
incidence counts are derived here. -/
public theorem the_two_steiner_quadruple_systems_on_the_projective_line_over_seven :
    let X (u : Fin 8) : ZMod 7 := if u = 7 then 1 else u.val
    let Y (u : Fin 8) : ZMod 7 := if u = 7 then 0 else 1
    let proj (a b : ZMod 7) : Fin 8 :=
      if b = 0 then 7 else ⟨(a * b⁻¹).val, by have h := (a * b⁻¹ : ZMod 7).val_lt; omega⟩
    let act (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) (u : Fin 8) :=
      proj (g 0 0 * X u + g 0 1 * Y u) (g 1 0 * X u + g 1 1 * Y u)
    let reps : Fin 3 → Finset (Fin 8) := ![{7, 0, 1, 2}, {7, 0, 1, 3}, {7, 0, 2, 3}]
    let O (i : Fin 3) := {s : Finset (Fin 8) | ∃ g, s = (reps i).image (act g)}
    let det (u v : Fin 8) := X u * Y v - X v * Y u
    let pos (u v w : Fin 8) := det u v * det v w * det w u ∈ ({ 1, 2, 4 } : Finset (ZMod 7))
    let times (u : Fin 8) : Fin 8 :=
      if u = 7 then 7
      else ⟨(3 * (u.val : ZMod 7)).val, by have h := (3 * (u.val : ZMod 7)).val_lt; omega⟩
    (∀ i, (O i).ncard = (![42, 14, 14] : Fin 3 → ℕ) i) ∧
      (∀ s : Finset (Fin 8), s.card = 4 → ∃! i, s ∈ O i) ∧
        (∀ t : Finset (Fin 8),
            t.card = 3 → ∀ i, {s ∈ O i | t ⊆ s}.ncard = (![3, 1, 1] : Fin 3 → ℕ) i) ∧
          (fun s : Finset (Fin 8) ↦ s.image times) '' O 1 = O 2 ∧
            (fun s : Finset (Fin 8) ↦ s.image times) '' O 2 = O 1 ∧
              (∀ (v : Bool) (a b c : Fin 8),
                  (∃ g, act g 7 = a ∧ act g 0 = b ∧ act g (if v then 3 else 1) = c) ↔
                    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (pos a b c ↔ pos 7 0 (if v then 3 else 1))) ∧
                (∀ x : ZMod 7, x ≠ 0 → (x ∈ ({ 1, 2, 4 } : Finset (ZMod 7)) ↔ IsSquare x)) ∧
                  (∀ (u v w : Fin 8) (l m n : (ZMod 7)ˣ),
                    let d (i j : Fin 8) (p q : (ZMod 7)ˣ) :=
                      (p : ZMod 7) * X i * (q * Y j) - (q : ZMod 7) * X j * (p * Y i)
                    d u v l m * d v w m n * d w u n l =
                      (l * m * n : (ZMod 7)ˣ).val ^ 2 * (det u v * det v w * det w u)) := by
  intro _ _ _ _ _ O _ _ times
  have orbit (i) : O i = (blocks i : Set (Finset pt)) := by ext t; exact (sl_range i t).symm
  have tm : times = timesThree := rfl
  obtain ⟨sz, unique, inc, swap1, swap2⟩ := designs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [orbit, Set.ncard_coe_finset, sz]
  · intro s h; obtain ⟨j, E⟩ := Finset.card_eq_one.mp (unique s h)
    have W (i) : s ∈ O i ↔ i = j := by
      rw [orbit];
      simpa using
        (show i ∈ Finset.univ.filter (fun k ↦ s ∈ blocks k) ↔ i = j by
          rw [E];
          exact Finset.mem_singleton)
    exact ⟨j, (W j).mpr rfl, fun i H ↦ (W i).mp H⟩
  · intro t h i; rw [orbit];
    rw [show {s ∈ (blocks i : Set (Finset pt)) | t ⊆ s} = ↑((blocks i).filter (t ⊆ ·)) by
        ext s; simp,
      Set.ncard_coe_finset];
    exact inc t h i
  · rw [orbit, orbit, tm, ← Finset.coe_image, swap1]
  · rw [orbit, orbit, tm, ← Finset.coe_image, swap2]
  · intro v a b c;
    change
      (∃ g : Matrix.SpecialLinearGroup (Fin 2) k,
          act (fromSL g) 7 = a ∧ act (fromSL g) 0 = b ∧ act (fromSL g) (mark v) = c) ↔
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (_ ↔ _);
    convert triple_orbit v a b c using 6; simp only [sign, decide_eq_decide]; rfl
  · intro x X; change _ ↔ ∃ a : ZMod 7, x = a * a; revert x; decide +kernel
  · intro u v w l m n; dsimp; ring

end MetaMathlibExt
