/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SquareLevelSignedSymbols
open Submodule

/-- Integral numerator and denominator columns for determinant-one lifts of the projective pairs. -/
@[expose] public def liftRow : Fin 56 → ℤ × ℤ × ℤ × ℤ :=
  ![(1, 0, 0, 1), (0, -1, 1, 0), (0, -1, 1, 1), (0, -1, 1, 2), (0, -1, 1, 3), (0, -1, 1, 4),
    (0, -1, 1, 5), (0, -1, 1, 6), (0, -1, 1, 7), (0, -1, 1, 8), (0, -1, 1, 9), (0, -1, 1, 10),
    (0, -1, 1, 11), (0, -1, 1, 12), (0, -1, 1, 13), (0, -1, 1, 14), (0, -1, 1, 15), (0, -1, 1,
    16), (0, -1, 1, 17), (0, -1, 1, 18), (0, -1, 1, 19), (0, -1, 1, 20), (0, -1, 1, 21), (0, -1,
    1, 22), (0, -1, 1, 23), (0, -1, 1, 24), (0, -1, 1, 25), (0, -1, 1, 26), (0, -1, 1, 27), (0,
    -1, 1, 28), (0, -1, 1, 29), (0, -1, 1, 30), (0, -1, 1, 31), (0, -1, 1, 32), (0, -1, 1, 33),
    (0, -1, 1, 34), (0, -1, 1, 35), (0, -1, 1, 36), (0, -1, 1, 37), (0, -1, 1, 38), (0, -1, 1,
    39), (0, -1, 1, 40), (0, -1, 1, 41), (0, -1, 1, 42), (0, -1, 1, 43), (0, -1, 1, 44), (0, -1,
    1, 45), (0, -1, 1, 46), (0, -1, 1, 47), (0, -1, 1, 48), (1, 0, 7, 1), (4, 1, 7, 2), (5, 2,
    7, 3), (2, 1, 7, 4), (3, 2, 7, 5), (6, 5, 7, 6)]
/-- Bottom row of a lift, reduced modulo the level. -/
public def row (i : Fin 56) : ZMod 49 × ZMod 49 :=
  ((liftRow i).2.2.1,(liftRow i).2.2.2)
private def raw (c d : ZMod 49) := if d.val%7≠0 then (c*d⁻¹).val else 49+(d*c⁻¹).val/7
private def lookup : Fin 56 → Fin 56 :=
  ![0, 2, 26, 34, 38, 11, 42, 50, 44, 12, 6, 10, 46, 35, 53, 37, 47, 27, 31, 32, 28, 54, 30,
    33, 48, 3, 18, 21, 51, 23, 19, 20, 24, 4, 14, 52, 16, 5, 41, 45, 39, 7, 55, 9, 40, 13, 17,
    25, 49, 1, 8, 15, 22, 29, 36, 43]
/-- Index of a primitive row under the usual projective unit scaling. -/
public def slot (c d : ZMod 49) : Fin 56 := lookup ⟨raw c d % 56,Nat.mod_lt _ (by decide)⟩
private def normFactor (c d : ZMod 49) : ZMod 49 :=
  let v := liftRow (slot c d); ((v.1:ZMod 49)*d-(v.2.1:ZMod 49)*c)⁻¹
private lemma coverRows : ∀ c d : ZMod 49, Nat.gcd (Nat.gcd c.val d.val) 49=1 →
    let (a,b) := row (slot c d); ∃ u : ZMod 49,Nat.Coprime u.val 49 ∧ (u*c,u*d)=(a,b) := by
  intro c d h; exact ⟨normFactor c d,(by decide +kernel : ∀ c d : ZMod 49,
    Nat.gcd (Nat.gcd c.val d.val) 49=1 → let u := normFactor c d
      Nat.Coprime u.val 49 ∧ (u*c,u*d)=row (slot c d)) c d h⟩
private lemma uniqueRow : ∀ i (u : ZMod 49),Nat.Coprime u.val 49 →
    slot (u*(row i).1) (u*(row i).2)=i := by decide +kernel
private lemma lifts : ∀ i,let (a,b,c,d) := liftRow i; a*d-b*c=1 ∧ slot c d=i := by decide +kernel
private def shifts : Fin 56 → Fin 3 → Fin 56 :=
  ![![1, 1, 0], ![0, 49, 1], ![49, 25, 49], ![25, 17, 48], ![17, 13, 47], ![13, 40, 46], ![40,
    9, 45], ![9, 55, 44], ![55, 7, 43], ![7, 39, 42], ![39, 45, 41], ![45, 41, 40], ![41, 5,
    39], ![5, 16, 38], ![16, 52, 37], ![52, 14, 36], ![14, 4, 35], ![4, 24, 34], ![24, 20, 33],
    ![20, 19, 32], ![19, 23, 31], ![23, 51, 30], ![51, 21, 29], ![21, 18, 28], ![18, 3, 27],
    ![3, 48, 26], ![48, 33, 25], ![33, 30, 24], ![30, 54, 23], ![54, 28, 22], ![28, 32, 21],
    ![32, 31, 20], ![31, 27, 19], ![27, 47, 18], ![47, 37, 17], ![37, 53, 16], ![53, 35, 15],
    ![35, 46, 14], ![46, 10, 13], ![10, 6, 12], ![6, 12, 11], ![12, 44, 10], ![44, 50, 9], ![50,
    42, 8], ![42, 11, 7], ![11, 38, 6], ![38, 34, 5], ![34, 26, 4], ![26, 2, 3], ![2, 0, 2],
    ![43, 43, 55], ![22, 22, 54], ![15, 15, 53], ![36, 36, 52], ![29, 29, 51], ![8, 8, 50]]
private lemma moves : ∀ i,let (c,d) := row i
    slot (-d) c=shifts i 0 ∧ slot (-c-d) c=shifts i 1 ∧ slot (-c) d=shifts i 2 := by
  decide +kernel
private abbrev Word (n : ℕ) := List (ℤ × Fin n)
private def evaluate {n : ℕ} {M : Type*} [AddCommGroup M] (v : Fin n → M) (w : Word n) : M :=
  (w.map fun t => t.1 • v t.2).sum
private lemma evalMap {n : ℕ} {M G : Type*} [AddCommGroup M] [AddCommGroup G]
    (f : M →+ G) (v : Fin n → M) (w : Word n) : f (evaluate v w)=evaluate (f ∘ v) w := by
  simp [evaluate,map_list_sum,List.map_map,Function.comp_def]
private def relWord (k : Fin 112) : Word 56 :=
  let i : Fin 56 := ⟨k.val / 2,by omega⟩
  if k.val % 2=0 then [(1,i),(1,shifts i 0)] else if k.val % 2=1 then
    [(1,i),(1,shifts i 1),(1,shifts (shifts i 1) 1)] else [(1,i),(-1,shifts i 2)]
private def δ {n : ℕ} (i : Fin n) : Fin n → ℚ := Pi.single i 1
/-- Manin two- and three-term relations on the projective pairs. -/
public def relation (k : Fin 112) : Fin 56 → ℚ := evaluate δ (relWord k)
/-- Rational relative Manin symbols, before imposing the cusp boundary. -/
public abbrev Symbols := (Fin 56 → ℚ) ⧸ span ℚ (Set.range relation)
/-- The class of an oriented projective row. -/
public def edge (i : Fin 56) : Symbols := Submodule.Quotient.mk (δ i)
/-- Image of the integral generators in the rational relative presentation. -/
public def lattice : Submodule ℤ Symbols := span ℤ (Set.range edge)
private def co : Fin 56 → Fin 9 → ℤ :=
  ![![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0, 0], ![-1, -1, 0, 0, 0, 0, 0, 0,
    0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0,
    0], ![-1, -1, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0,
    0, 0], ![0, -1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0,
    0, -1], ![0, 0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0,
    -1, 0], ![0, 0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0, 0]]
private def frame : Fin 9 → Word 56 :=
  ![[(1, 10)], [(1, 26)], [(1, 0)], [(1, 8)], [(1, 15)], [(1, 22)], [(1, 29)], [(1, 36)], [(1,
    43)]]
private def cert : Fin 56 → Word 112 :=
  ![[], [(1, 0)], [(1, 0), (-1, 1), (1, 4)], [(1, 0), (-1, 1), (1, 4), (-1, 5), (1, 6), (1,
    52)], [(3, 0), (-3, 1), (3, 4), (-3, 5), (3, 6), (-3, 7), (3, 8), (3, 36), (-3, 37), (3,
    38), (-1, 39), (3, 42), (-3, 43), (3, 44), (3, 52)], [(3, 0), (-3, 1), (3, 4), (-3, 5), (3,
    6), (-3, 7), (3, 8), (-3, 9), (3, 10), (3, 28), (-3, 29), (3, 30), (3, 36), (-3, 37), (3,
    38), (-1, 39), (3, 42), (-3, 43), (3, 44), (3, 52)], [(1, 13), (-1, 14), (1, 15), (-1, 16),
    (-1, 20)], [(1, 15), (-1, 16)], [], [(1, 14), (-1, 15), (1, 16)], [], [(-3, 21), (3, 22),
    (-3, 53), (3, 54), (-3, 55), (3, 56), (-3, 57), (3, 58), (3, 62), (-1, 63), (3, 68), (-3,
    69), (3, 70), (-3, 71), (3, 72), (3, 76)], [(-3, 0), (3, 1), (-3, 4), (3, 5), (-3, 6), (3,
    7), (-3, 8), (3, 9), (-3, 10), (3, 11), (-3, 12), (3, 13), (-3, 14), (3, 15), (-3, 16), (-3,
    20), (-3, 28), (3, 29), (-3, 30), (-3, 36), (3, 37), (-3, 38), (1, 39), (-3, 42), (3, 43),
    (-3, 44), (-3, 52)], [(-3, 0), (3, 1), (-3, 4), (3, 5), (-3, 6), (3, 7), (-3, 8), (3, 9),
    (-3, 28), (3, 29), (-3, 30), (-3, 36), (3, 37), (-3, 38), (1, 39), (-3, 42), (3, 43), (-3,
    44), (-3, 52)], [(1, 29), (-1, 30)], [], [(1, 28), (-1, 29), (1, 30)], [(-3, 0), (3, 1),
    (-3, 4), (3, 5), (-3, 6), (3, 7), (-3, 36), (3, 37), (-3, 38), (1, 39), (-3, 42), (3, 43),
    (-3, 44), (-3, 52)], [(3, 37), (-3, 38), (1, 39), (-3, 42), (3, 43), (-3, 44)], [(1, 39)],
    [(3, 38), (-1, 39)], [(1, 43), (-1, 44)], [], [(1, 42), (-1, 43), (1, 44)], [(3, 36), (-3,
    37), (3, 38), (-1, 39), (3, 42), (-3, 43), (3, 44)], [(-1, 0), (1, 1), (-1, 4), (1, 5), (-1,
    52)], [], [(3, 55), (-3, 56), (3, 57), (-3, 58), (-3, 62), (1, 63)], [(1, 57), (-1, 58)],
    [], [(1, 56), (-1, 57), (1, 58)], [(1, 63)], [(3, 62), (-1, 63)], [(3, 54), (-3, 55), (3,
    56), (-3, 57), (3, 58), (3, 62), (-1, 63)], [(-3, 53), (3, 54), (-3, 55), (3, 56), (-3, 57),
    (3, 58), (3, 62), (-1, 63), (3, 68)], [(1, 71), (-1, 72)], [], [(1, 70), (-1, 71), (1, 72)],
    [(-3, 53), (3, 54), (-3, 55), (3, 56), (-3, 57), (3, 58), (3, 62), (-1, 63), (3, 68), (-3,
    69), (3, 70), (-3, 71), (3, 72), (3, 76)], [(1, 20)], [(1, 12), (-1, 13), (1, 14), (-1, 15),
    (1, 16), (1, 20)], [(3, 0), (-3, 1), (3, 4), (-3, 5), (3, 6), (-3, 7), (3, 8), (-3, 9), (3,
    10), (-3, 11), (3, 12), (-3, 13), (3, 14), (-3, 15), (3, 16), (3, 20), (3, 24), (3, 28),
    (-3, 29), (3, 30), (3, 36), (-3, 37), (3, 38), (-1, 39), (3, 42), (-3, 43), (3, 44), (3,
    52)], [(3, 0), (-3, 1), (3, 4), (-3, 5), (3, 6), (-3, 7), (3, 8), (-3, 9), (3, 10), (-3,
    11), (3, 12), (-3, 13), (3, 14), (-3, 15), (3, 16), (3, 20), (-3, 21), (3, 22), (-3, 23),
    (3, 24), (3, 28), (-3, 29), (3, 30), (3, 36), (-3, 37), (3, 38), (-1, 39), (3, 42), (-3,
    43), (3, 44), (3, 52), (-3, 53), (3, 54), (-3, 55), (3, 56), (-3, 57), (3, 58), (3, 62),
    (-1, 63), (3, 68), (-3, 69), (3, 70), (-3, 71), (3, 72), (3, 76), (3, 84)], [], [(-3, 0),
    (3, 1), (-3, 4), (3, 5), (-3, 6), (3, 7), (-3, 8), (3, 9), (-3, 10), (3, 11), (-3, 12), (3,
    13), (-3, 14), (3, 15), (-3, 16), (-3, 20), (3, 21), (-3, 22), (3, 23), (-3, 24), (-3, 28),
    (3, 29), (-3, 30), (-3, 36), (3, 37), (-3, 38), (1, 39), (-3, 42), (3, 43), (-3, 44), (-3,
    52), (3, 53), (-3, 54), (3, 55), (-3, 56), (3, 57), (-3, 58), (-3, 62), (1, 63), (-3, 68),
    (3, 69), (-3, 70), (3, 71), (-3, 72), (-3, 76)], [(3, 21), (3, 53), (-3, 54), (3, 55), (-3,
    56), (3, 57), (-3, 58), (-3, 62), (1, 63), (-3, 68), (3, 69), (-3, 70), (3, 71), (-3, 72),
    (-3, 76)], [(3, 53), (-3, 54), (3, 55), (-3, 56), (3, 57), (-3, 58), (-3, 62), (1, 63), (-3,
    68), (3, 69), (-3, 70), (3, 71), (-3, 72)], [(3, 53), (-3, 54), (3, 55), (-3, 56), (3, 57),
    (-3, 58), (-3, 62), (1, 63)], [(1, 52)], [(-1, 0), (1, 1)], [(-3, 0), (3, 1), (-3, 4), (3,
    5), (-3, 6), (3, 7), (-3, 8), (3, 9), (-3, 10), (3, 11), (-3, 12), (3, 13), (-3, 14), (3,
    15), (-3, 16), (-3, 20), (3, 21), (-3, 22), (3, 23), (-3, 24), (-3, 28), (3, 29), (-3, 30),
    (-3, 36), (3, 37), (-3, 38), (1, 39), (-3, 42), (3, 43), (-3, 44), (-3, 52), (3, 53), (-3,
    54), (3, 55), (-3, 56), (3, 57), (-3, 58), (-3, 62), (1, 63), (-3, 68), (3, 69), (-3, 70),
    (3, 71), (-3, 72), (-3, 76), (-3, 84), (3, 85)], [(1, 44)], [(1, 30)], [(1, 72)], [(1, 58)],
    [(1, 16)]]
private def den : Fin 56 → ℤ :=
  ![1, 1, 1, 1, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 1, 1, 1, 3, 1, 1, 3, 1, 1,
    1, 3, 3, 3, 3, 1, 1, 1, 3, 1, 1, 3, 3, 1, 3, 3, 3, 3, 1, 1, 3, 1, 1, 1, 1, 1]
private def castV {n : ℕ} (v : Fin n → ℤ) (i : Fin n) : ℚ := v i
private noncomputable def lin {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : Fin n → M) : (Fin n → ℚ) →ₗ[ℚ] M := ∑ i, (LinearMap.proj i).smulRight (f i)
private lemma lin_apply {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : Fin n → M) (v : Fin n → ℚ) : lin f v=∑ i,v i • f i := by simp [lin]
private lemma lin_δ {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : Fin n → M) (j : Fin n) : lin f (δ j)=f j := by
  rw [lin_apply]; simp [δ,Pi.single_apply]
private lemma coRel (k : Fin 112) : evaluate (castV ∘ co) (relWord k)=0 := by
  exact (by decide +kernel : ∀ j : Fin 112,evaluate (castV ∘ co) (relWord j)=0) k
set_option maxRecDepth 4096 in
private noncomputable def forward : Symbols →ₗ[ℚ] (Fin 9 → ℚ) :=
  (span ℚ (Set.range relation)).liftQ (lin (castV ∘ co)) (by
    apply span_le.mpr; rintro _ ⟨k,rfl⟩
    change lin (castV ∘ co) (relation k)=0
    unfold relation
    change (lin (castV ∘ co)).toAddMonoidHom (evaluate δ (relWord k))=0
    rw [evalMap]; change evaluate (fun j => lin (castV ∘ co) (δ j)) (relWord k)=0
    simp_rw [lin_δ]; exact coRel k)
private def gen (i : Fin 9) := evaluate edge (frame i)
private lemma readEdge (i : Fin 56) : forward (edge i)=castV (co i) := lin_δ _ i
private lemma readGen (k : Fin 9) : forward (gen k)=δ k := by
  change forward.toAddMonoidHom (evaluate edge (frame k))=_; rw [evalMap]
  change evaluate (fun j => forward (edge j)) (frame k)=_; simp_rw [readEdge]
  exact (by decide +kernel : ∀ i : Fin 9,evaluate (fun j => castV (co j)) (frame i)=δ i) k
private def dense (i : Fin 56) : Fin 56 → ℚ :=
  ∑ k,co i k • evaluate δ (frame k)
private lemma decomposes (i : Fin 56) : edge i=∑ k,co i k • gen k := by
  let Q := span ℚ (Set.range relation)
  have e : den i • (δ i-dense i)=evaluate relation (cert i) :=
    (by decide +kernel : ∀ j : Fin 56,den j • (δ j-dense j)=evaluate relation (cert j)) i
  have sub : evaluate relation (cert i)∈Q := list_sum_mem (fun t ht => by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
    exact Q.toAddSubgroup.zsmul_mem (subset_span ⟨t.2,rfl⟩) t.1)
  have d : (den i:ℚ)≠0 := by exact_mod_cast (by decide +kernel : ∀ j : Fin 56,den j≠0) i
  have ek : δ i-dense i∈Q := by
    rw [←e,←Int.cast_smul_eq_zsmul ℚ] at sub
    exact (Q.smul_mem_iff d).mp sub
  have eq := (Submodule.Quotient.eq Q).mpr ek
  change Q.mkQ (δ i)=∑ k,co i k • gen k
  change Q.mkQ (δ i)=Q.mkQ (dense i) at eq
  rw [eq,dense,map_sum]; apply Finset.sum_congr rfl; intro k _
  rw [map_zsmul]; congr 1; exact evalMap Q.mkQ.toAddMonoidHom δ (frame k)
private lemma lin_ext {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    {f g : (Fin n → ℚ) →ₗ[ℚ] M} (h : ∀ i, f (δ i) = g (δ i)) : f=g := by
  apply (Pi.basisFun ℚ (Fin n)).ext; simpa only [Pi.basisFun_apply,δ] using h
private noncomputable def iso : Symbols ≃ₗ[ℚ] (Fin 9 → ℚ) := by
  let Q := span ℚ (Set.range relation); let g := lin gen
  have fg : forward.comp g=LinearMap.id := lin_ext fun i => by
    change forward (lin gen (δ i))=δ i; rw [lin_δ,readGen]
  have gf : (g.comp forward).comp Q.mkQ=Q.mkQ := lin_ext fun i => by
    change lin gen (forward (edge i))=edge i; rw [readEdge,lin_apply,decomposes i]
    apply Finset.sum_congr rfl; intro j _; exact Int.cast_smul_eq_zsmul ℚ _ _
  exact LinearEquiv.ofLinearMap forward g fg (by
    apply LinearMap.ext; intro z; obtain ⟨v,rfl⟩ := Q.mkQ_surjective z
    exact LinearMap.congr_fun gf v)
private lemma isoEdge (i : Fin 56) : iso (edge i)=castV (co i) := readEdge i
private lemma memL (x : Symbols) : x∈lattice ↔ ∃ a : Fin 9 → ℤ,iso x=castV a := by
  let A := AddMonoidHom.mk' (castV (n:=9)) (fun x y => by ext j; simp [castV])
  constructor
  · intro h; have inc : lattice≤(A.range.comap iso.toAddEquiv.toAddMonoidHom).toIntSubmodule := by
      apply span_le.mpr; rintro _ ⟨i,rfl⟩; exact ⟨co i,(isoEdge i).symm⟩
    obtain ⟨a,h⟩ := inc h; exact ⟨a,h.symm⟩
  · rintro ⟨a,e⟩; have g (i : Fin 9) : gen i∈lattice := by
      change (List.map _ (frame i)).sum∈lattice
      apply list_sum_mem; intro y hy; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact lattice.smul_mem _ (subset_span ⟨v.2,rfl⟩)
    have eq : x=∑ i,a i • gen i := by
      apply iso.injective; rw [e,map_sum]
      simp only [map_zsmul,show ∀ i,iso (gen i)=δ i from readGen]
      funext j; simp [δ,Pi.single_apply,castV,Finset.sum_apply,zsmul_eq_mul]
    exact eq ▸ lattice.sum_mem (fun i _ => lattice.smul_mem _ (g i))

/-- Cusp of a primitive numerator and denominator at this level. -/
public def cusp (a c : ℤ) : Fin 8 :=
  if c%49=0 then 7 else if c%7=0 then ⟨((a*(c/7)-1)%7).toNat,by omega⟩ else 6
private def bdVec (i : Fin 56) : Fin 8 → ℚ :=
  let (a,b,c,d) := liftRow i; δ (cusp a c)-δ (cusp b d)
private def cols : Fin 9 → Fin 8 → ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 1], ![0, 0,
    0, 0, 0, -1, 1, 0], ![0, 0, 0, 0, -1, 0, 1, 0], ![0, 0, 0, -1, 0, 0, 1, 0], ![0, 0, -1, 0,
    0, 0, 1, 0], ![0, -1, 0, 0, 0, 0, 1, 0], ![-1, 0, 0, 0, 0, 0, 1, 0]]
private def recov : Fin 7 → Fin 8 → ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0,
    0, -1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 1, 1,
    1, 1, 1]]
/-- Boundary sending each oriented symbol to its final cusp minus its initial cusp. -/
public noncomputable def boundary : Symbols →ₗ[ℚ] (Fin 8 → ℚ) :=
  (lin (fun i => castV (cols i))).comp iso.toLinearMap
private lemma bdEdge (i : Fin 56) : boundary (edge i)=bdVec i := by
  change lin (fun k => castV (cols k)) (iso (edge i))=bdVec i; rw [isoEdge,lin_apply]
  exact (by decide +kernel : ∀ i : Fin 56,
    (∑ k,castV (co i) k • castV (cols k))=bdVec i) i
private lemma recover (v : Fin 9 → ℚ) (j : Fin 7) :
    v ⟨2+j.val,by omega⟩=∑ i,(recov j i:ℚ)*lin (fun k => castV (cols k)) v i := by
  rw [lin_apply]; fin_cases j <;> simp [recov,cols,castV,Fin.sum_univ_succ]
private lemma bdKer (x : Symbols) : boundary x=0 ↔ ∀ j : Fin 7,iso x ⟨2+j.val,by omega⟩=0 := by
  constructor
  · intro h j; rw [recover (iso x) j]; change (∑ i,(recov j i:ℚ)*boundary x i)=_; simp [h]
  intro h; change lin (fun k => castV (cols k)) (iso x)=0; rw [lin_apply]; funext j
  have h2 : iso x 2=0 := h 0
  have h3 : iso x 3=0 := h 1
  have h4 : iso x 4=0 := h 2
  have h5 : iso x 5=0 := h 3
  have h6 : iso x 6=0 := h 4
  have h7 : iso x 7=0 := h 5
  have h8 : iso x 8=0 := h 6
  fin_cases j <;> simp [Fin.sum_univ_succ,castV,cols, *]
/-- The integral cuspidal cycles in the relative symbol lattice. -/
public noncomputable def cycles : Submodule ℤ Symbols :=
  lattice ⊓ (LinearMap.ker boundary).restrictScalars ℤ
private lemma inCycles (x : Symbols) : x∈cycles ↔ x∈lattice ∧ boundary x=0 := Iff.rfl
private lemma integerCoords (x : Symbols) : x∈cycles ↔
    ∃ a : Fin 2 → ℤ,iso x=fun i => if h : i.val<2 then (a ⟨i.val,h⟩:ℚ) else 0 := by
  rw [inCycles,memL,bdKer]; constructor
  · rintro ⟨⟨v,e⟩,zero⟩; refine ⟨fun i => v ⟨i.val,by omega⟩,?_⟩
    funext i; split_ifs with h
    · exact congrFun e i
    · obtain ⟨j,hj⟩ : ∃ j : Fin 7,i.val=2+j.val := ⟨⟨i.val-2,by omega⟩,by dsimp; omega⟩
      rw [show i=(⟨2+j.val,by omega⟩ : Fin 9) from Fin.ext hj]; exact zero j
  · rintro ⟨a,e⟩; constructor
    · use fun i => if h : i.val<2 then a ⟨i.val,h⟩ else 0
      rw [e]; funext i; by_cases h : i.val<2 <;> simp [castV,h]
    · intro j; rw [e]; simp only [dite_eq_right (by omega : ¬2+j.val<2)]
private lemma frameCoord (i : Fin 9) : iso (gen i)=δ i := readGen i
private lemma frameUnique (x : Symbols) (a : Fin 2 → ℤ) :
    x=(∑ i,a i • gen ⟨i.val,by omega⟩) ↔
    iso x=fun i => if h : i.val<2 then (a ⟨i.val,h⟩:ℚ) else 0 := by
  have e : iso (∑ i,a i • gen ⟨i.val,by omega⟩)=
      fun i => if h : i.val<2 then (a ⟨i.val,h⟩:ℚ) else 0 := by
    rw [map_sum]; simp only [map_zsmul,frameCoord]; funext i
    fin_cases i <;> simp [Fin.sum_univ_succ,δ,Pi.single_apply]
  rw [←e,iso.injective.eq_iff]
private lemma basisCycle (x : Symbols) : x∈cycles ↔
    ∃! a : Fin 2 → ℤ,x=∑ i,a i • gen ⟨i.val,by omega⟩ := by
  rw [integerCoords]; constructor
  · rintro ⟨a,e⟩; refine ⟨a,(frameUnique ..).mpr e,?_⟩
    intro b h; have t := ((frameUnique ..).mp h).symm.trans e
    funext j; have s := congrFun t ⟨j.val,by omega⟩; simpa [j.isLt] using s
  · rintro ⟨a,e,_⟩; exact ⟨a,(frameUnique ..).mp e⟩
private def hrows (i : Fin 56) : List (Fin 56) :=
  let (c,d) := row i; [slot c (2*d),slot (2*c) d,slot (2*c) (c+d),slot (c+d) (2*d)]
private def tCols : Fin 9 → Fin 9 → ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 3, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 2, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 0, 2, 0, 0], ![1, 1, 0, 0, 0, 0, 0, 1, 2],
    ![-1, 0, 0, 2, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 2, 0, 0, 1], ![0, -1, 0, 0, 0, 1, 0, 2, 0]]
/-- The four determinant-two summands on the relative symbol module. -/
public noncomputable def T₂ : Symbols →ₗ[ℚ] Symbols :=
  (iso.symm.toLinearMap.comp (lin (fun j => castV (tCols j)))).comp iso.toLinearMap
private lemma Tedge (i : Fin 56) : T₂ (edge i)=((hrows i).map edge).sum := by
  apply iso.injective; change iso (iso.symm (lin _ (iso (edge i))))=_
  rw [LinearEquiv.apply_symm_apply,isoEdge,lin_apply]
  simp only [map_list_sum,List.map_map,Function.comp_def,isoEdge]
  exact (by decide +kernel : ∀ j : Fin 56, (∑ k,castV (co j) k • castV (tCols k))=
    ((hrows j).map (fun i => castV (co i))).sum) i
private lemma Tgen (j : Fin 9) : iso (T₂ (gen j))=castV (tCols j) := by
  change iso (iso.symm (lin (fun i => castV (tCols i)) (iso (gen j))))=_
  rw [LinearEquiv.apply_symm_apply,frameCoord,lin_δ]

private def signCols : Fin 9 → Fin 9 → ℤ :=
  ![![-1, -1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0,
    0], ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1, 0,
    0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0,
    0]]
/-- Complex conjugation on relative symbols. -/
public noncomputable def conjugation : Symbols →ₗ[ℚ] Symbols :=
  (iso.symm.toLinearMap.comp (lin (fun k => castV (signCols k)))).comp iso.toLinearMap
private lemma signEdge (i : Fin 56) : conjugation (edge i)=edge (slot (-(row i).1) (row i).2) := by
  apply iso.injective; change iso (iso.symm (lin _ (iso (edge i))))=_
  rw [LinearEquiv.apply_symm_apply,isoEdge,isoEdge,lin_apply]
  exact (by decide +kernel : ∀ j : Fin 56,(∑ k,castV (co j) k • castV (signCols k))=
    castV (co (slot (-(row j).1) (row j).2))) i
private def A := edge (slot 11 1)
private def B := edge (slot 2 1)
private lemma ga : gen 0=A := by
  rw [A,show slot 11 1=10 by decide +kernel]; change evaluate edge [(1,10)]=_; simp [evaluate]
private lemma gb : gen 1=B := by
  rw [B,show slot 2 1=26 by decide +kernel]; change evaluate edge [(1,26)]=_; simp [evaluate]
private lemma readAB (n m : ℤ) : iso (n • A+m • B)=n • δ 0+m • δ 1 := by
  simp only [←ga,←gb,map_add,map_zsmul,frameCoord]
private lemma abInj {n m j k : ℤ} (h : n • A + m • B = j • A + k • B) : n=j ∧ m=k := by
  have eq := congrArg iso h; rw [readAB,readAB] at eq
  have x := congrFun eq 0; have y := congrFun eq 1
  simpa [δ,Pi.single_apply,zsmul_eq_mul] using And.intro x y
private lemma cusp2 (x : Symbols) : x∈cycles ↔ ∃! a : ℤ × ℤ,x=a.1 • A+a.2 • B := by
  rw [basisCycle]; constructor
  · rintro ⟨a,e,_⟩; rw [Fin.sum_univ_two] at e; change x=a 0 • gen 0+a 1 • gen 1 at e
    rw [ga,gb] at e; refine ⟨(a 0,a 1),e,fun ⟨j,k⟩ h => ?_⟩
    obtain ⟨r,s⟩ := abInj (h.symm.trans e); exact Prod.ext r s
  · rintro ⟨⟨a,b⟩,e,_⟩; have ex := (frameUnique x ![a,b]).mpr (by
        rw [e,readAB]; funext i; fin_cases i <;> simp [δ,zsmul_eq_mul])
    apply (basisCycle x).mp; rw [integerCoords]; exact ⟨![a,b],(frameUnique ..).mp ex⟩
private lemma op : conjugation A= -A-B ∧ conjugation B=B ∧ T₂ A=A ∧ T₂ B=B ∧
    edge (slot 5 1)=A+B := by
  have sg (j : Fin 9) : iso (conjugation (gen j))=castV (signCols j) := by
    change iso (iso.symm (lin _ (iso (gen j))))=_
    rw [LinearEquiv.apply_symm_apply,frameCoord,lin_δ]
  simp only [←ga,←gb]; refine ⟨?_,?_,?_,?_,?_⟩ <;> apply iso.injective
  · rw [sg,map_sub,map_neg,frameCoord,frameCoord]; decide +kernel
  · rw [sg,frameCoord]; decide +kernel
  · rw [Tgen,frameCoord]; decide +kernel
  · rw [Tgen,frameCoord]; decide +kernel
  · rw [isoEdge,map_add,frameCoord,frameCoord]; decide +kernel
private lemma signAct (n m : ℤ) : conjugation (n • A+m • B)=(-n) • A+(m-n) • B := by
  rw [map_add,map_zsmul,map_zsmul,op.1,op.2.1]; module
private lemma fixed (n m : ℤ) : conjugation (n • A+m • B)=n • A+m • B ↔ n=0 := by
  rw [signAct]; constructor
  · exact fun h => by have h' := (abInj h).1; omega
  · rintro rfl; simp
private lemma anti (n m : ℤ) : conjugation (n • A+m • B)= -(n • A+m • B) ↔ n=2*m := by
  rw [signAct,neg_add,←neg_zsmul,←neg_zsmul]; constructor
  · intro h; have h' := (abInj h).2; omega
  · intro h; rw [show m-n= -m by omega]
private lemma parity (a b : ℤ) : (∃ n m : ℤ,(n-2*m,n)=(a,b)) ↔ a%2=b%2 := by
  constructor
  · rintro ⟨n,m,h⟩; have e := Prod.mk.inj h; omega
  · intro h; exact ⟨b,(b-a)/2,by congr 1; omega⟩
end SquareLevelSignedSymbols
open SquareLevelSignedSymbols

/-- **The parity lattice of direct period coordinates at level forty-nine.**
Take primitive projective pairs modulo 49 with the two- and three-term Manin relations. Take the
lattice generated by these pairs in the rational quotient, without identifying conjugate pairs.
Eight cusps give a boundary on this rank-nine lattice. Its kernel has integral basis A=(11:1)
and B=(2:1). The operator at two fixes both; conjugation sends A to −A−B and fixes B. The
fixed and anti-fixed lines are generated by B and 2A+B, and together have index two. The two
primitive signed coordinates of nA+mB are n−2m and n: their image consists exactly of the
pairs of equal parity. The path from 0 to 1/5 represents A+B and has coordinates (−1,1).

Source: J. E. Cremona, *Algorithms for Modular Elliptic Curves*, second edition,
[Appendix to Chapter II, Example 4, pp. 60–61](https://johncremona.github.io/book/fulltext/examples.pdf#page=9).
The source computes periods numerically; this result proves only the finite integral coordinate
identities, not an analytic period value or a Manin constant. -/
public theorem the_parity_lattice_of_direct_period_coordinates_at_level_forty_nine :
    let a := edge (slot 11 1); let b := edge (slot 2 1)
    (∃ e : Symbols ≃ₗ[ℚ] (Fin 9 → ℚ),∀ x,x∈lattice ↔ ∃ u : Fin 9 → ℤ,e x=fun j => (u j:ℚ)) ∧
    (∀ x,x∈cycles ↔ ∃! nm : ℤ × ℤ,x=nm.1 • a+nm.2 • b) ∧
    (∀ i,let (c,d) := row i
      T₂ (edge i)=([slot c (2*d),slot (2*c) d,slot (2*c) (c+d),slot (c+d) (2*d)].map edge).sum ∧
      conjugation (edge i)=edge (slot (-c) d)) ∧
    conjugation a= -a-b ∧ conjugation b=b ∧ T₂ a=a ∧ T₂ b=b ∧ edge (slot 5 1)=a+b ∧
    (∀ n m : ℤ,(conjugation (n • a+m • b)=n • a+m • b ↔ n=0) ∧
      (conjugation (n • a+m • b)= -(n • a+m • b) ↔ n=2*m)) ∧
    (∀ x y : ℤ,(∃ n m : ℤ,(n-2*m,n)=(x,y)) ↔ x%2=y%2) ∧
    ((1-2*1,1):ℤ × ℤ)=(-1,1) ∧ (10:ℤ)*5-1*49=1 ∧
    (∀ i,let (u,v,c,d) := liftRow i;
      boundary (edge i)=Pi.single (cusp u c) 1-Pi.single (cusp v d) 1) ∧
    (∀ i (u : ZMod 49),Nat.Coprime u.val 49 → slot (u*(row i).1) (u*(row i).2)=i) ∧
    (∀ i,let (u,v,c,d) := liftRow i; u*d-v*c=1 ∧ slot c d=i) ∧
    (∀ c d : ZMod 49,Nat.gcd (Nat.gcd c.val d.val) 49=1 →
      ∃ u : ZMod 49,Nat.Coprime u.val 49 ∧ (u*c,u*d)=row (slot c d)) := by
  exact ⟨⟨iso,memL⟩,cusp2,fun i => ⟨Tedge i,signEdge i⟩,op.1,op.2.1,op.2.2.1,
    op.2.2.2.1,op.2.2.2.2,fun n m => ⟨fixed n m,anti n m⟩,parity,by decide,by decide,
    bdEdge,uniqueRow,lifts,coverRows⟩

end MetaMathlibExt
