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
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

namespace MetaMathlibExt
namespace CompositePlusSymbols
open Submodule

/-- Integral numerator and denominator columns for determinant-one lifts of the projective pairs. -/
@[expose] public def liftRow : Fin 48 → ℤ × ℤ × ℤ × ℤ :=
  ![(1, 0, 0, 1), (0, -1, 1, 0), (0, -1, 1, 1), (0, -1, 1, 2), (0, -1, 1, 3), (0, -1, 1, 4),
    (0, -1, 1, 5), (0, -1, 1, 6), (0, -1, 1, 7), (0, -1, 1, 8), (0, -1, 1, 9), (0, -1, 1, 10),
    (0, -1, 1, 11), (0, -1, 1, 12), (0, -1, 1, 13), (0, -1, 1, 14), (0, -1, 1, 15), (0, -1, 1,
    16), (0, -1, 1, 17), (0, -1, 1, 18), (0, -1, 1, 19), (0, -1, 1, 20), (0, -1, 1, 21), (0, -1,
    1, 22), (0, -1, 1, 23), (0, -1, 1, 24), (0, -1, 1, 25), (0, -1, 1, 26), (0, -1, 1, 27), (0,
    -1, 1, 28), (0, -1, 1, 29), (0, -1, 1, 30), (0, -1, 1, 31), (0, -1, 1, 32), (1, 0, 3, 1),
    (2, 1, 3, 2), (1, 1, 3, 4), (2, 3, 3, 5), (1, 2, 3, 7), (2, 5, 3, 8), (1, 3, 3, 10), (2, 7,
    3, 11), (2, 9, 3, 14), (2, 11, 3, 17), (2, 13, 3, 20), (1, 0, 11, 1), (6, 1, 11, 2), (4, 1,
    11, 3)]
/-- Bottom row of a lift, reduced modulo the level. -/
public def row (i : Fin 48) : ZMod 33 × ZMod 33 :=
  ((liftRow i).2.2.1,(liftRow i).2.2.2)
private def raw (c d : ZMod 33) :=
  (if d.val%3=0 then 3 else ((c.val:ZMod 3)*(d.val:ZMod 3)⁻¹).val)*12+
  (if d.val%11=0 then 11 else ((c.val:ZMod 11)*(d.val:ZMod 11)⁻¹).val)
private def lookup : Fin 48 → Fin 48 :=
  ![0, 42, 38, 34, 44, 37, 43, 35, 40, 36, 39, 41, 46, 2, 29, 5, 26, 32, 14, 20, 8, 17, 11,
    23, 45, 24, 18, 27, 15, 21, 3, 9, 30, 6, 33, 12, 47, 13, 7, 16, 4, 10, 25, 31, 19, 28, 22,
    1]
/-- Index of a primitive row under the usual projective unit scaling. -/
public def slot (c d : ZMod 33) : Fin 48 := lookup ⟨raw c d % 48,Nat.mod_lt _ (by decide)⟩
private def normFactor (c d : ZMod 33) : ZMod 33 :=
  let v := liftRow (slot c d); ((v.1:ZMod 33)*d-(v.2.1:ZMod 33)*c)⁻¹
private lemma coverRows : ∀ c d : ZMod 33, Nat.gcd (Nat.gcd c.val d.val) 33=1 →
    let (a,b) := row (slot c d); ∃ u : ZMod 33,Nat.Coprime u.val 33 ∧ (u*c,u*d)=(a,b) := by
  intro c d h; exact ⟨normFactor c d,(by decide +kernel : ∀ c d : ZMod 33,
    Nat.gcd (Nat.gcd c.val d.val) 33=1 → let u := normFactor c d
      Nat.Coprime u.val 33 ∧ (u*c,u*d)=row (slot c d)) c d h⟩
private lemma uniqueRow : ∀ i (u : ZMod 33),Nat.Coprime u.val 33 →
    slot (u*(row i).1) (u*(row i).2)=i := by decide +kernel
private lemma lifts : ∀ i,let (a,b,c,d) := liftRow i; a*d-b*c=1 ∧ slot c d=i := by decide +kernel
private def shifts : Fin 48 → Fin 3 → Fin 48 :=
  ![![1, 1, 0], ![0, 33, 1], ![33, 17, 33], ![17, 40, 32], ![40, 9, 31], ![9, 14, 30], ![14,
    37, 29], ![37, 15, 28], ![15, 5, 27], ![5, 38, 26], ![38, 24, 25], ![24, 46, 24], ![46, 39,
    23], ![39, 6, 22], ![6, 8, 21], ![8, 35, 20], ![35, 3, 19], ![3, 32, 18], ![32, 44, 17],
    ![44, 27, 16], ![27, 29, 15], ![29, 42, 14], ![42, 45, 13], ![45, 11, 12], ![11, 36, 11],
    ![36, 30, 10], ![30, 20, 9], ![20, 43, 8], ![43, 21, 7], ![21, 26, 6], ![26, 34, 5], ![34,
    18, 4], ![18, 2, 3], ![2, 0, 2], ![31, 25, 40], ![16, 7, 44], ![25, 10, 38], ![7, 13, 43],
    ![10, 4, 36], ![13, 47, 42], ![4, 16, 34], ![47, 22, 41], ![22, 28, 39], ![28, 19, 37],
    ![19, 31, 35], ![23, 41, 46], ![12, 23, 45], ![41, 12, 47]]
private lemma moves : ∀ i,let (c,d) := row i
    slot (-d) c=shifts i 0 ∧ slot (-c-d) c=shifts i 1 ∧ slot (-c) d=shifts i 2 := by
  decide +kernel
private abbrev Word (n : ℕ) := List (ℤ × Fin n)
private def evaluate {n : ℕ} {M : Type*} [AddCommGroup M] (v : Fin n → M) (w : Word n) : M :=
  (w.map fun t => t.1 • v t.2).sum
private lemma evalMap {n : ℕ} {M G : Type*} [AddCommGroup M] [AddCommGroup G]
    (f : M →+ G) (v : Fin n → M) (w : Word n) : f (evaluate v w)=evaluate (f ∘ v) w := by
  simp [evaluate,map_list_sum,List.map_map,Function.comp_def]
private def relWord (k : Fin 144) : Word 48 :=
  let i : Fin 48 := ⟨k.val / 3,by omega⟩
  if k.val % 3=0 then [(1,i),(1,shifts i 0)] else if k.val % 3=1 then
    [(1,i),(1,shifts i 1),(1,shifts (shifts i 1) 1)] else [(1,i),(-1,shifts i 2)]
private def δ {n : ℕ} (i : Fin n) : Fin n → ℚ := Pi.single i 1
/-- Manin two- and three-term relations, with equal conjugate symbols, on the projective pairs. -/
public def relation (k : Fin 144) : Fin 48 → ℚ := evaluate δ (relWord k)
/-- Rational relative Manin symbols, before imposing the cusp boundary. -/
public abbrev Symbols := (Fin 48 → ℚ) ⧸ span ℚ (Set.range relation)
/-- The class of an oriented projective row. -/
public def edge (i : Fin 48) : Symbols := Submodule.Quotient.mk (δ i)
/-- Image of the integral generators in the rational relative presentation. -/
public def lattice : Submodule ℤ Symbols := span ℤ (Set.range edge)
private def co : Fin 48 → Fin 6 → ℤ :=
  ![![0, 0, 0, 1, 0, 0], ![0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0], ![0,
    0, 0, 0, 1, 0], ![0, -1, -1, 0, 0, 0], ![-1, -1, -1, 0, 0, 0], ![-1, 1, 0, 0, 1, 0], ![-1,
    0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 1, 0, 1, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0,
    0, 1], ![0, 2, 1, 0, 1, 0], ![1, 1, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 0],
    ![0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0], ![1, 1,
    1, 0, 0, 0], ![0, 2, 1, 0, 1, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 1,
    0], ![0, 1, 1, 0, 0, 0], ![-1, 0, 0, 0, 0, 0], ![-1, 1, 0, 0, 1, 0], ![-1, -1, -1, 0, 0, 0],
    ![0, -1, -1, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0,
    0, 0, 0, -1, 0], ![0, -1, 0, 0, -1, 0], ![0, -1, -1, 0, -1, 0], ![1, -1, 0, 0, -1, 0], ![0,
    -1, -1, 0, -1, 0], ![0, -2, -1, 0, -1, 0], ![0, 0, 0, 0, -1, 0], ![0, -2, -1, 0, -1, 1],
    ![0, -2, -1, 0, -1, 0], ![1, -1, 0, 0, -1, 0], ![0, -1, 0, 0, -1, 0], ![0, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, 0, -1], ![0, 2, 1, 0, 1, -1]]
private def frame : Fin 6 → Word 48 :=
  ![[(1, 20)], [(1, 18)], [(-1, 36), (1, 44)], [(1, 0)], [(1, 4)], [(1, 12)]]
private def cert : Fin 48 → Word 144 :=
  ![[], [(1, 0)], [(1, 0), (-1, 1), (1, 6)], [(1, 9), (-1, 53)], [], [(-2, 13), (2, 14), (2,
    15), (2, 30), (-2, 31), (1, 33), (-1, 35), (2, 55)], [(-2, 13), (2, 14), (2, 15), (-2, 16),
    (2, 18), (2, 24), (2, 30), (-2, 31), (1, 33), (-1, 35), (-2, 47), (2, 55)], [(-1, 9), (1,
    10), (-1, 12), (1, 22), (-1, 47), (-1, 48), (1, 53)], [(1, 24), (-1, 47)], [(2, 13), (-2,
    14), (-2, 30), (2, 31), (-1, 33), (1, 35), (-2, 55)], [(-2, 14), (2, 31), (-1, 33), (1, 35),
    (-2, 55)], [(1, 33), (1, 35)], [], [(-2, 9), (2, 10), (-2, 12), (2, 13), (-2, 14), (-2, 15),
    (2, 16), (-2, 18), (2, 19), (-2, 21), (2, 22), (-2, 24), (-2, 30), (2, 31), (-1, 33), (1,
    35), (-2, 48), (2, 53), (-2, 55)], [(2, 13), (-2, 14), (-2, 15), (2, 16), (-2, 24), (-2,
    30), (2, 31), (-1, 33), (1, 35), (2, 47), (-2, 55)], [(1, 47)], [(-1, 9), (1, 10), (-1, 12),
    (1, 53)], [(1, 53)], [], [(-1, 9), (1, 10), (-1, 12), (-1, 50), (1, 53)], [], [(2, 13), (-2,
    14), (-2, 15), (2, 16), (-2, 24), (-2, 30), (2, 31), (-1, 33), (1, 35), (-2, 44), (2, 47),
    (-2, 55)], [(-2, 9), (2, 10), (-2, 12), (2, 13), (-2, 14), (-2, 15), (2, 16), (-2, 18), (2,
    19), (-2, 21), (2, 22), (-2, 24), (-2, 30), (2, 31), (-1, 33), (1, 35), (-2, 41), (-2, 48),
    (2, 53), (-2, 55)], [(-1, 33), (2, 34), (-1, 35), (-2, 36)], [(1, 33), (-1, 35)], [(-2, 14),
    (2, 31), (-2, 32), (-1, 33), (1, 35), (-2, 55)], [(2, 13), (-2, 14), (-2, 29), (-2, 30), (2,
    31), (-1, 33), (1, 35), (-2, 55)], [(1, 24), (-1, 26), (-1, 47)], [(-1, 9), (1, 10), (-1,
    12), (1, 22), (-1, 23), (-1, 47), (-1, 48), (1, 53)], [(-2, 13), (2, 14), (2, 15), (-2, 16),
    (2, 18), (-2, 20), (2, 24), (2, 30), (-2, 31), (1, 33), (-1, 35), (-2, 47), (2, 55)], [(-2,
    13), (2, 14), (2, 15), (-2, 17), (2, 30), (-2, 31), (1, 33), (-1, 35), (2, 55)], [(-1, 14)],
    [(-1, 0), (1, 1), (-1, 6), (1, 7), (-1, 53)], [(-1, 0), (1, 1)], [(1, 13), (-1, 15), (1,
    17), (-1, 30), (1, 32), (1, 76)], [(1, 9), (-1, 10), (1, 12), (1, 48), (-1, 53)], [(1, 14),
    (1, 55)], [(1, 9), (-1, 10), (1, 12), (1, 21), (-1, 22), (1, 47), (1, 48), (-1, 53)], [(2,
    14), (2, 30), (-2, 31), (1, 33), (-1, 35), (2, 55)], [(2, 9), (-2, 10), (2, 12), (-2, 13),
    (2, 14), (2, 15), (-2, 16), (2, 18), (-2, 19), (2, 21), (-2, 22), (2, 24), (2, 30), (-2,
    31), (1, 33), (-1, 35), (2, 39), (2, 48), (-2, 53), (2, 55)], [(1, 12)], [(1, 9), (-1, 10),
    (1, 12), (-1, 13), (1, 14), (1, 15), (-1, 16), (1, 18), (-1, 19), (1, 21), (-1, 22), (1,
    24), (1, 30), (-1, 31), (1, 34), (-1, 35), (-1, 36), (1, 41), (1, 48), (-1, 53), (1, 55),
    (1, 67), (-1, 69)], [(2, 9), (-2, 10), (2, 12), (-2, 13), (2, 14), (2, 15), (-2, 16), (-2,
    22), (2, 23), (2, 24), (2, 30), (-2, 31), (1, 33), (-1, 35), (2, 44), (2, 48), (-2, 53), (2,
    55), (2, 64)], [(1, 9), (-1, 10), (1, 12), (-1, 24), (1, 26), (1, 47), (1, 50), (-1, 53),
    (1, 58)], [(1, 14), (1, 55)], [(1, 33), (-2, 34), (1, 35), (2, 36), (2, 69)], [(1, 36)],
    [(-2, 9), (2, 10), (-2, 12), (2, 13), (-2, 14), (-2, 15), (2, 16), (-2, 18), (2, 19), (-2,
    21), (2, 22), (-2, 24), (-2, 30), (2, 31), (-1, 33), (1, 35), (2, 37), (-2, 39), (-2, 48),
    (2, 53), (-2, 55)]]
private def den : Fin 48 → ℤ :=
  ![1, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 1, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 2,
    2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 2, 1, 1, 2, 1, 2]
private def castV {n : ℕ} (v : Fin n → ℤ) (i : Fin n) : ℚ := v i
private noncomputable def lin {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : Fin n → M) : (Fin n → ℚ) →ₗ[ℚ] M := ∑ i, (LinearMap.proj i).smulRight (f i)
private lemma lin_apply {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : Fin n → M) (v : Fin n → ℚ) : lin f v=∑ i,v i • f i := by simp [lin]
private lemma lin_δ {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : Fin n → M) (j : Fin n) : lin f (δ j)=f j := by
  rw [lin_apply]; simp [δ,Pi.single_apply]
private lemma coRel (k : Fin 144) : evaluate (castV ∘ co) (relWord k)=0 := by
  exact (by decide +kernel : ∀ j : Fin 144,evaluate (castV ∘ co) (relWord j)=0) k
set_option maxRecDepth 4096 in
private noncomputable def forward : Symbols →ₗ[ℚ] (Fin 6 → ℚ) :=
  (span ℚ (Set.range relation)).liftQ (lin (castV ∘ co)) (by
    apply span_le.mpr; rintro _ ⟨k,rfl⟩
    change lin (castV ∘ co) (relation k)=0
    unfold relation
    change (lin (castV ∘ co)).toAddMonoidHom (evaluate δ (relWord k))=0
    rw [evalMap]; change evaluate (fun j => lin (castV ∘ co) (δ j)) (relWord k)=0
    simp_rw [lin_δ]; exact coRel k)
private def gen (i : Fin 6) := evaluate edge (frame i)
private lemma readEdge (i : Fin 48) : forward (edge i)=castV (co i) := lin_δ _ i
private lemma readGen (k : Fin 6) : forward (gen k)=δ k := by
  change forward.toAddMonoidHom (evaluate edge (frame k))=_; rw [evalMap]
  change evaluate (fun j => forward (edge j)) (frame k)=_; simp_rw [readEdge]
  exact (by decide +kernel : ∀ i : Fin 6,evaluate (fun j => castV (co j)) (frame i)=δ i) k
private def dense (i : Fin 48) : Fin 48 → ℚ :=
  ∑ k,co i k • evaluate δ (frame k)
private lemma decomposes (i : Fin 48) : edge i=∑ k,co i k • gen k := by
  let Q := span ℚ (Set.range relation)
  have e : den i • (δ i-dense i)=evaluate relation (cert i) :=
    (by decide +kernel : ∀ j : Fin 48,den j • (δ j-dense j)=evaluate relation (cert j)) i
  have sub : evaluate relation (cert i)∈Q := list_sum_mem (fun t ht => by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
    exact Q.toAddSubgroup.zsmul_mem (subset_span ⟨t.2,rfl⟩) t.1)
  have d : (den i:ℚ)≠0 := by exact_mod_cast (by decide +kernel : ∀ j : Fin 48,den j≠0) i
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
private noncomputable def iso : Symbols ≃ₗ[ℚ] (Fin 6 → ℚ) := by
  let Q := span ℚ (Set.range relation); let g := lin gen
  have fg : forward.comp g=LinearMap.id := lin_ext fun i => by
    change forward (lin gen (δ i))=δ i; rw [lin_δ,readGen]
  have gf : (g.comp forward).comp Q.mkQ=Q.mkQ := lin_ext fun i => by
    change lin gen (forward (edge i))=edge i; rw [readEdge,lin_apply,decomposes i]
    apply Finset.sum_congr rfl; intro j _; exact Int.cast_smul_eq_zsmul ℚ _ _
  exact LinearEquiv.ofLinearMap forward g fg (by
    apply LinearMap.ext; intro z; obtain ⟨v,rfl⟩ := Q.mkQ_surjective z
    exact LinearMap.congr_fun gf v)
private lemma isoEdge (i : Fin 48) : iso (edge i)=castV (co i) := readEdge i
private lemma memL (x : Symbols) : x∈lattice ↔ ∃ a : Fin 6 → ℤ,iso x=castV a := by
  let A := AddMonoidHom.mk' (castV (n:=6)) (fun x y => by ext j; simp [castV])
  constructor
  · intro h; have inc : lattice≤(A.range.comap iso.toAddEquiv.toAddMonoidHom).toIntSubmodule := by
      apply span_le.mpr; rintro _ ⟨i,rfl⟩; exact ⟨co i,(isoEdge i).symm⟩
    obtain ⟨a,h⟩ := inc h; exact ⟨a,h.symm⟩
  · rintro ⟨a,e⟩; have g (i : Fin 6) : gen i∈lattice := by
      change (List.map _ (frame i)).sum∈lattice
      apply list_sum_mem; intro y hy; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact lattice.smul_mem _ (subset_span ⟨v.2,rfl⟩)
    have eq : x=∑ i,a i • gen i := by
      apply iso.injective; rw [e,map_sum]
      simp only [map_zsmul,show ∀ i,iso (gen i)=δ i from readGen]
      funext j; simp [δ,Pi.single_apply,castV,Finset.sum_apply,zsmul_eq_mul]
    exact eq ▸ lattice.sum_mem (fun i _ => lattice.smul_mem _ (g i))

/-- Cusp of a primitive numerator and denominator at this level. -/
public def cusp (_a c : ℤ) : Fin 4 :=
  if c%33=0 then 3 else if c%11=0 then 1 else if c%3=0 then 2 else 0
private def bdVec (i : Fin 48) : Fin 4 → ℚ :=
  let (a,b,c,d) := liftRow i; δ (cusp a c)-δ (cusp b d)
private def cols : Fin 6 → Fin 4 → ℤ :=
  ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![-1, 0, 0, 1], ![1, 0, -1, 0], ![1, -1, 0,
    0]]
private def recov : Fin 3 → Fin 4 → ℤ :=
  ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, -1, 0, 0]]
/-- Boundary sending each oriented symbol to its final cusp minus its initial cusp. -/
public noncomputable def boundary : Symbols →ₗ[ℚ] (Fin 4 → ℚ) :=
  (lin (fun i => castV (cols i))).comp iso.toLinearMap
private lemma bdEdge (i : Fin 48) : boundary (edge i)=bdVec i := by
  change lin (fun k => castV (cols k)) (iso (edge i))=bdVec i; rw [isoEdge,lin_apply]
  exact (by decide +kernel : ∀ i : Fin 48,
    (∑ k,castV (co i) k • castV (cols k))=bdVec i) i
private lemma recover (v : Fin 6 → ℚ) (j : Fin 3) :
    v ⟨3+j.val,by omega⟩=∑ i,(recov j i:ℚ)*lin (fun k => castV (cols k)) v i := by
  rw [lin_apply]; fin_cases j <;> simp [recov,cols,castV,Fin.sum_univ_succ]
private lemma bdKer (x : Symbols) : boundary x=0 ↔ ∀ j : Fin 3,iso x ⟨3+j.val,by omega⟩=0 := by
  constructor
  · intro h j; rw [recover (iso x) j]; change (∑ i,(recov j i:ℚ)*boundary x i)=_; simp [h]
  intro h; change lin (fun k => castV (cols k)) (iso x)=0; rw [lin_apply]; funext j
  have h3 : iso x 3=0 := h 0
  have h4 : iso x 4=0 := h 1
  have h5 : iso x 5=0 := h 2
  fin_cases j <;> simp [Fin.sum_univ_succ,castV,cols, *]
/-- The integral cuspidal cycles in the relative symbol lattice. -/
public noncomputable def cycles : Submodule ℤ Symbols :=
  lattice ⊓ (LinearMap.ker boundary).restrictScalars ℤ
private lemma inCycles (x : Symbols) : x∈cycles ↔ x∈lattice ∧ boundary x=0 := Iff.rfl
private lemma integerCoords (x : Symbols) : x∈cycles ↔
    ∃ a : Fin 3 → ℤ,iso x=fun i => if h : i.val<3 then (a ⟨i.val,h⟩:ℚ) else 0 := by
  rw [inCycles,memL,bdKer]; constructor
  · rintro ⟨⟨v,e⟩,zero⟩; refine ⟨fun i => v ⟨i.val,by omega⟩,?_⟩
    funext i; split_ifs with h
    · exact congrFun e i
    · obtain ⟨j,hj⟩ : ∃ j : Fin 3,i.val=3+j.val := ⟨⟨i.val-3,by omega⟩,by dsimp; omega⟩
      rw [show i=(⟨3+j.val,by omega⟩ : Fin 6) from Fin.ext hj]; exact zero j
  · rintro ⟨a,e⟩; constructor
    · use fun i => if h : i.val<3 then a ⟨i.val,h⟩ else 0
      rw [e]; funext i; by_cases h : i.val<3 <;> simp [castV,h]
    · intro j; rw [e]; simp only [dite_eq_right (by omega : ¬3+j.val<3)]
private lemma frameCoord (i : Fin 6) : iso (gen i)=δ i := readGen i
private lemma frameUnique (x : Symbols) (a : Fin 3 → ℤ) :
    x=(∑ i,a i • gen ⟨i.val,by omega⟩) ↔
    iso x=fun i => if h : i.val<3 then (a ⟨i.val,h⟩:ℚ) else 0 := by
  have e : iso (∑ i,a i • gen ⟨i.val,by omega⟩)=
      fun i => if h : i.val<3 then (a ⟨i.val,h⟩:ℚ) else 0 := by
    rw [map_sum]; simp only [map_zsmul,frameCoord]; funext i
    fin_cases i <;> simp [Fin.sum_univ_succ,δ,Pi.single_apply]
  rw [←e,iso.injective.eq_iff]
private lemma basisCycle (x : Symbols) : x∈cycles ↔
    ∃! a : Fin 3 → ℤ,x=∑ i,a i • gen ⟨i.val,by omega⟩ := by
  rw [integerCoords]; constructor
  · rintro ⟨a,e⟩; refine ⟨a,(frameUnique ..).mpr e,?_⟩
    intro b h; have t := ((frameUnique ..).mp h).symm.trans e
    funext j; have s := congrFun t ⟨j.val,by omega⟩; simpa [j.isLt] using s
  · rintro ⟨a,e,_⟩; exact ⟨a,(frameUnique ..).mp e⟩
private def hrows (i : Fin 48) : List (Fin 48) :=
  let (c,d) := row i; [slot c (2*d),slot (2*c) d,slot (2*c) (c+d),slot (c+d) (2*d)]
private def tCols : Fin 6 → Fin 6 → ℤ :=
  ![![-2, 0, 0, 0, 0, 0], ![0, 1, 2, 0, 0, 0], ![0, 0, -2, 0, 0, 0], ![0, -1, 0, 3, 0, 0],
    ![-1, 2, 0, 0, 3, 0], ![-1, -1, -1, 0, 0, 3]]
/-- The four determinant-two summands on the relative symbol module. -/
public noncomputable def T₂ : Symbols →ₗ[ℚ] Symbols :=
  (iso.symm.toLinearMap.comp (lin (fun j => castV (tCols j)))).comp iso.toLinearMap
private lemma Tedge (i : Fin 48) : T₂ (edge i)=((hrows i).map edge).sum := by
  apply iso.injective; change iso (iso.symm (lin _ (iso (edge i))))=_
  rw [LinearEquiv.apply_symm_apply,isoEdge,lin_apply]
  simp only [map_list_sum,List.map_map,Function.comp_def,isoEdge]
  exact (by decide +kernel : ∀ j : Fin 48, (∑ k,castV (co j) k • castV (tCols k))=
    ((hrows j).map (fun i => castV (co i))).sum) i
private lemma Tgen (j : Fin 6) : iso (T₂ (gen j))=castV (tCols j) := by
  change iso (iso.symm (lin (fun i => castV (tCols i)) (iso (gen j))))=_
  rw [LinearEquiv.apply_symm_apply,frameCoord,lin_δ]

private def A := edge (slot 7 1)
private def B := edge (slot 2 1)
private def C := edge (slot 15 1)-edge (slot 9 1)
private lemma gs : gen 0=A ∧ gen 1=B ∧ gen 2=C := by
  refine ⟨?_,?_,?_⟩
  · rw [A,show slot 7 1=20 by decide +kernel]; change evaluate edge [(1,20)]=_; simp [evaluate]
  · rw [B,show slot 2 1=18 by decide +kernel]; change evaluate edge [(1,18)]=_; simp [evaluate]
  · rw [C,show slot 15 1=44 by decide +kernel,show slot 9 1=36 by decide +kernel]
    change evaluate edge [(-1,36),(1,44)]=_; simp [evaluate]; abel
private def combination (x y z : ℤ) := x • A+y • B+z • C
private lemma readC (x y z : ℤ) : iso (combination x y z)=x • δ 0+y • δ 1+z • δ 2 := by
  simp only [combination,←gs.1,←gs.2.1,←gs.2.2,map_add,map_zsmul,frameCoord]
private lemma injC {i j k l m n : ℤ} (e : combination i j k = combination l m n) :
    i=l ∧ j=m ∧ k=n := by
  have h := congrArg iso e; rw [readC,readC] at h
  have q := And.intro (congrFun h 0) (And.intro (congrFun h 1) (congrFun h 2))
  simpa [δ,Pi.single_apply,zsmul_eq_mul] using q
private lemma base3 (x : Symbols) : x∈cycles ↔
    ∃! v : Fin 3 → ℤ,x=combination (v 0) (v 1) (v 2) := by
  rw [basisCycle]; have e (v : Fin 3 → ℤ) :
      (∑ i,v i • gen ⟨i.val,by omega⟩)=combination (v 0) (v 1) (v 2) := by
    rw [Fin.sum_univ_three]
    change v 0 • gen 0+v 1 • gen 1+v 2 • gen 2=_; rw [gs.1,gs.2.1,gs.2.2]; rfl
  simp only [e]
private lemma op : T₂ A= -2 • A ∧ T₂ B=B+2 • C ∧ T₂ C= -2 • C := by
  simp only [←gs.1,←gs.2.1,←gs.2.2]; refine ⟨?_,?_,?_⟩ <;> apply iso.injective
  · rw [Tgen,map_zsmul,frameCoord]; decide +kernel
  · rw [Tgen,map_add,map_nsmul,frameCoord,frameCoord]; decide +kernel
  · rw [Tgen,map_zsmul,frameCoord]; decide +kernel
private lemma spectrum (x y z : ℤ) :
    (T₂ (combination x y z)=(-2:ℤ) • combination x y z ↔ y=0) ∧
    (T₂ (combination x y z)=combination x y z ↔ x=0 ∧ ∃ n : ℤ,y=3*n ∧ z=2*n) := by
  have act : T₂ (combination x y z)=combination (-2*x) y (2*y-2*z) := by
    simp only [combination,map_add,map_zsmul,op.1,op.2.1,op.2.2]; module
  have minus : (-2:ℤ) • combination x y z=combination (-2*x) (-2*y) (-2*z) := by
    unfold combination; module
  rw [act,minus]; constructor <;> constructor
  · intro e; have t := (injC e).2.1; omega
  · rintro rfl; congr 1; ring
  · intro e; obtain ⟨a,_,b⟩ := injC e; exact ⟨by omega,y/3,by omega,by omega⟩
  · rintro ⟨rfl,n,rfl,rfl⟩; congr 1; ring
private def third : (Fin 3 → ℤ) →+ ZMod 3 where
  toFun v := v 1
  map_zero' := by simp
  map_add' _ _ := by simp
private lemma idx : third.ker.index=3 := by
  have onto : Function.Surjective third := fun v =>
    ⟨![0,(v.val:ℤ),0],by change (((v.val:ℤ):ZMod 3))=v; simp⟩
  rw [AddSubgroup.index_ker,third.range_eq_top_of_surjective onto,AddSubgroup.card_top,
    Nat.card_zmod]
private lemma eigenSum (v : Fin 3 → ℤ) : v∈third.ker ↔
    ∃ i j k : ℤ,v=![i,0,j]+k • ![0,3,2] := by
  change ((v 1:ℤ):ZMod 3)=0 ↔ _; rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k,h⟩; refine ⟨v 0,v 2-2*k,k,?_⟩; funext j; fin_cases j <;> simp [h,mul_comm]
  · rintro ⟨i,j,k,rfl⟩; exact ⟨k,by simp [mul_comm]⟩
private lemma polOrder (r s : ℤ) : (∃ f : Polynomial ℤ,f.eval (-2)=r ∧ f.eval 1=s) ↔ (3:ℤ)∣s-r := by
  constructor
  · rintro ⟨f,rfl,rfl⟩; simpa using Polynomial.sub_dvd_eval_sub (1:ℤ) (-2) f
  · rintro ⟨k,h⟩; refine ⟨Polynomial.C r+Polynomial.C k*(Polynomial.X+2),?_,?_⟩ <;> simp; omega
end CompositePlusSymbols
open CompositePlusSymbols

/-- **The index-three Hecke eigenlattice of plus symbols at level thirty-three.**
Take the integral lattice in the rational Manin quotient of the 48 projective pairs modulo 33,
identifying conjugate pairs. The relative lattice has rank six. The boundary at the four cusps
has kernel with basis A=(7:1), B=(2:1), C=(15:1)−(9:1). The Hecke operator at two sends these
to −2A, B+2C and −2C. Its −2 lattice is generated by A and C; its +1 lattice is generated by
3B+2C. Together they have index three. The +1 projector has exact denominator three, and the
integer polynomials in the operator give exactly the eigenvalue pairs congruent modulo three.

Source: J. E. Cremona, *Algorithms for Modular Elliptic Curves*, second edition,
[Appendix to Chapter II, Example 2, pp. 57–58](https://johncremona.github.io/book/fulltext/examples.pdf#page=6).
The integral index, projector denominator and congruence are deductions from the symbol action. -/
public theorem the_index_three_hecke_eigenlattice_of_plus_symbols_at_level_thirty_three :
    let a := edge (slot 7 1); let b := edge (slot 2 1); let c := edge (slot 15 1)-edge (slot 9 1)
    let L (x y z : ℤ) := x • a+y • b+z • c
    (∃ e : Symbols ≃ₗ[ℚ] (Fin 6 → ℚ),∀ x,x∈lattice ↔ ∃ u : Fin 6 → ℤ,e x=fun j => (u j:ℚ)) ∧
    (∀ x,x∈cycles ↔ ∃! v : Fin 3 → ℤ,x=L (v 0) (v 1) (v 2)) ∧
    (∀ i,let (c,d) := row i
      T₂ (edge i)=([slot c (2*d),slot (2*c) d,slot (2*c) (c+d),slot (c+d) (2*d)].map edge).sum) ∧
    T₂ a=(-2:ℤ) • a ∧ T₂ b=b+2 • c ∧ T₂ c=(-2:ℤ) • c ∧
    (∀ i j k : ℤ,(T₂ (L i j k)=(-2:ℤ) • L i j k ↔ j=0) ∧
      (T₂ (L i j k)=L i j k ↔ i=0 ∧ ∃ n : ℤ,j=3*n ∧ k=2*n)) ∧
    (∃ H : AddSubgroup (Fin 3 → ℤ),H.index=3 ∧ ∀ v,v∈H ↔ ∃ i j k : ℤ,v=![i,0,j]+k • ![0,3,2]) ∧
    (∀ d : ℤ,(∀ (v : Fin 3 → ℤ),∃ w : Fin 3 → ℤ,
      (fun j => (w j:ℚ))=(d:ℚ) • ![0,(v 1:ℚ),2*v 1/3]) ↔ (3:ℤ)∣d) ∧
    (∀ r s : ℤ,(∃ f : Polynomial ℤ,f.eval (-2)=r ∧ f.eval 1=s) ↔ (3:ℤ)∣s-r) ∧
    (∀ i,let (u,v,c,d) := liftRow i;
      boundary (edge i)=Pi.single (cusp u c) 1-Pi.single (cusp v d) 1) ∧
    (∀ i (u : ZMod 33),Nat.Coprime u.val 33 → slot (u*(row i).1) (u*(row i).2)=i) ∧
    (∀ i,let (u,v,c,d) := liftRow i; u*d-v*c=1 ∧ slot c d=i) ∧
    (∀ c d : ZMod 33,Nat.gcd (Nat.gcd c.val d.val) 33=1 →
      ∃ u : ZMod 33,Nat.Coprime u.val 33 ∧ (u*c,u*d)=row (slot c d)) := by
  refine ⟨⟨iso,memL⟩,base3,Tedge,op.1,op.2.1,op.2.2,spectrum,⟨_,idx,eigenSum⟩,?_,
    polOrder,bdEdge,uniqueRow,lifts,coverRows⟩
  intro d; constructor
  · intro h; obtain ⟨w,e⟩ := h ![0,1,0]; have t := congrFun e 2
    change (w 2:ℚ)=(d:ℚ)*(2*1/3) at t
    have q : 3*w 2=2*d := by exact_mod_cast (show (3:ℚ)*w 2=2*d by linarith)
    omega
  · rintro ⟨k,rfl⟩ v; use ![0,3*k*v 1,2*k*v 1]; funext j; fin_cases j <;> simp; ring

end MetaMathlibExt
