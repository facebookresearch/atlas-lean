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
public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.Tactic

namespace MetaMathlibExt
namespace TranslatedHeckeSymbols
open Submodule

/-- Integral numerator and denominator columns for determinant-one lifts of the projective pairs. -/
@[expose] public def liftRow : Fin 38 → ℤ × ℤ × ℤ × ℤ :=
  ![(1, 0, 0, 1), (0, -1, 1, 0), (0, -1, 1, 1), (0, -1, 1, 2), (0, -1, 1, 3), (0, -1, 1, 4),
    (0, -1, 1, 5), (0, -1, 1, 6), (0, -1, 1, 7), (0, -1, 1, 8), (0, -1, 1, 9), (0, -1, 1, 10),
    (0, -1, 1, 11), (0, -1, 1, 12), (0, -1, 1, 13), (0, -1, 1, 14), (0, -1, 1, 15), (0, -1, 1,
    16), (0, -1, 1, 17), (0, -1, 1, 18), (0, -1, 1, 19), (0, -1, 1, 20), (0, -1, 1, 21), (0, -1,
    1, 22), (0, -1, 1, 23), (0, -1, 1, 24), (0, -1, 1, 25), (0, -1, 1, 26), (0, -1, 1, 27), (0,
    -1, 1, 28), (0, -1, 1, 29), (0, -1, 1, 30), (0, -1, 1, 31), (0, -1, 1, 32), (0, -1, 1, 33),
    (0, -1, 1, 34), (0, -1, 1, 35), (0, -1, 1, 36)]
/-- Bottom row of a lift, reduced modulo the level. -/
public def row (i : Fin 38) : ZMod 37 × ZMod 37 :=
  ((liftRow i).2.2.1,(liftRow i).2.2.2)
private def raw (c d : ZMod 37) := if d=0 then 37 else (c*d⁻¹).val
private def lookup : Fin 38 → Fin 38 :=
  ![0, 2, 20, 26, 29, 16, 32, 17, 15, 34, 27, 28, 35, 21, 9, 6, 8, 25, 36, 3, 14, 31, 33, 30,
    18, 4, 11, 12, 5, 24, 22, 7, 23, 10, 13, 19, 37, 1]
/-- Index of a primitive row under the usual projective unit scaling. -/
public def slot (c d : ZMod 37) : Fin 38 := lookup ⟨raw c d % 38,Nat.mod_lt _ (by decide)⟩
private def normFactor (c d : ZMod 37) : ZMod 37 :=
  let v := liftRow (slot c d); ((v.1:ZMod 37)*d-(v.2.1:ZMod 37)*c)⁻¹
private lemma coverRows : ∀ c d : ZMod 37, Nat.gcd (Nat.gcd c.val d.val) 37=1 →
    let (a,b) := row (slot c d); ∃ u : ZMod 37,Nat.Coprime u.val 37 ∧ (u*c,u*d)=(a,b) := by
  intro c d h; exact ⟨normFactor c d,(by decide +kernel : ∀ c d : ZMod 37,
    Nat.gcd (Nat.gcd c.val d.val) 37=1 → let u := normFactor c d
      Nat.Coprime u.val 37 ∧ (u*c,u*d)=row (slot c d)) c d h⟩
private lemma uniqueRow : ∀ i (u : ZMod 37),Nat.Coprime u.val 37 →
    slot (u*(row i).1) (u*(row i).2)=i := by decide +kernel
private lemma lifts : ∀ i,let (a,b,c,d) := liftRow i; a*d-b*c=1 ∧ slot c d=i := by decide +kernel
private def shifts : Fin 38 → Fin 3 → Fin 38 :=
  ![![1, 1, 0], ![0, 37, 1], ![37, 19, 37], ![19, 13, 36], ![13, 10, 35], ![10, 23, 34], ![23,
    7, 33], ![7, 22, 32], ![22, 24, 31], ![24, 5, 30], ![5, 12, 29], ![12, 11, 28], ![11, 4,
    27], ![4, 18, 26], ![18, 30, 25], ![30, 33, 24], ![33, 31, 23], ![31, 14, 22], ![14, 3, 21],
    ![3, 36, 20], ![36, 25, 19], ![25, 8, 18], ![8, 6, 17], ![6, 9, 16], ![9, 21, 15], ![21, 35,
    14], ![35, 28, 13], ![28, 27, 12], ![27, 34, 11], ![34, 15, 10], ![15, 17, 9], ![17, 32, 8],
    ![32, 16, 7], ![16, 29, 6], ![29, 26, 5], ![26, 20, 4], ![20, 2, 3], ![2, 0, 2]]
private lemma moves : ∀ i,let (c,d) := row i
    slot (-d) c=shifts i 0 ∧ slot (-c-d) c=shifts i 1 ∧ slot (-c) d=shifts i 2 := by
  decide +kernel
private abbrev Word (n : ℕ) := List (ℤ × Fin n)
private def evaluate {n : ℕ} {M : Type*} [AddCommGroup M] (v : Fin n → M) (w : Word n) : M :=
  (w.map fun t => t.1 • v t.2).sum
private lemma evalMap {n : ℕ} {M G : Type*} [AddCommGroup M] [AddCommGroup G]
    (f : M →+ G) (v : Fin n → M) (w : Word n) : f (evaluate v w)=evaluate (f ∘ v) w := by
  simp [evaluate,map_list_sum,List.map_map,Function.comp_def]
private def relWord (k : Fin 114) : Word 38 :=
  let i : Fin 38 := ⟨k.val / 3,by omega⟩
  if k.val % 3=0 then [(1,i),(1,shifts i 0)] else if k.val % 3=1 then
    [(1,i),(1,shifts i 1),(1,shifts (shifts i 1) 1)] else [(1,i),(-1,shifts i 2)]
private def δ {n : ℕ} (i : Fin n) : Fin n → ℚ := Pi.single i 1
/-- Manin two- and three-term relations, with equal conjugate symbols, on the projective pairs. -/
public def relation (k : Fin 114) : Fin 38 → ℚ := evaluate δ (relWord k)
/-- Rational relative Manin symbols, before imposing the cusp boundary. -/
public abbrev Symbols := (Fin 38 → ℚ) ⧸ span ℚ (Set.range relation)
/-- The class of an oriented projective row. -/
public def edge (i : Fin 38) : Symbols := Submodule.Quotient.mk (δ i)
/-- Image of the integral generators in the rational relative presentation. -/
public def lattice : Submodule ℤ Symbols := span ℤ (Set.range edge)
private def co : Fin 38 → Fin 3 → ℤ :=
  ![![0, 0, 1], ![0, 0, -1], ![0, 0, 0], ![0, -2, 0], ![0, -1, 0], ![0, -1, 0], ![-1, -1, 0],
    ![0, 0, 0], ![-1, -1, 0], ![-1, 0, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 0], ![0, 1, 0], ![0,
    -1, 0], ![1, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 1, 0], ![0, 2, 0], ![0, 2, 0], ![0, 1, 0],
    ![1, 1, 0], ![1, 1, 0], ![1, 0, 0], ![0, -1, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 0], ![0, 1,
    0], ![-1, 0, 0], ![-1, -1, 0], ![0, 0, 0], ![-1, -1, 0], ![0, -1, 0], ![0, -1, 0], ![0, -2,
    0], ![0, 0, 0]]
private def frame : Fin 3 → Word 38 :=
  ![[(1, 15)], [(1, 21)], [(1, 0)]]
private def cert : Fin 38 → Word 114 :=
  ![[], [(1, 0)], [(1, 0), (-1, 1), (1, 6)], [(6, 10), (-6, 12), (6, 13), (-6, 15), (6, 16),
    (-6, 18), (6, 19), (-3, 21), (-6, 24), (12, 25), (-6, 26), (-12, 27), (6, 29), (-6, 33), (2,
    34), (-6, 42), (6, 43), (-6, 51)], [(6, 13), (-6, 15), (6, 16), (-6, 18), (6, 19), (-3, 21),
    (-6, 24), (6, 25), (-6, 27), (-6, 33), (2, 34)], [(2, 16), (-2, 18), (2, 19), (-1, 21), (-2,
    24), (2, 25), (-2, 27)], [(2, 19), (-1, 21), (-2, 24), (2, 25), (-2, 27), (2, 29), (2, 45)],
    [(1, 21)], [(1, 25), (-1, 27), (1, 29), (1, 45)], [(1, 29), (1, 45)], [(2, 15), (-2, 16),
    (2, 18), (-2, 19), (1, 21), (2, 24), (-2, 25), (2, 27)], [(1, 34)], [(3, 33), (-1, 34)],
    [(6, 12), (-6, 13), (6, 15), (-6, 16), (6, 18), (-6, 19), (3, 21), (6, 24), (-6, 25), (6,
    27), (6, 33), (-2, 34)], [(1, 25), (-1, 26), (-1, 27), (1, 29), (1, 43), (-1, 51)], [],
    [(-2, 19), (2, 20), (1, 21), (2, 24), (-2, 25), (2, 27), (-2, 29), (-2, 45), (2, 48)], [(-1,
    25), (1, 26), (1, 27), (-1, 29), (-1, 45), (1, 51)], [(-1, 25), (1, 26), (1, 27), (-1, 29),
    (1, 42), (-1, 43), (1, 51)], [(6, 9), (-6, 10), (6, 12), (-6, 13), (6, 15), (-6, 16), (6,
    18), (-6, 19), (3, 21), (6, 24), (-12, 25), (6, 26), (12, 27), (-6, 29), (6, 33), (-2, 34),
    (6, 42), (-6, 43), (6, 51)], [(6, 9), (-6, 10), (6, 12), (-6, 13), (6, 15), (-6, 16), (6,
    18), (-6, 19), (3, 21), (6, 24), (-12, 25), (6, 26), (12, 27), (-6, 29), (6, 33), (-2, 34),
    (6, 42), (-6, 43), (6, 51), (-6, 59)], [], [(1, 24), (-1, 25), (1, 27), (-1, 29), (-1, 45)],
    [(2, 18), (-2, 19), (1, 21), (2, 24), (-2, 25), (2, 27), (-2, 29), (-2, 45)], [(1, 27), (-1,
    29), (-1, 45)], [(1, 25), (-1, 26), (-1, 27), (1, 29), (1, 43), (-1, 44), (-1, 51)], [(6,
    12), (-6, 13), (6, 15), (-6, 16), (6, 18), (-6, 19), (3, 21), (6, 24), (-6, 25), (6, 27),
    (6, 33), (-2, 34), (-6, 41)], [(3, 33), (-1, 34), (-3, 38)], [(1, 34), (-3, 35)], [(2, 15),
    (-2, 16), (2, 18), (-2, 19), (1, 21), (2, 24), (-2, 25), (2, 27), (-2, 32)], [(1, 45)], [(1,
    25), (-1, 26), (-1, 27), (1, 29), (1, 45)], [(1, 21), (-2, 23)], [(2, 19), (-2, 20), (-1,
    21), (-2, 24), (2, 25), (-2, 27), (2, 29), (2, 45)], [(2, 16), (-2, 17), (-2, 18), (2, 19),
    (-1, 21), (-2, 24), (2, 25), (-2, 27)], [(6, 13), (-6, 14), (-6, 15), (6, 16), (-6, 18), (6,
    19), (-3, 21), (-6, 24), (6, 25), (-6, 27), (-6, 33), (2, 34)], [(-6, 0), (6, 1), (-6, 6),
    (6, 7), (-6, 9), (6, 10), (-6, 12), (6, 13), (-6, 15), (6, 16), (-6, 18), (6, 19), (-3, 21),
    (-6, 24), (12, 25), (-6, 26), (-12, 27), (6, 29), (-6, 33), (2, 34), (-6, 42), (6, 43), (-6,
    51)], [(-1, 0), (1, 1)]]
private def den : Fin 38 → ℤ :=
  ![1, 1, 1, 6, 6, 2, 2, 2, 1, 1, 2, 3, 3, 6, 1, 1, 2, 1, 1, 6, 6, 1, 1, 2, 1, 1, 6, 3, 3, 2,
    1, 1, 2, 2, 2, 6, 6, 1]
private def castV {n : ℕ} (v : Fin n → ℤ) (i : Fin n) : ℚ := v i
private noncomputable def lin {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : Fin n → M) : (Fin n → ℚ) →ₗ[ℚ] M := ∑ i, (LinearMap.proj i).smulRight (f i)
private lemma lin_apply {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : Fin n → M) (v : Fin n → ℚ) : lin f v=∑ i,v i • f i := by simp [lin]
private lemma lin_δ {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : Fin n → M) (j : Fin n) : lin f (δ j)=f j := by
  rw [lin_apply]; simp [δ,Pi.single_apply]
private lemma coRel (k : Fin 114) : evaluate (castV ∘ co) (relWord k)=0 := by
  exact (by decide +kernel : ∀ j : Fin 114,evaluate (castV ∘ co) (relWord j)=0) k
set_option maxRecDepth 4096 in
private noncomputable def forward : Symbols →ₗ[ℚ] (Fin 3 → ℚ) :=
  (span ℚ (Set.range relation)).liftQ (lin (castV ∘ co)) (by
    apply span_le.mpr; rintro _ ⟨k,rfl⟩
    change lin (castV ∘ co) (relation k)=0
    unfold relation
    change (lin (castV ∘ co)).toAddMonoidHom (evaluate δ (relWord k))=0
    rw [evalMap]; change evaluate (fun j => lin (castV ∘ co) (δ j)) (relWord k)=0
    simp_rw [lin_δ]; exact coRel k)
private def gen (i : Fin 3) := evaluate edge (frame i)
private lemma readEdge (i : Fin 38) : forward (edge i)=castV (co i) := lin_δ _ i
private lemma readGen (k : Fin 3) : forward (gen k)=δ k := by
  change forward.toAddMonoidHom (evaluate edge (frame k))=_; rw [evalMap]
  change evaluate (fun j => forward (edge j)) (frame k)=_; simp_rw [readEdge]
  exact (by decide +kernel : ∀ i : Fin 3,evaluate (fun j => castV (co j)) (frame i)=δ i) k
private def dense (i : Fin 38) : Fin 38 → ℚ :=
  ∑ k,co i k • evaluate δ (frame k)
private lemma decomposes (i : Fin 38) : edge i=∑ k,co i k • gen k := by
  let Q := span ℚ (Set.range relation)
  have e : den i • (δ i-dense i)=evaluate relation (cert i) :=
    (by decide +kernel : ∀ j : Fin 38,den j • (δ j-dense j)=evaluate relation (cert j)) i
  have sub : evaluate relation (cert i)∈Q := list_sum_mem (fun t ht => by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
    exact Q.toAddSubgroup.zsmul_mem (subset_span ⟨t.2,rfl⟩) t.1)
  have d : (den i:ℚ)≠0 := by exact_mod_cast (by decide +kernel : ∀ j : Fin 38,den j≠0) i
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
private noncomputable def iso : Symbols ≃ₗ[ℚ] (Fin 3 → ℚ) := by
  let Q := span ℚ (Set.range relation); let g := lin gen
  have fg : forward.comp g=LinearMap.id := lin_ext fun i => by
    change forward (lin gen (δ i))=δ i; rw [lin_δ,readGen]
  have gf : (g.comp forward).comp Q.mkQ=Q.mkQ := lin_ext fun i => by
    change lin gen (forward (edge i))=edge i; rw [readEdge,lin_apply,decomposes i]
    apply Finset.sum_congr rfl; intro j _; exact Int.cast_smul_eq_zsmul ℚ _ _
  exact LinearEquiv.ofLinearMap forward g fg (by
    apply LinearMap.ext; intro z; obtain ⟨v,rfl⟩ := Q.mkQ_surjective z
    exact LinearMap.congr_fun gf v)
private lemma isoEdge (i : Fin 38) : iso (edge i)=castV (co i) := readEdge i
private lemma memL (x : Symbols) : x∈lattice ↔ ∃ a : Fin 3 → ℤ,iso x=castV a := by
  let A := AddMonoidHom.mk' (castV (n:=3)) (fun x y => by ext j; simp [castV])
  constructor
  · intro h; have inc : lattice≤(A.range.comap iso.toAddEquiv.toAddMonoidHom).toIntSubmodule := by
      apply span_le.mpr; rintro _ ⟨i,rfl⟩; exact ⟨co i,(isoEdge i).symm⟩
    obtain ⟨a,h⟩ := inc h; exact ⟨a,h.symm⟩
  · rintro ⟨a,e⟩; have g (i : Fin 3) : gen i∈lattice := by
      change (List.map _ (frame i)).sum∈lattice
      apply list_sum_mem; intro y hy; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact lattice.smul_mem _ (subset_span ⟨v.2,rfl⟩)
    have eq : x=∑ i,a i • gen i := by
      apply iso.injective; rw [e,map_sum]
      simp only [map_zsmul,show ∀ i,iso (gen i)=δ i from readGen]
      funext j; simp [δ,Pi.single_apply,castV,Finset.sum_apply,zsmul_eq_mul]
    exact eq ▸ lattice.sum_mem (fun i _ => lattice.smul_mem _ (g i))

/-- Cusp of a primitive numerator and denominator at this level. -/
public def cusp (_a c : ℤ) : Fin 2 :=
  if c%37=0 then 1 else 0
private def bdVec (i : Fin 38) : Fin 2 → ℚ :=
  let (a,b,c,d) := liftRow i; δ (cusp a c)-δ (cusp b d)
private def cols : Fin 3 → Fin 2 → ℤ :=
  ![![0, 0], ![0, 0], ![-1, 1]]
private def recov : Fin 1 → Fin 2 → ℤ :=
  ![![0, 1]]
/-- Boundary sending each oriented symbol to its final cusp minus its initial cusp. -/
public noncomputable def boundary : Symbols →ₗ[ℚ] (Fin 2 → ℚ) :=
  (lin (fun i => castV (cols i))).comp iso.toLinearMap
private lemma bdEdge (i : Fin 38) : boundary (edge i)=bdVec i := by
  change lin (fun k => castV (cols k)) (iso (edge i))=bdVec i; rw [isoEdge,lin_apply]
  exact (by decide +kernel : ∀ i : Fin 38,
    (∑ k,castV (co i) k • castV (cols k))=bdVec i) i
private lemma recover (v : Fin 3 → ℚ) (j : Fin 1) :
    v ⟨2+j.val,by omega⟩=∑ i,(recov j i:ℚ)*lin (fun k => castV (cols k)) v i := by
  rw [lin_apply]; fin_cases j; simp [recov,cols,castV,Fin.sum_univ_succ]
private lemma bdKer (x : Symbols) : boundary x=0 ↔ ∀ j : Fin 1,iso x ⟨2+j.val,by omega⟩=0 := by
  constructor
  · intro h j; rw [recover (iso x) j]; change (∑ i,(recov j i:ℚ)*boundary x i)=_; simp [h]
  intro h; change lin (fun k => castV (cols k)) (iso x)=0; rw [lin_apply]; funext j
  have h2 : iso x 2=0 := h 0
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
    · obtain ⟨j,hj⟩ : ∃ j : Fin 1,i.val=2+j.val := ⟨⟨i.val-2,by omega⟩,by dsimp; omega⟩
      rw [show i=(⟨2+j.val,by omega⟩ : Fin 3) from Fin.ext hj]; exact zero j
  · rintro ⟨a,e⟩; constructor
    · use fun i => if h : i.val<2 then a ⟨i.val,h⟩ else 0
      rw [e]; funext i; by_cases h : i.val<2 <;> simp [castV,h]
    · intro j; rw [e]; simp only [dite_eq_right (by omega : ¬2+j.val<2)]
private lemma frameCoord (i : Fin 3) : iso (gen i)=δ i := readGen i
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
private def hrows (i : Fin 38) : List (Fin 38) :=
  let (c,d) := row i; [slot c (2*d),slot (2*c) d,slot (2*c) (c+d),slot (c+d) (2*d)]
private def tCols : Fin 3 → Fin 3 → ℤ :=
  ![![-2, 0, 0], ![0, 0, 0], ![0, -2, 3]]
/-- The four determinant-two summands on the relative symbol module. -/
public noncomputable def T₂ : Symbols →ₗ[ℚ] Symbols :=
  (iso.symm.toLinearMap.comp (lin (fun j => castV (tCols j)))).comp iso.toLinearMap
private lemma Tedge (i : Fin 38) : T₂ (edge i)=((hrows i).map edge).sum := by
  apply iso.injective; change iso (iso.symm (lin _ (iso (edge i))))=_
  rw [LinearEquiv.apply_symm_apply,isoEdge,lin_apply]
  simp only [map_list_sum,List.map_map,Function.comp_def,isoEdge]
  exact (by decide +kernel : ∀ j : Fin 38, (∑ k,castV (co j) k • castV (tCols k))=
    ((hrows j).map (fun i => castV (co i))).sum) i
private lemma Tgen (j : Fin 3) : iso (T₂ (gen j))=castV (tCols j) := by
  change iso (iso.symm (lin (fun i => castV (tCols i)) (iso (gen j))))=_
  rw [LinearEquiv.apply_symm_apply,frameCoord,lin_δ]

/-- The eight primes used for the finite comparison. -/
@[expose] public def prime : Fin 8 → ℕ := ![2,3,5,7,11,13,17,19]
/-- Coordinates of the two traces in prime order. -/
@[expose] public def tracePair : Fin 8 → ℤ × ℤ :=
  ![(-2,0),(-3,1),(-2,0),(-1,-1),(-5,3),(-2,-4),(0,6),(0,2)]
/-- Coordinates of the translated cusp differences in the cusp basis. -/
@[expose] public def difference : Fin 8 → ℤ × ℤ :=
  ![(-5,-1),(-7,-1),(-8,-2),(-9,-3),(-17,-3),(-16,-6),(-18,-4),(-20,-6)]
private abbrev Vertex := ℤ × ℤ
private def steps : ℕ → ℤ → ℤ → Vertex → Vertex → List Vertex
  | 0,_,_,_,_ => []
  | k+1,n,d,u,v => if d=0 then [] else
    let q := n/d; let w := (q*v.1+u.1,q*v.2+u.2)
    w::steps k d (n%d) v w
/-- Continued-fraction path from infinity to a cusp; the finite endpoint checks certify
that sixteen Euclidean steps suffice for every cusp used here. -/
public def path (n d : ℤ) : List (ℤ × ℤ) := (1,0)::steps 16 n d (0,1) (1,0)
private def det (u v : Vertex) : ℤ := v.1*u.2-u.1*v.2
private def signedEdges (sign : ℤ) : List Vertex → Word 38
  | u::v::l => (sign,slot (det u v*v.2) u.2)::signedEdges sign (v::l)
  | _ => []
private def valid : List Vertex → Bool
  | u::v::l => (det u v).natAbs==1 && valid (v::l)
  | _ => true
/-- The two endpoints after the diagonal or upper-triangular determinant-p transform. -/
@[expose] public def segment (p : ℕ) (i : Fin 38) (r : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let (a,b,c,d) := liftRow i
  if r=p then ((p*b,d),(p*a,c)) else ((b+r*d,p*d),(a+r*c,p*c))
private def summand (p : ℕ) (i : Fin 38) (r : ℕ) : Word 38 :=
  let (u,v) := segment p i r
  signedEdges 1 (path v.1 v.2) ++ signedEdges (-1) (path u.1 u.2)
/-- Sum the prime determinant cusp transforms on one oriented relative symbol. -/
public def transform (p : ℕ) (i : Fin 38) : List (ℤ × Fin 38) :=
  (List.range (p+1)).flatMap (summand p i)
/-- The finite test for a path to reach its given cusp with only unimodular steps. -/
public def validPathTo (x y : ℤ) : Bool :=
  let l := path x y; let w := l.getLastD (0,0)
  valid l && (w.1*y==x*w.2) && !(w.1==0 && w.2==0)
private lemma pathsOK (n : Fin 8) : ∀ i : Fin 38,∀ r : Fin (prime n+1),
    let (u,v) := segment (prime n) i r.val
    validPathTo u.1 u.2=true ∧ validPathTo v.1 v.2=true := by
  fin_cases n <;> decide +kernel
private def M : Fin 8 → Fin 3 → Fin 3 → ℤ :=
  ![
  ![![-2,0,0],![0,0,0],![0,-2,3]],
  ![![-3,0,0],![0,1,0],![0,-2,4]],
  ![![-2,0,0],![0,0,0],![0,-4,6]],
  ![![-1,0,0],![0,-1,0],![0,-6,8]],
  ![![-5,0,0],![0,3,0],![0,-6,12]],
  ![![-2,0,0],![0,-4,0],![0,-12,14]],
  ![![0,0,0],![0,6,0],![0,-8,18]],
  ![![0,0,0],![0,2,0],![0,-12,20]]]
private def combine (n : Fin 8) (v : Fin 3 → ℤ) :=
  v 0 • M n 0 + v 1 • M n 1 + v 2 • M n 2
private def rowAction (n : Fin 8) (i : Fin 38) : Prop :=
  combine n (co i)=evaluate co (transform (prime n) i)
private lemma rowAction0 : ∀ i,rowAction 0 i := by unfold rowAction; decide +kernel
private lemma rowAction1 : ∀ i,rowAction 1 i := by unfold rowAction; decide +kernel
private lemma rowAction2 : ∀ i,rowAction 2 i := by unfold rowAction; decide +kernel
private lemma rowAction3 : ∀ i,rowAction 3 i := by unfold rowAction; decide +kernel
private lemma rowAction4 : ∀ i,rowAction 4 i := by unfold rowAction; decide +kernel
private lemma rowAction5 : ∀ i,rowAction 5 i := by unfold rowAction; decide +kernel
private lemma rowAction6 : ∀ i,rowAction 6 i := by unfold rowAction; decide +kernel
private lemma rowAction7 : ∀ i,rowAction 7 i := by unfold rowAction; decide +kernel
private lemma data (n : Fin 8) : ∀ i : Fin 38,
    combine n (co i)=evaluate co (transform (prime n) i) := by
  fin_cases n <;> first | exact rowAction0 | exact rowAction1 | exact rowAction2 | exact rowAction3
                        | exact rowAction4 | exact rowAction5 | exact rowAction6 | exact rowAction7
/-- The Hecke action on the relative Manin quotient for each of the eight primes. -/
public noncomputable def hecke (n : Fin 8) : Symbols →ₗ[ℚ] Symbols :=
  (iso.symm.toLinearMap.comp (lin (fun i => castV (M n i)))).comp iso.toLinearMap
private lemma act (n : Fin 8) (i : Fin 38) :
    hecke n (edge i)=evaluate edge (transform (prime n) i) := by
  let c := AddMonoidHom.mk' (castV (n:=3)) (fun u v => by funext k; simp [castV])
  apply iso.injective; change iso (iso.symm (lin _ (iso (edge i))))=iso.toAddMonoidHom _
  rw [LinearEquiv.apply_symm_apply,isoEdge,lin_apply,evalMap]
  change _=evaluate (fun i => iso (edge i)) _; simp_rw [isoEdge]
  change _=evaluate (c ∘ co) _; rw [←evalMap,←data n i]
  funext j; simp [c,Fin.sum_univ_three,combine,castV,zsmul_eq_mul]
private lemma onFrame (n : Fin 8) (i : Fin 3) : iso (hecke n (gen i))=castV (M n i) := by
  change iso (iso.symm (lin _ (iso (gen i))))=_; rw [LinearEquiv.apply_symm_apply,frameCoord,lin_δ]
private def A := edge (slot 8 1)
private def B := edge (slot 13 1)
private def v := edge (slot 0 1)-edge (slot 5 1)
private lemma bases : gen 0=A ∧ gen 1=B ∧ gen 2=edge (slot 0 1) := by
  refine ⟨?_,?_,?_⟩
  · rw [A,show slot 8 1=15 by decide +kernel]; change evaluate edge [(1,15)]=_; simp [evaluate]
  · rw [B,show slot 13 1=21 by decide +kernel]; change evaluate edge [(1,21)]=_; simp [evaluate]
  · rw [show slot 0 1=0 by decide +kernel]; change evaluate edge [(1,0)]=_; simp [evaluate]
private lemma cuspBasis (x : Symbols) : x∈cycles ↔ ∃! c : Fin 2 → ℤ,x=c 0 • A+c 1 • B := by
  rw [basisCycle]; have e (c : Fin 2 → ℤ) : (∑ i,c i • gen ⟨i.val,by omega⟩)=c 0 • A+c 1 • B := by
    rw [Fin.sum_univ_two]; change c 0 • gen 0+c 1 • gen 1=_; rw [bases.1,bases.2.1]
  simp only [e]
private lemma middle : edge (slot 2 1)=2 • B ∧ edge (slot 5 1)=A+B := by
  rw [←bases.1,←bases.2.1]; constructor <;> apply iso.injective
  · rw [isoEdge,map_nsmul,frameCoord]; decide +kernel
  · rw [isoEdge,map_add,frameCoord,frameCoord]; decide +kernel
private lemma eigen (n : Fin 8) :
    hecke n A=(tracePair n).1 • A ∧ hecke n B=(tracePair n).2 • B := by
  rw [←bases.1,←bases.2.1]; constructor <;> apply iso.injective <;>
    rw [onFrame,map_zsmul,frameCoord]
  · exact (by decide +kernel : ∀ j : Fin 8,castV (M j 0)=(tracePair j).1 • δ 0) n
  · exact (by decide +kernel : ∀ j : Fin 8,castV (M j 1)=(tracePair j).2 • δ 1) n
private lemma shifted (n : Fin 8) :
    (1+prime n) • v-hecke n v=(difference n).1 • A+(difference n).2 • B := by
  simp only [v,middle.2,←bases.1,←bases.2.1,←bases.2.2,map_sub,map_add]
  apply iso.injective; simp only [map_sub,map_nsmul,map_add,map_zsmul,frameCoord,onFrame]
  exact (by decide +kernel : ∀ i : Fin 8,
    (1+prime i) • (δ 2-(δ 0+δ 1))-(castV (M i 2)-(castV (M i 0)+castV (M i 1)))=
      (difference i).1 • δ 0+(difference i).2 • δ 1) n

private def W₁ : WeierstrassCurve ℤ := ⟨0,0,1,-1,0⟩
private def W₂ : WeierstrassCurve ℤ := ⟨0,1,1,-23,-50⟩
open WeierstrassCurve WeierstrassCurve.Affine
private lemma cardCurve (a b c : ℤ) (p : ℕ) [Fact p.Prime]
    (g : ¬(p : ℤ) ∣ (⟨0, a, 1, b, c⟩ : WeierstrassCurve ℤ).Δ) :
    let W : WeierstrassCurve ℤ := ⟨0,a,1,b,c⟩
    Nat.card (W⁄(ZMod p)).Point=Fintype.card {u : ZMod p × ZMod p //
      u.2^2+u.2=u.1^3+a*u.1^2+b*u.1+c}+1 := by
  let W : WeierstrassCurve ℤ := ⟨0,a,1,b,c⟩
  have el : (W⁄(ZMod p)).IsElliptic := by
    rw [isElliptic_iff]; change IsUnit ((W.map (Int.castRingHom (ZMod p))).Δ)
    rw [map_Δ,isUnit_iff_ne_zero]; exact fun e => g ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)
  change Nat.card (W⁄(ZMod p)).Point=_
  rw [Affine.natCard_point_eq_natCard_affineSolutions_add_one,←Nat.card_eq_fintype_card]
  congr 1; apply Nat.card_congr; apply Equiv.subtypeEquivRight
  intro xy; rw [equation_iff]; simp [W]
private lemma counts (n : Fin 8) :
    ((prime n+1:ℤ)-Nat.card (W₁⁄(ZMod (prime n))).Point,
     (prime n+1:ℤ)-Nat.card (W₂⁄(ZMod (prime n))).Point)=tracePair n := by
  let hp : Fact (prime n).Prime := ⟨(by decide +kernel : ∀ j, (prime j).Prime) n⟩
  have g₁ : ¬(prime n:ℤ)∣W₁.Δ := (by decide +kernel : ∀ j, ¬(prime j:ℤ)∣W₁.Δ) n
  have g₂ : ¬(prime n:ℤ)∣W₂.Δ := (by decide +kernel : ∀ j, ¬(prime j:ℤ)∣W₂.Δ) n
  have a := cardCurve 0 (-1) 0 (prime n) g₁
  have b := cardCurve 1 (-23) (-50) (prime n) g₂
  change Nat.card (W₁⁄(ZMod (prime n))).Point=_ at a
  change Nat.card (W₂⁄(ZMod (prime n))).Point=_ at b
  rw [a,b]; fin_cases n <;> decide +kernel
end TranslatedHeckeSymbols
open TranslatedHeckeSymbols WeierstrassCurve.Affine

/-- **Two Hecke lines detected by a translated cusp at level thirty-seven.**
In the plus Manin quotient on the 38 projective pairs modulo 37, the integral cuspidal lattice
has basis A=(8:1), B=(13:1). The path from 0 to 1/2 is 2B. In contrast, for the path v from
1/5 to infinity, the difference 3v−T₂v is −5A−B. In prime order 2,3,5,7,11,13,17,19 the
pairs of Hecke eigenvalues are (−2,0), (−3,1), (−2,0), (−1,−1), (−5,3), (−2,−4), (0,6),
(0,2). Applying 1+p−Tₚ to v gives both coordinates even when the two eigenvalues coincide.
The respective eigenvalues equal p+1 minus the point count, including infinity, of the curves
y²+y=x³−x and y²+y=x³+x²−23x−50 over the field with p elements.

Source: J. E. Cremona, *Algorithms for Modular Elliptic Curves*, second edition,
[Appendix to Chapter II, Example 3, pp. 58–60](https://johncremona.github.io/book/fulltext/examples.pdf#page=8).
The computation uses determinant-p cusp transforms and finite continued-fraction paths.
The point counts check only the eight primes specified, not analytic rank or modularity. -/
public theorem two_hecke_lines_detected_by_a_translated_cusp_at_level_thirty_seven :
    let a := edge (slot 8 1); let b := edge (slot 13 1); let v := edge (slot 0 1)-edge (slot 5 1)
    let E : WeierstrassCurve ℤ := ⟨0,0,1,-1,0⟩; let G : WeierstrassCurve ℤ := ⟨0,1,1,-23,-50⟩
    (∀ x,x∈cycles ↔ ∃! c : Fin 2 → ℤ,x=c 0 • a+c 1 • b) ∧ edge (slot 2 1)=2 • b ∧
    (∀ j,hecke j a=(tracePair j).1 • a ∧ hecke j b=(tracePair j).2 • b ∧
      (1+prime j) • v-hecke j v=(difference j).1 • a+(difference j).2 • b ∧
      ((prime j+1:ℤ)-Nat.card (E⁄(ZMod (prime j))).Point,
       (prime j+1:ℤ)-Nat.card (G⁄(ZMod (prime j))).Point)=tracePair j ∧
      (∀ i,hecke j (edge i)=((transform (prime j) i).map (fun z => z.1 • edge z.2)).sum) ∧
      ∀ i (r : Fin (prime j+1)),let (u,v) := TranslatedHeckeSymbols.segment (prime j) i r.val
        validPathTo u.1 u.2=true ∧ validPathTo v.1 v.2=true) ∧
    (∀ i,let (x,y,c,d) := liftRow i;
      boundary (edge i)=Pi.single (cusp x c) 1-Pi.single (cusp y d) 1) ∧
    (∀ i (u : ZMod 37),Nat.Coprime u.val 37 → slot (u*(row i).1) (u*(row i).2)=i) ∧
    (∀ i,let (x,y,c,d) := liftRow i; x*d-y*c=1 ∧ slot c d=i) ∧
    (∀ c d : ZMod 37,Nat.gcd (Nat.gcd c.val d.val) 37=1 →
      ∃ u : ZMod 37,Nat.Coprime u.val 37 ∧ (u*c,u*d)=row (slot c d)) := by
  refine ⟨cuspBasis,middle.1,fun j => ⟨(eigen j).1,(eigen j).2,shifted j,counts j,act j,?_⟩,
    bdEdge,uniqueRow,lifts,coverRows⟩
  exact pathsOK j

end MetaMathlibExt
