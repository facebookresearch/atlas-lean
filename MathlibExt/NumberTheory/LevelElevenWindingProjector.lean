/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Tactic

open Finset Submodule

namespace MetaMathlibExt
namespace ElevenWinding

/-- Primitive points of the projective line modulo 11, in the chosen order. -/
@[expose] public def row : Fin 12 → ZMod 11 × ZMod 11 :=
  ![(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1,
    10)]

/-- The order-two and order-three Manin substitutions on points of the projective line. -/
@[expose] public def turn : Fin 2 → Fin 12 → Fin 12 :=
  ![![1, 0, 11, 6, 8, 9, 3, 10, 4, 5, 7, 2], ![1, 11, 6, 8, 9, 3, 10, 4, 5, 7, 2, 0]]

private abbrev C (n : ℕ) := Fin n → ℤ
private def delta {n : ℕ} (i : Fin n) : C n := Pi.single i 1

/-- The two- and three-term relations on the twelve integral generators. -/
@[expose] public def relation (i : Fin 24) : Fin 12 → ℤ :=
  let j : Fin 12 := ⟨i.val % 12, Nat.mod_lt _ (by decide)⟩
  if i.val < 12 then Pi.single j 1 + Pi.single (turn 0 j) 1 else
    Pi.single j 1 + Pi.single (turn 1 j) 1 + Pi.single (turn 1 (turn 1 j)) 1

/-- The integral relative modular-symbol module in its Manin presentation. -/
public abbrev Symbols := (Fin 12 → ℤ) ⧸ span ℤ (Set.range relation)

/-- Three distinguished Manin generators in the quotient. -/
@[expose] public def base : Fin 3 → Fin 12 := ![1, 9, 10]

/-- The class of a single oriented Manin edge. -/
public def edge (i : Fin 12) : Symbols := Submodule.Quotient.mk (Pi.single i (1:ℤ))

private def points : Fin 12 → C 3 :=
  ![![-1, 0, 0], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1], ![0, -1, 1], ![0, -1, 0], ![0, 0, -1], ![0,
    0, -1], ![0, 1, -1], ![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
private def certificate : Fin 12 → Fin 24 → ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0,
    0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0,
    0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-1,
    0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-1, 0, -1, -1, 0, -1, 0, 0, 0, 0,
    0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private noncomputable def lin {n : ℕ} {M : Type*} [AddCommGroup M]
    (f : Fin n → M) : C n →ₗ[ℤ] M := ∑ i, (LinearMap.proj i).smulRight (f i)

private lemma lin_apply {n : ℕ} {M : Type*} [AddCommGroup M]
    (f : Fin n → M) (v : C n) : lin f v = ∑ i, v i • f i := by simp [lin]

private lemma lin_delta {n : ℕ} {M : Type*} [AddCommGroup M]
    (f : Fin n → M) (j : Fin n) : lin f (delta j) = f j := by
  rw [lin_apply]; simp [delta,Pi.single_apply]

private lemma lin_ext {n : ℕ} {M : Type*} [AddCommGroup M]
    {f g : C n →ₗ[ℤ] M} (h : ∀ i, f (delta i) = g (delta i)) : f=g := by
  apply (Pi.basisFun ℤ (Fin n)).ext
  simpa only [Pi.basisFun_apply,delta] using h

private lemma encode_rel : span ℤ (Set.range relation) ≤ LinearMap.ker (lin points) := by
  rw [span_le]; rintro _ ⟨i,rfl⟩; change lin points (relation i) = 0
  rw [lin_apply]
  exact (by decide +kernel : ∀ i : Fin 24, (∑ j, relation i j • points j) = 0) i

private lemma decomposes (i : Fin 12) : edge i = ∑ k, points i k • edge (base k) := by
  let Q := span ℤ (Set.range relation)
  change Q.mkQ (delta i) = ∑ k, points i k • Q.mkQ (delta (base k))
  simp_rw [← map_smul]; rw [← map_sum]
  apply (Submodule.Quotient.eq Q).mpr
  have cert := (by decide +kernel : ∀ i : Fin 12,
    delta i - (∑ k, points i k • delta (base k)) = ∑ j, certificate i j • relation j) i
  rw [cert]; exact Q.sum_mem fun j _ => Q.smul_mem _ (subset_span ⟨j,rfl⟩)

private noncomputable def basisEquiv : Symbols ≃ₗ[ℤ] C 3 := by
  let Q := span ℤ (Set.range relation)
  let f := Q.liftQ (lin points) encode_rel
  let g := lin (fun k => edge (base k))
  have f_edge (j : Fin 12) : f (edge j) = points j := lin_delta points j
  have fg : f.comp g = LinearMap.id := lin_ext (fun j => by
    change f (lin (fun k : Fin 3 => edge (base k)) (delta j))=delta j
    rw [lin_delta,f_edge]; exact (by decide +kernel : ∀ i : Fin 3, points (base i)=delta i) j)
  have gf : (g.comp f).comp Q.mkQ = Q.mkQ := lin_ext (fun j => by
    change g (f (edge j))=edge j
    rw [f_edge,lin_apply]; exact (decomposes j).symm)
  exact LinearEquiv.ofLinearMap f g fg (by
    apply LinearMap.ext; intro q
    obtain ⟨a,rfl⟩ := Q.mkQ_surjective q
    exact LinearMap.congr_fun gf a)

private lemma basis_edge (j : Fin 12) : basisEquiv (edge j) = points j := lin_delta points j

local instance primeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩
private abbrev F := ZMod 11
/-- Index of a primitive projective row modulo eleven. -/
public def slot (c d : ZMod 11) : Fin 12 :=
  letI modulusPrime : Fact (Nat.Prime 11) := ⟨by decide⟩
  if c=0 then 0 else ⟨(d/c).val+1,by have h := ZMod.val_lt (d/c); omega⟩

private lemma standard (i : Fin 12) : slot (row i).1 (row i).2=i := by revert i; decide +kernel
private lemma projective : ∀ a b c d : F, a*d-b*c=1 →
    ∃ u : F, u≠0 ∧ row (slot c d) = (u*c,u*d) := by decide +kernel
private lemma substitutions : ∀ i : Fin 12, let (c,d) := row i
    slot d (-c) = turn 0 i ∧ slot (c+d) (-c)=turn 1 i := by decide +kernel

/-- The four determinant-two Heilbronn summands on a single Manin generator. -/
public def images (i : Fin 12) : List (Fin 12) :=
  let (c,d) := row i
  [slot c (2*d),slot (2*c) d,slot (2*c) (c+d),slot (c+d) (2*d)]

private def imagePoint (i : Fin 12) : C 3 := ((images i).map points).sum
private def matrix (i : Fin 3) := imagePoint (base i)
private lemma data : matrix = ![![3,0,-1],![0,-2,0],![0,0,-2]] := by decide +kernel
private lemma respects : ∀ i : Fin 12, imagePoint i=∑ j, points i j • matrix j := by decide +kernel

/-- The determinant-two Hecke endomorphism on the integral Manin quotient. -/
public noncomputable def hecke : Symbols →ₗ[ℤ] Symbols :=
  (basisEquiv.symm.toLinearMap.comp (lin matrix)).comp basisEquiv.toLinearMap

private lemma image_edge (i : Fin 12) : hecke (edge i)=((images i).map edge).sum := by
  apply basisEquiv.injective
  change basisEquiv (basisEquiv.symm (lin matrix (basisEquiv (edge i))))=_
  rw [LinearEquiv.apply_symm_apply,basis_edge,lin_apply,←respects]
  simp only [map_list_sum,List.map_map,Function.comp_def,basis_edge,imagePoint]

/-- A vertex of a Farey path is represented by its primitive numerator and denominator. -/
public abbrev Vertex := ℤ × ℤ

private def det (u v : Vertex) := v.1*u.2-u.1*v.2

/-- Sum an oriented chain of adjacent Farey vertices. -/
public def walk : List Vertex → Symbols
  | u::v::rest => edge (slot v.2 ((det u v)*u.2)) + walk (v::rest)
  | _ => 0

private def walkCoord : List Vertex → C 3
  | u::v::rest => points (slot v.2 ((det u v)*u.2)) + walkCoord (v::rest)
  | _ => 0

private lemma read_walk (l : List Vertex) : basisEquiv (walk l)=walkCoord l := by
  match l with
  | [] => simp [walk,walkCoord]
  | [_] => simp [walk,walkCoord]
  | u::v::ls => rw [walk,walkCoord,map_add,basis_edge,read_walk (v::ls)]

private def unimod : List Vertex → Bool
  | u::v::ls => (det u v).natAbs==1 && unimod (v::ls)
  | _ => true

/-- The winding path, two cuspidal paths, and their transforms. -/
@[expose] public def paths : Fin 7 → List Vertex :=
  ![[(0,1),(1,0)],[(-1,7),(0,1)],[(-1,5),(0,1)],[(-2,5),(-1,2),(0,1)],
    [(-1,10),(0,1)],[(2,5),(1,2)],[(1,2),(0,1),(1,0)]]

private lemma paths_data : (∀ i, unimod (paths i)=true) ∧
    walkCoord ∘ paths =
      ![![-1,0,0],![0,1,-1],![0,0,-1],![0,-1,2],![0,0,0],![0,1,0],![-1,0,1]] := by
  decide +kernel

private def rational (v : C 3) : Fin 3 → ℚ := fun j => v j
private def T {R : Type*} [CommRing R] (v : Fin 3 → R) : Fin 3 → R :=
  ![3*v 0,-2*v 1,-v 0-2*v 2]

private lemma eqT (x : Symbols) : basisEquiv (hecke x) = T (basisEquiv x) := by
  change basisEquiv (basisEquiv.symm (lin matrix (basisEquiv x))) = _
  rw [LinearEquiv.apply_symm_apply,lin_apply,data]
  funext i; fin_cases i <;> simp [T,Fin.sum_univ_three] <;> ring

/-- The rational spectral projection away from the eigenvalue three. -/
@[expose] public def project (v : Fin 3 → ℚ) : Fin 3 → ℚ :=
  (1/5:ℚ) • ((fun i => 3*v i) - ![3*v 0,-2*v 1,-v 0-2*v 2])

private lemma pi_formula (v : Fin 3 → ℚ) : project v=![0,v 1,v 2+v 0/5] := by
  funext j; fin_cases j <;> simp [project,Matrix.vecHead,Matrix.vecTail] <;> ring

private lemma denominator (d : ℤ) :
    (∃ w : C 3, rational w=(d:ℚ) • project (rational (basisEquiv (walk (paths 0))))) ↔ 5∣d := by
  have H : walkCoord (paths 0)=![-1,0,0] := congrFun paths_data.2 0
  rw [read_walk,H,pi_formula]
  constructor
  · rintro ⟨w,hw⟩
    have h := congrFun hw 2
    have hh : (w 2:ℚ) = (d:ℚ)*(-1/5:ℚ) := by simpa [rational] using h
    exact ⟨-w 2,by exact_mod_cast (show (d:ℚ)=5*(-(w 2:ℚ)) by linarith)⟩
  · rintro ⟨k,rfl⟩
    exact ⟨![0,0,-k],by funext j; fin_cases j <;> simp [rational]; ring⟩

end ElevenWinding

open ElevenWinding in
/-- **The denominator-five winding projector at level eleven.**
In the weight-two relative Manin module for level eleven, the integral path basis consists of the
Manin symbols $(1:0)$, $(1:8)$ and $(1:9)$. The determinant-two Hecke sum acts as three on the
boundary and as minus two on its kernel. The rational spectral projection onto the cuspidal part is
three minus the Hecke operator, divided by five. The projection of the path from zero to infinity
has exact order five modulo the integral cuspidal lattice.

Write a and b for the paths from −1/7 and −1/5 to zero. The fivefold projected winding path is
b. Doubling both endpoints of the paths in this relation gives different projections, b and
−a−b. In contrast the sum over all three determinant-two cosets gives −2b on both sides.
The winding relation is a relation after projection, not in the relative module.

Source: Kenneth Ribet and William Stein, *Lectures on Modular Forms and Hecke Operators* (2017),
[Examples 7.3.1 and 7.3.3, pp. 59–60](https://wstein.org/books/ribet-stein/main.pdf#page=68);
William Stein, *Modular Forms: A Computational Approach*,
[Example 8.34, pp. 149–150](https://wstein.org/books/modform/stein-modform.pdf#page=163).
The projector and its exact denominator follow from the integral relations. -/
public theorem the_denominator_five_winding_projector_at_level_eleven :
    ∃ E : Symbols ≃ₗ[ℤ] (Fin 3 → ℤ),
    (∀ i, E (edge (base i))=Pi.single i 1) ∧
    (∀ i, hecke (edge i)=((images i).map edge).sum) ∧
    (∀ x, E (hecke x) = ![3*E x 0,-2*E x 1,-E x 0-2*E x 2]) ∧
    (∀ v : Fin 3 → ℚ, project (project v)=project v ∧ (project v=v ↔ v 0=0)) ∧
    let w (j : Fin 7) := fun i => (E (walk (paths j)) i : ℚ)
    (∀ d : ℤ, (∃ z : Fin 3 → ℤ, (fun i => (z i:ℚ))=(d:ℚ) • project (w 0)) ↔ 5∣d) ∧
    (5:ℚ) • project (w 0) = w 2 ∧ project (w 3) = -w 1-w 2 ∧ w 2 ≠ project (w 3) ∧
    (5:ℚ) • project (w 0+w 0+w 6) = (-2:ℚ) • w 2 ∧
    project (w 3+w 4+w 5) = (-2:ℚ) • w 2 := by
  refine ⟨basisEquiv,fun i => (basis_edge _).trans ?_, image_edge,eqT,?_,denominator,?_⟩
  · exact (by decide +kernel : ∀ i : Fin 3, points (base i)=delta i) i
  · intro v; simp only [pi_formula]; constructor
    · funext j; fin_cases j <;> simp
    · constructor
      · intro h; exact (congrFun h 0).symm
      · intro h; funext j; fin_cases j <;> simp [h]
  · dsimp only; simp_rw [read_walk]
    have vals (i : Fin 7) := congrFun paths_data.2 i
    change ∀ i : Fin 7, walkCoord (paths i)=_ at vals
    simp only [vals,pi_formula]; decide +kernel

end MetaMathlibExt
