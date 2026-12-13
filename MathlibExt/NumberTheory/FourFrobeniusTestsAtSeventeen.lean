/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.GaloisRepresentation
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SeventeenCharacters
open Matrix
/-- The source and quotient of the exceptional rational seventeen-isogeny. -/
@[expose] public def E (dual : Bool) : WeierstrassCurve ℚ := if dual then ⟨1,0,1,-3041,
    64278⟩ else ⟨1,0,1,-190891,-36002922⟩
private def rhs {p : ℕ} (x : ZMod p) := x^3-190891*x-36002922
/-- Cardinality of the ordinate fiber of y²+(x+1)y=x³−190891x−36002922. -/
public def fiberSize (p : ℕ) [NeZero p] (x : ZMod p) := (Finset.univ.filter
    (fun y => y^2+(x+1)*y=rhs x)).card
/-- The good-reduction trace obtained by counting rational points. -/
public def trace (p : ℕ) [NeZero p] : ℤ := (p:ℤ) - ∑ x : ZMod p,(fiberSize p x:ℤ)
private def disc {p : ℕ} (x : ZMod p) := (x+1)^2+4*rhs x
private def fast {p : ℕ} [NeZero p] (x : ZMod p) : ℤ :=
  if disc x=0 then 1 else if (disc x)^(p/2)=1 then 2 else 0
private lemma fiber (p : ℕ) [hp : Fact p.Prime] (odd : p ≠ 2) (x : ZMod p) :
    (fiberSize p x:ℤ)=fast x := by
  have hn : (2:ZMod p)≠0 := by
    intro h; have dv := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact odd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp dv)
  let e : {y : ZMod p // y^2+(x+1)*y=rhs x} ≃ {v : ZMod p // v^2=disc x} := {
    toFun := fun y => ⟨2*y.val+x+1,by dsimp [disc]; linear_combination 4*y.prop⟩
    invFun := fun v => ⟨(v.val-x-1)/2,by
      have z := v.prop; dsimp [disc] at z; field_simp [hn]; linear_combination z⟩
    left_inv := fun y => Subtype.ext (by dsimp; field_simp [hn]; ring)
    right_inv := fun v => Subtype.ext (by dsimp; field_simp [hn]; ring) }
  have eq := Fintype.card_congr e; simp only [Fintype.card_subtype] at eq
  have cr := legendreSym.card_sqrts p odd ((disc x).val:ℤ)
  have cv : (((disc x).val:ℤ):ZMod p)=disc x := by simp
  rw [cv,Set.toFinset_ofPred] at cr
  rw [fiberSize,eq,cr]; unfold fast; split
  · rename_i h; rw [(legendreSym.eq_zero_iff p _).mpr (cv.trans h)]; norm_num
  · rename_i h; split
    · rename_i hy
      have sq : IsSquare (((disc x).val : ℤ) : ZMod p) := by
        rw [cv]; exact (ZMod.euler_criterion p h).mpr hy
      rw [(legendreSym.eq_one_iff p (by rwa [cv])).mpr sq]; norm_num
    · rename_i hy
      rw [(legendreSym.eq_neg_one_iff p).mpr (by rw [cv,ZMod.euler_criterion p h]; exact hy)]
      norm_num
private lemma traceEq (p : ℕ) [Fact p.Prime] (odd : p ≠ 2) : trace p =
    (p:ℤ)-∑ x : ZMod p, fast x := by
  unfold trace; simp_rw [fiber p odd]
private local instance prm103 : Fact (Nat.Prime 103) := ⟨by norm_num⟩
private local instance prm137 : Fact (Nat.Prime 137) := ⟨by norm_num⟩
private local instance prm307 : Fact (Nat.Prime 307) := ⟨by norm_num⟩
private local instance prm641 : Fact (Nat.Prime 641) := ⟨by norm_num⟩
private lemma traces : trace 103=0 ∧ trace 137=0 ∧ trace 307=0 ∧ trace 641= -9 := by
  rw [traceEq _ (by decide),traceEq _ (by decide),traceEq _ (by decide),traceEq _ (by decide)]
  decide +kernel
public abbrev F := ZMod 17
public abbrev GroupAt := (Matrix (Fin 2) (Fin 2) F)ˣ
@[expose] public local instance prime : Fact (Nat.Prime 17) := ⟨by decide⟩
private def un (m n : Matrix (Fin 2) (Fin 2) F) (e : m * n = 1
    ∧ n * m = 1) : GroupAt := ⟨m, n, e.1, e.2⟩
private def d1 (dual : Bool) := if dual then un !![11,0;0,2] !![14,0;0,9] (by decide +kernel)
    else un !![2,0;0,11] !![9,0;0,14] (by decide +kernel)
private def d2 (dual : Bool) := if dual then un !![13,0;0,4] !![4,0;0,13] (by decide +kernel)
    else un !![4,0;0,13] !![13,0;0,4] (by decide +kernel)
private def t := un !![1,1;0,1] !![1,16;0,1] (by decide +kernel)
private def gs (b : Bool) : Fin 3→GroupAt := ![d1 b,d2 b,t]
/-- The two finite image subgroups for the isogenous curves. -/
public def H (b : Bool) := Subgroup.closure (Set.range (gs b))
private abbrev Diag := Fin 16 × Fin 4
private def a (d : Diag) : F := 2^d.1.val*4^d.2.val
private def c (d : Diag) : F := 11^d.1.val*13^d.2.val
private def first (b : Bool) (d : Diag) := if b then c d else a d
private def last (b : Bool) (d : Diag) := if b then a d else c d
private lemma nz (b : Bool) (d : Diag) : first b d≠0 ∧ last b d≠0 := (by decide +kernel : ∀ b
    d,first b d≠0 ∧ last b d≠0) b d
private noncomputable def tab (b : Bool) (v : Diag × F) : GroupAt :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![first b v.1,v.2;0,last b v.1]
      (by rw [Matrix.det_fin_two_of]; simpa using mul_ne_zero (nz b v.1).1 (nz b v.1).2)
private lemma diagPow (b : Bool) (d : Diag) : ((d1 b)^d.1.val*(d2 b)^d.2.val).val=!![first b
    d,0;0,last b d] :=
  (by decide +kernel : ∀ b (d : Diag),((d1 b)^d.1.val*(d2 b)^d.2.val).val=!![first b d,0;0,
    last b d]) b d
private lemma upper (u : F) : (t^u.val).val=!![1,u;0,1] := (by decide +kernel : ∀ u : F,
    (t^u.val).val=!![1,u;0,1]) u
private lemma mem (b : Bool) (v : Diag × F) : tab b v ∈ H b := by
  have gen (i : Fin 3) : gs b i∈H b := Subgroup.subset_closure ⟨i,rfl⟩
  let d := v.1; let u := v.2/first b d
  have eq : tab b v=d1 b^d.1.val*d2 b^d.2.val*t^u.val := by
    apply Units.ext; rw [Units.val_mul,diagPow,upper]; ext i j
    fin_cases i <;> fin_cases j <;> simp [tab,Matrix.mul_apply,Fin.sum_univ_two,u,d]
    field_simp [(nz b v.1).1]
  rw [eq]; exact (H b).mul_mem ((H b).mul_mem ((H b).pow_mem (gen 0) _) ((H b).pow_mem
    (gen 1) _)) ((H b).pow_mem (gen 2) _)
private lemma addDiag (b : Bool) (d e : Diag) : first b (d+e)=first b d*first b e ∧ last b
    (d+e)=last b d*last b e :=
  (by decide +kernel : ∀ b (d e : Diag),first b (d+e)=first b d*first b e ∧ last b
    (d+e)=last b d*last b e) b d e
private lemma normal (b : Bool) : (H b:Set GroupAt)=Set.range (tab b) := by
  ext g; constructor
  · intro h
    have m : g∈Submonoid.closure (Set.range (gs b)) := Subgroup.closure_toSubmonoid_of_finite
      (s:=Set.range (gs b)) ▸ h
    clear h; induction m using Submonoid.closure_induction_right with
    | one => exact ⟨((0,0),0),(by decide +kernel : ∀ b,tab b ((0,0),0)=1) b⟩
    | mul_right x _ y hy ih =>
      obtain ⟨j,rfl⟩ := hy; obtain ⟨⟨d,u⟩,rfl⟩ := ih
      have gen := (by decide +kernel : ∀ b (j : Fin 3),∃ w : Fin 3, gs b j=tab b (![(((1,
        0):Diag),0),((0,1),0),((0,0),1)] w)) b j
      obtain ⟨k,e⟩ := gen; let v : Diag×F := ![(((1,0):Diag),0),((0,1),0),((0,0),1)] k
      change gs b j=tab b v at e; rw [e]
      refine ⟨(d+v.1,first b d*v.2+u*last b v.1),?_⟩; apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [tab,Matrix.mul_apply,Fin.sum_univ_two,
        (addDiag b d v.1).1,(addDiag b d v.1).2]
  · rintro ⟨i,rfl⟩; exact mem b i

private lemma size (b : Bool) : Nat.card (H b)=1088 := by
  have inj : Function.Injective (tab b) := by
    rintro ⟨d,u⟩ ⟨e,v⟩ eq; have vals := congrArg Units.val eq
    have firstEq := congrFun (congrFun vals 0) 0; have lastEq := congrFun (congrFun vals 1) 1
    have same := (by decide +kernel : ∀ b (d e : Diag),first b d=first b e →
      last b d=last b e → d=e) b d e firstEq lastEq
    exact Prod.ext same (congrFun (congrFun vals 0) 1)
  change Nat.card (H b:Set GroupAt)=1088
  rw [normal,Nat.card_range_of_injective inj,Nat.card_prod,Nat.card_prod,Nat.card_fin,
    Nat.card_fin,Nat.card_zmod]
private lemma idx (b : Bool) : (H b).index=72 := by
  have h := (H b).index_mul_card; rw [size] at h
  have c : Nat.card GroupAt=78336 := by
    rw [Matrix.card_GL_field (𝔽:=F) 2,ZMod.card,Fin.prod_univ_two]; decide
  rw [c] at h; exact Nat.eq_of_mul_eq_mul_right (by decide) h
public abbrev Vec := F × F
private def mv (g : GroupAt) (v : Vec) : Vec := (g.val 0 0*v.1+g.val 0 1*v.2,
    g.val 1 0*v.1+g.val 1 1*v.2)
/-- The orbit on all nonzero torsion points, not just their cyclic subgroups. -/
public def orb (b : Bool) (v : Vec) := Set.range (fun g : H b => mv g.val v)
private def computed (b : Bool) (v : Vec) := Finset.univ.image (fun i : Diag×F =>
    (first b i.1*v.1+i.2*v.2,last b i.1*v.2))
private lemma table (b : Bool) (v : Vec) : orb b v=(computed b v:Set Vec) := by
  ext q; simp only [orb,Set.mem_range,computed,Finset.mem_coe,Finset.mem_image,
    Finset.mem_univ,true_and]; constructor
  · rintro ⟨g,rfl⟩; have h : g.val∈(H b:Set GroupAt) := g.prop; rw [normal] at h; obtain ⟨i,e⟩ := h
    refine ⟨i,?_⟩; rw [←e]; simp [mv,tab]
  · rintro ⟨i,rfl⟩; exact ⟨⟨tab b i,mem b i⟩,by simp [mv,tab]⟩
/-- The nonzero-vector orbit decomposition for the two images. -/
public def Orbits := (orb false (0, 1)).ncard = 272 ∧ (orb false (1, 0)).ncard = 8 ∧ (orb false (3,
    0)).ncard = 8 ∧
  (orb true (1, 0)).ncard = 16 ∧ (orb true (0, 1)).ncard = 136 ∧ (orb true (0, 3)).ncard = 136 ∧
  (∀ v : Vec,v≠0 ↔ v∈orb false (0,1) ∨ v∈orb false (1,0) ∨ v∈orb false (3,0)) ∧
  (∀ v : Vec,v≠0 ↔ v∈orb true (1,0) ∨ v∈orb true (0,1) ∨ v∈orb true (0,3))
-- Normalize the images of all 1088 matrices on these representatives.
set_option maxRecDepth 8192 in
private lemma orbs : Orbits := by
  unfold Orbits; simp only [table,Set.ncard_coe_finset,Finset.mem_coe]; decide +kernel
public abbrev U := (ZMod 320)ˣ
private def u103 : U := ⟨103,87,by decide +kernel,by decide +kernel⟩
private def u137 : U := ⟨137,313,by decide +kernel,by decide +kernel⟩
private def u307 : U := ⟨307,123,by decide +kernel,by decide +kernel⟩
private def logs (i : Fin 320) : ℕ × ℕ × ℕ :=
  (![![(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 2, 9), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 2, 4)],
    ![(0, 0, 0), (0, 0, 10), (0, 0, 0), (0, 3, 13), (0, 0, 0), (1, 3, 5), (0, 0, 0), (0, 0, 0)],
    ![(0, 0, 0), (0, 3, 6), (0, 0, 0), (0, 3, 11), (0, 0, 0), (1, 0, 5), (0, 0, 0), (1, 0, 4)],
    ![(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 2, 3), (0, 0, 0), (1, 0, 7), (0, 0, 0), (1, 1, 0)],
    ![(0, 0, 0), (0, 1, 14), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 3, 11), (0, 0, 0), (1, 1, 6)],
    ![(0, 0, 0), (0, 2, 14), (0, 0, 0), (0, 0, 3), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 0, 6)],
    ![(0, 0, 0), (0, 2, 8), (0, 0, 0), (0, 1, 7), (0, 0, 0), (1, 1, 3), (0, 0, 0), (0, 0, 0)],
    ![(0, 0, 0), (0, 1, 12), (0, 0, 0), (0, 1, 5), (0, 0, 0), (1, 2, 11), (0, 0, 0), (1, 2, 14)],
    ![(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 13), (0, 0, 0), (1, 2, 13), (0, 0, 0), (1, 3, 10)],
    ![(0, 0, 0), (0, 3, 12), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 1, 9), (0, 0, 0), (1, 3, 0)],
    ![(0, 0, 0), (0, 0, 4), (0, 0, 0), (0, 2, 5), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 2, 0)],
    ![(0, 0, 0), (0, 0, 14), (0, 0, 0), (0, 3, 9), (0, 0, 0), (1, 3, 9), (0, 0, 0), (0, 0, 0)],
    ![(0, 0, 0), (0, 3, 10), (0, 0, 0), (0, 3, 7), (0, 0, 0), (1, 0, 9), (0, 0, 0), (1, 0, 0)],
    ![(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 2, 15), (0, 0, 0), (1, 0, 11), (0, 0, 0), (1, 1, 12)],
    ![(0, 0, 0), (0, 1, 2), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 3, 15), (0, 0, 0), (1, 1, 2)],
    ![(0, 0, 0), (0, 2, 2), (0, 0, 0), (0, 0, 15), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 0, 2)],
    ![(0, 0, 0), (0, 2, 12), (0, 0, 0), (0, 1, 3), (0, 0, 0), (1, 1, 7), (0, 0, 0), (0, 0, 0)],
    ![(0, 0, 0), (0, 1, 0), (0, 0, 0), (0, 1, 1), (0, 0, 0), (1, 2, 15), (0, 0, 0), (1, 2, 10)],
    ![(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 9), (0, 0, 0), (1, 2, 1), (0, 0, 0), (1, 3, 6)],
    ![(0, 0, 0), (0, 3, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 1, 13), (0, 0, 0), (1, 3, 12)],
    ![(0, 0, 0), (0, 0, 8), (0, 0, 0), (0, 2, 1), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 2, 12)],
    ![(0, 0, 0), (0, 0, 2), (0, 0, 0), (0, 3, 5), (0, 0, 0), (1, 3, 13), (0, 0, 0), (0, 0, 0)],
    ![(0, 0, 0), (0, 3, 14), (0, 0, 0), (0, 3, 3), (0, 0, 0), (1, 0, 13), (0, 0, 0), (1, 0, 12)],
    ![(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 2, 11), (0, 0, 0), (1, 0, 15), (0, 0, 0), (1, 1, 8)],
    ![(0, 0, 0), (0, 1, 6), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 3, 3), (0, 0, 0), (1, 1, 14)],
    ![(0, 0, 0), (0, 2, 6), (0, 0, 0), (0, 0, 11), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 0, 14)],
    ![(0, 0, 0), (0, 2, 0), (0, 0, 0), (0, 1, 15), (0, 0, 0), (1, 1, 11), (0, 0, 0), (0, 0, 0)],
    ![(0, 0, 0), (0, 1, 4), (0, 0, 0), (0, 1, 13), (0, 0, 0), (1, 2, 3), (0, 0, 0), (1, 2, 6)],
    ![(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 5), (0, 0, 0), (1, 2, 5), (0, 0, 0), (1, 3, 2)],
    ![(0, 0, 0), (0, 3, 4), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 1, 1), (0, 0, 0), (1, 3, 8)],
    ![(0, 0, 0), (0, 0, 12), (0, 0, 0), (0, 2, 13), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 2, 8)],
    ![(0, 0, 0), (0, 0, 6), (0, 0, 0), (0, 3, 1), (0, 0, 0), (1, 3, 1), (0, 0, 0), (0, 0, 0)],
    ![(0, 0, 0), (0, 3, 2), (0, 0, 0), (0, 3, 15), (0, 0, 0), (1, 0, 1), (0, 0, 0), (1, 0, 8)],
    ![(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 2, 7), (0, 0, 0), (1, 0, 3), (0, 0, 0), (1, 1, 4)],
    ![(0, 0, 0), (0, 1, 10), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 3, 7), (0, 0, 0), (1, 1, 10)],
    ![(0, 0, 0), (0, 2, 10), (0, 0, 0), (0, 0, 7), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 0, 10)],
    ![(0, 0, 0), (0, 2, 4), (0, 0, 0), (0, 1, 11), (0, 0, 0), (1, 1, 15), (0, 0, 0), (0, 0, 0)],
    ![(0, 0, 0), (0, 1, 8), (0, 0, 0), (0, 1, 9), (0, 0, 0), (1, 2, 7), (0, 0, 0), (1, 2, 2)],
    ![(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 1), (0, 0, 0), (1, 2, 9), (0, 0, 0), (1, 3, 14)],
    ![(0, 0, 0), (0, 3, 8), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 1, 5), (0, 0, 0), (1, 3,
      4)]] : Fin 40→Fin 8→ℕ × ℕ × ℕ) ⟨i.val/8,by omega⟩ ⟨i.val%8,by omega⟩
private lemma generators (u : U) : ∃ a b c : ℕ,u=u103^a*u137^b*u307^c := by
  let i : Fin 320 := ⟨u.val.val,u.val.val_lt⟩; let z := logs i
  have prime := ZMod.val_coe_unit_coprime u
  refine ⟨z.1,z.2.1,z.2.2,Units.ext ?_⟩
  have table := (by decide +kernel : ∀ j : Fin 320,j.val.Coprime 320 →
    (j.val:ZMod 320)=(u103.val)^(logs j).1*u137.val^(logs j).2.1*u307.val^(logs j).2.2) i prime
  simpa only [z,i,Units.val_mul,Units.val_pow_eq_pow_val,ZMod.natCast_zmod_val] using table
/-- The characteristic equation at a good prime, for an eigenvalue in the base field. -/
public def root (p : ℕ) [NeZero p] (d : F) := d^2-(trace p:F)*d+(p:F)=0
private lemma rootsAt (i : Fin 4) (v : F) : let p : Fin 4→ℕ := ![103,137,307,641]
    let n := p i; let _nn : NeZero n := ⟨(by decide +kernel : ∀ j : Fin 4,p j≠0) i⟩
    root n v ↔ (if i=3 then v=2 ∨ v=6 else v=4 ∨ v=13) := by
  dsimp only; fin_cases i
  · change v^2-(trace 103:F)*v+103=0 ↔ (v=4 ∨ v=13)
    rw [traces.1]; exact (by decide +kernel : ∀ v : F,v^2-(0)*v+103=0 ↔ (v=4 ∨ v=13)) v
  · change v^2-(trace 137:F)*v+137=0 ↔ (v=4 ∨ v=13)
    rw [traces.2.1]; exact (by decide +kernel : ∀ v : F,v^2-(0)*v+137=0 ↔ (v=4 ∨ v=13)) v
  · change v^2-(trace 307:F)*v+307=0 ↔ (v=4 ∨ v=13)
    rw [traces.2.2.1]; exact (by decide +kernel : ∀ v : F,v^2-(0)*v+307=0 ↔ (v=4 ∨ v=13)) v
  · change v^2-(trace 641:F)*v+641=0 ↔ (v=2 ∨ v=6)
    rw [traces.2.2.2]; exact (by decide +kernel : ∀ v : F,v^2-(-9)*v+641=0 ↔ (v=2 ∨ v=6)) v

/-- The residual character unramified away from 2 and 5, factored through units mod 320. -/
public abbrev Aux := U →* Fˣ
private lemma character (χ : Aux) (a : Fin 16) (h1 : root 103 (χ u103).val) (h2 : root 137
    (χ u137).val)
    (h3 : root 307 (χ u307).val) (h4 : root 641 ((641 : F) ^ a.val)) (bound :
      ((641 : F) ^ a.val) ^ 8 = 1) :
    a=6 ∧ Nat.card χ.range=4 := by
  have p1 := (rootsAt 0 _).mp h1; have p2 := (rootsAt 1 _).mp h2; have p3 := (rootsAt 2 _).mp h3
  have p4 := (rootsAt 3 _).mp h4
  have exp := (by decide +kernel : ∀ a : Fin 16,((641:F)^a.val=2 ∨ (641:F)^a.val=6) →
    ((641:F)^a.val)^8=1 → a=6) a p4 bound
  refine ⟨exp,?_⟩
  let S := {v : Fˣ | v^4=1}
  have power4 (v : Fˣ) (h : v.val=4 ∨ v.val=13) : v^4=1 := (by decide +kernel : ∀ v : Fˣ,
    (v.val=4 ∨ v.val=13) → v^4=1) v h
  have eq : (χ.range:Set Fˣ)=S := by
    ext v; constructor
    · rintro ⟨u,rfl⟩; obtain ⟨r,s,t,h⟩ := generators u; rw [h]; change χ (_*_ *_)^4=1
      rw [map_mul,map_mul,map_pow,map_pow,map_pow,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul]
      rw [Nat.mul_comm r,Nat.mul_comm s,Nat.mul_comm t,pow_mul,pow_mul,pow_mul,power4 _ p1,
        power4 _ p2,power4 _ p3]; simp
    · intro v4
      obtain ⟨k,h⟩ := (by decide +kernel : ∀ x y : Fˣ,(x.val=4 ∨ x.val=13) → y^4=1 →
        ∃ k : Fin 4,x^k.val=y) (χ u103) v p1 v4
      exact ⟨u103^k.val,by rw [map_pow,h]⟩
  change Nat.card (χ.range:Set Fˣ)=4; rw [eq,Nat.card_eq_fintype_card]; decide +kernel

/-- The four trace tests imposed on the two characters by Frobenius. -/
public def Tests (χ : Aux) (a : Fin 16) := root 103 (χ u103).val ∧ root 137 (χ u137).val ∧
    root 307 (χ u307).val ∧ root 641 ((641:F)^a.val) ∧ ((641:F)^a.val)^8=1
/-- The projective action in affine slope coordinates. -/
public def lin (g : GroupAt) (z : Option F) : Option F :=
  let v : Vec := z.elim (0,1) (fun x => (1,x)); let w := mv g v
  if w.1=0 then none else some (w.2/w.1)
/-- The stable kernel line and its complementary orbit of seventeen lines. -/
public def CyclicLines (b : Bool) := (∀ g ∈ H b, lin g (some 0) = some 0) ∧
    Set.range (fun g : H b => lin g.val none)={z : Option F | z≠some 0}
private lemma lineData (b : Bool) : CyclicLines b := by
  constructor
  · intro g m; change g∈(H b:Set GroupAt) at m; rw [normal] at m; obtain ⟨v,rfl⟩ := m
    simp [lin,mv,tab,(nz b v.1).1]
  · ext z; constructor
    · rintro ⟨g,rfl⟩; have m : g.val∈(H b:Set GroupAt) := g.prop; rw [normal] at m
      obtain ⟨v,e⟩ := m; change lin g.val none≠some 0; rw [←e]
      simp [lin,mv,tab,(nz b v.1).2]
    · intro z0
      have h := (by decide +kernel : ∀ b (z : Option F),z≠some 0 → ∃ u : F,lin (tab b ((0,0),
        u)) none=z) b z z0
      obtain ⟨u,h⟩ := h; exact ⟨⟨_,mem b ((0,0),u)⟩,h⟩
end SeventeenCharacters
open SeventeenCharacters

/-- **Four Frobenius tests distinguish the characters of a seventeen-isogeny.**
For E: y²+xy+y=x³−190891x−36002922 the j-invariant is −882216989/131072. Its isogenous
partner E′: y²+xy+y=x³−3041x+64278 has j=−297756989/2. At 103,137,307,641 the point counts
give Frobenius traces 0,0,0,−9. At the first three primes the mod-17 eigenvalues are 4 and −4,
both of order four; at 641 they are 2 and 6, the sixth and eleventh powers of 641 mod 17.
For the kernel character ωᵃχ, with ω cyclotomic, use the conductor bound that χ factors
through the units modulo 320 and the bound that the kernel character has order dividing eight.
The first three primes generate all 128 units. Their characteristic equations and the test
at 641 force a=6 and the image of χ to have order four. These conclusions are not assumptions.

For E the classified generators are $\begin{pmatrix}2&0\\0&11\end{pmatrix}$,
$\begin{pmatrix}4&0\\0&-4\end{pmatrix}$ and $\begin{pmatrix}1&1\\0&1\end{pmatrix}$;
for E′ interchange the diagonal entries in the first two. Both groups have order 1088,
index 72 and cyclic-line orbit sizes 1 and 17. The nonzero-vector orbit lengths distinguish
them: 8,8,272 for E and 16,136,136 for E′.

Source: D. Zywina, *On the possible images of the mod ℓ representations associated to elliptic
curves over ℚ*, [Theorem 1.10(i), p. 9](https://arxiv.org/pdf/1508.07660#page=9) and
[§4.7, pp. 30–31](https://arxiv.org/pdf/1508.07660#page=30), gives the curve identification,
ramification and kernel-character bounds. The traces and finite groups are computed here. -/
public theorem four_frobenius_tests_distinguish_the_characters_of_a_seventeen_isogeny
    (χ : Aux) (a : Fin 16) (tests : Tests χ a)
    (r : Bool → Field.absoluteGaloisGroup ℚ →* GroupAt)
    (e : ∀ b, torsionPts (E b) 17 ≃ₗ[F] (Fin 2 → F))
    (_coords : ∀ b σ v, e b (galLinearMap (E b) 17 σ v) = (r b σ).val.mulVec (e b v))
    (image : ∀ b, (r b).range = H b) :
    trace 103=0 ∧ trace 137=0 ∧ trace 307=0 ∧ trace 641= -9 ∧ a=6 ∧ Nat.card χ.range=4 ∧
    (∀ b,Nat.card (r b).range=1088 ∧ (r b).range.index=72 ∧ CyclicLines b) ∧ Orbits ∧
    (E false).c₄^3/(E false).Δ= -882216989/131072 ∧ (E true).c₄^3/(E true).Δ= -297756989/2 := by
  obtain ⟨u,v⟩ := character χ a tests.1 tests.2.1 tests.2.2.1 tests.2.2.2.1 tests.2.2.2.2
  exact ⟨traces.1,traces.2.1,traces.2.2.1,traces.2.2.2,u,v,fun b => by
      rw [image]; exact ⟨size b,idx b,lineData b⟩,orbs,by decide +kernel,by decide +kernel⟩
end MetaMathlibExt
