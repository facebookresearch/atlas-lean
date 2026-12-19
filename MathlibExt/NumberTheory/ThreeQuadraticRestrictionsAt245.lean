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
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace Ternary245
open Matrix
public abbrev F := ZMod 3
public abbrev Mat := Matrix (Fin 2) (Fin 2) F
public abbrev GroupAt := Matˣ
public abbrev Vec := Fin 2 → F
public abbrev GG := Field.absoluteGaloisGroup ℚ
@[expose] public local instance prime : Fact (Nat.Prime 3) := ⟨by decide⟩
private def unit (x y : Mat) (h : x * y = 1 ∧ y * x = 1) : GroupAt := ⟨x, y, h.1, h.2⟩
private def grp {m : ℕ} (gs : Fin m → GroupAt) := Subgroup.closure (Set.range gs)
private def word {m : ℕ} (gs : Fin m → GroupAt) (w : List (Fin m)) := (w.map gs).prod
private lemma wordMem {m : ℕ} (gs : Fin m → GroupAt) (w : List (Fin m)) : word gs w ∈ grp gs := by
  induction w with
  | nil => exact (grp gs).one_mem
  | cons j w h => exact (grp gs).mul_mem (Subgroup.subset_closure ⟨j,rfl⟩) h
private lemma enumerate {n m : ℕ} [NeZero n] (gs : Fin m → GroupAt) (f : Fin n → GroupAt)
    (w : Fin n → List (Fin m)) (step : Fin n → Fin m → Fin n) (one : f 0 = 1)
    (reach : ∀ i, f i = word gs (w i)) (next : ∀ i j, f i * gs j = f (step i j)) :
    (grp gs:Set GroupAt)=Set.range f := by
  ext g; constructor
  · intro hg; have mem : g∈Submonoid.closure (Set.range gs) :=
      Subgroup.closure_toSubmonoid_of_finite (s:=Set.range gs) ▸ hg
    clear hg; induction mem using Submonoid.closure_induction_right with
    | one => exact ⟨0,one⟩
    | mul_right x _ y hy ih =>
      obtain ⟨j,rfl⟩ := hy; obtain ⟨i,rfl⟩ := ih; exact ⟨step i j,(next i j).symm⟩
  · rintro ⟨i,rfl⟩; rw [reach]; exact wordMem gs _
private noncomputable def enumEquiv {n : ℕ} (H : Subgroup GroupAt) (f : Fin n → GroupAt)
    (eq : (H : Set GroupAt) = Set.range f) (inj : Function.Injective f) : Fin n ≃ H :=
  Equiv.ofBijective (fun i => ⟨f i,by change f i∈(H:Set GroupAt); rw [eq]; exact ⟨i,rfl⟩⟩) ⟨
    fun _ _ h => inj (congrArg Subtype.val h),by
      intro g; have m : g.val∈(H:Set GroupAt) := g.prop; rw [eq] at m
      obtain ⟨i,h⟩ := m; exact ⟨i,Subtype.ext h⟩⟩
private lemma ambient : Nat.card GroupAt=48 := by
  rw [Matrix.card_GL_field (𝔽:=F) 2,ZMod.card,Fin.prod_univ_two]; decide
private def HG0 : GroupAt := unit !![1, 2; 1, 1] !![2, 2; 1, 2] (by decide +kernel)
private def HG1 : GroupAt := unit !![1, 0; 0, 2] !![1, 0; 0, 2] (by decide +kernel)
private def HGs : Fin 2→GroupAt := ![HG0, HG1]
/-- The full ternary image. -/
public def H := grp HGs
private def HW : Fin 16 → List (Fin 2) :=
  ![[],
    [0],
    [1],
    [0, 0],
    [0, 1],
    [1, 0],
    [0, 0, 0],
    [0, 0, 1],
    [0, 1, 0],
    [1, 0, 0],
    [0, 0, 0, 0],
    [0, 0, 1, 0],
    [0, 1, 0, 0],
    [1, 0, 0, 1],
    [0, 0, 0, 0, 0],
    [0, 1, 0, 0, 1]]
private def HT (i : Fin 16) := word HGs (HW i)
private def HStep : Fin 16 → Fin 2→Fin 16 :=
  ![![1, 2],
    ![3, 4],
    ![5, 0],
    ![6, 7],
    ![8, 1],
    ![9, 6],
    ![10, 5],
    ![11, 3],
    ![12, 10],
    ![4, 13],
    ![14, 8],
    ![2, 14],
    ![7, 15],
    ![15, 9],
    ![13, 11],
    ![0, 12]]
private lemma HSet : (H:Set GroupAt)=Set.range HT :=
  enumerate HGs HT HW HStep (by decide +kernel) (fun _ => rfl) (by decide +kernel)
private lemma HInj : Function.Injective HT := by decide +kernel
private noncomputable def HE := enumEquiv H HT HSet HInj
private lemma HSize : Nat.card H=16 := (Nat.card_congr HE.symm).trans (Nat.card_fin _)
private lemma HIndex : H.index=3 := by
  have h := H.index_mul_card; rw [HSize,ambient] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide) h
private def C8G0 : GroupAt := unit !![1, 2; 1, 1] !![2, 2; 1, 2] (by decide +kernel)
private def C8Gs : Fin 1→GroupAt := ![C8G0]
/-- The cyclic Cartan restriction. -/
public def C8 := grp C8Gs
private def C8W : Fin 8 → List (Fin 1) :=
  ![[],
    [0],
    [0, 0],
    [0, 0, 0],
    [0, 0, 0, 0],
    [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0]]
private def C8T (i : Fin 8) := word C8Gs (C8W i)
private def C8Step : Fin 8 → Fin 1→Fin 8 :=
  ![![1],
    ![2],
    ![3],
    ![4],
    ![5],
    ![6],
    ![7],
    ![0]]
private lemma C8Set : (C8:Set GroupAt)=Set.range C8T :=
  enumerate C8Gs C8T C8W C8Step (by decide +kernel) (fun _ => rfl) (by decide +kernel)
private lemma C8Inj : Function.Injective C8T := by decide +kernel
private noncomputable def C8E := enumEquiv C8 C8T C8Set C8Inj
private lemma C8Size : Nat.card C8=8 := (Nat.card_congr C8E.symm).trans (Nat.card_fin _)
private lemma C8Index : C8.index=6 := by
  have h := C8.index_mul_card; rw [C8Size,ambient] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide) h
private def Q8G0 : GroupAt := unit !![0, 1; 2, 0] !![0, 2; 1, 0] (by decide +kernel)
private def Q8G1 : GroupAt := unit !![1, 1; 1, 2] !![2, 2; 2, 1] (by decide +kernel)
private def Q8Gs : Fin 2→GroupAt := ![Q8G0, Q8G1]
/-- The determinant-one restriction. -/
public def Q8 := grp Q8Gs
private def Q8W : Fin 8 → List (Fin 2) :=
  ![[],
    [0],
    [1],
    [0, 0],
    [0, 1],
    [1, 0],
    [0, 0, 0],
    [0, 0, 1]]
private def Q8T (i : Fin 8) := word Q8Gs (Q8W i)
private def Q8Step : Fin 8 → Fin 2→Fin 8 :=
  ![![1, 2],
    ![3, 4],
    ![5, 3],
    ![6, 7],
    ![2, 6],
    ![7, 1],
    ![0, 5],
    ![4, 0]]
private lemma Q8Set : (Q8:Set GroupAt)=Set.range Q8T :=
  enumerate Q8Gs Q8T Q8W Q8Step (by decide +kernel) (fun _ => rfl) (by decide +kernel)
private lemma Q8Inj : Function.Injective Q8T := by decide +kernel
private noncomputable def Q8E := enumEquiv Q8 Q8T Q8Set Q8Inj
private lemma Q8Size : Nat.card Q8=8 := (Nat.card_congr Q8E.symm).trans (Nat.card_fin _)
private lemma Q8Index : Q8.index=6 := by
  have h := Q8.index_mul_card; rw [Q8Size,ambient] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide) h
private def D8G0 : GroupAt := unit !![0, 1; 2, 0] !![0, 2; 1, 0] (by decide +kernel)
private def D8G1 : GroupAt := unit !![1, 0; 0, 2] !![1, 0; 0, 2] (by decide +kernel)
private def D8Gs : Fin 2→GroupAt := ![D8G0, D8G1]
/-- The restriction to the product of the two quadratic characters. -/
public def D8 := grp D8Gs
private def D8W : Fin 8 → List (Fin 2) :=
  ![[],
    [0],
    [1],
    [0, 0],
    [0, 1],
    [1, 0],
    [0, 0, 0],
    [0, 0, 1]]
private def D8T (i : Fin 8) := word D8Gs (D8W i)
private def D8Step : Fin 8 → Fin 2→Fin 8 :=
  ![![1, 2],
    ![3, 4],
    ![5, 0],
    ![6, 7],
    ![2, 1],
    ![7, 6],
    ![0, 5],
    ![4, 3]]
private lemma D8Set : (D8:Set GroupAt)=Set.range D8T :=
  enumerate D8Gs D8T D8W D8Step (by decide +kernel) (fun _ => rfl) (by decide +kernel)
private lemma D8Inj : Function.Injective D8T := by decide +kernel
private noncomputable def D8E := enumEquiv D8 D8T D8Set D8Inj
private lemma D8Size : Nat.card D8=8 := (Nat.card_congr D8E.symm).trans (Nat.card_fin _)
private lemma D8Index : D8.index=6 := by
  have h := D8.index_mul_card; rw [D8Size,ambient] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide) h
private def C4G0 : GroupAt := unit !![0, 1; 2, 0] !![0, 2; 1, 0] (by decide +kernel)
private def C4Gs : Fin 1→GroupAt := ![C4G0]
/-- The common cyclic subgroup. -/
public def C4 := grp C4Gs
private def C4W : Fin 4 → List (Fin 1) :=
  ![[],
    [0],
    [0, 0],
    [0, 0, 0]]
private def C4T (i : Fin 4) := word C4Gs (C4W i)
private def C4Step : Fin 4 → Fin 1→Fin 4 :=
  ![![1],
    ![2],
    ![3],
    ![0]]
private lemma C4Set : (C4:Set GroupAt)=Set.range C4T :=
  enumerate C4Gs C4T C4W C4Step (by decide +kernel) (fun _ => rfl) (by decide +kernel)
private lemma C4Inj : Function.Injective C4T := by decide +kernel
private noncomputable def C4E := enumEquiv C4 C4T C4Set C4Inj
private lemma C4Size : Nat.card C4=4 := (Nat.card_congr C4E.symm).trans (Nat.card_fin _)
private lemma C4Index : C4.index=12 := by
  have h := C4.index_mul_card; rw [C4Size,ambient] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide) h

/-- The matrix signature: determinant, trace and dimension of the fixed subspace. -/
public def sig (g : GroupAt) : F×F×ℕ := (g.val.det,g.val.trace,
  if g=1 then 2 else if (g.val-1).det=0 then 1 else 0)
/-- The orbit of a torsion vector. -/
public def pts (H : Subgroup GroupAt) (v : Vec) := Set.range (fun g : H => g.val.val.mulVec v)
/-- Action on the projective line of slopes, including infinity. -/
public def line (g : GroupAt) (l : Option F) : Option F :=
  let v : Vec := l.elim ![0,1] (fun z => ![1,z]); let u := g.val.mulVec v
  if u 0=0 then none else some (u 1/u 0)
/-- The orbit of a cyclic isogeny kernel. -/
public def lines (H : Subgroup GroupAt) (l : Option F) := Set.range (fun g : H => line g.val l)
private lemma tabulate {I H X : Type*} [Fintype I] [DecidableEq X] (e : I ≃ H)
    (f : H → X) (g : I → X)
      (h : ∀ i, f (e i) = g i) : Set.range f = (Finset.univ.image g:Set X) := by
  ext x; simp only [Set.mem_range,Finset.mem_coe,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨u,rfl⟩; obtain ⟨i,rfl⟩ := e.surjective u; exact ⟨i,(h i).symm⟩
  · rintro ⟨i,rfl⟩; exact ⟨e i,h i⟩
private lemma tally {H : Subgroup GroupAt} {n : ℕ} (e : Fin n ≃ H) (f : Fin n → GroupAt)
    (he : ∀ i, (e i).val = f i) (P : GroupAt → Prop) [DecidablePred P] :
    Nat.card {g : H // P g.val}=(Finset.univ.filter (fun i => P (f i))).card := by
  let q := e.subtypeEquiv (p:=fun i => P (f i)) (q:=fun g => P g.val) (fun i => by rw [he])
  rw [←Nat.card_congr q,Nat.card_eq_fintype_card,Fintype.card_subtype]
private lemma HPts (v : Vec) : pts H v=(Finset.univ.image (fun i => (HT i).val.mulVec v):Set
    Vec) := tabulate HE _ _ (fun _ => rfl)
private lemma HLines (l : Option F) : lines H l=(Finset.univ.image (fun i => line
    (HT i) l):Set (Option F)) := tabulate HE _ _ (fun _ => rfl)
private lemma HSig : Set.range (fun g : H => sig g.val)=(Finset.univ.image (fun i => sig
    (HT i)):Set (F×F×ℕ)) := tabulate HE _ _ (fun _ => rfl)
private lemma HFreq (P : GroupAt → Prop) [DecidablePred P] : Nat.card {g : H // P
    g.val}=(Finset.univ.filter (fun i => P (HT i))).card := tally HE HT (fun _ => rfl) P
private lemma C8Pts (v : Vec) : pts C8 v=(Finset.univ.image (fun i => (C8T i).val.mulVec
    v):Set Vec) := tabulate C8E _ _ (fun _ => rfl)
private lemma C8Lines (l : Option F) : lines C8 l=(Finset.univ.image (fun i => line
    (C8T i) l):Set (Option F)) := tabulate C8E _ _ (fun _ => rfl)
private lemma C8Sig : Set.range (fun g : C8 => sig g.val)=(Finset.univ.image (fun i => sig
    (C8T i)):Set (F×F×ℕ)) := tabulate C8E _ _ (fun _ => rfl)
private lemma C8Freq (P : GroupAt → Prop) [DecidablePred P] : Nat.card {g : C8 // P
    g.val}=(Finset.univ.filter (fun i => P (C8T i))).card := tally C8E C8T (fun _ => rfl) P
private lemma Q8Pts (v : Vec) : pts Q8 v=(Finset.univ.image (fun i => (Q8T i).val.mulVec
    v):Set Vec) := tabulate Q8E _ _ (fun _ => rfl)
private lemma Q8Lines (l : Option F) : lines Q8 l=(Finset.univ.image (fun i => line
    (Q8T i) l):Set (Option F)) := tabulate Q8E _ _ (fun _ => rfl)
private lemma Q8Sig : Set.range (fun g : Q8 => sig g.val)=(Finset.univ.image (fun i => sig
    (Q8T i)):Set (F×F×ℕ)) := tabulate Q8E _ _ (fun _ => rfl)
private lemma Q8Freq (P : GroupAt → Prop) [DecidablePred P] : Nat.card {g : Q8 // P
    g.val}=(Finset.univ.filter (fun i => P (Q8T i))).card := tally Q8E Q8T (fun _ => rfl) P
private lemma D8Pts (v : Vec) : pts D8 v=(Finset.univ.image (fun i => (D8T i).val.mulVec
    v):Set Vec) := tabulate D8E _ _ (fun _ => rfl)
private lemma D8Lines (l : Option F) : lines D8 l=(Finset.univ.image (fun i => line
    (D8T i) l):Set (Option F)) := tabulate D8E _ _ (fun _ => rfl)
private lemma D8Sig : Set.range (fun g : D8 => sig g.val)=(Finset.univ.image (fun i => sig
    (D8T i)):Set (F×F×ℕ)) := tabulate D8E _ _ (fun _ => rfl)
private lemma D8Freq (P : GroupAt → Prop) [DecidablePred P] : Nat.card {g : D8 // P
    g.val}=(Finset.univ.filter (fun i => P (D8T i))).card := tally D8E D8T (fun _ => rfl) P
private lemma C4Pts (v : Vec) : pts C4 v=(Finset.univ.image (fun i => (C4T i).val.mulVec
    v):Set Vec) := tabulate C4E _ _ (fun _ => rfl)
private lemma C4Lines (l : Option F) : lines C4 l=(Finset.univ.image (fun i => line
    (C4T i) l):Set (Option F)) := tabulate C4E _ _ (fun _ => rfl)
private lemma C4Sig : Set.range (fun g : C4 => sig g.val)=(Finset.univ.image (fun i => sig
    (C4T i)):Set (F×F×ℕ)) := tabulate C4E _ _ (fun _ => rfl)
private lemma C4Freq (P : GroupAt → Prop) [DecidablePred P] : Nat.card {g : C4 // P
    g.val}=(Finset.univ.filter (fun i => P (C4T i))).card := tally C4E C4T (fun _ => rfl) P
/-- The semidihedral generators inside the finite matrix group. -/
public def rotation : GroupAt := HG0
/-- The reflection in the semidihedral group. -/
public def reflection : GroupAt := HG1
private lemma rotationOrder : orderOf rotation=8 := by
  apply (orderOf_eq_iff (by decide : 0<8)).mpr
  constructor
  · decide +kernel
  · intro n hn pos
    have check : ∀ i : Fin 8, 0 < i.val → rotation ^ i.val ≠ 1 := by decide +kernel
    exact check ⟨n,hn⟩ pos
private lemma C8InH : C8≤H := by
  intro x hx; change x∈(C8:Set GroupAt) at hx; change x∈(H:Set GroupAt)
  rw [C8Set] at hx; rw [HSet]; obtain ⟨i,rfl⟩ := hx
  exact (by decide +kernel : ∀ i,∃ j,HT j=C8T i) i
private lemma Q8InH : Q8≤H := by
  intro x hx; change x∈(Q8:Set GroupAt) at hx; change x∈(H:Set GroupAt)
  rw [Q8Set] at hx; rw [HSet]; obtain ⟨i,rfl⟩ := hx
  exact (by decide +kernel : ∀ i,∃ j,HT j=Q8T i) i
private lemma D8InH : D8≤H := by
  intro x hx; change x∈(D8:Set GroupAt) at hx; change x∈(H:Set GroupAt)
  rw [D8Set] at hx; rw [HSet]; obtain ⟨i,rfl⟩ := hx
  exact (by decide +kernel : ∀ i,∃ j,HT j=D8T i) i
private lemma C4InH : C4≤H := by
  intro x hx; change x∈(C4:Set GroupAt) at hx; change x∈(H:Set GroupAt)
  rw [C4Set] at hx; rw [HSet]; obtain ⟨i,rfl⟩ := hx
  exact (by decide +kernel : ∀ i,∃ j,HT j=C4T i) i
private lemma kernelQ (g : GroupAt) (h : g ∈ H) : g ∈ Q8 ↔ g.val.det = 1 := by
  change g∈(H:Set GroupAt) at h; rw [HSet] at h; obtain ⟨i,rfl⟩ := h
  change HT i∈(Q8:Set GroupAt) ↔ _; rw [Q8Set]
  exact (by decide +kernel : ∀ i,(∃ j,Q8T j=HT i) ↔ (HT i).val.det=1) i
private lemma kernelD (g : GroupAt) (h : g ∈ H) : g ∈ D8 ↔ (g ∈ C8 ↔ g.val.det = 1) := by
  change g∈(H:Set GroupAt) at h; rw [HSet] at h; obtain ⟨i,rfl⟩ := h
  change HT i∈(D8:Set GroupAt) ↔ (HT i∈(C8:Set GroupAt) ↔ _); rw [D8Set,C8Set]
  exact (by decide +kernel : ∀ i,(∃ j,D8T j=HT i) ↔ ((∃ j,C8T j=HT i) ↔ (HT i).val.det=1)) i
private lemma C8Q8 : C8⊓Q8=C4 := by
  ext x; change (x∈(C8:Set GroupAt) ∧ x∈(Q8:Set GroupAt)) ↔ x∈(C4:Set GroupAt)
  rw [C8Set,Q8Set,C4Set]; constructor
  · rintro ⟨⟨i,rfl⟩,⟨j,eq⟩⟩; exact (by decide +kernel : ∀ i j,Q8T j=C8T i → ∃ k,C4T k=C8T i) i j eq
  · rintro ⟨i,rfl⟩; exact (by decide +kernel : ∀ i,(∃ j,C8T j=C4T i) ∧ (∃ k,Q8T k=C4T i)) i
private lemma C8D8 : C8⊓D8=C4 := by
  ext x; change (x∈(C8:Set GroupAt) ∧ x∈(D8:Set GroupAt)) ↔ x∈(C4:Set GroupAt)
  rw [C8Set,D8Set,C4Set]; constructor
  · rintro ⟨⟨i,rfl⟩,⟨j,eq⟩⟩; exact (by decide +kernel : ∀ i j,D8T j=C8T i → ∃ k,C4T k=C8T i) i j eq
  · rintro ⟨i,rfl⟩; exact (by decide +kernel : ∀ i,(∃ j,C8T j=C4T i) ∧ (∃ k,D8T k=C4T i)) i
private lemma Q8D8 : Q8⊓D8=C4 := by
  ext x; change (x∈(Q8:Set GroupAt) ∧ x∈(D8:Set GroupAt)) ↔ x∈(C4:Set GroupAt)
  rw [Q8Set,D8Set,C4Set]; constructor
  · rintro ⟨⟨i,rfl⟩,⟨j,eq⟩⟩; exact (by decide +kernel : ∀ i j,D8T j=Q8T i → ∃ k,C4T k=Q8T i) i j eq
  · rintro ⟨i,rfl⟩; exact (by decide +kernel : ∀ i,(∃ j,Q8T j=C4T i) ∧ (∃ k,D8T k=C4T i)) i
private def mapQ8 : QuaternionGroup 2 → GroupAt
  | .a i => Q8G0^i.val
  | .xa i => Q8G1*Q8G0^i.val
private noncomputable def isoQ8 : QuaternionGroup 2 ≃* Q8 := by
  have h (g : QuaternionGroup 2) : mapQ8 g∈Q8 := by
    change mapQ8 g∈(Q8:Set GroupAt); rw [Q8Set]; exact (by decide +kernel : ∀ g,∃ i,Q8T i=mapQ8 g) g
  let f (g : QuaternionGroup 2) : Q8 := ⟨mapQ8 g,h g⟩
  have inj : Function.Injective f := fun _ _ e => (by decide +kernel : Function.Injective
    mapQ8) (congrArg Subtype.val e)
  have sur : Function.Surjective f := by
    intro g; obtain ⟨i,rfl⟩ := Q8E.surjective g
    obtain ⟨u,e⟩ := (by decide +kernel : ∀ i,∃ g,mapQ8 g=Q8T i) i; exact ⟨u,Subtype.ext e⟩
  have rule : ∀ g k,mapQ8 (g*k)=mapQ8 g*mapQ8 k := by decide +kernel
  exact {toEquiv := Equiv.ofBijective f ⟨inj,sur⟩, map_mul' := fun g k => Subtype.ext (rule g k)}
private def mapD8 : DihedralGroup 4 → GroupAt
  | .r i => D8G0^i.val
  | .sr i => D8G1*D8G0^i.val
private noncomputable def isoD8 : DihedralGroup 4 ≃* D8 := by
  have h (g : DihedralGroup 4) : mapD8 g∈D8 := by
    change mapD8 g∈(D8:Set GroupAt); rw [D8Set]; exact (by decide +kernel : ∀ g,∃ i,D8T i=mapD8 g) g
  let f (g : DihedralGroup 4) : D8 := ⟨mapD8 g,h g⟩
  have inj : Function.Injective f := fun _ _ e => (by decide +kernel : Function.Injective
    mapD8) (congrArg Subtype.val e)
  have sur : Function.Surjective f := by
    intro g; obtain ⟨i,rfl⟩ := D8E.surjective g
    obtain ⟨u,e⟩ := (by decide +kernel : ∀ i,∃ g,mapD8 g=D8T i) i; exact ⟨u,Subtype.ext e⟩
  have rule : ∀ g k,mapD8 (g*k)=mapD8 g*mapD8 k := by decide +kernel
  exact {toEquiv := Equiv.ofBijective f ⟨inj,sur⟩, map_mul' := fun g k => Subtype.ext (rule g k)}
public abbrev K := AlgebraicClosure ℚ
/-- Restriction to the subgroup of automorphisms fixing a specific quadratic generator. -/
public def fixing (u : K) : Subgroup GG where
  carrier := {g | galAlgEquiv g u=u}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh; change galAlgEquiv g (galAlgEquiv h u)=u; rw [show galAlgEquiv h u=u from hh]
    exact hg
  inv_mem' := by
    intro g h; change (galAlgEquiv g).symm u=u; exact (galAlgEquiv g).symm_apply_eq.mpr h.symm
private lemma productFix {u v : K} (a : u ^ 2 = -7) (b : v ^ 2 = -3) (g : GG) :
    galAlgEquiv g (u*v)=u*v ↔ (galAlgEquiv g u=u ↔ galAlgEquiv g v=v) := by
  let σ := galAlgEquiv g; have hu : u≠0 := by intro h; rw [h] at a; norm_num at a
  have hv : v≠0 := by intro h; rw [h] at b; norm_num at b
  have signs {t : K} {n : ℤ} (eq : t^2=n) : σ t=t ∨ σ t= -t := sq_eq_sq_iff_eq_or_eq_neg.mp
    (by rw [←map_pow,eq,map_intCast])
  change σ (u*v)=u*v ↔ _; rw [map_mul]; change _ ↔ (σ u=u ↔ σ v=v)
  rcases signs (n:= -7) (by simpa using a) with e|e <;> rcases signs (n:= -3) (by simpa
    using b) with f|f <;> rw [e,f] <;> simp [hu,hv,neg_eq_self]
private lemma restrictions {u v : K} (a : u ^ 2 = -7) (b : v ^ 2 = -3) (r : GG →* GroupAt)
    (im : r.range = H)
    (cartan : ∀ g, galAlgEquiv g u = u ↔ r g ∈ C8) (det : ∀ g, galAlgEquiv g v = v
      ↔ (r g).val.det = 1) :
    (fixing u).map r=C8 ∧ (fixing v).map r=Q8 ∧ (fixing (u*v)).map r=D8 := by
  have reduce (t : K) (U : Subgroup GroupAt) (sub : U≤H) (test : ∀ g,galAlgEquiv g t=t ↔ r
    g∈U) : (fixing t).map r=U := by
    ext x; constructor
    · rintro ⟨g,h,rfl⟩; exact (test g).mp h
    · intro h; have m := sub h; rw [←im] at m; obtain ⟨g,rfl⟩ := m; exact ⟨g,(test g).mpr h,rfl⟩
  have mem (g : GG) : r g∈H := im ▸ (show r g∈r.range from ⟨_,rfl⟩)
  exact ⟨reduce _ _ C8InH cartan,reduce _ _ Q8InH (fun g => (det g).trans (kernelQ _
    (mem g)).symm),reduce _ _ D8InH (fun g => by rw [productFix a b,cartan,det,kernelD _ (mem g)])⟩
/-- The rational curve of conductor 245. -/
@[expose] public def E : WeierstrassCurve ℚ := ⟨0,0,1,-7,12⟩
/-- The orbit and trace counts on the three quadratic restrictions. -/
public def RestrictionData := Nat.card {g : C8 // g.val.val.trace = 0} = 2 ∧ Nat.card {g : Q8 //
    g.val.val.trace = 0} = 6 ∧ Nat.card {g : D8 // g.val.val.trace = 0} = 6 ∧
  (pts C8 ![0, 1]).ncard = 8 ∧ (pts Q8 ![0, 1]).ncard = 8 ∧ (pts D8 ![0, 1]).ncard = 4
    ∧ (pts D8 ![1,
    1]).ncard = 4 ∧
  (lines C8 none).ncard = 4 ∧ (lines Q8 none).ncard = 4 ∧ (lines D8 (some 0)).ncard = 2 ∧ (lines D8
    (some 1)).ncard = 2 ∧
  (∀ v : Vec,v≠0 ↔ v∈pts D8 ![0,1] ∨ v∈pts D8 ![1,1]) ∧ (∀ l,l∈lines D8 (some 0) ∨ l∈lines D8
    (some 1))
private lemma dataProof : RestrictionData := by
  unfold RestrictionData
  rw [C8Freq (fun g => g.val.trace=0),Q8Freq (fun g => g.val.trace=0),D8Freq
    (fun g => g.val.trace=0)]
  simp only [C8Pts,Q8Pts,D8Pts,C8Lines,Q8Lines,D8Lines,Finset.mem_coe,Set.ncard_coe_finset]
  decide +kernel

private def fiber {p : ℕ} [NeZero p] (l r : ZMod p) :=
  (Finset.univ.filter (fun y : ZMod p => y^2+l*y=r)).card
private def ffast {p : ℕ} [NeZero p] (l r : ZMod p) : ℤ :=
  let d := l^2+4*r
  if d=0 then 1 else if d^(p/2)=1 then 2 else 0
private lemma fiberEq {p : ℕ} [hp : Fact p.Prime] (odd : p ≠ 2) (l r : ZMod p) :
    (fiber l r:ℤ)=ffast l r := by
  let d := l^2+4*r
  have hn : (2:ZMod p)≠0 := by
    intro h; have v := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact odd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp v)
  let e : {y : ZMod p // y^2+l*y=r} ≃ {v : ZMod p // v^2=d} := {
    toFun := fun y => ⟨2*y.val+l,by dsimp [d]; linear_combination 4*y.prop⟩
    invFun := fun v => ⟨(v.val-l)/2,by
      have h := v.prop; dsimp [d] at h; field_simp [hn]; linear_combination h⟩
    left_inv := fun y => Subtype.ext (by dsimp; field_simp [hn]; ring)
    right_inv := fun v => Subtype.ext (by dsimp; field_simp [hn]; ring) }
  have eq := Fintype.card_congr e; simp only [Fintype.card_subtype] at eq
  have cr := legendreSym.card_sqrts p odd (d.val:ℤ)
  have cv : ((d.val:ℤ):ZMod p)=d := by simp
  rw [cv,Set.toFinset_ofPred] at cr; rw [fiber,eq,cr]
  change _=(if d=0 then 1 else if d^(p/2)=1 then 2 else 0)
  by_cases h : d=0
  · rw [ite_eq_left h,(legendreSym.eq_zero_iff p _).mpr (cv.trans h)]; norm_num
  · rw [ite_eq_right h]; split
    · rename_i hy; have sq : IsSquare ((d.val:ℤ):ZMod p) := by
        rw [cv]; exact (ZMod.euler_criterion p h).mpr hy
      rw [(legendreSym.eq_one_iff p (by rwa [cv])).mpr sq]; norm_num
    · rename_i hy
      rw [(legendreSym.eq_neg_one_iff p).mpr (by rw [cv,ZMod.euler_criterion p h]; exact hy)]
      norm_num
/-- The good-prime trace on the given Weierstrass equation, with p=n+1. -/
public def trace (n : ℕ) : ℤ := (n+1:ℕ)-∑ x : ZMod (n+1),(fiber 1 (x^3-7*x+12):ℤ)
private def ft (n : ℕ) : ℤ := (n+1:ℕ)-∑ x : ZMod (n+1),ffast 1 (x^3-7*x+12)
private def square (n : ℕ) (d : ℤ) := decide (∃ v : ZMod (n+1),v^2=(d:ZMod (n+1)))
/-- Odd good primes up to 127 different from three, indexed by p−1. -/
public def sample := (List.range 127).filter (fun n => decide ((n+1).Prime ∧ n+1≠2 ∧ n+1≠3 ∧
    n+1≠5 ∧ n+1≠7))
private def obs (n : ℕ) := (square n (-7),square n (-3),decide (trace n%3=0))
private def small (n : ℕ) := (square n (-7),square n (-3),decide (ft n%3=0))
private lemma agree : sample.map obs=sample.map small := by
  apply List.map_congr_left; intro n h; obtain ⟨_,test⟩ := List.mem_filter.mp h
  obtain ⟨pr,odd,_⟩ := of_decide_eq_true test; have fact : Fact (n+1).Prime := ⟨pr⟩
  unfold obs small trace ft; simp_rw [fiberEq odd]
/-- Counts by the two splitting signs, and their trace-zero subcounts. -/
private def signs : Fin 4→Bool×Bool := ![(false,false),(false,true),(true,false),(true,true)]
public def SampleData := ∀ i : Fin 4, let pair := signs i;
  ((sample.map obs).filter (fun z => (z.1,z.2.1)==pair)).length=(![7,7,7,6] : Fin 4→ℕ) i ∧
  (sample.map obs).count (pair.1,pair.2,true)=(![7,7,0,3] : Fin 4→ℕ) i
private lemma checkSample : SampleData := by
  intro i; dsimp only; rw [agree]; fin_cases i <;> decide +kernel
end Ternary245
open Ternary245

/-- **Three quadratic restrictions of the ternary image at conductor 245.**
On E: y²+y=x³−7x+12 the discriminant is −42875 and j=−110592/125. The classified mod-three
image is generated by R=$\begin{pmatrix}1&2\\1&1\end{pmatrix}$ and
S=$\begin{pmatrix}1&0\\0&-1\end{pmatrix}$. Its order is 16, R has order eight, and SRS=R³.
The Cartan character cuts out ℚ(√−7); the determinant cuts out ℚ(√−3). These are inputs.
Over the three quadratic fields generated by √−7, √−3 and √21 the image is cyclic,
quaternion and dihedral of order eight, respectively. Every pair intersects in ⟨R²⟩.
Their trace-zero counts are 2,6,6. The cyclic and quaternion groups are transitive on
eight nonzero points and four lines. The dihedral group has point orbits 4,4 and line orbits 2,2.

For the 27 odd good primes p≤127 with p≠3, order the two quadratic-residue signs for −7,−3
as (−,−),(−,+),(+,−),(+,+). Counting the points gives 7,7,7,6 primes, with 7,7,0,3
trace-zero reductions mod three. These are bounded counts, not asymptotic densities.

Source: A. V. Sutherland, *Computing images of Galois representations attached to elliptic
curves*, [§3.3, pp. 9–11](https://arxiv.org/pdf/1504.07618#page=10) and
[Tables 3, 5 and 6, pp. 37–39](https://arxiv.org/pdf/1504.07618#page=38). The image and
Cartan restriction identify the example; the three kernels and counts are derived here. -/
public theorem three_quadratic_restrictions_of_the_ternary_image_at_conductor_245
    (r : GG →* GroupAt) (e : torsionPts E 3 ≃ₗ[F] Vec)
    (_cmp : ∀ σ v, e (galLinearMap E 3 σ v) = (r σ).val.mulVec (e v)) (im : r.range = H)
    (u v : K) (a : u ^ 2 = -7) (b : v ^ 2 = -3) (cartan : ∀ g, galAlgEquiv g u = u ↔ r g ∈ C8)
    (det : ∀ g, galAlgEquiv g v = v ↔ (r g).val.det = 1) :
    Nat.card r.range=16 ∧ orderOf rotation=8 ∧ reflection*rotation*reflection=rotation^3 ∧
    (fixing u).map r=C8 ∧ (fixing v).map r=Q8 ∧ (fixing (u*v)).map r=D8 ∧ (u*v)^2=21 ∧
    Nat.card C8=8 ∧ Nonempty (QuaternionGroup 2 ≃* Q8) ∧ Nonempty (DihedralGroup 4 ≃* D8) ∧
    C8⊓Q8=C4 ∧ C8⊓D8=C4 ∧ Q8⊓D8=C4 ∧ Nat.card C4=4 ∧ RestrictionData ∧ SampleData ∧
    E.Δ= -42875 ∧ E.c₄^3/E.Δ= -110592/125 := by
  obtain ⟨x,y,z⟩ := restrictions a b r im cartan det; rw [im]
  exact ⟨HSize,rotationOrder,by decide +kernel,x,y,z,by rw [mul_pow,a,b]; norm_num,C8Size,
    ⟨isoQ8⟩,⟨isoD8⟩,C8Q8,C8D8,Q8D8,C4Size,dataProof,checkSample,by decide +kernel,by decide +kernel⟩
end MetaMathlibExt
