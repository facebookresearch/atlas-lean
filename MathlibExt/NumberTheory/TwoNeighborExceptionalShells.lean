/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

open Finset

namespace MetaMathlibExt
namespace QuaternaryTwoNeighbors

private abbrev V := Fin 4 → ZMod 4
private abbrev Z := Fin 4 → ℤ
private abbrev Q := Fin 4 → ℚ

private def dot {R : Type*} [CommRing R] (x y : Fin 4 → R) : R :=
  x 0 * y 0 + 3*x 1*y 1 + 5*x 2*y 2 + 7*x 3*y 3

private def even (z : V) : Prop := ∀ j, z j = 0 ∨ z j = 2

private instance decEven (z : V) : Decidable (even z) :=
  inferInstanceAs (Decidable (∀ j, z j = 0 ∨ z j = 2))

private def E : AddSubgroup V where
  carrier := {z | even z}
  zero_mem' := by intro i; exact Or.inl rfl
  add_mem' {x y} hx hy := fun i => (by decide : ∀ a b : ZMod 4, a=0 ∨ a=2 → b=0 ∨ b=2 →
    a+b=0 ∨ a+b=2) _ _ (hx i) (hy i)
  neg_mem' {x} hx := fun i => (by decide : ∀ a : ZMod 4, a=0 ∨ a=2 → -a=0 ∨ -a=2) _ (hx i)

private def shifts : Fin 10 → V := ![
  ![1,1,0,0], ![3,1,0,0], ![1,0,0,1], ![3,0,0,1], ![0,1,1,0],
  ![0,3,1,0], ![0,0,1,1], ![0,0,3,1], ![1,1,1,1], ![3,1,1,1]]

private def ortho (w z : V) : Bool := decide (even z ∧ dot w z = 0)

private def cells (w : V) : Finset V := univ.filter fun z => ortho w z || ortho w (z-w)

private def code (i : Fin 10) := cells (shifts i)

attribute [local instance 2000] Finset.decidableDforallFinset

private lemma code_ok (i : Fin 10) : (0 : V) ∈ code i ∧
    (∀ x ∈ code i, -x ∈ code i) ∧ (∀ x ∈ code i, ∀ y ∈ code i, x+y ∈ code i) ∧
    (∀ x ∈ code i, ∀ y ∈ code i, dot x y = 0) := by
  exact (by decide +kernel : ∀ j, (0 : V) ∈ code j ∧ (∀ x ∈ code j, -x ∈ code j) ∧
    (∀ x ∈ code j, ∀ y ∈ code j, x+y ∈ code j) ∧ (∀ x ∈ code j, ∀ y ∈ code j, dot x y = 0)) i

private def group (i : Fin 10) : AddSubgroup V where
  carrier := code i
  zero_mem' := (code_ok i).1
  neg_mem' := fun h => (code_ok i).2.1 _ h
  add_mem' := fun h h' => (code_ok i).2.2.1 _ h _ h'

private lemma indices (i : Fin 10) : E.relIndex (group i) = 2 ∧ (group i).relIndex E = 2 := by
  have base : Nat.card E = 16 := by
    change Nat.card {x : V // even x} = 16
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have cg : Nat.card (group i) = 16 := by
    change Nat.card (code i) = _
    rw [Nat.card_eq_finsetCard]
    exact (by decide +kernel : ∀ j, (code j).card = 16) i
  have inter : Nat.card ↥(E ⊓ group i) = 8 := by
    change Nat.card {x : V // even x ∧ x ∈ code i} = 8
    rw [Nat.card_eq_fintype_card]
    exact (by decide +kernel : ∀ j, Fintype.card {x : V // even x ∧ x ∈ code j} = 8) i
  have h := E.relIndex_mul_card (group i)
  have h' := (group i).relIndex_mul_card E
  rw [inter,cg] at h
  rw [inf_comm,inter,base] at h'
  omega

private lemma group_inj : Function.Injective group := by
  intro i j h
  have eq : code i = code j :=
    Finset.coe_injective (congrArg (fun H : AddSubgroup V => (H : Set V)) h)
  exact (by decide +kernel : ∀ a b, code a = code b → a = b) i j eq

private lemma code_classification (C : AddSubgroup V) (hi : E.relIndex C = 2)
    (hj : C.relIndex E = 2) (hb : ∀ x ∈ C, ∀ y ∈ C, dot x y = 0) : ∃ i, C = group i := by
  classical
  obtain ⟨w,hw,hwe,cover⟩ := AddSubgroup.relIndex_eq_two_iff_exists_notMem_and.mp hi
  have wodd : ¬even w := hwe
  have wz := hb w hw w hw
  let H := univ.filter fun e : V => ortho w e
  have Hcard : H.card = 8 := (by decide +kernel : ∀ v : V, ¬even v →
    (univ.filter fun e : V => ortho v e).card = 8) w wodd
  have he : Nat.card E = 16 := by
    change Nat.card {v : V // even v} = 16
    rw [Nat.card_eq_fintype_card]; exact (by decide +kernel : Fintype.card {v : V // even v} = 16)
  have ic := C.relIndex_mul_card E
  rw [hj,he] at ic
  let S := (univ : Finset V).filter fun x => x ∈ C ∧ even x
  have sc : S.card = 8 := by
    have eq : S.card = Nat.card ↥(C ⊓ E) := by
      change _ = Nat.card {x : V // x ∈ C ∧ even x}
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    omega
  have hsub : S ⊆ H := by
    intro x hx
    have h := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, by simp [ortho,h.2,hb w hw x h.1]⟩
  have Heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq (Hcard.trans sc.symm))
  have hmem (z : V) : ortho w z = true ↔ z ∈ C ∧ even z := by
    have h := Finset.ext_iff.mp Heq z
    simpa [S,H,iff_comm] using h
  have cw : (C : Set V) = (cells w : Set V) := by
    ext z
    change z ∈ C ↔ z ∈ cells w
    simp only [cells,mem_filter,mem_univ,true_and,Bool.or_eq_true,hmem]
    constructor
    · intro hz
      by_cases hev : even z
      · exact Or.inl ⟨hz,hev⟩
      · right
        refine ⟨C.sub_mem hz hw,?_⟩
        have hminus := cover (-z) (C.neg_mem hz)
        rcases hminus with h | h
        · have hh := E.neg_mem h
          change z-w ∈ E
          simpa [neg_add_rev, sub_eq_add_neg, add_comm] using hh
        · exact (hev (show z ∈ E by simpa using E.neg_mem h)).elim
    · rintro (h | h)
      · exact h.1
      · simpa using C.add_mem h.1 hw
  have catalog : ∀ w : V, ¬even w → dot w w = 0 → ∃ i, cells w = code i := by decide +kernel
  obtain ⟨i,hi'⟩ := catalog w wodd wz
  exact ⟨i,SetLike.coe_injective (cw.trans (congrArg (fun s : Finset V => (s : Set V)) hi'))⟩

private def red : Z →+ V where
  toFun z i := (z i : ZMod 4)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private def half : Z →+ Q where
  toFun z i := (z i : ℚ) / 2
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [add_div]

private def injZ : Z →+ Q where
  toFun z i := (z i : ℚ)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private lemma red_surj : Function.Surjective red := fun w =>
  ⟨fun i => (w i).val, funext fun i => by simp [red]⟩

private lemma half_inj : Function.Injective half := by
  intro z t h
  ext i
  have he := congrFun h i
  simpa [half] using he

private lemma even_red (z : Z) : even (red z) ↔ ∃ t : Z, z = t + t := by
  have scalar (x : ℤ) : (x : ZMod 4) = 0 ∨ (x : ZMod 4) = 2 ↔ ∃ y : ℤ, x = y+y := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : (x : ZMod 4) = 2 ↔ (4:ℤ) ∣ x-2 := by
      change _ ↔ ((4 : ℕ) : ℤ) ∣ x-2
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.symm
    rw [this]
    constructor
    · rintro (⟨a,h⟩ | ⟨a,h⟩)
      · exact ⟨2*a,by omega⟩
      · exact ⟨2*a+1,by omega⟩
    · rintro ⟨a,rfl⟩
      omega
  change (∀ j, (z j : ZMod 4) = 0 ∨ (z j : ZMod 4) = 2) ↔ _
  simp_rw [scalar]
  constructor
  · intro h
    choose t ht using h
    exact ⟨t,funext ht⟩
  · rintro ⟨t,rfl⟩
    exact fun j => ⟨t j,rfl⟩

private def liftGroup (C : AddSubgroup V) : AddSubgroup Q := (C.comap red).map half

private lemma base_eq : liftGroup E = injZ.range := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨t,rfl⟩ := (even_red z).mp hz
    exact ⟨t,funext fun i => by simp [half,injZ]⟩
  · rintro ⟨z,rfl⟩
    refine ⟨z+z,(even_red _).2 ⟨z,rfl⟩,funext fun i => ?_⟩
    simp [half,injZ]

private lemma lift_index (C D : AddSubgroup V) :
    (liftGroup C).relIndex (liftGroup D) = C.relIndex D := by
  rw [liftGroup,liftGroup,AddSubgroup.relIndex_map_map_of_injective _ _ half_inj,
    AddSubgroup.relIndex_comap,AddSubgroup.map_comap_eq_self_of_surjective red_surj]

private lemma int_pair (z t : Z) : (∃ a : ℤ, dot (half z) (half t) = a) ↔
    dot (red z) (red t) = 0 := by
  have rat : dot (half z) (half t) = ((dot z t : ℤ) : ℚ)/4 := by simp [dot,half]; ring
  have mod4 : dot (red z) (red t) = (dot z t : ℤ) := by simp [dot,red]
  rw [rat,mod4,ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    have h : ((dot z t : ℤ) : ℚ) = 4*a := by linarith
    exact_mod_cast h
  · rintro ⟨a,ha⟩
    exact ⟨a,by rw [ha]; push_cast; ring⟩

private lemma two_mem {A B : AddSubgroup Q} (hi : A.relIndex B = 2) {x : Q} (hx : x ∈ B) :
    x+x ∈ A := by
  exact (A.addSubgroupOf B).add_self_mem_of_index_two hi ⟨x,hx⟩

private lemma all_neighbors (M : AddSubgroup Q) (hl : injZ.range.relIndex M = 2)
    (hm : M.relIndex injZ.range = 2) (hb : ∀ x ∈ M, ∀ y ∈ M, ∃ a : ℤ, dot x y = a) :
    ∃ i, M = liftGroup (group i) := by
  let N := M.comap half
  let C := N.map red
  have hker : red.ker ≤ N := by
    intro z hz
    have H : ∀ j, (4:ℤ) ∣ z j := fun j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrFun (show red z = 0 from hz) j)
    choose a ha using H
    have he : half z = injZ a + injZ a := by
      ext j
      simp [half,injZ,ha j]; ring
    change half z ∈ M
    rw [he]
    exact two_mem hm ⟨a,rfl⟩
  have hN : C.comap red = N := AddSubgroup.comap_map_eq_self hker
  have hM : liftGroup C = M := by
    rw [liftGroup,hN,AddSubgroup.map_comap_eq]
    apply inf_eq_right.mpr
    intro x hx
    obtain ⟨a,ha⟩ := two_mem hl hx
    refine ⟨a,?_⟩
    ext j
    have he := congrFun ha j
    simp [half,injZ] at he ⊢
    linarith
  have ci : E.relIndex C = 2 := by rwa [← lift_index,base_eq,hM]
  have cj : C.relIndex E = 2 := by rwa [← lift_index,hM,base_eq]
  obtain ⟨i,hi⟩ := code_classification C ci cj (by
    rintro x ⟨z,hz,rfl⟩ y ⟨t,ht,rfl⟩
    exact (int_pair z t).mp (hb _ hz _ ht))
  exact ⟨i,hM.symm.trans (congrArg liftGroup hi)⟩

private lemma lift_inj : Function.Injective liftGroup := by
  intro A B h
  have he : A.comap red = B.comap red := by
    simpa [liftGroup,AddSubgroup.comap_map_eq_self_of_injective half_inj] using
      congrArg (AddSubgroup.comap half) h
  exact AddSubgroup.comap_injective red_surj he

private lemma neighbor_good (i : Fin 10) :
    injZ.range.relIndex (liftGroup (group i)) = 2 ∧ (liftGroup (group i)).relIndex injZ.range = 2 ∧
    ∀ x ∈ liftGroup (group i), ∀ y ∈ liftGroup (group i), ∃ a : ℤ, dot x y = a := by
  rw [← base_eq,lift_index,lift_index]
  refine ⟨(indices i).1,(indices i).2,?_⟩
  rintro x ⟨z,hz,rfl⟩ y ⟨t,ht,rfl⟩
  exact (int_pair _ _).mpr ((code_ok i).2.2.2 _ hz _ ht)

private abbrev box := Fin 19 × Fin 11 × Fin 9 × Fin 7

private def vector (b : box) : Z := ![(b.1.val : ℤ)-9,(b.2.1.val : ℤ)-5,
  (b.2.2.1.val : ℤ)-4,(b.2.2.2.val : ℤ)-3]

private lemma vinj : Function.Injective vector := by
  intro x y he
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  have h3 := congrFun he 3
  change (x.1.val : ℤ)-9 = y.1.val-9 at h0
  change (x.2.1.val : ℤ)-5 = y.2.1.val-5 at h1
  change (x.2.2.1.val : ℤ)-4 = y.2.2.1.val-4 at h2
  change (x.2.2.2.val : ℤ)-3 = y.2.2.2.val-3 at h3
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega))
    (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

private lemma small_vector (z : Z) (h : dot z z ≤ 88) : ∃ b, vector b = z := by
  dsimp [dot] at h
  have bounds : -9 ≤ z 0 ∧ z 0 ≤ 9 ∧ -5 ≤ z 1 ∧ z 1 ≤ 5 ∧ -4 ≤ z 2 ∧ z 2 ≤ 4 ∧
      -3 ≤ z 3 ∧ z 3 ≤ 3 := by
    have hn (t : ℤ) := sq_nonneg t
    have h₀ : z 0 ^ 2 ≤ 88 := by nlinarith [hn (z 1),hn (z 2),hn (z 3)]
    have h₁ : 3 * z 1 ^ 2 ≤ 88 := by nlinarith [hn (z 0),hn (z 2),hn (z 3)]
    have h₂ : 5 * z 2 ^ 2 ≤ 88 := by nlinarith [hn (z 0),hn (z 1),hn (z 3)]
    have h₃ : 7 * z 3 ^ 2 ≤ 88 := by nlinarith [hn (z 0),hn (z 1),hn (z 2)]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> by_contra! H <;> nlinarith
  refine ⟨(⟨(z 0+9).toNat,by omega⟩,⟨(z 1+5).toNat,by omega⟩,
    ⟨(z 2+4).toNat,by omega⟩,⟨(z 3+3).toNat,by omega⟩),?_⟩
  ext j
  fin_cases j <;> simp [vector] <;> omega

private def shellBox (n : ℕ) : Finset box := univ.filter fun b => dot (vector b) (vector b) = 4*n

open Classical in
private lemma shell_card (C : AddSubgroup V) (n : ℕ) (hn : n ≤ 22) :
    Nat.card {x : Q // x ∈ liftGroup C ∧ dot x x = n} =
      ((shellBox n).filter fun b => red (vector b) ∈ C).card := by
  classical
  let S := (shellBox n).filter fun b => red (vector b) ∈ C
  have norm (z : Z) : dot (half z) (half z) = ((dot z z : ℤ) : ℚ)/4 := by simp [dot,half]; ring
  let f (b : S) : {x : Q // x ∈ liftGroup C ∧ dot x x = n} := by
    refine ⟨half (vector b),⟨_,(mem_filter.mp b.2).2,rfl⟩,?_⟩
    have hs : b.val ∈ shellBox n := (mem_filter.mp b.2).1
    have h : dot (vector b) (vector b) = 4*n :=
      (Finset.mem_filter.mp (show b.val ∈ (univ : Finset box).filter
      (fun v => dot (vector v) (vector v) = 4*n) from hs)).2
    rw [norm,h]; push_cast; ring
  have inj : Function.Injective f := fun a b h =>
    Subtype.ext (vinj (half_inj (congrArg Subtype.val h)))
  have sur : Function.Surjective f := by
    rintro ⟨x,⟨z,hz,rfl⟩,hx⟩
    rw [norm] at hx
    have hq := (div_eq_iff (by norm_num : (4:ℚ) ≠ 0)).1 hx
    have h : dot z z = (4:ℤ)*n := by exact_mod_cast hq.trans (mul_comm ..)
    obtain ⟨b,hb⟩ := small_vector z (by omega)
    subst z
    have hs : b ∈ shellBox n := mem_filter.mpr ⟨mem_univ _,h⟩
    exact ⟨⟨b,mem_filter.mpr ⟨hs,hz⟩⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)).symm.trans (Nat.card_eq_finsetCard _)

private def nval : Fin 2 → ℕ := ![2,22]

private def counts : Fin 10 → Fin 2 → ℕ :=
  ![![0,0],![0,0],![2,16],![2,16],![2,4],![2,4],![0,12],![0,12],![0,24],![0,24]]

private lemma actual_card (i : Fin 10) (k : Fin 2) :
    Nat.card {x : Q // x ∈ liftGroup (group i) ∧ dot x x = nval k} = counts i k := by
  classical
  rw [shell_card _ _ ((by decide : ∀ k, nval k ≤ 22) k)]
  have convertSet : ((shellBox (nval k)).filter fun b => red (vector b) ∈ group i) =
      ((shellBox (nval k)).filter fun b => red (vector b) ∈ code i) := by
    ext b
    simp only [mem_filter]
    rfl
  rw [convertSet]
  exact (by decide +kernel : ∀ i k,
    ((shellBox (nval k)).filter fun b => red (vector b) ∈ code i).card = counts i k) i k

private lemma none_integral (k : Fin 2) : ¬ ∃ z : Z, dot z z = nval k := by
  rintro ⟨z,hz⟩
  have hle := (by decide : ∀ j, nval j ≤ 22) k
  have hz' : dot (z+z) (z+z) = 4 * (nval k : ℤ) := by
    rw [← hz]; unfold dot; simp only [Pi.add_apply]; ring
  obtain ⟨b,hb⟩ := small_vector (z+z) (by omega)
  have hs : b ∈ shellBox (nval k) := mem_filter.mpr ⟨mem_univ _,hb ▸ hz'⟩
  have ev : even (red (vector b)) := (even_red _).2 ⟨z,hb⟩
  exact (by decide +kernel : ∀ j, ∀ t ∈ shellBox (nval j), ¬even (red (vector t))) k b hs ev

private lemma half_card (k : Fin 2) : Nat.card {x : Q // x ∈ half.range ∧ dot x x = nval k} =
    (![8,112] : Fin 2 → ℕ) k := by
  have eq : liftGroup ⊤ = half.range := by
    rw [liftGroup, AddSubgroup.comap_top, AddMonoidHom.range_eq_map]
  rw [←eq,shell_card _ _ ((by decide : ∀ k, nval k ≤ 22) k)]
  simp only [AddSubgroup.mem_top, filter_true]
  exact (by decide +kernel : ∀ j, (shellBox (nval j)).card = (![8,112] : Fin 2 → ℕ) j) k

private lemma local_rep (k : Fin 2) (p : ℕ) [Fact p.Prime] :
    ∃ x : Fin 4 → ℤ_[p], dot x x = nval k := by
  let D := if p=2 then (3:ℕ) else 2
  let z : Z := if p=2 then (![![1,2,1,0],![1,8,1,0]] : Fin 2 → Z) k
    else (![![1,0,0,1],![9,0,0,1]] : Fin 2 → Z) k
  have h : dot z z = (nval k : ℤ)*D^2 := by
    by_cases hp : p=2 <;> fin_cases k <;> norm_num [D,z,hp,dot,nval]
  have hd : ¬p ∣ D := by
    dsimp [D]; split_ifs with hp
    · subst p; decide
    · exact fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
  have hu : IsUnit (D : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hd
  obtain ⟨u,hu⟩ := hu
  refine ⟨fun i => (z i : ℤ_[p]) * (↑u⁻¹ : ℤ_[p]),?_⟩
  have cast : dot (fun i => (z i : ℤ_[p])) (fun i => (z i : ℤ_[p])) = (nval k : ℤ_[p])*u^2 := by
    rw [hu]
    have h' := congrArg (Int.castRingHom ℤ_[p]) h
    simpa [dot] using h'
  calc
    _ = dot (fun i => (z i : ℤ_[p])) (fun i => (z i : ℤ_[p])) * (↑u⁻¹ : ℤ_[p])^2 := by
      unfold dot; ring
    _ = _ := by rw [cast,mul_assoc,← mul_pow,Units.mul_inv]; simp

/-- Numerator residues modulo four in the ten half-integral lattices. -/
@[expose] public def neighborResidue (i : Fin 10) (z : Fin 4 → ZMod 4) : Prop :=
  let w : Fin 4 → ZMod 4 := (![![1,1,0,0],![3,1,0,0],![1,0,0,1],![3,0,0,1],![0,1,1,0],
    ![0,3,1,0],![0,0,1,1],![0,0,3,1],![1,1,1,1],![3,1,1,1]] : Fin 10 → Fin 4 → ZMod 4) i
  let H (v : Fin 4 → ZMod 4) := (∀ j, v j = 0 ∨ v j = 2) ∧
    w 0*v 0 + 3*w 1*v 1 + 5*w 2*v 2 + 7*w 3*v 3 = 0
  H z ∨ H (z-w)

private lemma residue (i : Fin 10) (z : V) : z ∈ code i ↔ neighborResidue i z := by
  simp [code,cells,ortho,neighborResidue,even,shifts,dot]

end QuaternaryTwoNeighbors

open QuaternaryTwoNeighbors in
/-- **The ten index-two neighbors of a quaternary lattice at the exceptions 2 and 22.**
On rational four-space give the coordinate axes squared lengths 1, 3, 5 and 7, orthogonally.
Take the integer lattice. An integral neighbor is a lattice on which the bilinear pairing is
integer-valued and whose intersection with the integer lattice has index two in both lattices.
There are ten. Each is determined by a parity vector v and one of two choices: take the integer
vectors pairing evenly with v, then adjoin v/2 or v/2 plus the first coordinate vector in its
support. The supports xy, xw, yz, zw and xyzw give respective pairs of shell sizes at 2 and 22
of (0,0), (2,16), (2,4), (0,12) and (0,24) for either choice. Neither norm occurs integrally.
Their least common coordinate denominator is two, with 8 and 112 representations respectively.
Both norms occur over every ring of p-adic integers.

Source: Pete L. Clark, *Number Theory: A Contemporary Introduction* (2018),
[Chapter 19 §3, Theorem 19.12, p. 244](http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=244).
Hanke’s example specifies the two exceptions. The neighbor classification and shell counts are
computed here; no assertion about all other positive integers is needed. -/
public theorem two_neighbor_lattices_for_the_exceptions_two_and_twenty_two :
    let Q := Fin 4 → ℚ
    let B (x y : Q) := x 0*y 0 + 3*x 1*y 1 + 5*x 2*y 2 + 7*x 3*y 3
    let L : Set Q := Set.range (fun z : Fin 4 → ℤ => fun i => (z i : ℚ))
    ∃ L₀ : AddSubgroup Q, (L₀ : Set Q) = L ∧ ∃ M : Fin 10 → AddSubgroup Q,
      Function.Injective M ∧ (∀ H : AddSubgroup Q,
        (L₀.relIndex H = 2 ∧ H.relIndex L₀ = 2 ∧ ∀ x ∈ H, ∀ y ∈ H, ∃ z : ℤ, B x y = z) ↔
        ∃ i, H = M i) ∧
      (∀ i x, x ∈ M i ↔ ∃ z : Fin 4 → ℤ, (fun j => (z j : ℚ)/2) = x ∧
        neighborResidue i (fun j => (z j : ZMod 4))) ∧
      (∀ (i : Fin 10) (k : Fin 2),
        Nat.card {x : Q // x ∈ M i ∧ B x x = ((![2,22] : Fin 2 → ℕ) k : ℕ)} =
        (![![0,0],![0,0],![2,16],![2,16],![2,4],![2,4],![0,12],![0,12],![0,24],![0,24]] :
          Fin 10 → Fin 2 → ℕ) i k) ∧
      (∀ k : Fin 2, let N := (![2,22] : Fin 2 → ℕ) k
        (¬ ∃ x ∈ L, B x x = N) ∧
        Nat.card {x : Q // (∃ z : Fin 4 → ℤ, (fun i => (z i : ℚ)/2) = x) ∧ B x x = N} =
          (![8,112] : Fin 2 → ℕ) k ∧
        ∀ (p : ℕ) [Fact (Nat.Prime p)], ∃ x : Fin 4 → ℤ_[p],
          x 0^2 + 3*x 1^2 + 5*x 2^2 + 7*x 3^2 = N) := by
  dsimp only
  refine ⟨injZ.range,rfl,fun i => liftGroup (group i),lift_inj.comp group_inj,?_,?_,?_,?_⟩
  · intro H
    exact ⟨fun h => all_neighbors H h.1 h.2.1 h.2.2,fun ⟨i,he⟩ => he ▸ neighbor_good i⟩
  · intro i x
    constructor
    · rintro ⟨z,hz,rfl⟩; exact ⟨z,rfl,(residue i _).mp hz⟩
    · rintro ⟨z,rfl,hz⟩; exact ⟨z,(residue i _).mpr hz,rfl⟩
  · intro i k
    exact actual_card i k
  · intro k
    refine ⟨?_,half_card k,?_⟩
    · rintro ⟨x,⟨z,rfl⟩,h⟩
      apply none_integral k
      refine ⟨z,?_⟩
      change dot (fun j => (z j : ℚ)) (fun j => (z j : ℚ)) = (nval k : ℚ) at h
      apply (Int.cast_inj (α := ℚ)).mp
      simpa only [dot,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using h
    · intro p hp
      obtain ⟨x,hx⟩ := local_rep k p
      exact ⟨x,by simpa only [sq, dot, mul_assoc, nval] using hx⟩

end MetaMathlibExt
