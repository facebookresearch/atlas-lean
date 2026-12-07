/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseCRT
public import Mathlib.Data.ZMod.QuotientRing

/-!
# Prime-power components of sparse higher-tuple residue families

At each prime power, the selected edges identify precisely the vertices in the same
support component. Higher supports map to lower supports. Compatible native tuples
on these components reconstruct the original tuples by CRT at each vertex.
-/

public noncomputable section

open CategoryTheory Limits
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

variable {I : Type} (M : I → ℕ) (E : I → I → Prop)

local notation "Supported[" q "]" => {i : I // q ∣ M i}
local notation "Edge[" q "]" => (fun a b : Supported[q] ↦ E (Subtype.val a) (Subtype.val b))

/-- The components of the selected edges on the vertices divisible by `q`. The quotient
identifies either direction of each selected edge and hence any undirected path. -/
abbrev CRTSupportComponents (q : ℕ) := Quot (Edge[q])

private theorem equivPi_cast {m : ℕ} (hm : m ≠ 0) (p : m.primeFactors) (z : ZMod m) :
    ZMod.equivPi m hm z p = ZMod.castHom (Nat.ordProj_dvd m p.val) _ z := by
  exact DFunLike.congr_fun (RingHom.ext_zmod
    ((Pi.evalRingHom (fun p : m.primeFactors ↦ ZMod (p.val ^ m.factorization p.val)) p).comp
      (ZMod.equivPi m hm).toRingHom) _) z

variable (rings : ∀ m : ℕ, CommRingObj (C := Type) (ZMod m))

variable (casts : letI := rings;
  ∀ (a b : ℕ) (h : b ∣ a), IsRingHom (↾(ZMod.castHom h (ZMod b)) : ZMod a ⟶ ZMod b))

private abbrev castObj {a b : ℕ} (h : b ∣ a) :
    letI := rings
    CommRingObjCat.mk (ZMod a) ⟶ CommRingObjCat.mk (ZMod b) := by
  letI := rings
  letI := casts
  exact CommRingObjCat.Hom.mk (↾(ZMod.castHom h (ZMod b)))

local notation "castObj[" h "]" => (castObj rings casts h)

variable (k r : ℕ) (T : Type)

local notation "D[" m "]" => (@higherInfinitesimalsTuple Type _ _ _ (ZMod m) (rings m) k r _ _ _)
local notation "red[" h "]" => (map k r (castObj[h]))
local notation "At[" q "," i "," h "]" => (Quot.mk (Edge[q]) ⟨i, h⟩)

/-- A native tuple at each component of every prime-power support. Restriction from a
higher to a lower exponent is along the literal divisor cast and the component map
induced by support inclusion, tested on every vertex. Exponent zero contributes
only the unique native tuple over `ZMod 1`. -/
structure CRTSupportTupleData where
  value : ∀ (p : {p : ℕ // p.Prime}) (e : ℕ),
    CRTSupportComponents M E (p.val ^ e) → (T ⟶ D[p.val ^ e])
  reduce : ∀ (p : {p : ℕ // p.Prime}) (a b : ℕ) (h : a ≤ b) (i : I) (hi : p.val ^ b ∣ M i),
    letI := rings
    letI := casts
    let f : CommRingObjCat.mk (ZMod (p.val ^ b)) ⟶ CommRingObjCat.mk (ZMod (p.val ^ a)) :=
      CommRingObjCat.Hom.mk (↾(ZMod.castHom (pow_dvd_pow p.val h) _))
    value p b (At[p.val ^ b, i, hi]) ≫ map k r f =
      value p a (At[p.val ^ a, i, (pow_dvd_pow p.val h).trans hi])

private theorem reduce_comp {a b c : ℕ} (hab : b ∣ a) (hbc : c ∣ b) :
    red[hab] ≫ red[hbc] = red[hbc.trans hab] := by
  let _ := rings
  let _ := casts
  rw [← map_comp]
  congr 1
  exact CommRingObjCat.hom_ext (congrArg (fun f : ZMod a →+* ZMod c ↦ (↾f : ZMod a ⟶ ZMod c))
    (ZMod.castHom_comp hbc hab))

private theorem vertex_ext {m : ℕ} (hm : m ≠ 0) {x y : T ⟶ D[m]}
    (h : ∀ p : m.primeFactors, x ≫ red[Nat.ordProj_dvd m p.val] =
      y ≫ red[Nat.ordProj_dvd m p.val]) : x = y := by
  let _ := rings
  let _ := casts
  apply hom_ext (ZMod m) k r
  intro c
  apply ConcreteCategory.ext_apply
  intro t
  apply (ZMod.equivPi m hm).injective
  funext p
  rw [equivPi_cast, equivPi_cast]
  have e := congrArg (fun f ↦ f ≫ coord (ZMod (p.val ^ m.factorization p.val)) k r c) (h p)
  rw [Category.assoc, Category.assoc, map_coord, ← Category.assoc, ← Category.assoc] at e
  exact ConcreteCategory.congr_hom e t

include casts in
private def vertexTuple {m : ℕ} (hm : m ≠ 0)
    (x : ∀ p : m.primeFactors, T ⟶ D[p.val ^ m.factorization p.val]) : T ⟶ D[m] := by
  letI := rings
  letI := casts
  let f (c : Fin r) : T ⟶ ZMod m := ↾fun t ↦
    (ZMod.equivPi m hm).symm (fun p ↦ (x p ≫ coord _ k r c) t)
  refine lift (ZMod m) k r f (fun w ↦ ?_)
  apply ConcreteCategory.ext_apply
  intro t
  apply (ZMod.equivPi m hm).injective
  funext p
  rw [equivPi_cast, equivPi_cast]
  let g : (T ⟶ ZMod m) →+* (T ⟶ ZMod (p.val ^ m.factorization p.val)) :=
    ((yonedaCommRing.map (castObj[Nat.ordProj_dvd m p.val])).app (.op T)).hom
  change g (∏ j, f (w j)) t = g 0 t
  rw [map_prod, map_zero]
  have read (c : Fin r) : g (f c) = x p ≫ coord _ k r c := by
    apply ConcreteCategory.ext_apply
    intro t
    change ZMod.castHom (Nat.ordProj_dvd m p.val) _
      ((ZMod.equivPi m hm).symm (fun q ↦ (x q ≫ coord _ k r c) t)) = _
    rw [← equivPi_cast hm, RingEquiv.apply_symm_apply]
  simp only [read, prod_coord]

private theorem vertexTuple_read {m : ℕ} (hm : m ≠ 0)
    (x : ∀ p : m.primeFactors, T ⟶ D[p.val ^ m.factorization p.val]) (p : m.primeFactors) :
    vertexTuple rings casts k r T hm x ≫ red[Nat.ordProj_dvd m p.val] = x p := by
  let _ := rings
  let _ := casts
  apply hom_ext (ZMod _) k r
  intro c
  rw [Category.assoc, map_coord, ← Category.assoc]
  unfold vertexTuple
  rw [lift_coord]
  apply ConcreteCategory.ext_apply
  intro t
  change ZMod.castHom (Nat.ordProj_dvd m p.val) _
    ((ZMod.equivPi m hm).symm (fun q ↦ (x q ≫ coord _ k r c) t)) = _
  rw [← equivPi_cast hm, RingEquiv.apply_symm_apply]

private theorem reduce_one (x y : T ⟶ D[1]) : x = y := by
  let _ := rings
  apply hom_ext (ZMod 1) k r
  intro c
  exact ConcreteCategory.ext_apply fun _ ↦ Subsingleton.elim _ _

private theorem data_ext (x y : CRTSupportTupleData M E rings casts k r T)
    (h : x.value = y.value) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- Sparse native residue tuples are equivalent to compatible native component choices.
The forward values are literal prime-power reductions. The inverse takes the choices
at the highest exponent of each prime at a vertex and uses the original CRT ring
inverse on each coordinate. Every defining word vanishes by CRT injectivity. -/
def crtSparseTupleComponentsEquiv (hM : ∀ i, M i ≠ 0) :
    letI := rings
    letI := casts
    letI : ∀ i j, IsRingHom (↾(ZMod.castHom (Nat.gcd_dvd_left (M i) (M j)) _) :
        ZMod (M i) ⟶ ZMod (Nat.gcd (M i) (M j))) := fun _ _ ↦ casts _ _ _
    letI : ∀ i j, IsRingHom (↾(ZMod.castHom (Nat.gcd_dvd_right (M i) (M j)) _) :
        ZMod (M j) ⟶ ZMod (Nat.gcd (M i) (M j))) := fun _ _ ↦ casts _ _ _
    FiniteCRTSparseTupleFamily M E k r T ≃ CRTSupportTupleData M E rings casts k r T := by
  letI := rings
  letI := casts
  letI : ∀ i j, IsRingHom (↾(ZMod.castHom (Nat.gcd_dvd_left (M i) (M j)) _) :
      ZMod (M i) ⟶ ZMod (Nat.gcd (M i) (M j))) := fun _ _ ↦ casts _ _ _
  letI : ∀ i j, IsRingHom (↾(ZMod.castHom (Nat.gcd_dvd_right (M i) (M j)) _) :
      ZMod (M j) ⟶ ZMod (Nat.gcd (M i) (M j))) := fun _ _ ↦ casts _ _ _
  let project (x : FiniteCRTSparseTupleFamily M E k r T) (q : ℕ) :
      CRTSupportComponents M E q → (T ⟶ D[q]) :=
    Quot.lift (fun i : Supported[q] ↦ x.val i.val ≫ red[i.property]) (by
      intro i j h
      have hd := Nat.dvd_gcd i.property j.property
      have he := congrArg (fun f : T ⟶ D[Nat.gcd (M i.val) (M j.val)] ↦ f ≫ red[hd])
        (x.property i.val j.val h)
      change (x.val i.val ≫ red[Nat.gcd_dvd_left _ _]) ≫ red[hd] =
        (x.val j.val ≫ red[Nat.gcd_dvd_right _ _]) ≫ red[hd] at he
      rw [Category.assoc, Category.assoc,
        reduce_comp rings casts k r (Nat.gcd_dvd_left _ _) hd,
        reduce_comp rings casts k r (Nat.gcd_dvd_right _ _) hd] at he
      exact he)
  have project_mk (x : FiniteCRTSparseTupleFamily M E k r T) (q : ℕ) (i : I) (h : q ∣ M i) :
      project x q (At[q,i,h]) = x.val i ≫ red[h] := rfl
  let forward (x : FiniteCRTSparseTupleFamily M E k r T) :
      CRTSupportTupleData M E rings casts k r T :=
    ⟨fun p e ↦ project x (p.val ^ e), fun p a b h i hi ↦ by
      change project x (p.val ^ b) (At[p.val ^ b,i,hi]) ≫ red[pow_dvd_pow p.val h] =
        project x (p.val ^ a) (At[p.val ^ a,i,(pow_dvd_pow p.val h).trans hi])
      rw [project_mk, project_mk, Category.assoc,
        reduce_comp rings casts k r hi (pow_dvd_pow p.val h)]⟩
  let top (y : CRTSupportTupleData M E rings casts k r T) (i : I) (p : (M i).primeFactors) :=
    y.value ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩ ((M i).factorization p.val)
      (At[p.val ^ (M i).factorization p.val, i, Nat.ordProj_dvd (M i) p.val])
  let restore (y : CRTSupportTupleData M E rings casts k r T) (i : I) :=
    vertexTuple rings casts k r T (hM i) (top y i)
  have restored (y : CRTSupportTupleData M E rings casts k r T) (p : {p : ℕ // p.Prime}) (e : ℕ)
      (i : I) (hi : p.val ^ e ∣ M i) :
      restore y i ≫ red[hi] = y.value p e (At[p.val ^ e,i,hi]) := by
    cases e with
    | zero => exact reduce_one rings k r T _ _
    | succ e =>
      have hle := (p.property.pow_dvd_iff_le_factorization (hM i)).mp hi
      have hp : p.val ∣ M i := (dvd_pow_self _ (Nat.succ_ne_zero e)).trans hi
      let q : (M i).primeFactors := ⟨p.val, p.property.mem_primeFactors hp (hM i)⟩
      let htop := Nat.ordProj_dvd (M i) q.val
      let hlow := pow_dvd_pow p.val hle
      calc
        restore y i ≫ red[hi] = (restore y i ≫ red[htop]) ≫ red[hlow] := by
          rw [Category.assoc, reduce_comp]
        _ = top y i q ≫ red[hlow] := by
          change (vertexTuple rings casts k r T (hM i) (top y i) ≫ red[htop]) ≫ _ = _
          rw [vertexTuple_read]
        _ = _ := y.reduce p _ _ hle i htop
  let backward (y : CRTSupportTupleData M E rings casts k r T) :
      FiniteCRTSparseTupleFamily M E k r T :=
    ⟨restore y, by
      intro i j h
      let g := Nat.gcd (M i) (M j)
      apply vertex_ext rings casts k r T (Nat.gcd_ne_zero_left (hM i))
      intro p
      let d := Nat.ordProj_dvd g p.val
      let hi := d.trans (Nat.gcd_dvd_left (M i) (M j))
      let hj := d.trans (Nat.gcd_dvd_right (M i) (M j))
      let q : {p : ℕ // p.Prime} := ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩
      rw [Category.assoc, Category.assoc, reduce_comp, reduce_comp,
        restored y q _ i hi, restored y q _ j hj]
      exact congrArg (y.value q _) (Quot.sound h)⟩
  refine ⟨forward, backward, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    funext i
    apply vertex_ext rings casts k r T (hM i)
    intro p
    exact (vertexTuple_read rings casts k r T (hM i) (top (forward x) i) p).trans
      (project_mk x _ i _)
  · intro y
    apply data_ext
    funext p e q
    induction q using Quot.ind with
    | mk i => exact restored y p e i.val i.property

end CategoryTheory.higherInfinitesimalsTuple
