/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.CyclicLensChains
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Tactic

/-! # Integral homology of a cyclic ring of tetrahedra -/

public noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits
open scoped BigOperators

namespace CyclicTetrahedra

local notation "F" n:arg k:arg => Cell n k →₀ ℤ
variable {n : ℕ} [NeZero n]

private def balance (x : F n 1) : ℤ :=
  x (axis n) + x (equator n) - ∑ i, CyclicSum.partialSum (fun j ↦ x (spoke j)) i

def residue (x : F n 1) : ZMod n :=
  (balance x : ℤ)

private lemma balance_edge (a b : ℤ) (s : ZMod n → ℤ) :
    balance (edgeChain a b s) = a + b - ∑ i, CyclicSum.partialSum s i := by
  unfold balance; obtain ⟨u, v, w⟩ := edge_read a b s; rw [u, v]; simp_rw [w]

lemma residue_equator : residue (gen (equator n)) = (1 : ZMod n) := by
  classical
  have e : ∀ j : ZMod n, gen (equator n) (spoke j) = 0 := fun j ↦ by
    simp [gen, (edge_types j).2.2]
  have a : gen (equator n) (axis n) = 0 := by
    simp [gen, Ne.symm (edge_types (0 : ZMod n)).1]
  unfold residue balance; simp only [e, a]; simp [CyclicSum.partialSum, gen]

private lemma bound_balance (d f : ZMod n → ℤ) :
    balance (((chains n).d 2 1) (faceChain d f)) = (n : ℤ) * (d (-1) + f 0) := by
  rw [face_d, balance_edge]; simp_rw [CyclicSum.prefix_diff]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, CyclicSum.shift]
  simp [ZMod.card]; ring

lemma boundary_residue (x : F n 2) : residue (((chains n).d 2 1) x) = 0 := by
  let d := fun i : ZMod n ↦ x (bottom i); let f := fun i : ZMod n ↦ x (wall i)
  have h : faceChain d f = x := face_expansion x
  unfold residue; rw [← h, bound_balance]; simp

-- Put the desired axis coefficient on one wall. The partial sums then determine the bottom
-- faces up to a constant; divisibility of the balance makes that constant integral.
private lemma fill_cycle (x : F n 1) (hx : ((chains n).d 1 0) x = 0)
    (hz : residue x = 0) : ∃ y : F n 2, ((chains n).d 2 1) y = x := by
  classical
  let s := fun i : ZMod n ↦ x (spoke i); let a := x (axis n); let b := x (equator n)
  let P := CyclicSum.partialSum s
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (balance x) n).mp hz
  change a + b - ∑ i, P i = (n : ℤ) * k at hk
  let f (i : ZMod n) : ℤ := if i = 0 then a else 0
  let d (i : ZMod n) : ℤ := P i + k - f (i + 1)
  have fs : ∑ i, f i = a := by simp [f]
  have ds : ∑ i, d i = b := by
    unfold d
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, CyclicSum.shift, fs]
    simp [ZMod.card]; lia
  have g : (fun i ↦ d i + f (i + 1)) = fun i ↦ P i + k := by funext i; unfold d; ring
  have df : CyclicSum.diff (fun i ↦ P i + k) = s := by
    have h := CyclicSum.diff_prefix s ((edge_cycle x).mp hx); funext i
    have hi := congrFun h i; change P i - P (i - 1) = s i at hi
    change (P i + k) - (P (i - 1) + k) = _; linarith
  exact ⟨faceChain d f, by rw [face_d, fs, ds, g, df]; exact edge_expansion x⟩

/-- **A cyclic tetrahedral one-cycle bounds exactly when its residue vanishes.**

The residue adds the two loop coefficients, subtracts the sum of the inclusive partial
sums of the spoke coefficients, and reduces modulo $n$. On integral one-cycles, its
vanishing is equivalent to being the boundary of an integral face chain.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 8, printed p. 131. -/
lemma edge_boundary_iff (x : F n 1) (hx : ((chains n).d 1 0) x = 0) :
    (∃ y : F n 2, ((chains n).d 2 1) y = x) ↔ residue x = 0 :=
  ⟨fun ⟨y, e⟩ ↦ e ▸ boundary_residue y, fill_cycle x hx⟩

private def residueLinear : (F n 1) →ₗ[ℤ] ZMod n :=
  AddMonoidHom.toIntLinearMap
    { toFun := residue
      map_zero' := by simp [residue, balance, CyclicSum.partialSum]
      map_add' := by
        intro x y
        simp [residue, balance, CyclicSum.partialSum, Finset.sum_add_distrib]; ring }

private def equivH {R D : Type} [Ring R] [AddCommGroup D] [Module R D]
    (C : ShortComplex (ModuleCat R)) (p : C.g.hom.ker →ₗ[R] D) (onto : Surjective p)
    (eq : C.moduleCatToCycles.range = p.ker) : C.homology ≅ ModuleCat.of R D :=
  C.moduleCatHomologyIso ≪≫
    ((Submodule.quotEquivOfEq _ _ eq).trans
        (p.quotKerEquivOfSurjective onto)).toModuleIso

private abbrev sc (n j : ℕ) :=
  (chains n).sc' (j + 1) j (j - 1)

private def kerRead : (sc n 1).g.hom.ker →ₗ[ℤ] ZMod n :=
  residueLinear.comp ((sc n 1).g.hom.ker.subtype)

private def equatorCycle : (sc n 1).g.hom.ker :=
  ⟨gen (equator n), (edge_boundary (0 : ZMod n)).2.1⟩

private lemma read_onto : Surjective (kerRead (n := n)) := by
  intro z
  refine ⟨(z.val : ℤ) • equatorCycle, ?_⟩; rw [map_smul]
  change (z.val : ℤ) • residue (gen (equator n)) = z; rw [residue_equator]
  simp [zsmul_eq_mul]

private lemma read_ker : (sc n 1).moduleCatToCycles.range = (kerRead (n := n)).ker := by
  ext x; constructor
  · rintro ⟨y, rfl⟩; exact boundary_residue y
  · intro h; obtain ⟨y, e⟩ := fill_cycle x.val x.property h; exact ⟨y, Subtype.ext e⟩

private def hIso : (sc n 1).homology ≅ ModuleCat.of ℤ (ZMod n) :=
  equivH (sc n 1) (kerRead (n := n)) (read_onto (n := n)) (read_ker (n := n))

def degree_one (n : ℕ) [NeZero n] :
    (chains n).homology 1 ≅ ModuleCat.of ℤ (ZMod n) :=
  (chains n).homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫ hIso (n := n)

private def moveH (n k : ℕ) : (chains n).homology k ≅ (sc n k).homology :=
  (chains n).homologyIsoSc' (k + 1) k (k - 1) (by simp)
    (by cases k <;> simp)

-- Send an actual kernel representative to its homology class.
private def cls {k : ℕ} (x : (sc n k).g.hom.ker) : (chains n).homology k :=
  (moveH n k).inv ((sc n k).homologyπ ((sc n k).moduleCatCyclesIso.inv x))

omit [NeZero n] in
private lemma cls_eq {k : ℕ} (x : (sc n k).g.hom.ker) :
    (sc n k).moduleCatHomologyIso.hom ((moveH n k).hom (cls x)) =
      Submodule.Quotient.mk x := by
  let C := sc n k; unfold cls; rw [ModuleCat.hom_inv_apply]
  have e :=
    ConcreteCategory.congr_hom (ShortComplex.π_moduleCatCyclesIso_hom C)
      (C.moduleCatCyclesIso.inv x)
  change
    C.moduleCatHomologyIso.hom (C.homologyπ (C.moduleCatCyclesIso.inv x)) =
      C.moduleCatLeftHomologyData.π
        (C.moduleCatCyclesIso.hom (C.moduleCatCyclesIso.inv x)) at e
  rw [ModuleCat.hom_inv_apply] at e; exact e

def equatorialClass (n : ℕ) [NeZero n] : (chains n).homology 1 :=
  cls (k := 1) equatorCycle

/-- **The equatorial class generates the first integral homology group.**

The degree-one isomorphism sends the class of the oriented equatorial loop to
$1$ in the integers modulo $n$. For $n=1$ the target is the zero group.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 8, printed p. 131. -/
lemma equatorial_generator (n : ℕ) [NeZero n] :
    (degree_one n).hom (equatorialClass n) = 1 := by
  change
    ((Submodule.quotEquivOfEq _ _ (read_ker (n := n))).trans
          (kerRead.quotKerEquivOfSurjective read_onto))
        ((sc n 1).moduleCatHomologyIso.hom ((moveH n 1).hom (cls equatorCycle))) =
      1
  rw [cls_eq]; exact residue_equator

lemma degree_two (n : ℕ) [NeZero n] : IsZero ((chains n).homology 2) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  rw [(chains n).exactAt_iff' 3 2 1 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  change
    ∀ x : F n 2, ((chains n).d 2 1) x = 0 → ∃ z : F n 3, ((chains n).d 3 2) z = x
  intro x hx; let d (i : ZMod n) : ℤ := x (bottom i)
  let f (i : ZMod n) : ℤ := x (wall i)
  have rep : faceChain d f = x := face_expansion x
  let g (i : ZMod n) : ℤ := d i + f (i + 1)
  have e : edgeChain (∑ i, f i) (∑ i, d i) (CyclicSum.diff g) = 0 := by
    rw [← face_d, rep, hx]
  have a : ∑ i, f i = 0 :=
    ((edge_read ..).1.symm.trans (congrArg (fun c : F n 1 ↦ c (axis n)) e))
  have b : ∑ i, d i = 0 :=
    ((edge_read ..).2.1.symm.trans (congrArg (fun c : F n 1 ↦ c (equator n)) e))
  have z (i : ZMod n) : CyclicSum.diff g i = 0 :=
    ((edge_read ..).2.2 i).symm.trans (congrArg (fun c : F n 1 ↦ c (spoke i)) e)
  -- Closedness says the shifted face totals form a constant sequence of total zero.
  have eq := CyclicSum.constant_of_diff z
  have sum : ∑ i, g i = 0 := by
    unfold g
    rw [Finset.sum_add_distrib, CyclicSum.shift, a, b, add_zero]
  have cst : g = fun _ ↦ g 0 := funext eq
  have g0 : g 0 = 0 := by
    rw [cst] at sum
    simpa [ZMod.card, NeZero.ne n] using sum
  let t (i : ZMod n) : ℤ := CyclicSum.partialSum d (i - 1)
  have td (i : ZMod n) : t (i + 1) - t i = d i := by
    have u := congrFun (CyclicSum.diff_prefix d b) i
    simpa only [t, add_sub_cancel_right, CyclicSum.diff] using u
  have tf (i : ZMod n) : t (i - 1) - t i = f i := by
    have u := td (i - 1)
    have v : g (i - 1) = 0 := (eq _).trans g0; unfold g at v
    rw [sub_add_cancel] at u v; linarith
  refine ⟨topChain t, ?_⟩
  rw [sector_d, show (fun i ↦ t (i + 1) - t i) = d from funext td,
    show (fun i ↦ t (i - 1) - t i) = f from funext tf, rep]

lemma degree_high (n k : ℕ) : IsZero ((chains n).homology (k + 4)) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  apply HomologicalComplex.ExactAt.of_isZero
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ (F n (k + 4)))

private lemma d4 (n : ℕ) : (chains n).d 4 3 = 0 := by
  apply ModuleCat.free_hom_ext
  intro c; exact isEmptyElim (α := Cell n (0 + 4)) c

def orientedSum (n : ℕ) [NeZero n] : F n 3 :=
  topChain (fun _ ↦ 1)

lemma oriented_cycle (n : ℕ) [NeZero n] : ((chains n).d 3 2) (orientedSum n) = 0 := by
  unfold orientedSum; rw [sector_d]; ext c
  rcases faces c with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact (face_read ..).1.trans (sub_self _)
  · exact (face_read ..).2.trans (sub_self _)

private lemma cycle_top (x : F n 3) (hx : ((chains n).d 3 2) x = 0) (i : ZMod n) :
    x (sector i) = x (sector (0 : ZMod n)) := by
  let t (i : ZMod n) : ℤ := x (sector i); have e := sector_d t
  rw [top_expansion, hx] at e; apply CyclicSum.constant_of_diff (f := t) _ i
  intro j
  have u :=
    ((face_read ..).2).symm.trans (congrArg (fun c : F n 2 ↦ c (wall j)) e.symm)
  change t (j - 1) - t j = 0 at u; unfold CyclicSum.diff; lia

private def topKer : (sc n 3).g.hom.ker ≃ₗ[ℤ] ℤ where
  toFun x := Finsupp.lapply (R := ℤ) (M := ℤ) (sector (0 : ZMod n)) x.val
  invFun a :=
    ⟨a • orientedSum n, by
      change ((chains n).d 3 2).hom _ = 0; rw [map_smul]
      change a • ((chains n).d 3 2) (orientedSum n) = 0
      rw [oriented_cycle, smul_zero]⟩
  left_inv x := by
    apply Subtype.ext; apply Finsupp.ext; intro c
    obtain ⟨i, rfl⟩ := sectors c
    change _ * topChain (fun _ : ZMod n ↦ 1) (sector i) = _; rw [top_read, mul_one]
    exact (cycle_top x.val x.property i).symm
  right_inv a := by
    change a * topChain (fun _ : ZMod n ↦ 1) (sector (0 : ZMod n)) = a
    rw [top_read, mul_one]
  map_add' a b := rfl
  map_smul' a b := rfl

private def topToKer (n : ℕ) :
    (chains n).homology 3 ≅ (sc n 3).moduleCatLeftHomologyData.K :=
  ((chains n).isoHomologyπ 4 3 (by simp) (d4 n)).symm ≪≫
    (chains n).cyclesIsoSc' 4 3 2 (by simp) (by simp) ≪≫ (sc n 3).moduleCatCyclesIso

def degree_three (n : ℕ) [NeZero n] : (chains n).homology 3 ≅ ModuleCat.of ℤ ℤ :=
  topToKer n ≪≫ (topKer (n := n)).toModuleIso

private def topRep (n : ℕ) [NeZero n] : (sc n 3).g.hom.ker :=
  ⟨orientedSum n, oriented_cycle n⟩

def orientedClass (n : ℕ) [NeZero n] : (chains n).homology 3 :=
  (topToKer n).inv (topRep n)

/-- **The sum of the oriented tetrahedra generates the third homology group.**

The integral degree-three isomorphism sends the class with coefficient one on each
oriented sector to $1$ in the integers.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 8, printed p. 131. -/
lemma oriented_generator (n : ℕ) [NeZero n] :
    (degree_three n).hom (orientedClass n) = 1 := by
  change topKer ((topToKer n).hom ((topToKer n).inv (topRep n))) = 1
  rw [ModuleCat.hom_inv_apply]; exact top_read _ _

private def aug (n : ℕ) : (F n 0) →ₗ[ℤ] ℤ :=
  Finsupp.lapply (pole n) + Finsupp.lapply (rim n)

omit [NeZero n] in
private lemma aug_eq (x : F n 0) : aug n x = x (pole n) + x (rim n) := rfl

private lemma aug_sur (n : ℕ) : Surjective (aug n) := by
  intro a
  refine ⟨a • gen (pole n), ?_⟩; rw [aug_eq]
  simp [gen, vertices_ne n]

private lemma aug_range : ((chains n).d 1 0).hom.range = (aug n).ker := by
  ext x; constructor
  · rintro ⟨y, rfl⟩; change aug n (((chains n).d 1 0) y) = 0
    have e := edge_d (y (axis n)) (y (equator n)) (fun i ↦ y (spoke i))
    rw [edge_expansion] at e; rw [e, map_smul, map_sub]
    simp [aug_eq, gen, vertices_ne n, Ne.symm (vertices_ne n)]
  · intro h; change x (pole n) + x (rim n) = 0 at h
    refine ⟨x (rim n) • gen (spoke (0 : ZMod n)), ?_⟩; rw [map_smul]
    change _ • ((chains n).d 1 0) (gen (spoke _)) = x; rw [(edge_boundary _).2.2]
    ext c
    rcases vertices c with rfl | rfl <;>
        simp [gen, vertices_ne n, Ne.symm (vertices_ne n)]
    lia

def degree_zero (n : ℕ) [NeZero n] : (chains n).homology 0 ≅ ModuleCat.of ℤ ℤ :=
  (chains n).isoHomologyι₀ ≪≫
    (chains n).opcyclesIsoSc' 1 0 0 (by simp) (by simp) ≪≫
      (sc n 0).moduleCatOpcyclesIso ≪≫
        ((Submodule.quotEquivOfEq _ _ aug_range).trans
            ((aug n).quotKerEquivOfSurjective (aug_sur n))).toModuleIso

lemma residue_formula (x : F n 1) :
    residue x = ((x (axis n) + x (equator n) -
      ∑ i, CyclicSum.partialSum (fun j ↦ x (spoke j)) i : ℤ) : ZMod n) := by
  unfold residue balance
  rfl

-- Transport the concrete kernel element into the native cycles object.
private def liftCycle {k : ℕ} (x : (sc n k).g.hom.ker) : (chains n).cycles k :=
  ((chains n).cyclesIsoSc' (k + 1) k (k - 1) (by simp) (by cases k <;> simp)).inv
    ((sc n k).moduleCatCyclesIso.inv x)

omit [NeZero n] in
private lemma liftCycle_val {k : ℕ} (x : (sc n k).g.hom.ker) :
    (chains n).iCycles k (liftCycle x) = x.val := by
  let C := sc n k
  let y := C.moduleCatCyclesIso.inv x
  have h := ConcreteCategory.congr_hom ((chains n).cyclesIsoSc'_inv_iCycles
    (k + 1) k (k - 1) (by simp) (by cases k <;> simp)) y
  exact h.trans (ConcreteCategory.congr_hom C.moduleCatCyclesIso_inv_iCycles x)

omit [NeZero n] in
private lemma liftCycle_class {k : ℕ} (x : (sc n k).g.hom.ker) :
    (chains n).homologyπ k (liftCycle x) = cls x := by
  have h := ConcreteCategory.congr_hom ((chains n).π_homologyIsoSc'_inv
    (k + 1) k (k - 1) (by simp) (by cases k <;> simp)) ((sc n k).moduleCatCyclesIso.inv x)
  exact h.symm

lemma equatorial_representative (n : ℕ) [NeZero n] :
    ∃ z : (chains n).cycles 1, (chains n).iCycles 1 z = gen (equator n) ∧
      (chains n).homologyπ 1 z = equatorialClass n :=
  ⟨liftCycle equatorCycle, liftCycle_val equatorCycle, liftCycle_class equatorCycle⟩

lemma oriented_coeff (i : ZMod n) : orientedSum n (sector i) = 1 := top_read _ i

lemma oriented_representative (n : ℕ) [NeZero n] :
    ∃ z : (chains n).cycles 3, (chains n).iCycles 3 z = orientedSum n ∧
      (chains n).homologyπ 3 z = orientedClass n :=
  ⟨liftCycle (topRep n), liftCycle_val (topRep n), rfl⟩

/-- **The cyclic tetrahedral lens complex has first homology of order $n$.**

For $n>0$, glue the vertical faces of consecutive tetrahedral sectors and the bottom
face of sector $i$ to the top face of sector $i+1$, in cyclic order. The integral
simplicial homology is infinite cyclic in degrees zero and three, cyclic of order $n$ in
degree one, and zero in degree two and every degree above three.

Source: Posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 8, printed p. 131. -/
lemma simplicial_homology (n : ℕ) [NeZero n] :
    Nonempty ((chains n).homology 0 ≅ ModuleCat.of ℤ ℤ) ∧
      Nonempty ((chains n).homology 1 ≅ ModuleCat.of ℤ (ZMod n)) ∧
      IsZero ((chains n).homology 2) ∧ Nonempty ((chains n).homology 3 ≅ ModuleCat.of ℤ ℤ) ∧
      ∀ k, IsZero ((chains n).homology (k + 4)) :=
  ⟨⟨degree_zero n⟩, ⟨degree_one n⟩, degree_two n, ⟨degree_three n⟩, degree_high n⟩

end CyclicTetrahedra
