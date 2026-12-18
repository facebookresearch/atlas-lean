/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.SourceRetractHomology
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic

/-!
# Noncommutative source coefficients and original class quotients

Use the actual source retract \(R\triangleleft R^2\) over an arbitrary ring,
with inclusion \(x\mapsto(x,0)\) and first-coordinate retraction. Give both
modules the literal zero-differential cochain complexes in every integer degree.
The original class of \((x,y)\mapsto xu+yv\) restricts to the class of \(x\mapsto xu\).

Diagonal source coefficients \((a,b)\) act by \((u,v)\mapsto(au,bv)\).
For \(R=M_2(\mathbb Z/4)\), this retains the distinct products \(E_{12}E_{21}\)
and \(E_{21}E_{12}\). The nonzero complementary diagonal coefficient compresses
to zero and acts nontrivially on the larger classes. The off-diagonal original
source map sends a genuine restriction-kernel class outside that kernel.

All classes use the original native additive homotopy chart. Their nonzero
values are proved from actual zero-differential homotopies, not assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.Limits.WeightedKernel CochainComplex.HomComplex

namespace SourceRetractMatrixClasses

universe u

variable (R : Type u) [Ring R]

/-- **The original module category uses the actual ring universe.**
Use native left \(R\)-modules with carriers in the same universe as \(R\).

Source: derived here.
-/
abbrev C := ModuleCat.{u} R

/-- **The actual smaller zero-differential complex has regular-module terms.**
At each integer its object is the native left regular \(R\)-module, with zero differential.

Source: derived here.
-/
def K : CochainComplex (C R) ℤ where
  X _ := ModuleCat.of R R
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- **The actual larger complex has two regular-module coordinates.**
At every integer its object is \(R^2\), with literal zero differential.

Source: derived here.
-/
def P : CochainComplex (C R) ℤ where
  X _ := ModuleCat.of R (R × R)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- **The original source inclusion is the first-coordinate inclusion.**
Each native module component sends \(x\) to \((x,0)\).

Source: derived here.
-/
def inclusion : K R ⟶ P R where
  f _ := ModuleCat.ofHom (LinearMap.inl R R R)
  comm' _ _ _ := by simp [K, P]

/-- **The original source retraction is first-coordinate projection.**
Each component sends \((x,y)\) to \(x\), in the same left \(R\)-module category.

Source: derived here.
-/
def retraction : P R ⟶ K R where
  f _ := ModuleCat.ofHom (LinearMap.fst R R R)
  comm' _ _ _ := by simp [K, P]

/-- **The actual complex maps form a native retract.**
Their literal composition is identity on the regular-module complex.

Source: derived here.
-/
def complexRetract : Retract (K R) (P R) where
  i := inclusion R
  r := retraction R
  retract := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- **The original homotopy objects retain the actual source retract.**
Apply only the native quotient functor to the original inclusion and retraction.

Source: derived here.
-/
def homotopyRetract :
    Retract ((HomotopyCategory.quotient (C R) (.up ℤ)).obj (K R))
      ((HomotopyCategory.quotient (C R) (.up ℤ)).obj (P R)) :=
  (complexRetract R).map (HomotopyCategory.quotient (C R) (.up ℤ))

variable {R}

/-- **Right multiplication is linear on the actual left regular module.**
For arbitrary \(R\), \(x\mapsto xa\) is left \(R\)-linear by associativity.

Source: derived here.
-/
def rightLinear (a : R) : R →ₗ[R] R where
  toFun x := x * a
  map_add' x y := add_mul x y a
  map_smul' r x := by
    change (r * x) * a = r * (x * a)
    exact mul_assoc r x a

/-- **The actual two-coordinate row is an original linear map.**
For \(a,b\in R\), use \((x,y)\mapsto xa+yb\) on the native left module \(R^2\).

Source: derived here.
-/
def rowLinear (a b : R) : R × R →ₗ[R] R :=
  (rightLinear a).comp (LinearMap.fst R R R) +
    (rightLinear b).comp (LinearMap.snd R R R)

/-- **The diagonal source map retains ordered right multiplication.**
For \(a,b\in R\), use \((x,y)\mapsto(xa,yb)\) on the same original module.

Source: derived here.
-/
def diagonalLinear (a b : R) : R × R →ₗ[R] R × R :=
  ((rightLinear a).comp (LinearMap.fst R R R)).prod
    ((rightLinear b).comp (LinearMap.snd R R R))

/-- **The original smaller complex has right-multiplication endomorphisms.**
At every integer, the native component is \(x\mapsto xa\); zero differentials commute.

Source: derived here.
-/
def smallerEnd (a : R) : End (K R) := End.of
  { f := fun _ => ModuleCat.ofHom (rightLinear a)
    comm' := fun _ _ _ => by simp [K] }

/-- **The original larger complex has diagonal source endomorphisms.**
Every component is \((x,y)\mapsto(xa,yb)\), in the same native module category.

Source: derived here.
-/
def diagonalEnd (a b : R) : End (P R) := End.of
  { f := fun _ => ModuleCat.ofHom (diagonalLinear a b)
    comm' := fun _ _ _ => by simp [P] }

/-- **The original right-multiplication map has its actual integer-shifted target.**
For \(n\in\mathbb Z\), send each component by \(x\mapsto xa\) into \(K[n]\).
Its differential remains literally zero after the native shift.

Source: derived here.
-/
def smallerShiftedMap (a : R) (n : ℤ) : K R ⟶ (K R)⟦n⟧ where
  f _ := ModuleCat.ofHom (rightLinear a)
  comm' _ _ _ := by simp [K]

/-- **The original row map has its actual shifted target.**
For \(n\in\mathbb Z\), every component is \((x,y)\mapsto xa+yb\) into \(K[n]\).
No quasi-isomorphism or cohomology premise is used.

Source: derived here.
-/
def rowShiftedMap (a b : R) (n : ℤ) : P R ⟶ (K R)⟦n⟧ where
  f _ := ModuleCat.ofHom (rowLinear a b)
  comm' _ _ _ := by simp [K, P]

private theorem diagonal_inclusion (a b : R) :
    (complexRetract R).i ≫ (diagonalEnd a b).asHom =
      (smallerEnd a).asHom ≫ (complexRetract R).i := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> simp [complexRetract, inclusion, diagonalEnd, smallerEnd,
    diagonalLinear, rightLinear]

private theorem diagonal_retraction (a b : R) :
    (diagonalEnd a b).asHom ≫ (complexRetract R).r =
      (complexRetract R).r ≫ (smallerEnd a).asHom := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private theorem diagonal_commutes_projector (a b : R) :
    Commute (diagonalEnd a b) (retractEndProjector (complexRetract R)) := by
  apply End.ext
  change ((complexRetract R).r ≫ (complexRetract R).i) ≫ (diagonalEnd a b).asHom =
    (diagonalEnd a b).asHom ≫ ((complexRetract R).r ≫ (complexRetract R).i)
  rw [Category.assoc, diagonal_inclusion, ← Category.assoc,
    ← diagonal_retraction, Category.assoc]

/-- **The diagonal coefficient belongs to the actual homotopy projector centralizer.**
The original diagonal map intertwines the original inclusion and retraction,
so its native quotient endomorphism commutes with the actual projector.

Source: derived here.
-/
def diagonalCoefficient (a b : R) :
    Subring.centralizer ({retractEndProjector (homotopyRetract R)} :
      Set (End ((HomotopyCategory.quotient (C R) (.up ℤ)).obj (P R)))) := by
  let Q := HomotopyCategory.quotient (C R) (.up ℤ)
  refine ⟨Q.mapEnd (diagonalEnd a b), ?_⟩
  apply Subring.mem_centralizer_iff.mpr
  intro p hp
  have hp' : p = retractEndProjector (homotopyRetract R) := Set.mem_singleton_iff.mp hp
  subst p
  have hproj : Q.mapEnd (retractEndProjector (complexRetract R)) =
      retractEndProjector (homotopyRetract R) := by
    apply End.ext
    change Q.map ((complexRetract R).r ≫ (complexRetract R).i) =
      Q.map (complexRetract R).r ≫ Q.map (complexRetract R).i
    exact Q.map_comp _ _
  have h := congrArg (fun t : End (P R) => Q.mapEnd t)
    (diagonal_commutes_projector a b).eq
  simpa only [map_mul, hproj] using h.symm

/-- **The diagonal coefficient compresses to the original first-coordinate endomorphism.**
For \((a,b)\), the actual compressed coefficient is the native quotient of right
multiplication by \(a\) on the smaller complex.

Source: derived here.
-/
theorem diagonalCoefficient_compression (a b : R) :
    retractCentralizerAction (homotopyRetract R) (diagonalCoefficient a b) =
      (HomotopyCategory.quotient (C R) (.up ℤ)).mapEnd (smallerEnd a) := by
  let Q := HomotopyCategory.quotient (C R) (.up ℤ)
  apply End.ext
  change Q.map (inclusion R) ≫ Q.map (diagonalEnd a b).asHom ≫
    Q.map (retraction R) = Q.map (smallerEnd a).asHom
  rw [← Q.map_comp, ← Q.map_comp]
  apply congrArg Q.map
  rw [diagonal_retraction, ← Category.assoc, (complexRetract R).retract,
    Category.id_comp]

/-- **The original smaller class is defined by its actual shifted map.**
Use the native additive chart inverse of the quotient of \(x\mapsto xa\).
This gives an original degree-\(n\) class for every integer \(n\).

Source: derived here.
-/
def smallerClass (a : R) (n : ℤ) : CohomologyClass (K R) (K R) n :=
  (CohomologyClass.homAddEquiv (K R) (K R) n).symm
    ((HomotopyCategory.quotient (C R) (.up ℤ)).map (smallerShiftedMap a n))

/-- **The original row class is defined by the actual two-coordinate shifted map.**
Use the native chart inverse of \((x,y)\mapsto xu+yv\), with the original
complexes and degree-\(n\) shift unchanged.

Source: derived here.
-/
def rowClass (a b : R) (n : ℤ) : CohomologyClass (P R) (K R) n :=
  (CohomologyClass.homAddEquiv (P R) (K R) n).symm
    ((HomotopyCategory.quotient (C R) (.up ℤ)).map (rowShiftedMap a b n))

local instance smallerClassModule (n : ℤ) :
    Module (Subring.centralizer ({retractEndProjector (homotopyRetract R)} :
      Set (End ((HomotopyCategory.quotient (C R) (.up ℤ)).obj (P R)))))ᵐᵒᵖ
      (CohomologyClass (K R) (K R) n) :=
  sourceRetractSmallerClassModule (K R) (P R) (K R) n (homotopyRetract R)

local instance largerClassModule (n : ℤ) :
    Module (Subring.centralizer ({retractEndProjector (homotopyRetract R)} :
      Set (End ((HomotopyCategory.quotient (C R) (.up ℤ)).obj (P R)))))ᵐᵒᵖ
      (CohomologyClass (P R) (K R) n) :=
  sourceRetractLargerClassModule (K R) (P R) (K R) n (homotopyRetract R)

/-- **The actual class restriction reads the first row coefficient.**
The original row class \((a,b)\) restricts to the original smaller class \(a\).

Source: derived here.
-/
theorem restrict_rowClass (a b : R) (n : ℤ) :
    sourceRetractClassRestrict (K R) (P R) (K R) n (homotopyRetract R)
      (rowClass a b n) = smallerClass a n := by
  apply (CohomologyClass.homAddEquiv (K R) (K R) n).injective
  rw [sourceRetractClassRestrict_chart]
  simp only [rowClass, smallerClass, AddEquiv.apply_symm_apply]
  rw [← Functor.map_comp]
  apply congrArg (HomotopyCategory.quotient (C R) (.up ℤ)).map
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x * a + 0 * b = x * a
  rw [zero_mul, add_zero]

/-- **The actual class extension inserts a zero second row coefficient.**
The original smaller class \(a\) extends to the original row class \((a,0)\).

Source: derived here.
-/
theorem extend_smallerClass (a : R) (n : ℤ) :
    sourceRetractClassExtend (K R) (P R) (K R) n (homotopyRetract R)
      (smallerClass a n) = rowClass a 0 n := by
  apply (CohomologyClass.homAddEquiv (P R) (K R) n).injective
  rw [sourceRetractClassExtend_chart]
  simp only [rowClass, smallerClass, AddEquiv.apply_symm_apply]
  rw [← Functor.map_comp]
  apply congrArg (HomotopyCategory.quotient (C R) (.up ℤ)).map
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x.1 * a = x.1 * a + x.2 * 0
  rw [mul_zero, add_zero]

/-- **The original row class is zero exactly when both coefficients are zero.**
If its actual shifted map is null-homotopic, the literal zero differentials
force its degree-zero component to vanish. The two coordinate basis values
therefore recover \(a=0\) and \(b=0\).

Source: derived here.
-/
theorem rowClass_eq_zero_iff (a b : R) (n : ℤ) :
    rowClass a b n = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hc := congrArg (CohomologyClass.homAddEquiv (P R) (K R) n) h
    simp only [rowClass, AddEquiv.apply_symm_apply, map_zero] at hc
    obtain ⟨H⟩ := (HomotopyCategory.quotient_map_eq_zero_iff (rowShiftedMap a b n)).1 hc
    have h0 := H.comm 0
    rw [HomologicalComplex.dNext_eq H.hom
        (show (ComplexShape.up ℤ).Rel 0 1 by simp),
      HomologicalComplex.prevD_eq H.hom
        (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)] at h0
    have hdP : (P R).d 0 1 = 0 := rfl
    have hdK : ((K R)⟦n⟧).d (-1) 0 = 0 := by simp [K]
    simp only [hdP, hdK, zero_comp, comp_zero, zero_add, HomologicalComplex.zero_f] at h0
    change ModuleCat.ofHom (rowLinear a b) = 0 at h0
    have ha := congrArg (fun f : ModuleCat.of R (R × R) ⟶ ModuleCat.of R R =>
      f.hom (1, 0)) h0
    have hb := congrArg (fun f : ModuleCat.of R (R × R) ⟶ ModuleCat.of R R =>
      f.hom (0, 1)) h0
    change 1 * a + 0 * b = 0 at ha
    change 0 * a + 1 * b = 0 at hb
    exact ⟨by simpa only [one_mul, zero_mul, add_zero] using ha,
      by simpa only [one_mul, zero_mul, zero_add] using hb⟩
  · rintro ⟨rfl, rfl⟩
    have hz : rowShiftedMap (0 : R) 0 n = 0 := by
      apply HomologicalComplex.hom_ext
      intro i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change x.1 * 0 + x.2 * 0 = 0
      rw [mul_zero, mul_zero, add_zero]
    simp only [rowClass, hz, Functor.map_zero, map_zero]

/-- **The original smaller class is zero exactly when its coefficient is zero.**
Use the actual extension to the row \((a,0)\) for the forward implication,
and actual restriction of the zero row for the reverse implication.

Source: derived here.
-/
theorem smallerClass_eq_zero_iff (a : R) (n : ℤ) : smallerClass a n = 0 ↔ a = 0 := by
  constructor
  · intro h
    have he := congrArg
      (sourceRetractClassExtend (K R) (P R) (K R) n (homotopyRetract R)) h
    rw [extend_smallerClass, map_zero] at he
    exact ((rowClass_eq_zero_iff a 0 n).1 he).1
  · intro h
    rw [h, ← restrict_rowClass (0 : R) 0 n,
      (rowClass_eq_zero_iff (0 : R) 0 n).2 ⟨rfl, rfl⟩, map_zero]

/-- **The actual source coefficient multiplies smaller row values on the left.**
For the opposite centralizer action, the diagonal \((a,b)\) sends the original
smaller class \(u\) to the class of \(au\), with ordered ring multiplication.

Source: derived here.
-/
theorem diagonal_smul_smallerClass (a b u : R) (n : ℤ) :
    MulOpposite.op (diagonalCoefficient a b) • smallerClass u n = smallerClass (a * u) n := by
  apply (CohomologyClass.homAddEquiv (K R) (K R) n).injective
  rw [sourceRetractSmallerClass_smul_chart, diagonalCoefficient_compression]
  simp only [smallerClass, AddEquiv.apply_symm_apply]
  rw [← Functor.map_comp]
  apply congrArg (HomotopyCategory.quotient (C R) (.up ℤ)).map
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x * a) * u = x * (a * u)
  exact mul_assoc x a u

/-- **The actual source coefficient multiplies the two larger row values on the left.**
The diagonal \((a,b)\) sends \((u,v)\) to \((au,bv)\) on original classes.
The ring may be noncommutative, and no central scalar premise is used.

Source: derived here.
-/
theorem diagonal_smul_rowClass (a b u v : R) (n : ℤ) :
    MulOpposite.op (diagonalCoefficient a b) • rowClass u v n =
      rowClass (a * u) (b * v) n := by
  apply (CohomologyClass.homAddEquiv (P R) (K R) n).injective
  rw [sourceRetractLargerClass_smul_chart]
  simp only [rowClass, AddEquiv.apply_symm_apply]
  rw [← Functor.map_comp]
  apply congrArg (HomotopyCategory.quotient (C R) (.up ℤ)).map
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x.1 * a) * u + (x.2 * b) * v = x.1 * (a * u) + x.2 * (b * v)
  rw [mul_assoc, mul_assoc]

/-- **The actual smaller classes preserve subtraction of original coefficients.**
For \(a,b\in R\), the native additive chart gives
\([a-b]=[a]-[b]\), with the same original shifted maps.

Source: derived here.
-/
theorem smallerClass_sub (a b : R) (n : ℤ) :
    smallerClass (a - b) n = smallerClass a n - smallerClass b n := by
  apply (CohomologyClass.homAddEquiv (K R) (K R) n).injective
  simp only [smallerClass, AddEquiv.apply_symm_apply, map_sub]
  rw [← Functor.map_sub]
  apply congrArg (HomotopyCategory.quotient (C R) (.up ℤ)).map
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x * (a - b) = x * a - x * b
  exact mul_sub x a b

section NoncommutativeMatrix

/-- **The concrete coefficient ring is noncommutative and has characteristic four.**
Use \(S=M_2(\mathbb Z/4)\), with its native ordered matrix multiplication.

Source: derived here.
-/
abbrev S := Matrix (Fin 2) (Fin 2) (ZMod 4)

/-- **The original first diagonal matrix unit.**
Use \(E_{11}\) in the actual coefficient ring \(S=M_2(\mathbb Z/4)\).

Source: derived here.
-/
def E11 : S := !![1, 0; 0, 0]
/-- **The original upper off-diagonal matrix unit.**
Use \(E_{12}\in S\), whose upper-right entry is one and other entries are zero.

Source: derived here.
-/
def E12 : S := !![0, 1; 0, 0]
/-- **The original lower off-diagonal matrix unit.**
Use \(E_{21}\in S\), whose lower-left entry is one and other entries are zero.

Source: derived here.
-/
def E21 : S := !![0, 0; 1, 0]
/-- **The original second diagonal matrix unit.**
Use \(E_{22}\in S\), with lower-right entry one and other entries zero.

Source: derived here.
-/
def E22 : S := !![0, 0; 0, 1]

/-- **A nonzero complementary row is killed by the actual source restriction.**
Over \(M_2(\mathbb Z/4)\), the original row \((0,E_{12})\) is nonzero in
every degree and has zero restriction to the first-coordinate source.

Source: derived here.
-/
theorem matrix_row_kernel (n : ℤ) :
    rowClass (0 : S) E12 n ≠ 0 ∧
      sourceRetractClassRestrict (K S) (P S) (K S) n (homotopyRetract S)
        (rowClass (0 : S) E12 n) = 0 := by
  constructor
  · intro h
    exact (by decide : E12 ≠ 0) ((rowClass_eq_zero_iff (0 : S) E12 n).1 h).2
  · rw [restrict_rowClass, (smallerClass_eq_zero_iff (0 : S) n).2 rfl]

/-- **The two actual source-coefficient orders give different nonzero matrix units.**
Acting by \(E_{21}\) and then \(E_{12}\) gives the original class of \(E_{11}\).
The reverse order gives the original class of \(E_{22}\).

Source: derived here.
-/
theorem matrix_source_orders (n : ℤ) :
    MulOpposite.op (diagonalCoefficient E12 (0 : S)) •
        (MulOpposite.op (diagonalCoefficient E21 (0 : S)) • smallerClass (1 : S) n) =
      smallerClass E11 n ∧
    MulOpposite.op (diagonalCoefficient E21 (0 : S)) •
        (MulOpposite.op (diagonalCoefficient E12 (0 : S)) • smallerClass (1 : S) n) =
      smallerClass E22 n := by
  constructor
  · rw [diagonal_smul_smallerClass, diagonal_smul_smallerClass, mul_one,
      show E12 * E21 = E11 by decide]
  · rw [diagonal_smul_smallerClass, diagonal_smul_smallerClass, mul_one,
      show E21 * E12 = E22 by decide]

/-- **The actual ordered matrix source classes are distinct.**
The original degree-\(n\) classes of \(E_{11}\) and \(E_{22}\) differ,
because their nonzero difference is detected by the native zero-class criterion.

Source: derived here.
-/
theorem matrix_source_orders_distinct (n : ℤ) : smallerClass E11 n ≠ smallerClass E22 n := by
  intro h
  have hz : smallerClass (E11 - E22) n = 0 := by
    rw [smallerClass_sub, h, sub_self]
  exact (by decide : E11 - E22 ≠ 0) ((smallerClass_eq_zero_iff _ n).1 hz)

/-- **A nonzero actual centralizer coefficient lies in the compression kernel.**
The complementary diagonal \((0,E_{21})\) has zero compression but sends
the original nonzero row \((0,E_{12})\) to \((0,E_{22})\ne0\).

Source: derived here.
-/
theorem matrix_nonzero_compression_kernel (n : ℤ) :
    retractCentralizerAction (homotopyRetract S) (diagonalCoefficient (0 : S) E21) = 0 ∧
      diagonalCoefficient (0 : S) E21 ≠ 0 ∧
      MulOpposite.op (diagonalCoefficient (0 : S) E21) • rowClass (0 : S) E12 n =
        rowClass (0 : S) E22 n ∧ rowClass (0 : S) E22 n ≠ 0 := by
  have hc : retractCentralizerAction (homotopyRetract S)
      (diagonalCoefficient (0 : S) E21) = 0 := by
    rw [diagonalCoefficient_compression]
    have hs : smallerEnd (0 : S) = 0 := by
      apply End.ext
      apply HomologicalComplex.hom_ext
      intro i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact mul_zero x
    apply End.ext
    change (HomotopyCategory.quotient (C S) (.up ℤ)).map (smallerEnd (0 : S)).asHom = 0
    rw [hs]
    exact Functor.map_zero _
  have ha : MulOpposite.op (diagonalCoefficient (0 : S) E21) • rowClass (0 : S) E12 n =
      rowClass (0 : S) E22 n := by
    rw [diagonal_smul_rowClass, zero_mul, show E21 * E12 = E22 by decide]
  have hn : rowClass (0 : S) E22 n ≠ 0 := by
    intro h
    exact (by decide : E22 ≠ 0) ((rowClass_eq_zero_iff (0 : S) E22 n).1 h).2
  refine ⟨hc, ?_, ha, hn⟩
  intro h
  have hz : MulOpposite.op (diagonalCoefficient (0 : S) E21) •
      rowClass (0 : S) E12 n = 0 := by
    simp only [h, MulOpposite.op_zero, zero_smul]
  exact hn (ha.symm.trans hz)

/-- **The actual nonzero complementary coefficient has zero native quotient class.**
For the compression kernel in the original centralizer, the diagonal
\((0,E_{21})\) represents zero, while its larger class action remains nonzero.

Source: derived here.
-/
theorem matrix_kernel_quotient_zero (n : ℤ) :
    Ideal.Quotient.mk (RingHom.ker (retractCentralizerAction (homotopyRetract S)))
      (diagonalCoefficient (0 : S) E21) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change retractCentralizerAction (homotopyRetract S) (diagonalCoefficient (0 : S) E21) = 0
  exact (matrix_nonzero_compression_kernel n).1

/-- **The compressed source coefficient ring is genuinely noncommutative.**
The actual images of the diagonal \(E_{12}\) and \(E_{21}\) coefficients do
not commute: their source actions send the original identity-valued class to
the distinct classes of \(E_{11}\) and \(E_{22}\).

Source: derived here.
-/
theorem matrix_compressed_coefficients_noncommute (n : ℤ) :
    ¬ Commute
      (retractCentralizerAction (homotopyRetract S) (diagonalCoefficient E12 (0 : S)))
      (retractCentralizerAction (homotopyRetract S) (diagonalCoefficient E21 (0 : S))) := by
  intro h
  have hc := sourceRetractSmallerClass_smul_commute
    (K S) (P S) (K S) n (homotopyRetract S)
    (diagonalCoefficient E12 (0 : S)) (diagonalCoefficient E21 (0 : S)) h
    (smallerClass (1 : S) n)
  rw [(matrix_source_orders n).1, (matrix_source_orders n).2] at hc
  exact matrix_source_orders_distinct n hc

/-- **The compressed-kernel coefficient kills every original smaller class.**
For the actual complementary diagonal coefficient \((0,E_{21})\), all
original smaller classes vanish under its source action, even though its
larger action is nonzero by the preceding explicit row calculation.

Source: derived here.
-/
theorem matrix_kernel_kills_smaller (n : ℤ) (x : CohomologyClass (K S) (K S) n) :
    MulOpposite.op (diagonalCoefficient (0 : S) E21) • x = 0 :=
  sourceRetractSmallerClass_smul_zero (K S) (P S) (K S) n (homotopyRetract S)
    (diagonalCoefficient (0 : S) E21) (matrix_nonzero_compression_kernel n).1 x

/-- **A nonzero two-torsion original class is killed by a nonzero source value.**
The actual class of \(2E_{12}\ne0\) is killed by the source coefficient
\((2I,0)\), since \((2I)(2E_{12})=0\) in \(M_2(\mathbb Z/4)\).

Source: derived here.
-/
theorem matrix_source_two_torsion (n : ℤ) :
    smallerClass ((2 : S) * E12) n ≠ 0 ∧
      MulOpposite.op (diagonalCoefficient (2 : S) 0) •
        smallerClass ((2 : S) * E12) n = 0 := by
  constructor
  · intro h
    exact (by decide : (2 : S) * E12 ≠ 0) ((smallerClass_eq_zero_iff _ n).1 h)
  · rw [diagonal_smul_smallerClass,
      show (2 : S) * ((2 : S) * E12) = 0 by decide,
      (smallerClass_eq_zero_iff (0 : S) n).2 rfl]

/-- **The actual off-diagonal source endomorphism shifts the first coordinate.**
On the larger complex over \(S\), each component sends \((x,y)\) to \((0,x)\).

Source: derived here.
-/
def escapedSourceMap : End (P S) := End.of
  { f := fun _ => ModuleCat.ofHom
      ((0 : S × S →ₗ[S] S).prod (LinearMap.fst S S S))
    comm' := fun _ _ _ => by simp [P] }

/-- **The escaped original class uses actual source precomposition.**
Precompose the native chart of the row \((0,E_{12})\) by the original
off-diagonal source endomorphism and return through the same additive chart.

Source: derived here.
-/
def escapedRowClass (n : ℤ) : CohomologyClass (P S) (K S) n :=
  (CohomologyClass.homAddEquiv (P S) (K S) n).symm
    (((HomotopyCategory.quotient (C S) (.up ℤ)).mapEnd escapedSourceMap).asHom ≫
      CohomologyClass.homAddEquiv (P S) (K S) n (rowClass (0 : S) E12 n))

/-- **The original off-diagonal source map escapes the actual restriction kernel.**
Precomposition by \((x,y)\mapsto(0,x)\) sends the genuine kernel row
\((0,E_{12})\) to \((E_{12},0)\), with nonzero smaller restriction.
This map is used as an original arrow, not as a centralizer coefficient.

Source: derived here.
-/
theorem matrix_off_diagonal_escape (n : ℤ) :
    escapedRowClass n = rowClass E12 (0 : S) n ∧
      sourceRetractClassRestrict (K S) (P S) (K S) n (homotopyRetract S)
        (escapedRowClass n) ≠ 0 := by
  have he : escapedRowClass n = rowClass E12 (0 : S) n := by
    apply (CohomologyClass.homAddEquiv (P S) (K S) n).injective
    simp only [escapedRowClass, rowClass, AddEquiv.apply_symm_apply]
    rw [← Functor.map_comp]
    apply congrArg (HomotopyCategory.quotient (C S) (.up ℤ)).map
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change 0 * 0 + x.1 * E12 = x.1 * E12 + x.2 * 0
    rw [zero_mul, mul_zero, zero_add, add_zero]
  refine ⟨he, ?_⟩
  rw [he, restrict_rowClass]
  intro h
  exact (by decide : E12 ≠ 0) ((smallerClass_eq_zero_iff E12 n).1 h)

/-- **The original nonzero complementary class gives a native homology element.**
Return the actual row class \((0,E_{12})\) through the native homology chart,
on the original Hom complex from the larger source to the regular target.

Source: derived here.
-/
def complementaryHomologyClass (n : ℤ) : (HomComplex (P S) (K S)).homology n :=
  (homologyAddEquiv (P S) (K S) n).symm (rowClass (0 : S) E12 n)

/-- **The actual native homology restriction has a nonzero kernel in every degree.**
The original homology element of \((0,E_{12})\) is nonzero and has zero
smaller source restriction. Both assertions follow from the original
class calculation through the native homology-to-class charts.

Source: derived here.
-/
theorem matrix_native_homology_kernel (n : ℤ) :
    letI := sourceRetractSmallerHomologyModule (K S) (P S) (K S) n (homotopyRetract S)
    letI := sourceRetractLargerHomologyModule (K S) (P S) (K S) n (homotopyRetract S)
    complementaryHomologyClass n ≠ 0 ∧
      sourceRetractHomologyRestrict (K S) (P S) (K S) n (homotopyRetract S)
        (complementaryHomologyClass n) = 0 := by
  letI := sourceRetractSmallerHomologyModule (K S) (P S) (K S) n (homotopyRetract S)
  letI := sourceRetractLargerHomologyModule (K S) (P S) (K S) n (homotopyRetract S)
  constructor
  · intro h
    have hc := congrArg (homologyAddEquiv (P S) (K S) n) h
    simp only [complementaryHomologyClass, AddEquiv.apply_symm_apply, map_zero] at hc
    exact (matrix_row_kernel n).1 hc
  · apply (homologyAddEquiv (K S) (K S) n).injective
    rw [sourceRetractHomologyRestrict_chart]
    simp only [complementaryHomologyClass, AddEquiv.apply_symm_apply, map_zero]
    exact (matrix_row_kernel n).2

/-- **Positive degree retains both a genuine kernel and noncommuting source actions.**
The original degree-one row \((0,E_{12})\) is a nonzero restriction-kernel
class, and the actual source-coefficient orders remain distinct.

Source: derived here.
-/
theorem degree_one_source_controls :
    rowClass (0 : S) E12 1 ≠ 0 ∧
      sourceRetractClassRestrict (K S) (P S) (K S) 1 (homotopyRetract S)
        (rowClass (0 : S) E12 1) = 0 ∧ smallerClass E11 1 ≠ smallerClass E22 1 :=
  ⟨(matrix_row_kernel 1).1, (matrix_row_kernel 1).2, matrix_source_orders_distinct 1⟩

/-- **Negative degree retains the same original source-kernel and ordered coefficients.**
The actual degree-minus-two classes use the original native shift and
retain the same nonzero matrix values and distinct source-coefficient orders.

Source: derived here.
-/
theorem degree_minus_two_source_controls :
    rowClass (0 : S) E12 (-2) ≠ 0 ∧
      sourceRetractClassRestrict (K S) (P S) (K S) (-2) (homotopyRetract S)
        (rowClass (0 : S) E12 (-2)) = 0 ∧
      smallerClass E11 (-2) ≠ smallerClass E22 (-2) :=
  ⟨(matrix_row_kernel (-2)).1, (matrix_row_kernel (-2)).2, matrix_source_orders_distinct (-2)⟩

end NoncommutativeMatrix

end SourceRetractMatrixClasses
