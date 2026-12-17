/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.ScalarRestrictionIntertwiner
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum

/-!
# Nonzero matrix scalar transport and actual homotopy coherence

The coefficient ring is \(M_2(\mathbb Z/4)\). The source scalar map is identity;
the target scalar map conjugates by the swap matrix \(P\). The actual coefficient
\(\theta=P+P\) intertwines the two maps, is nonzero, and squares to zero.
Its original module component and the native degree-zero single-complex homology
map are nonzero and noninjective. On a zero-differential cochain complex with
nonzero module terms, an actual homotopy has right-multiplication-by-\(E_{12}\)
components. Its coefficient-composed component sends one to \(2E_{22}\neq0\).
Ordered matrix products \(E_{12}E_{21}\) and \(E_{21}E_{12}\) are distinct.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MatrixScalarHomotopyCoherence

/-- **Actual matrix coefficient ring.**

Use \(S=M_2(\mathbb Z/4)\), with ordinary ordered matrix multiplication.

Source: derived here.
-/
abbrev S := Matrix (Fin 2) (Fin 2) (ZMod 4)

/-- **Actual swap matrix.**

The off-diagonal entries of \(P\) are one; its diagonal entries are zero.

Source: derived here.
-/
def P : S := !![0, 1; 1, 0]
/-- **Original first diagonal matrix unit.**

Use \(E_{11}\in S\), with upper-left entry one and other entries zero.

Source: derived here.
-/
def E11 : S := !![1, 0; 0, 0]
/-- **Original second diagonal matrix unit.**

Use \(E_{22}\in S\), with lower-right entry one and other entries zero.

Source: derived here.
-/
def E22 : S := !![0, 0; 0, 1]
/-- **Original upper matrix unit.**

Use \(E_{12}\in S\), with upper-right entry one and other entries zero.

Source: derived here.
-/
def E12 : S := !![0, 1; 0, 0]
/-- **Original lower matrix unit.**

Use \(E_{21}\in S\), with lower-left entry one and other entries zero.

Source: derived here.
-/
def E21 : S := !![0, 0; 1, 0]
/-- **Actual doubled swap coefficient.**

Use \(\theta=P+P\); its nonzero off-diagonal entries are two modulo four.

Source: derived here.
-/
def θ : S := P + P

/-- **The actual swap matrix is its own inverse.**

The entries give \(P^2=1\) in the noncommutative matrix ring \(S\).

Source: derived here.
-/
theorem P_mul_P : P * P = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The two actual scalar maps differ by swap conjugation.**

Use \(\sigma=1_S\) and \(\tau(a)=PaP\); the latter is a ring map because \(P^2=1\).

Source: derived here.
-/
def σ : S →+* S := RingHom.id S

/-- **Actual target scalar restriction map.**

Use \(\tau(a)=PaP\) on the matrix ring, with \(P^2=1\) supplying multiplicativity.

Source: derived here.
-/
def τ : S →+* S where
  toFun a := P * a * P
  map_one' := by simpa using P_mul_P
  map_mul' a b := by
    symm
    calc
      (P * a * P) * (P * b * P) = P * a * (P * P) * b * P := by noncomm_ring
      _ = P * (a * b) * P := by rw [P_mul_P]; simp only [mul_one]; noncomm_ring
  map_zero' := by simp
  map_add' a b := by simp [mul_add, add_mul]

/-- **The actual doubled swap coefficient intertwines the scalar maps.**

For every matrix \(a\), \(\theta\sigma(a)=\tau(a)\theta\); no commutativity is used.

Source: derived here.
-/
theorem θ_intertwines (a : S) : θ * σ a = τ a * θ := by
  change (P + P) * a = (P * a * P) * (P + P)
  calc
    (P + P) * a = P * a + P * a := by noncomm_ring
    _ = P * a * (P * P) + P * a * (P * P) := by rw [P_mul_P]; simp
    _ = (P * a * P) * (P + P) := by noncomm_ring

/-- **The actual coefficient is nonzero.**

Its upper-right entry is \(2\neq0\) modulo four.

Source: derived here.
-/
theorem θ_ne_zero : θ ≠ 0 := by
  intro h
  have hh := congrFun (congrFun h 0) 1
  norm_num [θ, P] at hh

/-- **The actual coefficient squares to zero.**

The fourfold swap square is zero in characteristic four.

Source: derived here.
-/
theorem θ_mul_θ : θ * θ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [θ, P, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Original module category.**

Use the native category \(C=\mathrm{Mod}_S\) in carrier universe zero.

Source: derived here.
-/
abbrev C := ModuleCat.{0} S
/-- **Original regular coefficient module.**

Use the native left regular module \(M=S\) over the actual matrix ring.

Source: derived here.
-/
def M : C := ModuleCat.of S S
/-- **Actual identity scalar restriction.**

Use native restriction along \(\sigma=1_S\), with its canonical additive and exact instances.

Source: derived here.
-/
abbrev F : C ⥤ C := ModuleCat.restrictScalars σ
/-- **Actual conjugate scalar restriction.**

Use native restriction along \(\tau(a)=PaP\), with its canonical additive and exact instances.

Source: derived here.
-/
abbrev G : C ⥤ C := ModuleCat.restrictScalars τ
/-- **Actual noninvertible scalar transformation.**

Multiplication by \(\theta\) gives \(\alpha:F\to G\) from the proved intertwiner equation.

Source: derived here.
-/
def α : F ⟶ G := ModuleCat.restrictScalarsIntertwiner σ τ θ θ_intertwines

/-- **The actual scalar component has nonzero value on one.**

The same underlying module element maps to \(\theta\).

Source: derived here.
-/
theorem α_one : (α.app M).hom (show F.obj M from (1 : S)) =
    (show G.obj M from θ) := by
  change θ * (1 : S) = θ
  exact mul_one θ

/-- **The actual scalar component kills a nonzero original element.**

The source element \(\theta\neq0\) maps to \(\theta^2=0\).

Source: derived here.
-/
theorem α_θ : (α.app M).hom (show F.obj M from θ) = 0 := by
  change θ * θ = 0
  exact θ_mul_θ

/-- **The actual component is noninjective.**

The original nonzero element \(\theta\) and zero have equal images.

Source: derived here.
-/
theorem α_not_injective : ¬ Function.Injective (α.app M).hom := by
  intro h
  have hh := h (α_θ.trans (map_zero (α.app M).hom).symm)
  change θ = 0 at hh
  exact θ_ne_zero hh

/-- **The actual component is nonzero.**

Its value on one is the nonzero coefficient \(\theta\).

Source: derived here.
-/
theorem α_ne_zero : α.app M ≠ 0 := by
  intro h
  have hh := congrArg (fun f : F.obj M ⟶ G.obj M =>
    f.hom (show F.obj M from (1 : S))) h
  rw [α_one, ModuleCat.hom_zero, LinearMap.zero_apply] at hh
  exact θ_ne_zero hh

/-- **The target scalar map changes the original diagonal idempotent.**

The actual value \(\tau(E_{11})=E_{22}\) differs from \(\sigma(E_{11})\).

Source: derived here.
-/
theorem τ_E11 : τ E11 = E22 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [τ, P, E11, E22, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The two original scalar maps are distinct.**

The first diagonal idempotent has values \(E_{11}\) and \(E_{22}\).

Source: derived here.
-/
theorem σ_ne_τ : σ ≠ τ := by
  intro h
  have hh := congrArg (fun f : S →+* S => f E11) h
  rw [τ_E11] at hh
  have he := congrFun (congrFun hh 0) 0
  norm_num [σ, E11, E22] at he

/-- **Ordered original matrix products are genuinely distinct.**

The products are \(E_{11}\) and \(E_{22}\), so no commutativity shortcut is valid.

Source: derived here.
-/
theorem ordered_products_ne : E12 * E21 ≠ E21 * E12 := by
  intro h
  have hh := congrFun (congrFun h 0) 0
  norm_num [E12, E21, Matrix.mul_apply, Fin.sum_univ_two] at hh

/-- **The coefficient-composed homotopy value is nonzero.**

The original product \(\theta E_{12}\) has lower-right entry two.

Source: derived here.
-/
theorem θ_E12_ne_zero : θ * E12 ≠ 0 := by
  intro h
  have hh := congrFun (congrFun h 1) 1
  norm_num [θ, P, E12, Matrix.mul_apply, Fin.sum_univ_two] at hh

/-- **The original unbounded cochain complex has nonzero module terms.**

All terms are the original regular module \(M\), and all differentials are zero.
This is a constructed complex, not a zero-homology hypothesis.

Source: derived here.
-/
def K : CochainComplex C ℤ where
  X _ := M
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- **Actual regular-module coefficient endomorphism.**

For \(a\in S\), right multiplication \(x\mapsto xa\) is left \(S\)-linear, without commutativity.

Source: derived here.
-/
def rightMul (a : S) : M ⟶ M := ModuleCat.ofHom
  { toFun x := x * a
    map_add' x y := add_mul x y a
    map_smul' r x := by
      change (r * x) * a = r * (x * a)
      exact mul_assoc r x a }

/-- **An actual homotopy retains nonzero matrix components.**

For the constructed zero-differential complex, \(h:1_K\simeq1_K\) has component
right multiplication by \(E_{12}\) whenever \(j+1=i\), and zero otherwise.

Source: derived here.
-/
def h : Homotopy (𝟙 K) (𝟙 K) where
  hom i j := if j + 1 = i then rightMul E12 else 0
  zero i j hij := by
    have hn : ¬ j + 1 = i := hij
    simp only [if_neg hn]
  comm i := by
    simp [HomologicalComplex.dNext, HomologicalComplex.prevD,
      HomologicalComplex.dFrom, HomologicalComplex.dTo, K]

/-- **Actual coefficient-composed homotopy.**

Use the native mapped homotopy \(F(h)\) followed by the complex component \(\alpha_K\).

Source: derived here.
-/
abbrev leftHomotopy :=
  (F.mapHomotopy h).compRight ((NatTrans.mapHomologicalComplex α (.up ℤ)).app K)

/-- **The actual coefficient-composed homotopy has nonzero value.**

Its \(1\to0\) component sends one to \(\theta E_{12}\neq0\).

Source: derived here.
-/
theorem leftHomotopy_component_one :
    (leftHomotopy.hom (1 : ℤ) 0).hom (show F.obj M from (1 : S)) =
      (show G.obj M from θ * E12) := by
  change θ * ((1 : S) * E12) = θ * E12
  rw [one_mul]

/-- **Actual nonzero homotopy component value.**

Its original value on one is \(\theta E_{12}=2E_{22}\ne0\).

Source: derived here.
-/
theorem leftHomotopy_component_ne_zero :
    (leftHomotopy.hom (1 : ℤ) 0).hom (show F.obj M from (1 : S)) ≠ 0 := by
  rw [leftHomotopy_component_one]
  exact θ_E12_ne_zero

/-- **The complete native homotopies agree after actual endpoint alignment.**

The transformation is noninvertible and the displayed homotopy component is
nonzero; native endpoint equality homotopies retain the witness.

Source: derived here.
-/
theorem actual_homotopy_coherence :
    leftHomotopy =
      ((Homotopy.ofEq ((NatTrans.mapHomologicalComplex α (.up ℤ)).naturality (𝟙 K))).trans
        ((G.mapHomotopy h).compLeft ((NatTrans.mapHomologicalComplex α (.up ℤ)).app K))).trans
          (Homotopy.ofEq ((NatTrans.mapHomologicalComplex α (.up ℤ)).naturality (𝟙 K)).symm) :=
  CategoryTheory.Functor.mapHomotopy_coefficient_naturality (.up ℤ) α h

/-- **Actual coefficient map between single complexes.**

Apply the native degree-zero single functor to \(\alpha_M:F(M)\to G(M)\).

Source: derived here.
-/
def singleMap :
    ((HomologicalComplex.single C (.up ℤ) (0 : ℤ)).obj (F.obj M)) ⟶
      ((HomologicalComplex.single C (.up ℤ) (0 : ℤ)).obj (G.obj M)) :=
  (HomologicalComplex.single C (.up ℤ) (0 : ℤ)).map (α.app M)

/-- **Actual native degree-zero homology map.**

Use native \(H^0\) of the same single-complex coefficient map.

Source: derived here.
-/
def H0Map := HomologicalComplex.homologyMap singleMap (0 : ℤ)

/-- **Native single-complex coefficient readout.**

Conjugate the actual \(H^0\) map by the earned native single-object homology isomorphisms.

Source: derived here.
-/
def H0Readout : F.obj M ⟶ G.obj M :=
  (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (F.obj M)).inv ≫
    H0Map ≫ (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (G.obj M)).hom

/-- **Native single-complex homology retains the actual scalar component.**

The earned native homology charts conjugate the original \(H^0\) map to
\(\alpha_M\), without a supplied comparison-isomorphism premise.

Source: derived here.
-/
theorem H0Readout_eq : H0Readout = α.app M := by
  change (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (F.obj M)).inv ≫
      HomologicalComplex.homologyMap
        ((HomologicalComplex.single C (.up ℤ) (0 : ℤ)).map (α.app M)) 0 ≫
      (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (G.obj M)).hom = α.app M
  rw [← Category.assoc, HomologicalComplex.singleObjHomologySelfIso_inv_naturality,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The actual degree-zero coefficient homology map is nonzero.**

Its native readout has value \(\theta\neq0\) on one, so the homology square is
not made vacuous by zero homology.

Source: derived here.
-/
theorem H0Map_ne_zero : H0Map ≠ 0 := by
  intro hz
  apply α_ne_zero
  rw [← H0Readout_eq]
  simp only [H0Readout, hz, comp_zero, zero_comp]

/-- **The actual degree-zero readout is noninjective.**

The original class represented by \(\theta\neq0\) is killed by the same native
coefficient map.

Source: derived here.
-/
theorem H0Readout_not_injective : ¬ Function.Injective H0Readout.hom := by
  rw [H0Readout_eq]
  exact α_not_injective

end MatrixScalarHomotopyCoherence

