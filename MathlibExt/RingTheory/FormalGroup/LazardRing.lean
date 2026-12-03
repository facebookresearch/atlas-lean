/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`Mathlib/RingTheory/FormalGroup/Basic.lean` (Mathlib), the proof of `FormalGroup.map`.
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Wenrong Zou
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.FormalGroup.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The universal one-dimensional commutative formal group law

The mixed coefficients of a normalized binary series generate a polynomial ring over `ℤ`.
Quotienting by the coefficients of the commutativity and associativity equations produces
a ring carrying the universal law. For every commutative ring `R`, ring homomorphisms from
this quotient to `R` correspond bijectively to one-dimensional **commutative** formal group
laws over `R` in a fixed coordinate, not to isomorphism classes. This construction does not
choose polynomial generators for the quotient.

Reference: M. Lazard, *Sur les groupes de Lie formels à un paramètre* (1955), pp. 251–274.
-/

@[expose] public section

namespace LazardRing

/-- The polynomial ring $\mathbb{Z}[a_{ij} \mid i,j\ge 0]$, where $a_{ij}$ is the
coefficient of $X^{i+1}Y^{j+1}$ in the generic normalized series. -/
abbrev CoeffRing := MvPolynomial (ℕ × ℕ) ℤ

/-- The variable $a_{ij}$ has weight $i+j+1$, one less than the total degree of its monomial. -/
def weight (p : ℕ × ℕ) : ℕ := p.1 + p.2 + 1

/-- The binary series $X+Y+\sum_{i,j\ge 0} a(i,j)X^{i+1}Y^{j+1}$ over `R`.
Its restrictions to the coordinate axes are $X$ and $Y$, respectively. -/
def series {R : Type*} [CommRing R] (a : ℕ × ℕ → R) : MvPowerSeries (Fin 2) R :=
  fun d => match d 0, d 1 with
    | 0, j => if j = 1 then 1 else 0
    | i + 1, 0 => if i = 0 then 1 else 0
    | i + 1, j + 1 => a (i, j)

/-- The normalized series recovers every prescribed mixed coefficient. -/
@[simp] theorem coeff_series_mixed {R : Type*} [CommRing R]
    (a : ℕ × ℕ → R) (i j : ℕ) :
    (series a).coeff (Finsupp.single 0 (i + 1) + Finsupp.single 1 (j + 1)) = a (i, j) := by
  change (series a) _ = _
  simp [series]

/-- The generic series $F(X,Y)=X+Y+\sum_{i,j\ge 0} a_{ij}X^{i+1}Y^{j+1}$,
whose mixed coefficients are the independent variables of `CoeffRing`. -/
noncomputable def generic : MvPowerSeries (Fin 2) CoeffRing := series MvPolynomial.X

noncomputable section

local notation "var₂" => (MvPowerSeries.X (σ := Fin 2))
local notation "var₃" => (MvPowerSeries.X (σ := Fin 3))

/-- The series obtained by interchanging the two coordinates. -/
def swapSeries {R : Type*} [CommRing R] (s : MvPowerSeries (Fin 2) R) :
    MvPowerSeries (Fin 2) R := s.subst ![var₂ 1, var₂ 0]

/-- The total substitution `MvPowerSeries.subst` for $s(s(X,Y),Z)$. It agrees with formal
composition when the outer substitution is admissible (`HasSubst`), in particular if
`s.constantCoeff = 0`. A polynomial outer series can always be evaluated; outside these
cases `subst` uses a dummy value. -/
def assocLeft {R : Type*} [CommRing R] (s : MvPowerSeries (Fin 2) R) :
    MvPowerSeries (Fin 3) R := s.subst ![s.subst ![var₃ 0, var₃ 1], var₃ 2]

/-- The total substitution `MvPowerSeries.subst` for $s(X,s(Y,Z))$. It agrees with formal
composition when the outer substitution is admissible (`HasSubst`), in particular if
`s.constantCoeff = 0`. A polynomial outer series can always be evaluated; outside these
cases `subst` uses a dummy value. -/
def assocRight {R : Type*} [CommRing R] (s : MvPowerSeries (Fin 2) R) :
    MvPowerSeries (Fin 3) R := s.subst ![var₃ 0, s.subst ![var₃ 1, var₃ 2]]

/-- For a binary multi-index, the indicated coefficient of $F(X,Y)-F(Y,X)$; for a ternary
multi-index, that of $F(F(X,Y),Z)-F(X,F(Y,Z))$, where $F$ is the generic series. -/
def relation : (Fin 2 →₀ ℕ) ⊕ (Fin 3 →₀ ℕ) → CoeffRing
  | .inl d => generic.coeff d - (swapSeries generic).coeff d
  | .inr d => (assocLeft generic).coeff d - (assocRight generic).coeff d

/-- The ideal imposing all commutativity and associativity coefficients. -/
def relationIdeal : Ideal CoeffRing := Ideal.span (Set.range relation)

/-- The integral Lazard ring `CoeffRing ⧸ relationIdeal`: the quotient of the mixed-coefficient
polynomial ring by all coefficients of the commutativity and associativity relations. -/
abbrev Ring := CoeffRing ⧸ relationIdeal

/-- Each defining coefficient relation vanishes in the quotient. -/
theorem mk_relation (e : (Fin 2 →₀ ℕ) ⊕ (Fin 3 →₀ ℕ)) :
    Ideal.Quotient.mk relationIdeal (relation e) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨e, rfl⟩)

/-- The normalized generic series after imposing the formal group identities. -/
def universalSeries : MvPowerSeries (Fin 2) Ring :=
  generic.map (Ideal.Quotient.mk relationIdeal)

open MvPowerSeries

open Finsupp

private theorem coeff_Xzero_axis {R : Type*} [CommRing R] (F : FormalGroup R) (n : ℕ) :
    PowerSeries.coeff n F.Xzero = F.toPowerSeries.coeff (single 0 n) := by
  change PowerSeries.coeff n (F.toPowerSeries.subst ![PowerSeries.X, 0]) = _
  rw [PowerSeries.coeff, coeff_subst, finsum_eq_single _ (single 0 n)]
  · simp [PowerSeries.coeff_X_pow]
  · intro d hd
    by_cases h₁ : d 1 = 0
    · have h₀ : d 0 ≠ n := by
        intro he
        apply hd
        ext k
        fin_cases k <;> simp [h₁, he]
      simp [h₁, Ne.symm h₀, PowerSeries.coeff_X_pow]
    · simp [h₁]
  · exact HasSubst.X_zero

private theorem coeff_zeroX_axis {R : Type*} [CommRing R] (F : FormalGroup R) (n : ℕ) :
    PowerSeries.coeff n F.zeroX = F.toPowerSeries.coeff (single 1 n) := by
  change PowerSeries.coeff n (F.toPowerSeries.subst ![0, PowerSeries.X]) = _
  rw [PowerSeries.coeff, coeff_subst, finsum_eq_single _ (single 1 n)]
  · simp [PowerSeries.coeff_X_pow]
  · intro d hd
    by_cases h₀ : d 0 = 0
    · have h₁ : d 1 ≠ n := by
        intro he
        apply hd
        ext k
        fin_cases k <;> simp [h₀, he]
      simp [h₀, Ne.symm h₁, PowerSeries.coeff_X_pow]
    · simp [h₀]
  · exact HasSubst.zero_X

/-- The coefficient of $X^{i+1}Y^{j+1}$ in the underlying series of `F` at index `(i,j)`.
In particular `(0,0)` picks out the coefficient of $XY$. -/
def mixedCoeff {R : Type*} [CommRing R] (F : FormalGroup R) (p : ℕ × ℕ) : R :=
  F.toPowerSeries.coeff (single 0 (p.1 + 1) + single 1 (p.2 + 1))

/-- Evaluate an integral coefficient polynomial by sending $a_{ij}$ to `mixedCoeff F (i,j)`
and each integer to its image in `R`. This evaluation does not require `F` to be commutative. -/
def evalCoeffs {R : Type*} [CommRing R] (F : FormalGroup R) : CoeffRing →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) (mixedCoeff F)

@[simp] theorem evalCoeffs_X {R : Type*} [CommRing R] (F : FormalGroup R) (p : ℕ × ℕ) :
    evalCoeffs F (MvPolynomial.X p) = mixedCoeff F p := by
  simp [evalCoeffs]

private theorem generic_axisY (n : ℕ) :
    generic.coeff (single 1 n) = if n = 1 then 1 else 0 := by
  change (series (R := CoeffRing) MvPolynomial.X) _ = _
  simp [series]

private theorem generic_axisX (n : ℕ) :
    generic.coeff (single 0 n) = if n = 1 then 1 else 0 := by
  change (series (R := CoeffRing) MvPolynomial.X) _ = _
  cases n <;> simp [series]

/-- Evaluating the generic series at the mixed coefficients recovers the whole law. -/
theorem map_generic_eq {R : Type*} [CommRing R] (F : FormalGroup R) :
    generic.map (evalCoeffs F) = F.toPowerSeries := by
  ext1 d
  obtain ⟨i, j, rfl⟩ : ∃ i j : ℕ, single (0 : Fin 2) i + single 1 j = d := by
    refine ⟨d 0, d 1, ?_⟩
    ext k
    fin_cases k <;> simp
  cases i with
  | zero =>
    simp only [single_zero, zero_add, coeff_map, generic_axisY]
    rw [← coeff_zeroX_axis, F.zeroX_eq_X, PowerSeries.coeff_X]
    split <;> simp
  | succ i =>
    cases j with
    | zero =>
      simp only [single_zero, add_zero, coeff_map, generic_axisX]
      rw [← coeff_Xzero_axis, F.Xzero_eq_X, PowerSeries.coeff_X]
      split <;> simp
    | succ j =>
      change (generic.map (evalCoeffs F)).coeff
        (single 0 (i + 1) + single 1 (j + 1)) = _
      rw [coeff_map]
      change evalCoeffs F ((series (R := CoeffRing) MvPolynomial.X).coeff _) = _
      rw [coeff_series_mixed, evalCoeffs_X]
      rfl

private theorem map_pair {R S τ : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g₁ g₂ : MvPowerSeries τ R) :
    ![g₁.map f, g₂.map f] = fun i => (![g₁, g₂] i).map f := by
  ext1 i
  fin_cases i <;> simp

private theorem swapSeries_map {R S : Type*} [CommRing R] [CommRing S]
    (s : MvPowerSeries (Fin 2) R) (f : R →+* S) :
    swapSeries (s.map f) = (swapSeries s).map f := by
  simp_rw [swapSeries, (map_X f _).symm, map_pair f, ← map_subst .X_X]

private theorem assocLeft_map {R S : Type*} [CommRing R] [CommRing S]
    (s : MvPowerSeries (Fin 2) R) (f : R →+* S) (h : s.constantCoeff = 0) :
    assocLeft (s.map f) = (assocLeft s).map f := by
  simp_rw [assocLeft, (map_X f _).symm, map_pair f, ← map_subst .X_X, map_pair f,
    ← map_subst (HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 h)]

private theorem assocRight_map {R S : Type*} [CommRing R] [CommRing S]
    (s : MvPowerSeries (Fin 2) R) (f : R →+* S) (h : s.constantCoeff = 0) :
    assocRight (s.map f) = (assocRight s).map f := by
  simp_rw [assocRight, (map_X f _).symm, map_pair f, ← map_subst .X_X, map_pair f,
    ← map_subst (HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2 h)]

private theorem generic_const : generic.constantCoeff = 0 := by
  change (series (R := CoeffRing) MvPolynomial.X) 0 = 0
  simp [series]

/-- The universal law has series $X+Y+\sum_{i,j\ge 0}\bar a_{ij}X^{i+1}Y^{j+1}$,
where $\bar a_{ij}$ denotes the class of the variable $a_{ij}$ in `CoeffRing ⧸ relationIdeal`.
The relations impose associativity and commutativity. -/
def universal : FormalGroup Ring where
  toPowerSeries := universalSeries
  zero_constantCoeff := by
    change Ideal.Quotient.mk relationIdeal (generic.constantCoeff) = 0
    rw [generic_const, map_zero]
  lin_coeff_X := by
    change Ideal.Quotient.mk relationIdeal (generic (Finsupp.single (0 : Fin 2) 1)) = 1
    simp [generic, series]
  lin_coeff_Y := by
    change Ideal.Quotient.mk relationIdeal (generic (Finsupp.single (1 : Fin 2) 1)) = 1
    simp [generic, series]
  assoc := by
    change assocLeft (generic.map _) = assocRight (generic.map _)
    rw [assocLeft_map _ _ generic_const, assocRight_map _ _ generic_const]
    ext1 d
    have h := mk_relation (.inr d)
    change Ideal.Quotient.mk relationIdeal
      ((assocLeft generic).coeff d - (assocRight generic).coeff d) = 0 at h
    simpa only [MvPowerSeries.coeff_map] using sub_eq_zero.mp (by simpa only [map_sub] using h)

/-- Interchanging the coordinates preserves the universal formal group law. -/
instance : FormalGroup.IsComm universal where
  comm := by
    change generic.map _ = swapSeries (generic.map _)
    rw [swapSeries_map]
    ext1 d
    have h := mk_relation (.inl d)
    change Ideal.Quotient.mk relationIdeal
      (generic.coeff d - (swapSeries generic).coeff d) = 0 at h
    simpa only [MvPowerSeries.coeff_map] using sub_eq_zero.mp (by simpa only [map_sub] using h)

private theorem eval_relation {R : Type*} [CommRing R] (F : FormalGroup R)
    (hF : FormalGroup.IsComm F) (e : (Fin 2 →₀ ℕ) ⊕ (Fin 3 →₀ ℕ)) :
    evalCoeffs F (relation e) = 0 := by
  cases e with
  | inl d =>
    change evalCoeffs F (generic.coeff d - (swapSeries generic).coeff d) = 0
    rw [map_sub, sub_eq_zero]
    calc
      _ = (generic.map (evalCoeffs F)).coeff d := by rw [coeff_map]
      _ = (swapSeries (generic.map (evalCoeffs F))).coeff d := by
        rw [map_generic_eq]
        exact congrArg (fun s : MvPowerSeries (Fin 2) R => s.coeff d) hF.comm
      _ = _ := by rw [swapSeries_map, coeff_map]
  | inr d =>
    change evalCoeffs F ((assocLeft generic).coeff d - (assocRight generic).coeff d) = 0
    rw [map_sub, sub_eq_zero]
    calc
      _ = (assocLeft (generic.map (evalCoeffs F))).coeff d := by
        rw [assocLeft_map _ _ generic_const, coeff_map]
      _ = (assocRight (generic.map (evalCoeffs F))).coeff d := by
        rw [map_generic_eq]
        exact congrArg (fun s : MvPowerSeries (Fin 3) R => s.coeff d) F.assoc
      _ = _ := by rw [assocRight_map _ _ generic_const, coeff_map]

/-- For a commutative law `F` over `R`, the homomorphism from the Lazard ring to `R` sending
the residue class of $a_{ij}$ to `mixedCoeff F (i,j)`. -/
def classify {R : Type*} [CommRing R] (F : FormalGroup R) [hF : F.IsComm] :
    Ring →+* R := Ideal.Quotient.lift relationIdeal (evalCoeffs F) (by
  have h : relationIdeal ≤ RingHom.ker (evalCoeffs F) := Ideal.span_le.mpr (by
    rintro _ ⟨e, rfl⟩
    exact eval_relation F hF e)
  exact fun x hx => h hx)

/-- The class of the coefficient of `X^(i+1)Y^(j+1)`. -/
def generator (p : ℕ × ℕ) : Ring := Ideal.Quotient.mk relationIdeal (MvPolynomial.X p)

@[simp] theorem classify_generator {R : Type*} [CommRing R] (F : FormalGroup R)
    [F.IsComm] (p : ℕ × ℕ) : classify F (generator p) = mixedCoeff F p :=
  evalCoeffs_X F p

@[simp] theorem mixedCoeff_map_universal {R : Type*} [CommRing R] (f : Ring →+* R)
    (p : ℕ × ℕ) : mixedCoeff (universal.map f) p = f (generator p) := by
  change ((generic.map (Ideal.Quotient.mk relationIdeal)).map f).coeff _ = _
  simp only [coeff_map, generic, coeff_series_mixed, generator]

/-- Homomorphisms from the Lazard ring are determined by the mixed coefficients. -/
theorem hom_ext {R : Type*} [CommRing R] {f g : Ring →+* R}
    (h : ∀ p, f (generator p) = g (generator p)) : f = g := by
  have he : f.comp (Ideal.Quotient.mk relationIdeal) = g.comp (Ideal.Quotient.mk relationIdeal) :=
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) h
  apply DFunLike.ext
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun he p

/-- Base change along the classifying homomorphism recovers the given law. -/
@[simp] theorem map_classify {R : Type*} [CommRing R] (F : FormalGroup R)
    [F.IsComm] : universal.map (classify F) = F := by
  apply FormalGroup.ext
  ext1 d
  change (generic.map (evalCoeffs F)).coeff d = F.toPowerSeries.coeff d
  rw [map_generic_eq]

/-- Base change preserves the commutativity of the universal law. -/
theorem comm_map_universal {R : Type*} [CommRing R] (f : Ring →+* R) :
    FormalGroup.IsComm (universal.map f) := by
  constructor
  change universalSeries.map f = swapSeries (universalSeries.map f)
  rw [swapSeries_map]
  have h : universalSeries = swapSeries universalSeries :=
    (inferInstance : FormalGroup.IsComm universal).comm
  exact congrArg (fun s : MvPowerSeries (Fin 2) Ring => s.map f) h

/-- The Lazard ring represents commutative one-dimensional formal group laws in a fixed
coordinate, not isomorphism classes of laws. The forward map is coefficientwise base change. -/
def lawEquiv (R : Type*) [CommRing R] :
    (Ring →+* R) ≃ {F : FormalGroup R // FormalGroup.IsComm F} where
  toFun f := ⟨universal.map f, comm_map_universal f⟩
  invFun G := by
    letI := G.2
    exact classify G.1
  left_inv f := by
    let := comm_map_universal f
    apply hom_ext
    intro p
    exact (classify_generator (universal.map f) p).trans (mixedCoeff_map_universal f p)
  right_inv G := by
    let := G.2
    exact Subtype.ext (map_classify G.1)

end

end LazardRing
