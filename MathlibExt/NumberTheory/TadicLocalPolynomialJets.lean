/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic

/-!
# Finite jets of fractions regular at the origin

Every denominator outside $(t)$ is a unit modulo $t^n$. Localization therefore does not
alter any finite jet ring. Compatibility of jets fixes each power-series coefficient once
and for all, without taking limits inside the rational function field.
-/

namespace MathlibExt.NumberTheory
open Polynomial
noncomputable section
variable (k : Type*) [Field k]
private abbrev P := Ideal.span ({X} : Set k[X])
private instance jetOriginMaximal : (P k).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
private abbrev A := Localization.AtPrime (P k)
private abbrev J := (P k).map (algebraMap k[X] (A k))
private abbrev R (n : ℕ) := k[X] ⧸ (P k)^n
private abbrev S (n : ℕ) := A k ⧸ (J k)^n
private def polys (n : ℕ) : R k n →+* S k n :=
  Ideal.quotientMap _ (algebraMap k[X] (A k)) (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]))
private lemma denominators (n : ℕ) (a : (P k).primeCompl) :
    IsUnit (Ideal.Quotient.mk ((P k)^n) (a:k[X])) :=
  Ideal.Quotient.isUnit_mk_pow_of_notMem (P k) a.property
private def loc (n : ℕ) : A k →+* R k n :=
  IsLocalization.lift (M := (P k).primeCompl) (denominators k n)
private lemma locComp (n : ℕ) : (loc k n).comp (algebraMap k[X] (A k)) = Ideal.Quotient.mk _ := by
  exact IsLocalization.lift_comp _
private def back (n : ℕ) : S k n →+* R k n := Ideal.Quotient.lift _ (loc k n) (by
  change (J k)^n ≤ RingHom.ker (loc k n)
  rw [← Ideal.map_pow,Ideal.map_le_iff_le_comap]; change (P k)^n ≤ RingHom.ker ((loc k n).comp _)
  rw [locComp,Ideal.mk_ker])
private def jets (n : ℕ) : R k n ≃+* S k n := RingEquiv.ofRingHom (polys k n) (back k n) (by
  apply Ideal.Quotient.ringHom_ext; apply IsLocalization.ringHom_ext (P k).primeCompl
  apply RingHom.ext; intro f
  change polys k n (loc k n (algebraMap _ (A k) f)) = _
  rw [show loc k n (algebraMap _ (A k) f) = Ideal.Quotient.mk ((P k)^n) f from
    RingHom.congr_fun (locComp k n) f]
  rfl) (by
  apply Ideal.Quotient.ringHom_ext; apply RingHom.ext; intro f
  exact RingHom.congr_fun (locComp k n) f)

private lemma jetEq (n : ℕ) (f g : k[X]) :
    Ideal.Quotient.mk ((P k)^n) f = Ideal.Quotient.mk _ g ↔ ∀ i<n, f.coeff i=g.coeff i := by
  rw [Ideal.Quotient.eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton,Polynomial.X_pow_dvd_iff]
  simp only [coeff_sub,sub_eq_zero]
private lemma step {m n : ℕ} (h : m ≤ n) (x : R k n) :
    Ideal.Quotient.factorPow (J k) h (jets k n x) =
      jets k m (Ideal.Quotient.factorPow (P k) h x) := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x; rfl

private lemma truncMul (n : ℕ) (F G : PowerSeries k) :
    Ideal.Quotient.mk ((P k)^n) ((F * G).trunc n) =
      Ideal.Quotient.mk _ (F.trunc n) * Ideal.Quotient.mk _ (G.trunc n) := by
  rw [← map_mul, jetEq, ← PowerSeries.trunc_trunc_mul_trunc]
  intro i hi
  simp only [PowerSeries.coeff_trunc, hi, ↓reduceIte, ← Polynomial.coe_mul,
    Polynomial.coeff_coe]
private lemma truncOne (n : ℕ) :
    Ideal.Quotient.mk ((P k)^n) ((1 : PowerSeries k).trunc n) = 1 := by
  cases n with
  | zero =>
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ n => rw [PowerSeries.trunc_one, map_one]

/-- **Compatible finite jets in the t-local polynomial ring are exactly power series.**
Let $k$ be a field, $I=(X)$ in $k[X]$, $L$ the localization of $k[X]$ at $I$ and $M=IL$.
There are ring isomorphisms $e_n : k[X]/I^n \simeq L/M^n$ that send the residue of each
polynomial to the residue of its image in $L$ and commute with the transition maps. For each
$n$, the map sending a power series $F$ to $e_n$ of the residue of its truncation
$\operatorname{trunc}_n F$ is additive and multiplicative and sends $1$ to $1$. A family
$s_n \in L/M^n$ is compatible with the transition maps iff it is the sequence of residues
$e_n(\operatorname{trunc}_n F)$ of the truncations of a unique power series $F$.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 8, Example 8.14,
p. 7, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes8.pdf>. The source states this for
a finite field $\mathbb{F}_q$; the declaration is stated for an arbitrary field $k$. -/
public theorem tadic_local_polynomial_jets_and_power_series_limit :
    let I : Ideal k[X] := Ideal.span {X}
    letI _jetLocalPrime : I.IsPrime :=
      (PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X (R := k))).isPrime
    let L := Localization.AtPrime I; let M := I.map (algebraMap k[X] L)
    ∃ e : (n : ℕ) → (k[X] ⧸ I^n) ≃+* (L ⧸ M^n),
      (∀ n (f : k[X]), e n (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (algebraMap _ L f)) ∧
      (∀ m n (h : m ≤ n) x, Ideal.Quotient.factorPow M h (e n x) =
        e m (Ideal.Quotient.factorPow I h x)) ∧
      (∀ n (F G : PowerSeries k),
        e n (Ideal.Quotient.mk _ ((F + G).trunc n)) =
            e n (Ideal.Quotient.mk _ (F.trunc n)) + e n (Ideal.Quotient.mk _ (G.trunc n)) ∧
          e n (Ideal.Quotient.mk _ ((F * G).trunc n)) =
            e n (Ideal.Quotient.mk _ (F.trunc n)) * e n (Ideal.Quotient.mk _ (G.trunc n))) ∧
      (∀ n, e n (Ideal.Quotient.mk _ ((1 : PowerSeries k).trunc n)) = 1) ∧
      ∀ s : (n : ℕ) → L ⧸ M^n,
        (∀ m n (h : m ≤ n), Ideal.Quotient.factorPow M h (s n) = s m) ↔
          ∃! F : PowerSeries k, ∀ n, e n (Ideal.Quotient.mk _ (F.trunc n)) = s n := by
  classical
  dsimp only
  refine ⟨jets k,fun _ _ ↦ rfl,fun _ _ h x ↦ step k h x,
    fun n F G ↦ ⟨by rw [map_add, map_add, map_add], by rw [truncMul, map_mul]⟩,
    fun n ↦ by rw [truncOne, map_one],?_⟩
  intro s
  let f (n : ℕ) := ((jets k n).symm (s n)).out
  have repr (n : ℕ) : jets k n (Ideal.Quotient.mk _ (f n)) = s n := by simp [f]
  have eq (F : PowerSeries k) (n) : jets k n (Ideal.Quotient.mk _ (F.trunc n)) = s n ↔
      ∀ i<n, F.coeff i=(f n).coeff i := by
    rw [← repr n,(jets k n).injective.eq_iff,jetEq]
    exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by simp [PowerSeries.coeff_trunc,hi]
  constructor
  · intro h; have cons {m n : ℕ} (hm : m ≤ n) : ∀ i<m, (f n).coeff i=(f m).coeff i := by
      apply (jetEq k m _ _).mp; apply (jets k m).injective
      have q := h m n hm; rw [← repr n,← repr m,step] at q; exact q
    let F := PowerSeries.mk (fun i ↦ (f (i+1)).coeff i)
    refine ⟨F,fun n ↦ (eq F n).mpr (fun i hi ↦ ?_),?_⟩
    · simp only [F,PowerSeries.coeff_mk]
      exact (cons (Nat.succ_le_of_lt hi) i (Nat.lt_succ_self i)).symm
    · intro G hG; apply PowerSeries.ext; intro i; simp only [F,PowerSeries.coeff_mk]
      exact (eq G _).mp (hG (i+1)) i (Nat.lt_succ_self i)
  · rintro ⟨F,h,_⟩ m n hm; rw [← h n,← h m,step]; apply congrArg
    apply (jetEq k m _ _).mpr; intro i hi; simp [PowerSeries.coeff_trunc,hi,lt_of_lt_of_le hi hm]

end
end MathlibExt.NumberTheory
