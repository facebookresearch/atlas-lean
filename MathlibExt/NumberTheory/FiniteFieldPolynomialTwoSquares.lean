/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Multiplicity
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic

/-!
# Polynomial sums of two squares over a finite field

In the nonsplit odd case, odd-degree primes are anisotropic in their residue fields. At an
even-degree prime the residue field contains a square root of minus one; a dimension count
produces a two-square multiple of the prime of no greater degree. Constant norms remove
the scalar. Multiplication then gives the complete criterion.
-/

namespace MetaMathlibExt
open Polynomial Module UniqueFactorizationMonoid
noncomputable section
variable {F : Type*} [Field F] [Fintype F]
private abbrev Rep2 (f : F[X]) := ∃ a b : F[X], f = a ^ 2 + b ^ 2
omit [Fintype F] in
private lemma mulRep {f g : F[X]} (hf : Rep2 f) (hg : Rep2 g) : Rep2 (f * g) := by
  obtain ⟨a,b,rfl⟩ := hf; obtain ⟨c,d,rfl⟩ := hg
  exact ⟨a*c-b*d,a*d+b*c,by ring⟩
private def represented : Submonoid F[X] where
  carrier := {f | Rep2 f}
  one_mem' := ⟨1,0,by simp⟩
  mul_mem' := mulRep
private lemma sumZero {E : Type*} [Field E] (h : ¬IsSquare (-1 : E)) {x y : E}
    (e : x ^ 2 + y ^ 2 = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hy : y=0
  · exact ⟨by simpa [hy] using e, hy⟩
  · exfalso; apply h; refine ⟨x/y,?_⟩; rw [←sq,div_pow]; field_simp; linear_combination -e
omit [Fintype F] in
private lemma polyZero (ns : ¬IsSquare (-1 : F)) {x y : F[X]} (h : x ^ 2 + y ^ 2 = 0) :
    x = 0 ∧ y = 0 := by
  have h' := congrArg leadingCoeff (show x^2= -(y^2) by linear_combination h)
  rw [leadingCoeff_pow,leadingCoeff_neg,leadingCoeff_pow] at h'
  obtain ⟨hx,hy⟩ := sumZero ns (eq_neg_iff_add_eq_zero.mp h')
  exact ⟨leadingCoeff_eq_zero.mp hx,leadingCoeff_eq_zero.mp hy⟩
omit [Fintype F] in
private lemma constRep [Finite F] (ns : ¬IsSquare (-1 : F)) (x : F) : Rep2 (C x) := by
  let baseFintype := Fintype.ofFinite F
  let fact : Fact (¬ IsSquare (-1 : F)) := ⟨ns⟩
  let E := QuadraticAlgebra F (-1) 0
  let ft : Fintype E := Fintype.ofEquiv _ (QuadraticAlgebra.basis (-1 : F) 0).equivFun.symm.toEquiv
  obtain ⟨z,hz⟩ := FiniteField.norm_surjective F E x
  have norm_eq : Algebra.norm F z=z.norm := QuadraticAlgebra.det_toLinearMap_eq_norm z
  rw [norm_eq,QuadraticAlgebra.norm_def] at hz
  refine ⟨C z.re,C z.im,?_⟩; rw [←map_pow,←map_pow,←map_add]; congr 1; linear_combination -hz
omit [Fintype F] in
private lemma unitsRep [Finite F] (ns : ¬IsSquare (-1 : F)) (u : F[X]ˣ) : Rep2 (u : F[X]) := by
  rw [eq_C_of_natDegree_eq_zero
    (natDegree_eq_zero_iff_degree_le_zero.mpr (degree_eq_zero_of_isUnit u.isUnit).le)]
  exact constRep ns _
private lemma ofDegreeEven {P : F[X]} (irr : Irreducible P) (he : Even P.natDegree)
    (h3 : Fintype.card F % 4 = 3) : Rep2 P := by
  classical
  have ns : ¬IsSquare (-1 : F) := fun h ↦ (FiniteField.isSquare_neg_one_iff.mp h) h3
  let primeP : Fact (Irreducible P) := ⟨irr⟩
  let E := AdjoinRoot P
  let B := AdjoinRoot.powerBasis irr.ne_zero
  let ft : Fintype E := Fintype.ofEquiv _ B.basis.equivFun.symm.toEquiv
  have dim : finrank F E = P.natDegree := B.finrank
  obtain ⟨d,hd⟩ := he
  have card : Fintype.card E = (Fintype.card F)^P.natDegree :=
    (Module.card_eq_pow_finrank).trans (by rw [dim])
  have pm : Fintype.card E % 4 ≠ 3 := by
    rw [card,hd,←two_mul,pow_mul]; rw [Nat.pow_mod, Nat.pow_mod (Fintype.card F) 2,h3]; simp
  obtain ⟨i,hi⟩ := FiniteField.isSquare_neg_one_iff.mpr pm
  have ii : i^2 = (-1 : E) := by simpa [sq] using hi.symm
  let V := degreeLT F (d+1)
  let finiteV : Module.Finite F V := Module.Finite.equiv (degreeLTEquiv F (d+1)).symm
  let ev := (AdjoinRoot.mkₐ P).toLinearMap.comp (degreeLT F (d+1)).subtype
  let T : V × V →ₗ[F] E := ev.comp (LinearMap.fst ..) + i • ev.comp (LinearMap.snd ..)
  have rise : ¬Function.Injective T := by
    intro inj; have h := T.finrank_le_finrank_of_injective inj
    have bd : finrank F V = d+1 := (degreeLTEquiv F (d+1)).finrank_eq.trans (finrank_fin_fun ..)
    rw [Module.finrank_prod,bd,dim,hd] at h; omega
  obtain ⟨v,hv,zv⟩ : ∃ v : V × V, v≠0 ∧ T v=0 := by
    by_contra! hh; apply rise; apply LinearMap.ker_eq_bot.mp; ext w
    simp only [LinearMap.mem_ker,Submodule.mem_bot]
    exact ⟨fun eq ↦ by_contra (fun hn ↦ hh _ hn eq),fun h ↦ h ▸ map_zero _⟩
  let a := (v.1:F[X]); let b := (v.2:F[X]); let t := a^2+b^2
  have nt : t≠0 := by
    intro h; obtain ⟨ha,hb⟩ := polyZero ns h; apply hv
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  have ev0 : AdjoinRoot.mk P a+i*AdjoinRoot.mk P b=0 := zv
  have dvd : P ∣ t := AdjoinRoot.mk_eq_zero.mp (by
    change AdjoinRoot.mk P (a^2+b^2)=0; rw [map_add,map_pow,map_pow]
    rw [eq_neg_of_add_eq_zero_left ev0,neg_sq,mul_pow,ii]; ring)
  have le (w : V) : (w:F[X]).natDegree ≤ d := by
    by_cases h : (w:F[X])=0
    · simp [h]
    · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp w.2))
  have dt : t.natDegree ≤ P.natDegree := by
    apply (natDegree_add_le ..).trans; rw [max_le_iff,natDegree_pow,natDegree_pow,hd]
    have h1 := le v.1; have h2 := le v.2
    change 2*a.natDegree ≤ d+d ∧ 2*b.natDegree ≤ d+d; dsimp [a,b]; omega
  obtain ⟨h,hh⟩ := dvd; have h0 : h≠0 := fun e ↦ nt (by simp [hh,e])
  have hc : h=C (h.coeff 0) := eq_C_of_natDegree_eq_zero (by
    rw [hh,natDegree_mul irr.ne_zero h0] at dt; omega)
  have c0 : h.coeff 0≠0 := by intro e; exact h0 (by rw [hc,e,map_zero])
  have H := mulRep (show Rep2 t from ⟨a,b,rfl⟩) (constRep ns (h.coeff 0)⁻¹)
  convert H using 1; rw [hh,mul_assoc]; nth_rw 1 [hc]
  rw [←map_mul,mul_inv_cancel₀ c0,map_one,mul_one]

private lemma oddTest {P : F[X]} (irr : Irreducible P) (ho : Odd P.natDegree)
    (h3 : Fintype.card F % 4 = 3) {f : F[X]} (hf : f ≠ 0) (repr : Rep2 f) :
    Even (multiplicity P f) := by
  classical
  let fact : Fact (Irreducible P) := ⟨irr⟩
  let E := AdjoinRoot P; let B := AdjoinRoot.powerBasis irr.ne_zero
  let ft : Fintype E := Fintype.ofEquiv _ B.basis.equivFun.symm.toEquiv
  have ns : ¬IsSquare (-1 : E) := by
    intro H; apply FiniteField.isSquare_neg_one_iff.mp H
    rw [Module.card_eq_pow_finrank (K := F),show finrank F E=P.natDegree from B.finrank]
    obtain ⟨k,hk⟩ := ho
    rw [hk,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod ((Fintype.card F)^2) k,
      Nat.pow_mod (Fintype.card F) 2,h3]; simp
  induction deg : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind d ih =>
    by_cases dv : P∣f
    · obtain ⟨a,b,h⟩ := repr
      have zero := AdjoinRoot.mk_eq_zero.mpr dv
      rw [h,map_add,map_pow,map_pow] at zero; obtain ⟨az,bz⟩ := sumZero ns zero
      obtain ⟨a',ha⟩ := AdjoinRoot.mk_eq_zero.mp az; obtain ⟨b',hb⟩ := AdjoinRoot.mk_eq_zero.mp bz
      let g := a'^2+b'^2
      have eq : f=P*(P*g) := by rw [h,ha,hb]; unfold g; ring
      have g0 : g≠0 := fun e ↦ hf (by simp [eq,e]); have p0 := irr.ne_zero
      have dp : 0<P.natDegree := by obtain ⟨j,hj⟩ := ho; omega
      have small : g.natDegree < d := by
        rw [eq,natDegree_mul p0 (mul_ne_zero p0 g0),natDegree_mul p0 g0] at deg; omega
      have ihg := ih _ small g0 (show Rep2 g from ⟨a',b',rfl⟩) rfl
      have fin₁ := FiniteMultiplicity.of_prime_left irr.prime (mul_ne_zero p0 g0)
      have fin₂ := FiniteMultiplicity.of_prime_left irr.prime (mul_ne_zero p0 (mul_ne_zero p0 g0))
      rw [eq,multiplicity_mul irr.prime fin₂,multiplicity_mul irr.prime fin₁,irr.multiplicity_self]
      obtain ⟨k,hk⟩ := ihg; exact ⟨k+1,by omega⟩
    · rw [multiplicity_eq_zero_of_not_dvd dv]; exact ⟨0,rfl⟩

/-- **Two polynomial squares over a finite field are detected by odd-degree factor orders.**
In characteristic two only squares occur. If the field size is one modulo four, every
polynomial occurs. In the remaining odd case every odd-degree irreducible factor of a
nonzero polynomial must occur with even multiplicity, and that condition suffices.

Source: Pete L. Clark, *Geometry of Numbers with Applications to Number Theory*, §17.2,
Corollary 17.7 (Leahey), pp. 127–128. Its proof is posed as an exercise and is derived here.
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf>. -/
public theorem finite_field_polynomial_two_squares_iff_odd_degree_orders_even (f : F[X]) :
    (ringChar F = 2 → ((∃ a b : F[X], f = a ^ 2 + b ^ 2) ↔ IsSquare f)) ∧
    (Fintype.card F % 4 = 1 → ∃ a b : F[X], f = a ^ 2 + b ^ 2) ∧
    (Fintype.card F % 4 = 3 → ((∃ a b : F[X], f = a ^ 2 + b ^ 2) ↔ f = 0 ∨
      ∀ P : F[X], P.Monic → Irreducible P → Odd P.natDegree → Even (multiplicity P f))) := by
  classical
  constructor
  · intro ch; have cf : CharP F 2 := ch ▸ ringChar.charP F
    constructor
    · rintro ⟨a,b,rfl⟩; exact ⟨a+b,by simpa only [←sq] using (add_pow_char a b 2).symm⟩
    · rintro ⟨a,rfl⟩; exact ⟨a,0,by simp [sq]⟩
  constructor
  · intro h; obtain ⟨i,hi⟩ := (FiniteField.isSquare_neg_one_iff (F := F)).mpr (by omega)
    have two : (2:F)≠0 := by
      intro bad
      have chdiv := (ringChar.spec F 2).mp bad
      have pp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
      have twochar : ringChar F=2 := ((Nat.dvd_prime Nat.prime_two).mp chdiv).resolve_left pp.ne_one
      have parity := FiniteField.even_card_of_char_two twochar; omega
    have i2 : i^2 = -1 := by simpa [sq] using hi.symm
    have H : (C (i*(2:F)⁻¹))^2= -(C ((2:F)⁻¹)^2) := by
      rw [map_mul,mul_pow,←map_pow,i2,map_neg,map_one]; ring
    refine ⟨C (2:F)⁻¹*(f+1),C (i*(2:F)⁻¹)*(f-1),?_⟩
    rw [mul_pow,mul_pow,H]
    have W : C ((2:F)⁻¹)*2=1 := by rw [←map_ofNat C 2,←map_mul,inv_mul_cancel₀ two,map_one]
    linear_combination (norm := ring_nf) -(f*(C ((2:F)⁻¹)*2+1))*W
  · intro h; constructor
    · intro R
      by_cases z : f = 0
      · exact Or.inl z
      · exact Or.inr fun P _ irr ho ↦ oddTest irr ho h z R
    · rintro (rfl|all)
      · exact ⟨0,0,by simp⟩
      by_cases z : f = 0
      · exact z ▸ ⟨0,0,by simp⟩
      · have ns : ¬IsSquare (-1 : F) := fun H ↦ FiniteField.isSquare_neg_one_iff.mp H h
        let m := normalizedFactors f
        have prod : (∏ P ∈ m.toFinset, P ^ m.count P) ∈ represented (F := F) := by
          apply Submonoid.prod_mem; intro P hP; have mem := Multiset.mem_toFinset.mp hP
          have irr := irreducible_of_normalized_factor P mem
          rcases Nat.even_or_odd P.natDegree with even|odd
          · exact (represented (F := F)).pow_mem (ofDegreeEven irr even h) _
          · have nrm := normalize_normalized_factor P mem
            have mon := monic_normalize irr.ne_zero; rw [nrm] at mon
            obtain ⟨k,hk⟩ := all P mon irr odd
            rw [multiplicity_eq_count_normalizedFactors irr,nrm] at hk
            change Rep2 (P ^ (m.count P)); rw [show m.count P=k+k from hk,pow_add]
            exact ⟨P^k,0,by simp [sq]⟩
        obtain ⟨u,hu⟩ := prod_normalizedFactors z
        have rep : Rep2 m.prod := by rw [Finset.prod_multiset_count]; exact prod
        exact hu ▸ mulRep rep (unitsRep ns u)

end
end MetaMathlibExt
