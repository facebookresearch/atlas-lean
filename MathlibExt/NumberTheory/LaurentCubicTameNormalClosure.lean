/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HahnSeries.LaurentExpandDecimate
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic

/-!
# A tame cubic whose normal closure acquires an unramified constant extension

Use complex Laurent series in the cubic uniformizer as a common overfield. Rational
coefficients persist in the radical field; exponents divisible by three persist in the
constant extension. These two restrictions distinguish the subfields inside the splitting field.
-/

namespace MetaMathlibExt
open HahnSeries Polynomial IntermediateField Module
noncomputable section
private abbrev QL := LaurentSeries ℚ
private abbrev CL := LaurentSeries ℂ

/-- Coefficientwise complexification of rational Laurent series. -/
public noncomputable def laurentComplexifyRational : LaurentSeries ℚ →+* LaurentSeries ℂ where
  toFun f := f.map (Rat.castHom ℂ)
  map_zero' := by ext i; simp
  map_one' := by ext i; by_cases h : i=0 <;> simp [h,HahnSeries.coeff_one]
  map_add' _ _ := HahnSeries.map_add (Rat.castHom ℂ).toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul (Rat.castHom ℂ).toNonUnitalRingHom
private lemma complex_single (i : ℤ) (q : ℚ) :
    laurentComplexifyRational (single i q)=single i (q:ℂ) := by
  exact HahnSeries.map_single (Rat.castHom ℂ).toZeroHom
private lemma complex_expand (x : QL) : LaurentSeries.expand ℂ 3 (laurentComplexifyRational x)=
    laurentComplexifyRational (LaurentSeries.expand ℚ 3 x) := by
  ext i
  change ((LaurentSeries.expand ℂ 3) _).coeff i = (((LaurentSeries.expand ℚ 3 x).coeff i:ℚ):ℂ)
  by_cases d : (3:ℤ)∣i
  · obtain ⟨j,rfl⟩ := d
    change ((LaurentSeries.expand ℂ 3) _).coeff (((3:ℕ):ℤ)*j) =
      (((LaurentSeries.expand ℚ 3 x).coeff (((3:ℕ):ℤ)*j):ℚ):ℂ)
    rw [LaurentSeries.coeff_expand_mul 3 _ j,LaurentSeries.coeff_expand_mul 3 _ j]; rfl
  · rw [LaurentSeries.coeff_expand_of_not_dvd 3 _ d,
      LaurentSeries.coeff_expand_of_not_dvd 3 _ d]; simp
private def asField (K : Type*) [Field K] {E : Type*} [Field E] [Algebra K E]
    (H : Subfield E) (h : ∀ x : K, algebraMap K E x∈H) : IntermediateField K E :=
  {H with algebraMap_mem' := h}

/-- **The normal closure of the tame Laurent cubic contains an unramified quadratic field.**
Let $K=\mathbb Q((t))$ and $L=K(u)$ with $u^3=t$; the normal closure of $L/K$ contains $K(\omega)$
with $\omega^2+\omega+1=0$. The order of $u$ is one; base-field orders are multiples of three. In
the cubic field all residues are rational, while the quadratic field has unchanged value group and
contains a nonrational constant cube root of unity. Thus the cubic is totally ramified (residue
characteristic zero), but not normal, and the constant quadratic is unramified.

Source: Pete L. Clark, *Algebraic Number Theory II: Valuations, Local Fields and Adeles*,
Ch. 2 §13, example after Theorem 2.57, p. 87, specialized to exponent three,
<https://web.archive.org/web/20211114060904id_/http://alpha.math.uga.edu/~pete/8410FULL.pdf>.
The concrete realization of the three fields by Laurent coefficients and orders is derived here. -/
public theorem laurent_cubic_radical_normal_closure_contains_unramified_quadratic
    (ζ : ℂ) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    letI _baseAlg : Algebra (LaurentSeries ℚ) (LaurentSeries ℂ) :=
      ((LaurentSeries.expand ℂ 3).comp laurentComplexifyRational).toAlgebra
    let u := HahnSeries.single (1 : ℤ) (1 : ℂ)
    let t := HahnSeries.single (1 : ℤ) (1 : ℚ)
    let c := (HahnSeries.C ζ : LaurentSeries ℂ)
    let L := IntermediateField.adjoin (LaurentSeries ℚ) {u}
    let U := IntermediateField.adjoin (LaurentSeries ℚ) {c}
    let f : Polynomial (LaurentSeries ℚ) := X ^ 3 - Polynomial.C t
    u ^ 3 = algebraMap _ _ t ∧ u.order = 1 ∧ Module.finrank (LaurentSeries ℚ) L = 3 ∧
      (∀ x ∈ L, ∃ q : ℚ, x.coeff 0 = (q : ℂ)) ∧ c * u ∉ L ∧
      Module.finrank (LaurentSeries ℚ) U = 2 ∧ (∀ x ∈ U, (3 : ℤ) ∣ x.order) ∧
      (∀ q : ℚ, c.coeff 0 ≠ (q : ℂ)) ∧
      (∀ j : ℤ, ∃ x ∈ L, x ≠ 0 ∧ x.order = j) ∧
      (∀ j : ℤ, ∃ x : LaurentSeries ℚ, x ≠ 0 ∧
        (algebraMap (LaurentSeries ℚ) (LaurentSeries ℂ) x).order = 3 * j) ∧
      ¬ Normal (LaurentSeries ℚ) L ∧
      f.IsSplittingField (LaurentSeries ℚ) (L ⊔ U : IntermediateField _ _) := by
  classical
  let φ := (LaurentSeries.expand ℂ 3).comp laurentComplexifyRational
  let baseAlg : Algebra QL CL := φ.toAlgebra
  let u : CL := single 1 1; let t : QL := single 1 1; let c : CL := HahnSeries.C ζ
  let L := IntermediateField.adjoin QL {u}; let U := IntermediateField.adjoin QL {c}
  let f : QL[X] := X^3-Polynomial.C t
  change u^3=φ t ∧ u.order=1 ∧ finrank QL L=3 ∧ _ ∧ _ ∧ finrank QL U=2 ∧ _ ∧ _ ∧
    _ ∧ _ ∧ ¬ Normal QL L ∧ f.IsSplittingField QL (L⊔U : IntermediateField QL CL)
  have u3 : u^3=φ t := by simp [φ,u,t,complex_single, single_pow]
  have ord : u.order=1 := by simp [u,order_single]
  have z2 : c^2+c+1=0 := by simpa [c,←map_pow,←map_add] using congrArg (HahnSeries.C : ℂ →+* CL) hζ
  have c3 : c^3=1 := by linear_combination (c-1)*z2
  have co : ∀ q : ℚ, c.coeff 0 ≠ (q:ℂ) := by
    intro q eq; have e : ζ=(q:ℂ) := by simpa [c,HahnSeries.C] using eq
    have h : q^2+q+1=0 := by exact_mod_cast e ▸ hζ
    nlinarith [sq_nonneg (2*q+1)]
  let rational := asField QL laurentComplexifyRational.fieldRange (fun x ↦
    ⟨LaurentSeries.expand ℚ 3 x, (complex_expand x).symm⟩)
  have rl : L ≤ rational := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
    (show u ∈ laurentComplexifyRational.fieldRange from ⟨t,by simp [t,u,complex_single]⟩))
  have res (x) (hx : x∈L) : ∃ q : ℚ, x.coeff 0=(q:ℂ) := by
    obtain ⟨v,hv⟩ := rl hx; exact ⟨v.coeff 0,hv ▸ rfl⟩
  have um : u∈L := IntermediateField.mem_adjoin_simple_self QL u
  have un : u≠0 := by simp [u]
  have cc : c∉L := fun h ↦ (res c h).elim (fun q eq ↦ co q eq)
  have cu : c*u∉L := fun h ↦ cc (by simpa [un] using L.div_mem h um)
  have irr : Irreducible f := by
    apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 3)
    intro x hx; have e := congrArg HahnSeries.order hx
    simp [t,HahnSeries.order_pow,order_single] at e; omega
  have mon : f.Monic := monic_X_pow_sub_C t (by decide)
  have evu : aeval u f=0 := by
    simp only [f,map_sub,map_pow,aeval_X,aeval_C]; exact sub_eq_zero.mpr u3
  have mini := minpoly.eq_of_irreducible_of_monic irr evu mon
  have rankL : finrank QL L=3 := by
    rw [IntermediateField.adjoin.finrank ⟨f,mon,evu⟩,←mini,natDegree_X_pow_sub_C]
  let g : QL[X] := X^2+X+1
  have gm : g.Monic := by dsimp [g]; monicity!
  have evc : aeval c g=0 := by simpa [g] using z2
  have intc : IsIntegral QL c := ⟨g,gm,evc⟩
  have up : (minpoly QL c).natDegree ≤ 2 := by
    have h := natDegree_le_of_dvd (minpoly.dvd QL c evc) gm.ne_zero
    exact h.trans (by dsimp [g]; compute_degree!)
  have rankU : finrank QL U=2 := by
    have low := minpoly.natDegree_pos intc
    have ne : finrank QL U ≠ 1 := by
      intro h; have H := IntermediateField.finrank_adjoin_simple_eq_one_iff.mp h
      exact cc ((bot_le : (⊥ : IntermediateField QL CL) ≤ L) H)
    rw [IntermediateField.adjoin.finrank intc] at ne ⊢; omega
  let triple := asField QL (LaurentSeries.expand ℂ 3).fieldRange (fun x ↦ ⟨_,rfl⟩)
  have tr : U ≤ triple := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
    (show c∈(LaurentSeries.expand ℂ 3).fieldRange from ⟨c,LaurentSeries.expand_C ..⟩))
  have mult (x) (hx : x∈U) : (3:ℤ)∣x.order := by
    obtain ⟨y,rfl⟩ := tr hx; by_contra H
    have zero := (HahnSeries.coeff_order_eq_zero.mp (LaurentSeries.coeff_expand_of_not_dvd 3 y H))
    simp [zero] at H
  refine ⟨u3,ord,rankL,res,cu,rankU,mult,co,?_,?_,?_⟩
  · intro j; refine ⟨single j 1,?_,by simp,order_single one_ne_zero⟩
    have e : single j (1:ℂ) = u^j := RatFunc.single_zpow j
    exact e.symm ▸ L.toSubfield.zpow_mem um j
  · intro j; refine ⟨single j 1,by simp,?_⟩
    change (φ (single j 1)).order=3*j
    simp [φ,complex_single,order_single]
  let M : IntermediateField QL CL := L⊔U
  have F : f.map (algebraMap QL CL)=
      (X-Polynomial.C u)*(X-Polynomial.C (c*u))*(X-Polynomial.C (c^2*u)) := by
    have C2 := congrArg (Polynomial.C : CL →+* Polynomial CL) z2
    have C3 := congrArg (Polynomial.C : CL →+* Polynomial CL) c3
    simp only [map_add,map_pow,map_one,map_zero] at C2 C3
    simp only [f,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
    change X^3 - Polynomial.C (φ t)=_; rw [←u3,map_pow,map_mul,map_mul,map_pow]
    linear_combination (norm := ring_nf) (Polynomial.C u*X^2-Polynomial.C u^2*X)*C2 +
      (Polynomial.C u^3 - Polynomial.C u^2*X)*C3
  have spl := show (f.map (algebraMap QL CL)).Splits by
    rw [F]; exact ((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)
  have roots : f.rootSet CL = {u,c*u,c^2*u} := by
    ext x; rw [mon.mem_rootSet,←eval_map_algebraMap,F]; simp [sub_eq_zero,or_assoc]
  constructor
  · intro normal
    have root : aeval (⟨u,um⟩ : L) f = 0 := by
      exact L.val.injective (show L.val (aeval (⟨u,um⟩ : L) f)=L.val 0 by
        rw [map_zero,←aeval_algHom_apply]; exact evu)
    have mL := minpoly.eq_of_irreducible_of_monic irr root mon
    have splits := normal.splits (⟨u,um⟩ : L)
    rw [←mL] at splits
    exact cu ((IntermediateField.splits_iff_mem spl).mp splits _ (by rw [roots]; simp))
  have eq : IntermediateField.adjoin QL (f.rootSet CL)=M := by
    rw [roots]; apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr; intro x hx
      have hu : u∈M := (le_sup_left : L ≤ M) um
      have hc : c∈M := (le_sup_right : U ≤ M) (IntermediateField.mem_adjoin_simple_self QL c)
      rcases hx with rfl|rfl|rfl
      · exact hu
      · exact M.mul_mem hc hu
      · exact M.mul_mem (M.pow_mem hc 2) hu
    · apply sup_le <;> apply IntermediateField.adjoin_le_iff.mpr <;>
        apply Set.singleton_subset_iff.mpr
      · exact IntermediateField.subset_adjoin _ _ (by simp)
      · have h0 := IntermediateField.subset_adjoin QL ({u,c*u,c^2*u}:Set CL) (show c*u∈_ by simp)
        have h1 := IntermediateField.subset_adjoin QL ({u,c*u,c^2*u}:Set CL) (show u∈_ by simp)
        simpa [un] using (IntermediateField.adjoin QL ({u,c*u,c^2*u}:Set CL)).div_mem h0 h1
  rw [←show M=L⊔U from rfl,←eq]; exact IntermediateField.adjoin_rootSet_isSplittingField spl

end
end MetaMathlibExt
