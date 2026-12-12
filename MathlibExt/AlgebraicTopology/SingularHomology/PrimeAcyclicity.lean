/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.PrimeDivision
public import MathlibExt.AlgebraicTopology.SingularHomology.FieldDetection
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Prime-field acyclicity and rational reduced homology

Use the existing field-detection theorem on a coefficient-natural endomorphism of
singular chains. It fixes the point summand and acts by $p$ on the reduced summand.
Thus one can test prime division rather than test vanishing of integral homology.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §2.2, Exercise 40, printed p. 159; §3.A, Corollary 3A.7,
  pp. 266–267, for detection by fields.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex Function
open CategoryTheory.Preadditive
namespace AlgebraicTopology.PrimeAcyclicity

local macro "Ab₀" : term => `(AddCommGrpCat.{0})
local macro "chains" : term => `((singularChainComplexFunctor.{0} Ab₀).flip)
local macro "Red" : term => `(reducedSingularHomology.{0} Ab₀)

private lemma diagonal_iff (S : ShortComplex Ab₀) (s : S.Splitting) (k : ℕ) :
    IsIso (k • (𝟙 S.X₂ - S.g ≫ s.s) + S.g ≫ s.s) ↔ IsIso (k • 𝟙 S.X₁) := by
  let u := k • (𝟙 S.X₂ - S.g ≫ s.s) + S.g ≫ s.s
  let d := biprod.map (k • 𝟙 S.X₁) (𝟙 S.X₃)
  have hw : s.isoBinaryBiproduct.hom ≫ d = u ≫ s.isoBinaryBiproduct.hom := by
    apply biprod.hom_ext <;> simp [d, u, Category.assoc, ShortComplex.Splitting.isoBinaryBiproduct,
      add_comp, sub_comp]
  let e := Arrow.isoMk' u d s.isoBinaryBiproduct s.isoBinaryBiproduct hw
  refine (Arrow.isIso_iff_isIso_of_isIso e.hom).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact isIso_left_of_isIso_biprod_map (k • 𝟙 S.X₁) (𝟙 S.X₃)
  · exact (biprod.mapIso (asIso (k • 𝟙 S.X₁)) (Iso.refl S.X₃)).isIso_hom

variable {X : TopCat.{0}}

private abbrev pointEnd (b : TopCat.of PUnit ⟶ X) :=
  (chains).map (TopCat.isTerminalPUnit.from X) ≫ (chains).map b

private def probe (b : TopCat.of PUnit ⟶ X) (k : ℕ) : (chains).obj X ⟶ (chains).obj X :=
  k • (𝟙 _ - pointEnd b) + pointEnd b

private lemma homology_probe {K L : ChainComplex Ab₀ ℕ} (n k : ℕ) (f : K ⟶ L) (g : L ⟶ K) :
    homologyMap (k • (𝟙 K - f ≫ g) + f ≫ g) n =
      k • (𝟙 _ - homologyMap f n ≫ homologyMap g n) + homologyMap f n ≫ homologyMap g n := by
  let F := homologyFunctor Ab₀ (.down ℕ) n
  change F.map (k • (𝟙 K - f ≫ g) + f ≫ g) = _
  rw [F.map_add, F.map_nsmul, F.map_sub, F.map_id, F.map_comp]; rfl

private lemma probe_iff (b : TopCat.of PUnit ⟶ X) (k : ℕ) (M : Ab₀) :
    QuasiIso ((probe b k).app M) ↔ ∀ n : ℕ, IsIso (k • 𝟙 (Red M n X)) := by
  rw [quasiIso_iff]; apply forall_congr'; intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let S := reducedSingularHomologyShortComplexObj Ab₀ M n X
  let s := reducedSingularHomologySplitting Ab₀ M n b
  simp only [probe, pointEnd, NatTrans.app_add, NatTrans.app_nsmul, NatTrans.app_sub,
    NatTrans.id_app, NatTrans.comp_app, homology_probe]
  exact diagonal_iff S s k

private lemma retract_scalar (S : ShortComplex Ab₀) (s : S.Splitting) (p : ℕ)
    [IsIso (p • 𝟙 S.X₂)] : IsIso (p • 𝟙 S.X₁) := by
  let h : RetractArrow (p • 𝟙 S.X₁) (p • 𝟙 S.X₂) := {
    i := Arrow.homMk' S.f S.f (by simp)
    r := Arrow.homMk' s.r s.r (by simp)
    retract := by ext <;> simp [s.f_r] }
  exact MorphismProperty.of_retract (P := MorphismProperty.isomorphisms _) h inferInstance

private abbrev atDegree (X : TopCat.{0}) (n : ℕ) :=
  singularChainComplexFunctor.{0} Ab₀ ⋙ (evaluation _ _).obj X ⋙ homologyFunctor _ (.down ℕ) n

private lemma scalar_unit (b : TopCat.of PUnit ⟶ X) (p : ℕ) (M : Ab₀)
    [IsIso (p • 𝟙 M)] (n : ℕ) : IsIso (p • 𝟙 (Red M n X)) := by
  let F := atDegree X n
  have h : IsIso (p • 𝟙 (F.obj M)) := by
    rw [← F.map_id, ← F.map_nsmul]; infer_instance
  let S := reducedSingularHomologyShortComplexObj Ab₀ M n X
  have : IsIso (p • 𝟙 S.X₂) := h
  exact retract_scalar S (reducedSingularHomologySplitting Ab₀ M n b) p

private lemma scalar_zero (b : TopCat.of PUnit ⟶ X) (p : ℕ) (M : Ab₀)
    (hM : p • 𝟙 M = 0) (n : ℕ) : p • 𝟙 (Red M n X) = 0 := by
  let F := atDegree X n
  have h : p • 𝟙 (F.obj M) = 0 := by rw [← F.map_id, ← F.map_nsmul, hM, F.map_zero]
  let S := reducedSingularHomologyShortComplexObj Ab₀ M n X
  have : Mono S.f := (reducedSingularHomologySplitting Ab₀ M n b).mono_f
  change p • 𝟙 S.X₁ = 0
  rw [← cancel_mono S.f, zero_comp, nsmul_comp, Category.id_comp]
  have h' : p • 𝟙 S.X₂ = 0 := h
  calc
    _ = S.f ≫ (p • 𝟙 S.X₂) := by rw [comp_nsmul, Category.comp_id]
    _ = 0 := by rw [h', comp_zero]

private lemma unit_coeff (p : ℕ) (K : Type) [Field K] (h : (p : K) ≠ 0) :
    IsIso (p • 𝟙 (AddCommGrpCat.of K)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).2
  change Bijective (fun x : K => p • x)
  simpa only [Nat.cast_smul_eq_nsmul] using
    (isUnit_iff_ne_zero.mpr h).smul_bijective (β := K)

private lemma at_prime (b : TopCat.of PUnit ⟶ X) (p : ℕ) :
    QuasiIso ((probe b p).app (AddCommGrpCat.of (ZMod p))) ↔
      ∀ n : ℕ, IsZero (Red (AddCommGrpCat.of (ZMod p)) n X) := by
  rw [probe_iff]; apply forall_congr'; intro n
  have h : p • 𝟙 (AddCommGrpCat.of (ZMod p)) = 0 := by
    apply ConcreteCategory.hom_ext; intro a; change p • a = 0
    simp [nsmul_eq_mul]
  rw [scalar_zero b p _ h n, isIsoZero_iff_source_target_isZero, and_self]

private lemma empty_zero (X : TopCat.{0}) [IsEmpty X] (M : Ab₀) (n : ℕ) : IsZero (Red M n X) :=
  (IsZero.of_mono (kernel.ι ((singularHomologyAugmentation Ab₀ M n).app X))
    ((homologyFunctor Ab₀ (.down ℕ) n).map_isZero
      (isZero_singularChainFunctor_of_isEmpty Ab₀ M X))).of_iso
    (reducedSingularHomologyObjIso Ab₀ M n X)

/-- **Vanishing reduced homology at one prime detects unique division by that prime.**
Let $p$ be prime. Reduced singular homology of a space with coefficients in $\mathbb F_p$
vanishes in every nonnegative degree if and only if multiplication by $p$ on *integral*
reduced homology is bijective in every nonnegative degree. This is an all-degrees
criterion and needs no finite generation, connectivity, or choice of basepoint.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.2, Exercise 40, printed p. 159, for the all-primes conclusion. The criterion at a
single specified prime is derived here. -/
theorem atPrime_iff (X : TopCat.{0}) (p : ℕ) (hp : p.Prime) :
    (∀ n : ℕ, IsZero (Red (AddCommGrpCat.of (ZMod p)) n X)) ↔
    ∀ n : ℕ, Bijective (fun x : (Red (AddCommGrpCat.of ℤ) n X) => p • x) := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    refine iff_of_true (empty_zero X _) fun n => ?_
    have := AddCommGrpCat.subsingleton_of_isZero (empty_zero X (AddCommGrpCat.of ℤ) n)
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  | inr h =>
    let b : TopCat.of PUnit ⟶ X := TopCat.ofHom (ContinuousMap.const PUnit h.some)
    have det := HomologyFieldDetection.quasiIso_iff_fields (probe b p)
    have int_iff : QuasiIso ((probe b p).app (AddCommGrpCat.of ℤ)) ↔
        ∀ n : ℕ, Bijective (fun x : (Red (AddCommGrpCat.of ℤ) n X) => p • x) := by
      rw [probe_iff]; apply forall_congr'; intro n
      let A := Red (AddCommGrpCat.of ℤ) n X
      exact (ConcreteCategory.isIso_iff_bijective (p • 𝟙 A)).trans Iff.rfl
    constructor
    · intro hmod; apply int_iff.mp; apply det.mpr; constructor
      · have := unit_coeff p ℚ (by exact_mod_cast hp.ne_zero)
        exact (probe_iff b p _).2 (scalar_unit b p _)
      · intro q hq; by_cases e : q = p
        · subst q; exact (at_prime b p).2 hmod
        · have : Fact q.Prime := ⟨hq⟩
          have nz : (p : ZMod q) ≠ 0 := fun hz => e
            ((Nat.prime_dvd_prime_iff_eq hq hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz))
          have := unit_coeff p (ZMod q) nz
          exact (probe_iff b p _).2 (scalar_unit b p _)
    · intro hmul; exact (at_prime b p).1 ((det.mp (int_iff.2 hmul)).2 p hp)

/-- **Prime-field acyclicity characterizes rational reduced integral homology.**
For a space $X$, every nonnegative reduced singular homology group with coefficients in
$\mathbb F_p$ vanishes for every prime $p$ if and only if each reduced integral homology
group admits a $\mathbb Q$-vector-space structure on its given additive group. The
integral groups are not required to be finitely generated or to vanish.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.2, Exercise 40, printed p. 159. The degrees here are nonnegative, using the kernel of
the augmentation to a point, also for the empty space. -/
theorem allPrimes_iff (X : TopCat.{0}) :
    (∀ p : ℕ, p.Prime → ∀ n : ℕ, IsZero (Red (AddCommGrpCat.of (ZMod p)) n X)) ↔
      ∀ n : ℕ, Nonempty (Module ℚ (Red (AddCommGrpCat.of ℤ) n X)) := by
  constructor
  · intro h n; apply (PrimeDivision.ratModule_iff _).2
    exact fun p hp => (atPrime_iff X p hp).1 (h p hp) n
  · intro h p hp; apply (atPrime_iff X p hp).2
    exact fun n => (PrimeDivision.ratModule_iff _).1 (h n) p hp

private lemma collapse_iff (b : TopCat.of PUnit ⟶ X) (M : Ab₀) (n : ℕ) :
    IsZero (Red M n X) ↔ IsIso (((singularHomologyFunctor Ab₀ n).obj M).map
      (TopCat.isTerminalPUnit.from X)) :=
  (reducedSingularHomologySplitting Ab₀ M n b).shortExact.isIso_g_iff.symm

/-- **Unique prime division in reduced homology detects acyclicity with finite coefficients.**
Let $G$ be a finite abelian group. If multiplication by each prime divisor of $|G|$ is
bijective on all nonnegative reduced integral singular homology groups of a space,
then its reduced singular homology with coefficients in $G$ vanishes in every such
degree. This sufficient condition imposes no rational vanishing test.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.2, Exercise 40, p. 159, for the prime-coefficient criterion. This finite-coefficient
consequence using only the prime divisors of the coefficient order is derived here. -/
theorem finite_of_primeDivision (X : TopCat.{0}) (G : Type) [AddCommGroup G] [Finite G]
    (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∀ n : ℕ,
      Bijective (fun x : Red (AddCommGrpCat.of ℤ) n X => p • x)) (i : ℕ) :
    IsZero (Red (AddCommGrpCat.of G) i X) := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact empty_zero X _ _
  | inr he =>
    let b := TopCat.ofHom (ContinuousMap.const PUnit he.some)
    apply (collapse_iff b _ i).2
    apply HomologyFieldDetection.finiteCoefficients _ G _ i
    intro p hp hd n; apply (collapse_iff b _ n).1
    exact (atPrime_iff X p hp).2 (h p hp hd) n

end AlgebraicTopology.PrimeAcyclicity
