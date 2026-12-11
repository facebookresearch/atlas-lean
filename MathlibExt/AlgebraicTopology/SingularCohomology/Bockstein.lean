/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomCochainComplexShortExact
public import MathlibExt.AlgebraicTopology.SingularHomology.Integral
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic

/-!
# Bocksteins, lifting coefficients, and prime-square torsion

For integral Hom cochains on a termwise projective chain complex, take the connecting map
for multiplication by a positive integer, then reduce its integral output. The resulting
Bockstein detects whether a cohomology class lifts modulo the square of the modulus. In a
given integral degree the reduction is injective on the entire primary subgroup precisely
when no class has order the square of the prime. Integral singular chains give natural
operations on ordinary singular cohomology without a finite generation assumption.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.E,
  pp. 303, 305–306, in particular Corollary 3E.4 and its proof. Page numbers here are
  those of that edition.
-/

open CategoryTheory Limits HomologicalComplex Opposite

noncomputable section

namespace AlgebraicTopology.CohomologyBockstein

local macro "Ab₀" : term => `(AddCommGrpCat.{0})
local notation "Z" => AddCommGrpCat.of ℤ
local notation "Mod" => fun m ↦ AddCommGrpCat.of (ZMod m)
local macro "H" : term => `(homCochainComplexHomologyFunctor AddCommGrpCat.{0})
local notation "red" => fun m ↦ AddCommGrpCat.ofHom (Int.castAddHom (ZMod m))

private def seq (m : ℕ) : ShortComplex Ab₀ := ShortComplex.mk (m • 𝟙 Z) (red m) (by
  apply ConcreteCategory.hom_ext
  change ∀ z : ℤ, ((m • z : ℤ) : ZMod m) = 0
  simp)

private lemma exactSeq (m : ℕ) [NeZero m] : (seq m).ShortExact where
  exact := by
    apply ShortComplex.ab_exact_iff_range_eq_ker.mpr
    change (nsmulAddMonoidHom (α := ℤ) m).range = (Int.castAddHom (ZMod m)).ker
    rw [Int.range_nsmulAddMonoidHom, ZMod.ker_intCastAddHom]
  mono_f := (AddCommGrpCat.mono_iff_injective _).mpr (by
    change Function.Injective (fun z : ℤ ↦ m • z)
    intro a b h
    simpa only [nsmul_eq_mul, mul_right_inj' (Int.natCast_ne_zero.mpr (NeZero.ne m))] using h)
  epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr ZMod.intCast_surjective

local macro "squareRed" : term => `(fun m : ℕ ↦
  AddCommGrpCat.ofHom (ZMod.castHom (dvd_mul_right m m) (ZMod m)).toAddMonoidHom)

private lemma red_comp (m : ℕ) : red (m * m) ≫ squareRed m = red m := by
  apply ConcreteCategory.hom_ext
  intro a
  exact map_intCast (ZMod.castHom (dvd_mul_right m m) (ZMod m)) a

-- Map the m² integral coefficient sequence to the m sequence: multiply the left endpoint by m.
private def compareSequences (m : ℕ) : seq (m * m) ⟶ seq m where
  τ₁ := m • 𝟙 Z
  τ₂ := 𝟙 Z
  τ₃ := squareRed m
  comm₁₂ := by
    apply ConcreteCategory.hom_ext
    change ∀ z : ℤ, m • (m • z) = (m * m) • z
    exact fun _ ↦ (mul_smul ..).symm
  comm₂₃ := by change 𝟙 _ ≫ red m = red (m * m) ≫ squareRed m; rw [red_comp, Category.id_comp]

variable (K : ChainComplex Ab₀ ℕ) [hK : ∀ n, Projective (K.X n)]

private abbrev C := homCochainComplexCoefficientFunctor K
private abbrev cs (m : ℕ) := (seq m).map (C K)
private lemma cExact (m : ℕ) [NeZero m] : (cs K m).ShortExact :=
  homCochainComplexCoefficientFunctor_map_shortExact_of_projective K _ (exactSeq m)

/-- **Integral Bockstein in cohomology.**
For $m>0$, the coefficient sequence with maps multiplication by $m$ on the integers and
reduction modulo $m$ gives a connecting map $H^n(K;\mathbb Z/m)\to H^{n+1}(K;\mathbb Z)$.
Here $K$ is a nonnegative chain complex of projective abelian groups, and cochains are its
full groups of homomorphisms into the coefficient group.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=312),
online edition, §3.E, p. 303, for singular cochains and the integral connecting map.
The termwise projective chain-complex form is derived here. -/
public def integral (m n : ℕ) [NeZero m] : (H K n).obj (Mod m) ⟶ (H K (n + 1)).obj Z :=
  (cExact K m).δ n (n + 1) rfl

private abbrev ρ (m n : ℕ) := (H K n).map (red m)

/-- **Bockstein on cohomology modulo a positive integer.**
The operation $\beta:H^n(K;\mathbb Z/m)\to H^{n+1}(K;\mathbb Z/m)$ is the integral
Bockstein followed by reduction modulo $m$, for $m>0$ and a nonnegative complex of
projective abelian groups.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=312),
online edition, §3.E, p. 303, for the identity expressing the singular cohomology Bockstein
as reduction of the integral Bockstein. The Hom cochain formulation is derived here. -/
public def beta (m n : ℕ) [NeZero m] : (H K n).obj (Mod m) ⟶ (H K (n + 1)).obj (Mod m) :=
  integral K m n ≫ ρ K m (n + 1)

omit hK in
private lemma mul_map (m n : ℕ) : (H K n).map (m • 𝟙 Z) = m • 𝟙 ((H K n).obj Z) := by
  let F := C K ⋙ homologyFunctor Ab₀ (.up ℕ) n
  change F.map (m • 𝟙 Z) = _
  have : F.Additive := by dsimp only [F]; infer_instance
  rw [F.map_nsmul, F.map_id]
  rfl

private lemma redker (m n : ℕ) [NeZero m] :
    (ρ K m n).hom.ker = (nsmulAddMonoidHom (α := (H K n).obj Z) m).range := by
  have e := ((cExact K m).homology_exact₂ n).ab_range_eq_ker
  change ((H K n).map (m • 𝟙 Z)).hom.range = (ρ K m n).hom.ker at e
  rw [mul_map] at e
  exact e.symm

private lemma integral_range (m n : ℕ) [NeZero m] :
    (integral K m n).hom.range = (nsmulAddMonoidHom (α := (H K (n + 1)).obj Z) m).ker := by
  have e := ((cExact K m).homology_exact₁ n (n + 1) rfl).ab_range_eq_ker
  change (integral K m n).hom.range = ((H K (n + 1)).map (m • 𝟙 Z)).hom.ker at e
  rw [mul_map] at e
  exact e

private lemma integral_ker (m n : ℕ) [NeZero m] :
    (integral K m n).hom.ker = (ρ K m n).hom.range :=
  ((cExact K m).homology_exact₃ n (n + 1) rfl).ab_range_eq_ker.symm

/-- **The cohomological Bockstein squares to zero.**
For every positive $m$, the composite of successive mod-$m$ Bocksteins on the cohomology of
a nonnegative complex of projective abelian groups is zero in every degree.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=314),
online edition, §3.E, p. 305, immediately before Proposition 3E.3, for singular cohomology.
The statement for Hom cochains on projective terms is derived here. -/
public theorem beta_comp_beta (m n : ℕ) [NeZero m] : beta K m n ≫ beta K m (n + 1) = 0 := by
  have he : ρ K m (n + 1) ≫ integral K m (n + 1) = 0 :=
    (cExact K m).comp_δ (n + 1) (n + 1 + 1) rfl
  rw [beta, beta, Category.assoc, ← Category.assoc (ρ K m (n + 1)), he, zero_comp, comp_zero]

private lemma compare (m n : ℕ) [NeZero m] : (H K n).map (squareRed m) ≫ integral K m n =
    integral K (m * m) n ≫ (m • 𝟙 ((H K (n + 1)).obj Z)) := by
  rw [← mul_map]
  exact (HomologySequence.δ_naturality ((C K).mapShortComplex.map (compareSequences m))
    (cExact K (m * m)) (cExact K m) n (n + 1) rfl).symm

/-- **The Bockstein detects lifts of a cohomology class modulo the square of the modulus.**
Let $m>0$. For Hom cochains on a nonnegative chain complex of projective abelian groups, a
class modulo $m$ has zero Bockstein exactly when it is the reduction of a cohomology class
modulo $m^2$ in the same degree. This does not require the modulus to be prime.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=312),
online edition, §3.E, p. 303, for the two singular coefficient sequences, their connecting
maps and exactness. The explicit lifting criterion for projective complexes is derived here. -/
public theorem ker_beta (m n : ℕ) [NeZero m] :
    (beta K m n).hom.ker = ((H K n).map (squareRed m)).hom.range := by
  let d := (integral K m n).hom
  let D := (integral K (m * m) n).hom
  let r := (ρ K m (n + 1)).hom
  let q := ((H K n).map (squareRed m)).hom
  have c (y) : d (q y) = m • D y := ConcreteCategory.congr_hom (compare K m n) y
  ext x
  constructor
  · intro hx
    have hz : d x ∈ r.ker := hx
    rw [show r.ker = _ from redker K m (n + 1)] at hz
    obtain ⟨z, hz⟩ := hz
    change m • z = d x at hz
    have hz2 : (m * m) • z = 0 := by
      rw [mul_smul, hz]
      exact (SetLike.ext_iff.mp (integral_range K m n) (d x)).mp ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := (SetLike.ext_iff.mp (integral_range K (m * m) n) z).mpr hz2
    have ht : x - q y ∈ d.ker := by change d (x - q y) = 0; rw [map_sub, c, hy, hz, sub_self]
    rw [show d.ker = _ from integral_ker K m n] at ht
    obtain ⟨w, hw⟩ := ht
    refine ⟨y + (ρ K (m * m) n).hom w, ?_⟩
    have htw : q ((ρ K (m * m) n).hom w) = (ρ K m n).hom w :=
      ConcreteCategory.congr_hom (((H K n).map_comp (red (m * m)) (squareRed m)).symm.trans
        ((H K n).congr_map (red_comp m))) w
    rw [map_add, htw, hw]
    abel
  · rintro ⟨y, rfl⟩
    change r (d (q y)) = 0
    rw [c]
    exact (SetLike.ext_iff.mp (redker K m (n + 1)) _).mpr ⟨D y, rfl⟩

/-- **Integral representatives for the Bockstein image.**
Let $K$ be a nonnegative chain complex of projective abelian groups, $m>0$, and $n\ge0$.
In degree $n+1$, the kernel of reduction modulo $m$ on integral cohomology is the subgroup
of $m$-fold multiples. The image of the mod-$m$ Bockstein from degree $n$ consists precisely
of the reductions of integral classes in degree $n+1$ annihilated by $m$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=312),
online edition, §3.E, p. 303, for the two singular coefficient sequences and the reduction
formula. The proof of Corollary 3E.4, p. 306, discusses the image in the prime case under
its finite generation hypothesis. The projective-complex assertion for every $m>0$ is
derived here. -/
public theorem reduction_ker_and_beta_range (m n : ℕ) [NeZero m] :
    ((H K (n + 1)).map (red m)).hom.ker =
        (nsmulAddMonoidHom (α := (H K (n + 1)).obj Z) m).range ∧
      (beta K m n).hom.range = (nsmulAddMonoidHom (α := (H K (n + 1)).obj Z) m).ker.map
        ((H K (n + 1)).map (red m)).hom := by
  refine ⟨redker K m (n + 1), ?_⟩
  change ((ρ K m (n + 1)).hom.comp (integral K m n).hom).range = _
  rw [AddMonoidHom.range_comp, integral_range]

private lemma torsion_criterion {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (p : ℕ) [hp : Fact p.Prime] (r : A →+ B) (hr : r.ker = (nsmulAddMonoidHom (α := A) p).range) :
    (Set.InjOn r (AddCommGroup.primaryComponent A p) ↔ ∀ z : A, addOrderOf z ≠ p ^ 2) ∧
      ((∀ z : A, addOrderOf z ≠ p ^ 2) → AddCommGroup.primaryComponent A p =
        (nsmulAddMonoidHom (α := A) p).ker) := by
  let P := AddCommGroup.primaryComponent A p
  let T := (nsmulAddMonoidHom (α := A) p).ker
  have ht : T ≤ P := fun x hx ↦ ⟨1, by rw [pow_one]; exact hx⟩
  have squash (h : ∀ z : A, addOrderOf z ≠ p ^ 2) (x : A) (hx : p ^ 2 • x = 0) : p • x = 0 := by
    by_contra he
    exact h x (addOrderOf_eq_prime_pow (n := 1) (by simpa only [pow_one] using he) hx)
  have equal (h : ∀ z : A, addOrderOf z ≠ p ^ 2) : P = T := by
    refine le_antisymm ?_ ht
    intro x ⟨k, hk⟩
    change p • x = 0
    induction k generalizing x with
    | zero => simp only [pow_zero, one_smul] at hk; rw [hk, smul_zero]
    | succ k ih =>
      apply squash h x
      rw [pow_two, mul_smul]
      apply ih (x := p • x)
      simpa only [← mul_smul, ← pow_succ] using hk
  refine ⟨⟨?_, ?_⟩, equal⟩
  · intro hi z hz
    have hmul : p ^ 2 • z = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (hz ▸ dvd_rfl)
    have hy : p • z ∈ T := by change p • (p • z) = 0; simpa only [pow_two, mul_smul] using hmul
    have hrz : p • z ∈ r.ker := hr ▸ ⟨z, rfl⟩
    have hzero := hi (ht hy) P.zero_mem (show r (p • z) = r 0 by rw [map_zero]; exact hrz)
    have hd := addOrderOf_dvd_of_nsmul_eq_zero hzero
    rw [hz] at hd
    exact (Nat.not_dvd_of_pos_of_lt hp.out.pos (by nlinarith [hp.out.two_le] : p < p ^ 2)) hd
  · intro h x hx y hy hxy
    have hrxy : x - y ∈ r.ker := by change r (x - y) = 0; rw [map_sub, hxy, sub_self]
    obtain ⟨z, hz⟩ := (hr ▸ hrxy : x - y ∈ (nsmulAddMonoidHom (α := A) p).range)
    change p • z = x - y at hz
    have hxyT : x - y ∈ T := (equal h) ▸ P.sub_mem hx hy
    have hz2 : p ^ 2 • z = 0 := by rw [pow_two, mul_smul, hz]; exact hxyT
    exact sub_eq_zero.mp (hz.symm.trans (squash h z hz2))

/-- **Reduction detects the absence of prime-square torsion in integral cohomology.**
For a prime $p$, reduction modulo $p$ in degree $n$ is injective on the subgroup of integral
classes killed by some power of $p$ if and only if that degree contains no class of exact
order $p^2$. This holds for cohomology of any nonnegative complex of projective abelian groups.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=315),
online edition, §3.E, proof of Corollary 3E.4, p. 306, for injectivity on primary torsion
in singular cohomology when every integral homology group of the space is finitely
generated. The degreewise result for projective complexes without that assumption is derived here.
-/
public theorem reduction_injOn_primary_iff (p n : ℕ) [Fact p.Prime] :
    Set.InjOn ((H K n).map (red p)).hom (AddCommGroup.primaryComponent ((H K n).obj Z) p) ↔
      ∀ z : (H K n).obj Z, addOrderOf z ≠ p ^ 2 := (torsion_criterion p _ (redker K p n)).1

local macro "Sing" : term => `(fun (G : AddCommGrpCat.{0}) (n : ℕ) ↦
  singularIntegralChainFunctor.{0}.op ⋙ homCochainComplexFunctor AddCommGrpCat.{0} G ⋙
    homologyFunctor AddCommGrpCat.{0} (.up ℕ) n)

open scoped Simplicial in
private instance projectiveSingularTerms (X : TopCat.{0}) (n : ℕ) :
    Projective ((singularIntegralChainFunctor.obj X).X n) := by
  change Projective (∐ fun _ : (TopCat.toSSet.obj X) _⦋n⦌ ↦ singularIntegralCoefficients)
  infer_instance

private abbrev family := homCochainComplexBifunctorOfFunctor singularIntegralChainFunctor.{0}
private lemma family_exact (x : TopCat.{0}ᵒᵖ) (S : ShortComplex Ab₀) (e : S.ShortExact) :
    (S.map (family.flip.obj x)).ShortExact :=
  homCochainComplexBifunctorOfFunctor_map_shortExact_of_projective
    singularIntegralChainFunctor x S e

/-- **The Bockstein as a natural operation on singular cohomology.**
For $m>0$, the mod-$m$ Bockstein from degree $n$ to degree $n+1$ commutes with the pullback
along every continuous map. The coefficient groups in this operation are those of full
singular cochains on the integral singular chains.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=312),
online edition, §3.E, p. 303, for the singular Bockstein as reduction of the integral
connecting map; naturality here is that of the coefficient exact sequence. -/
public def singularBeta (m n : ℕ) [NeZero m] : Sing (Mod m) n ⟶ Sing (Mod m) (n + 1) :=
  let δ : Sing (Mod m) n ⟶ Sing Z (n + 1) :=
    (HomologySequence.δBifunctor family family_exact n (n + 1) rfl).app ⟨seq m, exactSeq m⟩
  let r : Sing Z (n + 1) ⟶ Sing (Mod m) (n + 1) :=
    Functor.whiskerRight (family.map (red m)) (homologyFunctor Ab₀ (.up ℕ) (n + 1))
  δ ≫ r

/-- **The lifting test on ordinary singular cohomology.**
Let $X$ be a space, $m$ a positive integer, and $n\ge0$. A class in $H^n(X;\mathbb Z/m)$
is the reduction of a class in $H^n(X;\mathbb Z/m^2)$ if and only if its Bockstein is zero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=312),
online edition, §3.E, p. 303, for exactness of the Bockstein coefficient sequence. The
kernel and image here use the induced coefficient reduction in the singular cochain model. -/
public theorem singularBeta_ker (m n : ℕ) [NeZero m] (X : TopCat.{0}) :
    ((singularBeta m n).app (op X)).hom.ker =
      ((H (singularIntegralChainFunctor.obj X) n).map (squareRed m)).hom.range :=
  ker_beta (singularIntegralChainFunctor.obj X) m n

/-- **Prime-square torsion criterion for singular cohomology.**
Let $p$ be prime. In degree $n+1$, reduction modulo $p$ gives a bijection from the integral
$p$-primary subgroup onto the image of the incoming mod-$p$ Bockstein if and only if
that degree contains no integral class of exact order $p^2$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=315),
online edition, §3.E, Corollary 3E.4 and its proof, p. 306. Under finite generation of
all integral homology groups, the corollary identifies the image of primary torsion when
integral cohomology has no element of order $p^2$. The degreewise equivalence without
finite generation is derived here. -/
public theorem singular_reduction_bijOn_iff (p n : ℕ) [Fact p.Prime] (X : TopCat.{0}) :
    let K := singularIntegralChainFunctor.obj X
    let b : (H K n).obj (Mod p) ⟶ (H K (n + 1)).obj (Mod p) := (singularBeta p n).app (op X)
    Set.BijOn ((H K (n + 1)).map (red p)).hom
      (AddCommGroup.primaryComponent ((H K (n + 1)).obj Z) p)
      b.hom.range ↔
      ∀ z : (H K (n + 1)).obj Z, addOrderOf z ≠ p ^ 2 := by
  let K := singularIntegralChainFunctor.obj X
  let r := (ρ K p (n + 1)).hom
  let P := AddCommGroup.primaryComponent ((H K (n + 1)).obj Z) p
  change Set.BijOn r (↑P : Set _) (↑(beta K p n).hom.range : Set _) ↔ _
  refine ⟨fun hb ↦ (reduction_injOn_primary_iff K p (n + 1)).mp hb.injOn, fun h ↦ ?_⟩
  have hP := (torsion_criterion p r (redker K p (n + 1))).2 h
  have hr : (beta K p n).hom.range = P.map r := by
    change _ = (AddCommGroup.primaryComponent ((H K (n + 1)).obj Z) p).map r
    rw [(reduction_ker_and_beta_range K p n).2, hP]
  rw [hr]
  exact ⟨fun x hx ↦ ⟨x, hx, rfl⟩, (reduction_injOn_primary_iff K p (n + 1)).mpr h,
    fun _ hy ↦ hy⟩

end AlgebraicTopology.CohomologyBockstein

end
