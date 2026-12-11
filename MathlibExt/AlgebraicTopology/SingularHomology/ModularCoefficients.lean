/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Pi

/-!
# Computing singular homology with finite cyclic coefficients

The integral coefficient boundary separates two contributions to modular homology: reduction
of the integral group in the same degree, and torsion in the preceding degree. Finite cyclic
decompositions of those two groups give the cardinality at any positive modulus. At a prime,
the result determines the group itself as a finite sum of copies of the prime field.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.A,
  Corollary 3A.4, p. 264, Proposition 3A.5(5), p. 265, and Corollary 3A.6(b), p. 266;
  §3.E, p. 303, for the coefficient connecting map. Page numbers here are those of that edition.
-/

open CategoryTheory Limits HomologicalComplex
open scoped Simplicial

noncomputable section

namespace AlgebraicTopology.ModularHomology

local notation "Z" => AddCommGrpCat.of ℤ
local notation "Zmod" => fun m ↦ AddCommGrpCat.of (ZMod m)
local macro "H" : term => `(fun (n : ℕ) (X : TopCat.{0}) ↦
  (singularHomologyFunctor AddCommGrpCat.{0} n).flip.obj X)

private abbrev red (m : ℕ) : Z ⟶ Zmod m := AddCommGrpCat.ofHom (Int.castAddHom _)

private def coefficientSequence (m : ℕ) : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (m • 𝟙 Z) (red m) (by
    apply ConcreteCategory.hom_ext
    change ∀ a : ℤ, ((m • a : ℤ) : ZMod m) = 0
    simp)

private lemma coefficientSequence_exact (m : ℕ) [NeZero m] :
    (coefficientSequence m).ShortExact where
  exact := by
    apply ((coefficientSequence m).ab_exact_iff).mpr
    change ∀ b : ℤ, (b : ZMod m) = 0 → ∃ a : ℤ, m • a = b
    intro b hb
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b m).mp hb
    exact ⟨a, by simpa only [nsmul_eq_mul] using ha.symm⟩
  mono_f := (AddCommGrpCat.mono_iff_injective _).mpr (by
    change Function.Injective (fun a : ℤ ↦ m • a)
    intro a b h
    simpa only [nsmul_eq_mul, mul_right_inj' (Int.natCast_ne_zero.mpr (NeZero.ne m))] using h)
  epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr ZMod.intCast_surjective

private abbrev chains (X : TopCat.{0}) := (singularChainComplexFunctor AddCommGrpCat.{0}).flip.obj X

private def chainSequence (m : ℕ) (X : TopCat.{0}) := (coefficientSequence m).map (chains X)

private lemma chainSequence_exact (m : ℕ) [NeZero m] (X : TopCat.{0}) :
    (chainSequence m X).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  let I := (TopCat.toSSet.obj X) _⦋n⦌
  -- One copy of the short exact coefficient sequence for each singular simplex.
  let F := (Functor.const (Discrete I) : AddCommGrpCat.{0} ⥤ _) ⋙ colim
  exact (coefficientSequence_exact m).map_of_exact F

/-- **The integral coefficient Bockstein in singular homology.** For $m>0$, the short exact
sequence of coefficients $0\to\mathbb Z\xrightarrow{m}\mathbb Z\to\mathbb Z/m\to0$ induces
a connecting homomorphism $H_{n+1}(X;\mathbb Z/m)\to H_n(X;\mathbb Z)$, natural in continuous
maps of spaces.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=312),
online edition, §3.E, p. 303, for the integral coefficient sequence and Bockstein construction,
discussed there in cohomology with its homology counterpart noted. -/
public def integralBockstein (m n : ℕ) [NeZero m] :
    (singularHomologyFunctor.{0} AddCommGrpCat.{0} (n + 1)).obj (Zmod m) ⟶
      (singularHomologyFunctor.{0} AddCommGrpCat.{0} n).obj Z where
  app X := (chainSequence_exact m X).δ (n + 1) n rfl
  naturality X Y f := by
    let φ : chainSequence m X ⟶ chainSequence m Y := (coefficientSequence m).mapNatTrans
      ((singularChainComplexFunctor.{0} AddCommGrpCat.{0}).flip.map f)
    exact (HomologySequence.δ_naturality φ (chainSequence_exact m X) (chainSequence_exact m Y)
      (n + 1) n rfl).symm

private abbrev beta (m n : ℕ) [NeZero m] (X : TopCat.{0}) :
    (H (n + 1) X).obj (Zmod m) ⟶ (H n X).obj Z := (integralBockstein m n).app X

private abbrev homologyAt (n : ℕ) (X : TopCat.{0}) :=
  singularChainComplexFunctor.{0} AddCommGrpCat.{0} ⋙
    (evaluation _ _).obj X ⋙ homologyFunctor _ (.down ℕ) n

private instance homologyAt_additive (n : ℕ) (X : TopCat.{0}) : (homologyAt n X).Additive := by
  unfold homologyAt
  infer_instance

private lemma mulOnH (m n : ℕ) (X : TopCat.{0}) (A : AddCommGrpCat.{0}) :
    (H n X).map (m • 𝟙 A) = m • 𝟙 ((H n X).obj A) := by
  let G := homologyAt n X
  change G.map (m • 𝟙 A) = _
  have : G.Additive := homologyAt_additive n X
  rw [G.map_nsmul, G.map_id]
  rfl

private lemma red_ker (m n : ℕ) [NeZero m] (X : TopCat.{0}) :
    ((H n X).map (red m)).hom.ker = (nsmulAddMonoidHom (α := (H n X).obj Z) m).range := by
  have he := ShortComplex.ab_exact_iff_range_eq_ker.mp ((chainSequence_exact m X).homology_exact₂ n)
  change ((H n X).map (m • 𝟙 Z)).hom.range = ((H n X).map (red m)).hom.ker at he
  rw [mulOnH] at he
  exact he.symm

private lemma beta_range (m n : ℕ) [NeZero m] (X : TopCat.{0}) :
    (beta m n X).hom.range = (nsmulAddMonoidHom (α := (H n X).obj Z) m).ker := by
  have he := ShortComplex.ab_exact_iff_range_eq_ker.mp
    ((chainSequence_exact m X).homology_exact₁ (n + 1) n rfl)
  change (beta m n X).hom.range = ((H n X).map (m • 𝟙 Z)).hom.ker at he
  rw [mulOnH] at he
  exact he

private lemma beta_ker (m n : ℕ) [NeZero m] (X : TopCat.{0}) :
    (beta m n X).hom.ker = ((H (n + 1) X).map (red m)).hom.range :=
  (ShortComplex.ab_exact_iff_range_eq_ker.mp
    ((chainSequence_exact m X).homology_exact₃ (n + 1) n rfl)).symm

/-- **Exactness of reduction and the integral Bockstein.** Let $r$ be the reduction of integral
singular homology modulo $m>0$ in degree $n+1$, and let $b$ be the connecting map to integral
homology in degree $n$. The kernel of $r$ is the subgroup of $m$-fold multiples, the kernel
of $b$ is the image of $r$, and the image of $b$ is the subgroup annihilated by $m$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=312),
online edition, §3.E, p. 303, for the long exact coefficient sequence and its integral
coefficient maps; here exactness is stated in homology. -/
public theorem reduction_bockstein_exact (m n : ℕ) [NeZero m] (X : TopCat.{0}) :
    let r := ((H (n + 1) X).map (AddCommGrpCat.ofHom (Int.castAddHom (ZMod m)))).hom
    let b := ((integralBockstein m n).app X).hom
    r.ker = (nsmulAddMonoidHom (α := (H (n + 1) X).obj Z) m).range ∧
      b.ker = r.range ∧ b.range = (nsmulAddMonoidHom (α := (H n X).obj Z) m).ker :=
  ⟨red_ker m (n + 1) X, beta_ker m n X, beta_range m n X⟩

private abbrev mulN (m : ℕ) (A : Type*) [AddCommGroup A] := nsmulAddMonoidHom (α := A) m
private abbrev quotientN (m : ℕ) (A : Type*) [AddCommGroup A] := A ⧸ (mulN m A).range
private abbrev torsionN (m : ℕ) (A : Type*) [AddCommGroup A] := (mulN m A).ker

private lemma card_succ (m n : ℕ) [NeZero m] (X : TopCat.{0}) :
    Nat.card ((H (n + 1) X).obj (Zmod m)) =
      Nat.card (quotientN m ((H (n + 1) X).obj Z)) * Nat.card (torsionN m ((H n X).obj Z)) := by
  let b := (beta m n X).hom
  let r := ((H (n + 1) X).map (red m)).hom
  have hc := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup b.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange b).toEquiv,
    show b.range = _ from beta_range m n X, show b.ker = r.range from beta_ker m n X,
    ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange r).toEquiv,
    show r.ker = _ from red_ker m (n + 1) X, mul_comm] at hc
  exact hc

private lemma cyclic_counts (m d : ℕ) [NeZero m] : Nat.card (quotientN m (ZMod d)) = d.gcd m ∧
    Nat.card (torsionN m (ZMod d)) = if d = 0 then 1 else d.gcd m := by
  classical
  by_cases hd : d = 0
  · subst d
    change Nat.card (ℤ ⧸ (mulN m ℤ).range) = _ ∧ Nat.card (mulN m ℤ).ker = _
    constructor
    · rw [Int.range_nsmulAddMonoidHom,
        Nat.card_congr (Int.quotientZMultiplesNatEquivZMod m).toEquiv, Nat.card_zmod]
      simp
    · have h : (mulN m ℤ).ker = ⊥ := by ext x; change m • x = 0 ↔ x = 0; simp [NeZero.ne m]
      rw [h]
      simp
  · let : NeZero d := ⟨hd⟩
    let g := mulN m (ZMod d)
    have hr : g.range = AddSubgroup.zmultiples (m : ZMod d) := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        obtain ⟨a, rfl⟩ := ZMod.intCast_surjective y
        refine ⟨a, ?_⟩
        change a • (m : ZMod d) = m • (a : ZMod d)
        simp [zsmul_eq_mul, nsmul_eq_mul, mul_comm]
      · rintro ⟨k, rfl⟩
        refine ⟨(k : ZMod d), ?_⟩
        change m • (k : ZMod d) = k • (m : ZMod d)
        simp [nsmul_eq_mul, zsmul_eq_mul, mul_comm]
    have hc : Nat.card g.range = d / d.gcd m := by
      rw [hr, Nat.card_zmultiples, ZMod.addOrderOf_coe m hd]
    have hpos : 0 < Nat.card g.range := Nat.card_pos
    have hmul : Nat.card g.range * d.gcd m = d := by
      rw [hc, Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
    have hq := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.range
    have hk := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker
    rw [Nat.card_zmod] at hq hk
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv] at hk
    refine ⟨Nat.mul_right_cancel hpos (hq.symm.trans (hmul.symm.trans (mul_comm ..))), ?_⟩
    simp only [hd, ite_false]
    exact Nat.mul_left_cancel hpos (hk.symm.trans hmul.symm)

private def quotientProduct {A : Type*} [AddCommGroup A] {ι : Type*} [Fintype ι] (B : ι → Type*)
    [∀ i, AddCommGroup (B i)] (e : A ≃+ ∀ i, B i) (m : ℕ) :
    quotientN m A ≃+ ∀ i, quotientN m (B i) := by
  classical
  let P (i : ι) := (mulN m (B i)).range.toIntSubmodule
  refine (QuotientAddGroup.congr _ (Submodule.pi Set.univ P).toAddSubgroup e ?_).trans
    (Submodule.quotientPi P).toAddEquiv
  ext x
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩ i _
    change e (m • z) i ∈ (mulN m (B i)).range
    rw [map_nsmul]
    exact ⟨e z i, rfl⟩
  · intro hx
    choose z hz using fun i ↦ (show x i ∈ (mulN m (B i)).range from hx i (Set.mem_univ i))
    refine ⟨m • e.symm z, ⟨e.symm z, rfl⟩, ?_⟩
    change e (m • e.symm z) = x
    rw [map_nsmul, e.apply_symm_apply]
    exact funext hz

private def torsionProduct {A : Type*} [AddCommGroup A] {ι : Type*} (B : ι → Type*)
    [∀ i, AddCommGroup (B i)] (e : A ≃+ ∀ i, B i) (m : ℕ) :
    torsionN m A ≃ ∀ i, torsionN m (B i) := by
  refine (e.toEquiv.subtypeEquiv fun x ↦ ?_).trans Equiv.subtypePiEquivPi
  change m • x = 0 ↔ ∀ i, m • e x i = 0
  rw [← e.injective.eq_iff, map_nsmul, map_zero]
  exact funext_iff

private def zeroIso (m : ℕ) [NeZero m] (X : TopCat.{0}) :
    quotientN m ((H 0 X).obj Z) ≃+ (H 0 X).obj (Zmod m) := by
  let S := chainSequence m X
  have := (chainSequence_exact m X).epi_g
  have h := epi_homologyMap_of_epi_of_not_rel S.g 0 (by intro j; change j + 1 ≠ 0; omega)
  exact (QuotientAddGroup.quotientAddEquivOfEq (red_ker m 0 X).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ ((AddCommGrpCat.epi_iff_surjective _).mp h))

/-- **Order of modular singular homology from consecutive integral homology groups.** Let $m>0$.
Write the integral homology in degrees $n$ and $n-1$ as finite sums of cyclic groups of orders
$a_i$ and $b_j$, using order parameter zero for an infinite cyclic summand. The order of
$H_n(X;\mathbb Z/m)$ is the product of $\gcd(a_i,m)$ over all $i$, multiplied for $n>0$ by the
product of $\gcd(b_j,m)$ over the nonzero $b_j$. At degree zero the lower factor is one.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=275),
online edition, §3.A, Corollary 3A.6(b), p. 266, for the summand rule with prime coefficients;
Corollary 3A.4 and Proposition 3A.5(5), pp. 264–265, for the universal coefficient sequence and
the cyclic Tor calculation. The product formula for any positive modulus is derived here. -/
public theorem card_of_cyclic_factors (m n : ℕ) [NeZero m] (X : TopCat.{0}) {ι κ : Type}
    [Fintype ι] [Fintype κ] (a : ι → ℕ) (b : κ → ℕ)
    (e : (H n X).obj Z ≃+ ∀ i, ZMod (a i)) (d : (H (n - 1) X).obj Z ≃+ ∀ j, ZMod (b j)) :
    Nat.card ((H n X).obj (Zmod m)) = (∏ i, (a i).gcd m) *
      (if n = 0 then 1 else ∏ j, if b j = 0 then 1 else (b j).gcd m) := by
  classical
  have hc : Nat.card (quotientN m ((H n X).obj Z)) = ∏ i, (a i).gcd m := by
    rw [Nat.card_congr (quotientProduct (fun i ↦ ZMod (a i)) e m).toEquiv, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ (cyclic_counts m (a i)).1
  cases n with
  | zero =>
    simpa only [ite_true, mul_one] using (Nat.card_congr (zeroIso m X).symm.toEquiv).trans hc
  | succ n =>
    change (H n X).obj Z ≃+ ∀ j, ZMod (b j) at d
    rw [card_succ, hc, ite_eq_right (fun h ↦ (Nat.succ_ne_zero _ h).elim)]
    congr 1
    rw [Nat.card_congr (torsionProduct (fun j ↦ ZMod (b j)) d m), Nat.card_pi]
    exact Finset.prod_congr rfl fun j _ ↦ (cyclic_counts m (b j)).2

private lemma coeff_killed (m n : ℕ) (X : TopCat.{0}) (z : (H n X).obj (Zmod m)) : m • z = 0 := by
  have h : m • 𝟙 (Zmod m) = 0 := by
    apply ConcreteCategory.hom_ext
    change ∀ a : ZMod m, m • a = 0
    exact ZModModule.char_nsmul_eq_zero m
  let G := homologyAt n X
  have : G.Additive := homologyAt_additive n X
  have hh := G.congr_map h
  rw [G.map_nsmul, G.map_id, G.map_zero] at hh
  exact ConcreteCategory.congr_hom hh z

private lemma equiv_of_prime_card (p : ℕ) [hp : Fact p.Prime] (A : Type) [AddCommGroup A]
    (kill : ∀ x : A, p • x = 0) (k : ℕ) (hc : Nat.card A = p ^ k) :
    Nonempty (A ≃+ (Fin k → ZMod p)) := by
  let instM : Module (ZMod p) A := AddCommGroup.zmodModule kill
  have : Finite A := (Nat.card_pos_iff.mp (hc.symm ▸ pow_pos hp.out.pos k)).2
  have hfin : Module.Finite (ZMod p) A := Module.Finite.of_finite ..
  have he : Module.finrank (ZMod p) A = k := by
    apply Nat.pow_right_injective hp.out.two_le
    calc
      p ^ Module.finrank (ZMod p) A = Nat.card A := by
        simpa only [Nat.card_zmod] using (Module.natCard_eq_pow_finrank (K := ZMod p) (V := A)).symm
      _ = p ^ k := hc
  have hfree : Module.Free (ZMod p) A := Module.Free.of_divisionRing ..
  let basis := @Module.finBasisOfFinrankEq (ZMod p) A _ _ instM hfree _ hfin k he
  exact ⟨basis.equivFun.toAddEquiv⟩

/-- **Prime-coefficient singular homology from the integral cyclic summands.** Let $p$ be prime.
Suppose the degree-$n$ integral homology of $X$ is a finite sum of cyclic groups with order
parameters $a_i$, and use $b_j$ for degree $n-1$, with zero denoting an infinite cyclic group.
Then $H_n(X;\mathbb F_p)$ is a sum of one copy of $\mathbb F_p$ for every $i$ with $p\mid a_i$
and, if $n>0$, one for every $j$ with $b_j\ne0$ and $p\mid b_j$. Thus infinite cyclic factors
count only in the current degree. The isomorphism does not specify a basis.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=275),
online edition, §3.A, Corollary 3A.6(b), p. 266, for the free and prime-power summands of
finitely generated integral homology. The divisibility notation also permits cyclic summands
that have not been separated into primary factors. -/
public theorem primeCoefficients_of_cyclic_factors (p n : ℕ) [hp : Fact p.Prime] (X : TopCat.{0})
    {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → ℕ) (b : κ → ℕ)
    (e : (H n X).obj Z ≃+ ∀ i, ZMod (a i)) (d : (H (n - 1) X).obj Z ≃+ ∀ j, ZMod (b j)) :
    let k := (Finset.univ.filter fun i ↦ p ∣ a i).card +
      (if n = 0 then 0 else (Finset.univ.filter fun j ↦ b j ≠ 0 ∧ p ∣ b j).card)
    Nonempty ((H n X).obj (Zmod p) ≃+ (Fin k → ZMod p)) := by
  classical
  let k := (Finset.univ.filter fun i ↦ p ∣ a i).card +
    (if n = 0 then 0 else (Finset.univ.filter fun j ↦ b j ≠ 0 ∧ p ∣ b j).card)
  have hg (t : ℕ) : t.gcd p = if p ∣ t then p else 1 := by
    split_ifs with h
    · exact Nat.gcd_eq_right h
    · exact (hp.out.coprime_iff_not_dvd.mpr h).symm.gcd_eq_one
  have ht (t : ℕ) : (if t = 0 then 1 else t.gcd p) = if t ≠ 0 ∧ p ∣ t then p else 1 := by
    by_cases h : t = 0 <;> simp [h, hg]
  have hc : Nat.card ((H n X).obj (Zmod p)) = p ^ k := by
    rw [card_of_cyclic_factors p n X a b e d]
    simp_rw [ht, hg]
    rw [Finset.prod_ite, Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one]
    dsimp [k]
    split_ifs <;> simp [pow_add]
  exact equiv_of_prime_card p _ (coeff_killed p n X) k hc

end AlgebraicTopology.ModularHomology

end
