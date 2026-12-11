/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.Reduced
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology
public import Mathlib.Data.ZMod.Basic
import MathlibExt.Algebra.Homology.ShortComplex.MiddleQuasiIso
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic

/-!
# Detecting integral homology with rational and prime-field coefficients

A continuous map is an integral homology equivalence exactly when it is a homology equivalence
with rational coefficients and with coefficients in every prime field. The same fields detect
vanishing of all nonnegative reduced homology groups, including for the empty space, and of
all relative groups of a pair. There is no finite-generation condition.

The proof works with the coefficient functor itself. Short exact sequences remain exact on
singular chains, and homology commutes with filtered colimits in the coefficient. Prime-order
subgroups test finite coefficients. The increasing cyclic subgroups with factorial denominators
exhaust the rationals; their finite images exhaust the rational circle. The exact sequence
of the integers, rationals and rational circle then detects the integral coefficient.

## References

* A. Hatcher, *Algebraic Topology*, author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §3.A, Corollary 3A.7, printed pp. 266–267.
-/

open CategoryTheory Limits HomologicalComplex
open scoped Simplicial

noncomputable section

namespace AlgebraicTopology.HomologyFieldDetection

local macro "Ab₀" : term => `(AddCommGrpCat.{0})
local macro "chains" : term => `((singularChainComplexFunctor.{0} Ab₀).flip)
local macro "H " n:term:arg : term => `(singularHomologyFunctor.{0} Ab₀ $n)

variable {X Y : TopCat.{0}}

-- Work with arbitrary comparisons natural in the coefficient, not with a chosen splitting of UCT.
private abbrev Good (τ : (chains).obj X ⟶ (chains).obj Y) (M : Ab₀) := QuasiIso (τ.app M)

private lemma exact_chains (S : ShortComplex Ab₀) (h : S.ShortExact) (T : TopCat.{0}) :
    (S.map ((chains).obj T)).ShortExact := by
  apply shortExact_of_degreewise_shortExact; intro n
  let J := (TopCat.toSSet.obj T) _⦋n⦌
  exact h.map_of_exact ((Functor.const (Discrete J) : Ab₀ ⥤ _) ⋙ colim)

private lemma short_exact_closure (τ : (chains).obj X ⟶ (chains).obj Y) (S : ShortComplex Ab₀)
    (h : S.ShortExact) : (Good τ S.X₁ → Good τ S.X₂ → Good τ S.X₃) ∧
      (Good τ S.X₁ → Good τ S.X₃ → Good τ S.X₂) ∧ (Good τ S.X₂ → Good τ S.X₃ → Good τ S.X₁) := by
  let φ := S.mapNatTrans τ
  have hX := exact_chains S h X
  have hY := exact_chains S h Y
  refine ⟨HomologySequence.quasiIso_τ₃ φ hX hY, HomologySequence.quasiIso_τ₂ φ hX hY, ?_⟩
  intro h₂ h₃
  change QuasiIso φ.τ₂ at h₂
  change QuasiIso φ.τ₃ at h₃
  change QuasiIso φ.τ₁
  rw [quasiIso_iff]; intro n; rw [quasiIsoAt_iff_isIso_homologyMap]
  apply Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono' (show 1 + 4 ≤ 5 by decide)
    (HomologySequence.composableArrows₅_exact hX (n + 1) n rfl)
    (HomologySequence.composableArrows₅_exact hY (n + 1) n rfl)
    (HomologySequence.mapComposableArrows₅ φ hX hY (n + 1) n rfl) 1 2 3 4 5 rfl rfl rfl rfl rfl
  · exact inferInstanceAs (Epi (homologyMap φ.τ₂ (n + 1)))
  · exact inferInstanceAs (IsIso (homologyMap φ.τ₃ (n + 1)))
  · exact inferInstanceAs (IsIso (homologyMap φ.τ₂ n))
  · exact inferInstanceAs (Mono (homologyMap φ.τ₃ n))

private lemma transport (τ : (chains).obj X ⟶ (chains).obj Y) {G K : Type} [AddCommGroup G]
    [AddCommGroup K] (e : G ≃+ K) (h : Good τ (AddCommGrpCat.of G)) :
    Good τ (AddCommGrpCat.of K) := by
  let i := AddEquiv.toAddCommGrpIso (X := AddCommGrpCat.of G) (Y := AddCommGrpCat.of K) e
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (((chains).obj X).mapIso i)
    (((chains).obj Y).mapIso i) (τ.naturality i.hom))).mp h

-- Changing coefficients commutes with sequential colimits, degreewise on chains and then on Hₙ.
private instance preservesChains (T : TopCat.{0}) :
    PreservesColimitsOfShape ℕ ((chains).obj T) := by
  apply preservesColimitsOfShape_of_eval; intro n
  let J := (TopCat.toSSet.obj T) _⦋n⦌
  exact inferInstanceAs (PreservesColimitsOfShape ℕ
    ((Functor.const (Discrete J) : Ab₀ ⥤ _) ⋙ colim))

private instance preservesHomology (n : ℕ) : PreservesColimitsOfShape ℕ
    (homologyFunctor Ab₀ (.down ℕ) n) :=
  inferInstanceAs (PreservesColimitsOfShape ℕ
    (shortComplexFunctor Ab₀ (.down ℕ) n ⋙ ShortComplex.homologyFunctor Ab₀))

private lemma at_colimit (τ : (chains).obj X ⟶ (chains).obj Y) {K : ℕ ⥤ Ab₀}
    (c : Cocone K) (hc : IsColimit c) (h : ∀ i, Good τ (K.obj i)) : Good τ c.pt := by
  unfold Good; rw [quasiIso_iff]; intro n; rw [quasiIsoAt_iff_isIso_homologyMap]
  let u := Functor.whiskerRight τ (homologyFunctor Ab₀ (.down ℕ) n)
  have (i : ℕ) : IsIso ((Functor.whiskerLeft K u).app i) := by
    have := h i; exact inferInstanceAs (IsIso (homologyMap (τ.app (K.obj i)) n))
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft K u)
  exact isIso_app_coconePt_of_preservesColimit K u c hc

private def quotientRow {G : Type} [AddCommGroup G] (L : AddSubgroup G) : ShortComplex Ab₀ :=
  ShortComplex.mk (AddCommGrpCat.ofHom L.subtype) (AddCommGrpCat.ofHom (QuotientAddGroup.mk' L)) (by
    apply ConcreteCategory.hom_ext; intro x; exact (QuotientAddGroup.eq_zero_iff _).mpr x.prop)

private lemma quotientRow_exact {G : Type} [AddCommGroup G] (L : AddSubgroup G) :
    (quotientRow L).ShortExact where
  exact := ShortComplex.ab_exact_iff_range_eq_ker.mpr (by
    change L.subtype.range = (QuotientAddGroup.mk' L).ker
    rw [AddSubgroup.range_subtype, QuotientAddGroup.ker_mk'])
  mono_f := (AddCommGrpCat.mono_iff_injective _).mpr Subtype.val_injective
  epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr (QuotientAddGroup.mk'_surjective L)

private lemma mod_of_integral (τ : (chains).obj X ⟶ (chains).obj Y)
    (h : Good τ (AddCommGrpCat.of ℤ))
    (n : ℕ) (hn : n ≠ 0) : Good τ (AddCommGrpCat.of (ZMod n)) := by
  let L := AddSubgroup.zmultiples (n : ℤ)
  have hi : Good τ (AddCommGrpCat.of L) := transport τ
    (AddSubgroup.zmultiplesEquivInt (by exact_mod_cast hn : (n : ℤ) ≠ 0)).symm h
  exact transport τ (Int.quotientZMultiplesNatEquivZMod n)
    ((short_exact_closure τ _ (quotientRow_exact L)).1 hi h)

private lemma finite_of_primes (τ : (chains).obj X ⟶ (chains).obj Y) (G : Type) [AddCommGroup G]
    [Finite G] (hp : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → Good τ (AddCommGrpCat.of (ZMod p))) :
    Good τ (AddCommGrpCat.of G) := by
  classical
  generalize hc : Nat.card G = n at hp ⊢
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases h₁ : n ≤ 1
    · have sub : Subsingleton G := by
        by_contra! hh; have := Finite.one_lt_card (α := G); omega
      have hz : IsZero (AddCommGrpCat.of G) := (IsZero.iff_id_eq_zero _).mpr
        (ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _)
      have hz' (T : TopCat.{0}) : IsZero (((chains).obj T).obj (AddCommGrpCat.of G)) := by
        let C := singularChainComplexFunctor.{0} Ab₀ ⋙ (evaluation _ _).obj T
        exact C.map_isZero hz
      have := (hz' X).isIso (hz' Y) (τ.app (AddCommGrpCat.of G))
      exact inferInstanceAs (QuasiIso (τ.app (AddCommGrpCat.of G)))
    · let p := n.minFac
      have pp : p.Prime := Nat.minFac_prime (by omega)
      have : Fact p.Prime := ⟨pp⟩
      obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' (G := G) p (hc ▸ Nat.minFac_dvd n)
      let L := AddSubgroup.zmultiples g
      have hcL : Nat.card L = p := (Nat.card_zmultiples g).trans hg
      have hL : Good τ (AddCommGrpCat.of L) := by
        apply transport τ (zmodAddCyclicAddEquiv (G := L) inferInstance)
        rw [hcL]; exact hp p pp (Nat.minFac_dvd n)
      have hrel := L.card_eq_card_quotient_mul_card_addSubgroup
      rw [hc, hcL] at hrel
      have hq : Nat.card (G ⧸ L) < n := by
        rw [hrel]; exact lt_mul_of_one_lt_right Nat.card_pos pp.one_lt
      exact (short_exact_closure τ _ (quotientRow_exact L)).2.1 hL
        (ih _ hq (G ⧸ L) rfl (fun q pq hd ↦ hp q pq (hrel ▸ dvd_trans hd (dvd_mul_right _ _))))

private lemma at_union (τ : (chains).obj X ⟶ (chains).obj Y) {G : Type} [AddCommGroup G]
    (L : ℕ → AddSubgroup G) (hm : Monotone L) (hc : ∀ g, ∃ i, g ∈ L i)
    (h : ∀ i, Good τ (AddCommGrpCat.of (L i))) : Good τ (AddCommGrpCat.of G) := by
  let D : ℕ ⥤ Ab₀ := {
    obj i := AddCommGrpCat.of (L i)
    map e := AddCommGrpCat.ofHom (AddSubgroup.inclusion (hm (leOfHom e))) }
  let c : Cocone D :=
    { pt := AddCommGrpCat.of G, ι := {app i := AddCommGrpCat.ofHom (L i).subtype} }
  apply at_colimit τ c _ h
  have := reflectsColimit_of_reflectsIsomorphisms D (forget Ab₀)
  apply isColimitOfReflects (forget Ab₀); apply Types.FilteredColimit.isColimitOf'
  · intro x; obtain ⟨i, hi⟩ := hc x; exact ⟨i, ⟨x, hi⟩, rfl⟩
  · intro i x y he; exact ⟨i, 𝟙 _, congrArg _ (Subtype.ext he)⟩

private def stage (n : ℕ) := AddSubgroup.zmultiples ((n.factorial : ℚ)⁻¹)

private lemma fraction_mem {a n : ℕ} (ha : 0 < a) (h : a ∣ n.factorial) :
    (a : ℚ)⁻¹ ∈ stage n := by
  obtain ⟨k, hk⟩ := h; refine ⟨(k : ℤ), ?_⟩
  have han : (a : ℚ) ≠ 0 := by positivity
  have hfn : (n.factorial : ℚ) ≠ 0 := by positivity
  change (k : ℤ) • (n.factorial : ℚ)⁻¹ = (a : ℚ)⁻¹
  rw [zsmul_eq_mul, Int.cast_natCast, mul_inv_eq_iff_eq_mul₀ hfn, hk, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ han, one_mul]

private lemma stage_mono : Monotone stage := fun i _ hij ↦ AddSubgroup.zmultiples_le.mpr
  (fraction_mem (Nat.factorial_pos i) (Nat.factorial_dvd_factorial hij))

private lemma stage_cover (r : ℚ) : ∃ n, r ∈ stage n := by
  refine ⟨r.den, ?_⟩
  have h := (stage r.den).zsmul_mem (fraction_mem r.den_pos (Nat.dvd_factorial r.den_pos le_rfl))
    r.num
  simpa only [zsmul_eq_mul, ← div_eq_mul_inv, Rat.num_div_den] using h

private abbrev quotientMap := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))

private lemma rational_of_integral (τ : (chains).obj X ⟶ (chains).obj Y)
    (h : Good τ (AddCommGrpCat.of ℤ)) : Good τ (AddCommGrpCat.of ℚ) :=
  at_union τ stage stage_mono stage_cover fun n ↦
    transport τ (AddSubgroup.zmultiplesEquivInt (a := (n.factorial : ℚ)⁻¹) (by positivity)).symm h

private lemma circle_of_primes (τ : (chains).obj X ⟶ (chains).obj Y)
    (hp : ∀ p : ℕ, p.Prime → Good τ (AddCommGrpCat.of (ZMod p))) :
    Good τ (AddCommGrpCat.of (AddCircle (1 : ℚ))) := by
  apply at_union τ (fun n ↦ (stage n).map quotientMap)
    (fun _ _ h ↦ AddSubgroup.map_mono (stage_mono h))
  · intro g
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective _ g
    obtain ⟨n, hn⟩ := stage_cover r; exact ⟨n, r, hn, rfl⟩
  · intro n; rw [stage, AddMonoidHom.map_zmultiples]
    have : Finite (AddSubgroup.zmultiples (quotientMap (n.factorial : ℚ)⁻¹)) := by
      rw [finite_zmultiples, ← addOrderOf_pos_iff]
      change 0 < addOrderOf (↑((n.factorial : ℚ)⁻¹) : AddCircle (1 : ℚ))
      rw [← one_div, AddCircle.addOrderOf_period_div (Nat.factorial_pos n)]
      exact Nat.factorial_pos n
    exact finite_of_primes τ _ fun p pp _ ↦ hp p pp

/-- **Field detection for coefficient-natural singular chain maps.**
Fix spaces $X,Y$ and a family of chain maps $C_*(X;M)\to C_*(Y;M)$ natural in the abelian
coefficient group $M$. The integral component is a quasi-isomorphism if and only if the rational
component and every component at a prime field are quasi-isomorphisms.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=275),
author's online edition, §3.A, Corollary 3A.7(b), pp. 266–267, for chain maps induced by continuous
maps. The formulation for arbitrary coefficient-natural comparisons is derived here. -/
public theorem quasiIso_iff_fields (τ : (chains).obj X ⟶ (chains).obj Y) :
    QuasiIso (τ.app (AddCommGrpCat.of ℤ)) ↔ QuasiIso (τ.app (AddCommGrpCat.of ℚ)) ∧
      ∀ p : ℕ, p.Prime → QuasiIso (τ.app (AddCommGrpCat.of (ZMod p))) := by
  constructor
  · intro h; exact ⟨rational_of_integral τ h, fun p hp ↦ mod_of_integral τ h p hp.ne_zero⟩
  · rintro ⟨hq, hp⟩
    have h := (short_exact_closure τ _ (quotientRow_exact (AddSubgroup.zmultiples (1 : ℚ)))).2.2
      hq (circle_of_primes τ hp)
    exact transport τ (AddSubgroup.zmultiplesEquivInt (a := (1 : ℚ)) one_ne_zero) h

private lemma good_iff {U V : TopCat.{0}} (f : U ⟶ V) (M : Ab₀) :
    Good ((chains).map f) M ↔ ∀ n : ℕ, IsIso (((H n).obj M).map f) :=
  ⟨fun _ n ↦ inferInstanceAs (IsIso (homologyMap (((chains).map f).app M) n)),
    fun h ↦ ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).mpr (h n)⟩⟩

/-- **Prime fields test finite abelian coefficients.**
Let $G$ be a finite abelian group. If a continuous map induces isomorphisms in every homology
degree with coefficients in $\mathbb F_p$ for each prime dividing $|G|$, it induces isomorphisms
with coefficients in $G$ in every degree. No rational test is required for this conclusion.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=275),
author's online edition, §3.A, Corollary 3A.7(b), pp. 266–267, for the integral detection theorem.
The finite-coefficient test using only the prime divisors of the order is derived here. -/
public theorem finiteCoefficients (f : X ⟶ Y) (G : Type) [AddCommGroup G] [Finite G]
    (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∀ n : ℕ,
      IsIso (((H n).obj (AddCommGrpCat.of (ZMod p))).map f))
    (n : ℕ) : IsIso (((H n).obj (AddCommGrpCat.of G)).map f) :=
  (good_iff f _).mp (finite_of_primes ((chains).map f) G fun p hp hd ↦
    (good_iff f _).mpr (h p hp hd)) n

/-- **Rational and prime-field homology detect integral homology equivalences.**
A continuous map induces isomorphisms on integral singular homology in all degrees if and only
if it does so with rational coefficients and with coefficients in $\mathbb F_p$ for every prime
$p$. The test imposes no finiteness condition on the spaces or on their homology.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=275),
author's online edition, §3.A, Corollary 3A.7(b), printed pp. 266–267. -/
public theorem map_iff_fields (f : X ⟶ Y) :
    (∀ n : ℕ, IsIso (((H n).obj (AddCommGrpCat.of ℤ)).map f)) ↔
      (∀ n : ℕ, IsIso (((H n).obj (AddCommGrpCat.of ℚ)).map f)) ∧
      ∀ p : ℕ, p.Prime → ∀ n : ℕ, IsIso (((H n).obj (AddCommGrpCat.of (ZMod p))).map f) := by
  simp only [← good_iff]; exact quasiIso_iff_fields ((chains).map f)

local macro "Red" : term => `(reducedSingularHomology.{0} Ab₀)

private lemma point_test {T : TopCat.{0}} (b : TopCat.of PUnit ⟶ T) (M : Ab₀) :
    (∀ n : ℕ, IsZero (Red M n T)) ↔
      ∀ n : ℕ, IsIso (((H n).obj M).map (TopCat.isTerminalPUnit.from T)) :=
  forall_congr' fun n ↦ (reducedSingularHomologySplitting Ab₀ M n b).shortExact.isIso_g_iff.symm

private lemma empty_reduced (T : TopCat.{0}) [IsEmpty T] (M : Ab₀) (n : ℕ) : IsZero (Red M n T) :=
  (IsZero.of_mono (kernel.ι ((singularHomologyAugmentation Ab₀ M n).app T))
    ((homologyFunctor Ab₀ (.down ℕ) n).map_isZero
      (isZero_singularChainFunctor_of_isEmpty Ab₀ M T))).of_iso
    (reducedSingularHomologyObjIso Ab₀ M n T)

/-- **Rational and prime-field coefficients detect reduced acyclicity.**
The reduced integral singular homology groups of a space vanish in every nonnegative degree if
and only if the reduced rational groups and all the reduced prime-field groups vanish in every
nonnegative degree. No basepoint or nonemptiness hypothesis is required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=275),
author's online edition, §3.A, Corollary 3A.7(a), printed pp. 266–267. The reduced groups here
are the kernels of the point augmentations and are indexed by the natural numbers. -/
public theorem reduced_iff_fields (T : TopCat.{0}) :
    (∀ n : ℕ, IsZero (Red (AddCommGrpCat.of ℤ) n T)) ↔
      (∀ n : ℕ, IsZero (Red (AddCommGrpCat.of ℚ) n T)) ∧
      ∀ p : ℕ, p.Prime → ∀ n : ℕ, IsZero (Red (AddCommGrpCat.of (ZMod p)) n T) := by
  cases isEmpty_or_nonempty T with
  | inl _ => exact iff_of_true (empty_reduced T _) ⟨empty_reduced T _, fun _ _ ↦ empty_reduced T _⟩
  | inr ht =>
    let b := TopCat.ofHom (ContinuousMap.const PUnit ht.some)
    simp only [point_test b]; exact map_iff_fields _

local macro "Rel" : term => `(relativeSingularHomologyFunctor.{0} Ab₀)

private lemma relative_test (P : TopPair.{0}) (R : Ab₀) :
    (∀ n : ℕ, IsZero ((Rel R n).obj P)) ↔ Good ((chains).map P.map) R := by
  let S := (singularPairShortComplexFunctor Ab₀ R).obj P
  have hs : S.ShortExact := singularPairShortComplex_shortExact Ab₀ R P
  change (∀ n, IsZero (S.X₃.homology n)) ↔ QuasiIso S.f
  constructor
  · intro h; rw [quasiIso_iff]; intro n; rw [quasiIsoAt_iff_isIso_homologyMap]
    have : Mono (homologyMap S.f n) :=
      (hs.homology_exact₁ (n + 1) n rfl).mono_g ((h (n + 1)).eq_of_src _ _)
    have : Epi (homologyMap S.f n) := (hs.homology_exact₂ n).epi_f ((h n).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  · intro h n; exact (exactAt_iff_isZero_homology _ _).mp (hs.acyclic_X₃ h n)

/-- **Rational and prime-field coefficients detect relative acyclicity.**
For a topological pair $(X,A)$, all relative integral singular homology groups vanish if and only
if they vanish with rational coefficients and with coefficients in every prime field. This is
relative homology of the pair, not separately vanishing homology of $X$ and $A$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=275),
author's online edition, §3.A, Corollary 3A.7(b), pp. 266–267, for homology equivalences.
The relative statement follows by applying that criterion to the inclusion and using the
exact sequence of the pair (§2.1, pp. 115–117, Theorem 2.16). -/
public theorem relative_iff_fields (P : TopPair.{0}) :
    (∀ n : ℕ, IsZero ((Rel (AddCommGrpCat.of ℤ) n).obj P)) ↔
      (∀ n : ℕ, IsZero ((Rel (AddCommGrpCat.of ℚ) n).obj P)) ∧
      ∀ p : ℕ, p.Prime → ∀ n : ℕ, IsZero ((Rel (AddCommGrpCat.of (ZMod p)) n).obj P) := by
  simp only [relative_test]; exact quasiIso_iff_fields _

end AlgebraicTopology.HomologyFieldDetection

end
