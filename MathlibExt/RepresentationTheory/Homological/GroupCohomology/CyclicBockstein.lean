/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.RepresentationTheory.GroupCohomology.CyclicCarry
import Mathlib.CategoryTheory.Abelian.ShortExact
import MathlibExt.AlgebraicGeometry.MotivicBocksteinModels

/-!
# Coefficient Bocksteins in group cohomology

The mod-$m$ map below is the connecting morphism of the square-modulus sequence itself.
It is compared by naturality, not by definition, with the integral connecting map followed
by reduction. The action on all coefficient groups is trivial.

## References

* Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §3.E, printed pp. 303–304, especially Example 3E.1.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex
open MathlibExt.AlgebraicGeometry.MotivicBocksteinModels (modInjectionAdd)

namespace groupCohomology.Bockstein

section General

variable (G : Type) [Group G] (m : ℕ) [NeZero m]

abbrev H (A : Type) [AddCommGroup A] (n : ℕ) := groupCohomology (Rep.trivial ℤ G A) n

private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev M (r : ℕ) := ModuleCat.of ℤ (ZMod r)
private abbrev castMap (r : ℕ) : Z ⟶ M r := ModuleCat.ofHom (Int.castAddHom _).toIntLinearMap
private abbrev mulMap (r : ℕ) : Z ⟶ Z := r • 𝟙 Z
private abbrev injMap (r : ℕ) : M r ⟶ M (r * r) :=
  ModuleCat.ofHom (modInjectionAdd r).toIntLinearMap
private abbrev reduceMap (r : ℕ) : M (r * r) ⟶ M r :=
  ModuleCat.ofHom (ZMod.castHom (dvd_mul_right r r) (ZMod r)).toAddMonoidHom.toIntLinearMap

omit [NeZero m] in
private lemma inj_cast (z : ℤ) : injMap m (z : ZMod m) = ((m : ℤ) * z : ℤ) := by
  change modInjectionAdd m _ = _
  rw [modInjectionAdd, ZMod.lift_coe]
  change (m : ℤ) • (z : ZMod (m * m)) = _
  rw [zsmul_eq_mul, Int.cast_mul]

omit [NeZero m] in
private lemma red_cast (z : ℤ) : reduceMap m (z : ZMod (m * m)) = (z : ZMod m) :=
  map_intCast (ZMod.castHom (dvd_mul_right m m) (ZMod m)) z

private abbrev intRow := ShortComplex.mk (mulMap m) (castMap m) (by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
  change ((m • z : ℤ) : ZMod m) = 0; simp)

private abbrev squareRow := ShortComplex.mk (injMap m) (reduceMap m) (by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
  change reduceMap m (injMap m (a : ZMod m)) = 0
  rw [inj_cast, red_cast, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul])

private lemma intExact : (intRow m).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro a
    change ((a : ℤ) : ZMod m) = 0 ↔ ∃ z : ℤ, m • z = a
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; simp only [nsmul_eq_mul]
    exact exists_congr fun _ => eq_comm
  · change Function.Injective (fun z : ℤ => m • z)
    simpa only [nsmul_eq_mul] using mul_right_injective₀ (Int.natCast_ne_zero.mpr (NeZero.ne m))
  · exact ZMod.intCast_surjective

private lemma squareExact : (squareRow m).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro a; obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    change reduceMap m (k : ZMod (m * m)) = 0 ↔ ∃ z, injMap m z = _
    rw [red_cast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨b, rfl⟩; exact ⟨(b : ZMod m), inj_cast m b⟩
    · rintro ⟨z, h⟩; obtain ⟨b, rfl⟩ := ZMod.intCast_surjective z
      have e := congrArg (reduceMap m) ((inj_cast m b).symm.trans h)
      rw [red_cast, red_cast, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul] at e
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd k m).mp e.symm
  · change Function.Injective (modInjectionAdd m)
    unfold modInjectionAdd; rw [ZMod.lift_injective]; intro k hk
    change (m : ℤ) • (k : ZMod (m * m)) = 0 at hk
    rw [zsmul_eq_mul, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul,
      Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (NeZero.ne m))] at hk
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd k m).mpr hk
  · exact ZMod.castHom_surjective (dvd_mul_right m m)

private abbrev T := Rep.trivialFunctor ℤ G
private local instance trivialAdditive : (T G).Additive where
  map_add := by intros; rfl

private abbrev integralSequence := (intRow m).map (T G)
private abbrev coefficientSequence := (squareRow m).map (T G)

private lemma intShort : (integralSequence G m).ShortExact :=
  ShortExact.reflects_shortExact_of_faithful (forget₂ (Rep ℤ G) (ModuleCat ℤ)) (S := _) (intExact m)

private lemma modShort : (coefficientSequence G m).ShortExact :=
  ShortExact.reflects_shortExact_of_faithful (forget₂ (Rep ℤ G) (ModuleCat ℤ))
    (S := _) (squareExact m)

private def compare : intRow m ⟶ squareRow m where
  τ₁ := castMap m
  τ₂ := castMap (m * m)
  τ₃ := 𝟙 _
  comm₁₂ := ModuleCat.hom_ext (LinearMap.ext fun z => (inj_cast m z).trans (by rfl))
  comm₂₃ := ModuleCat.hom_ext (LinearMap.ext (red_cast m))

/-- **The square-modulus connecting map in group cohomology.** For $m>0$ and a group $G$,
the coefficient sequence $0\to\mathbb Z/m\to\mathbb Z/m^2\to\mathbb Z/m\to0$ with trivial
action defines a homomorphism from $H^n(G;\mathbb Z/m)$ to $H^{n+1}(G;\mathbb Z/m)$.
The first coefficient map sends $[x]$ to $[mx]$ and the second is reduction modulo $m$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, printed p. 303, for the coefficient Bockstein and its use in
Example 3E.1. The construction on group cochains is used here. -/
def beta (n : ℕ) : H G (ZMod m) n ⟶ H G (ZMod m) (n + 1) :=
  groupCohomology.δ (modShort G m) n (n + 1) rfl

/-- **Integral coefficient boundary for group cohomology.** For trivial group action, the
short exact sequence with multiplication by $m>0$ on the integers and reduction modulo $m$
sends a degree-$n$ class modulo $m$ to an integral class one degree higher.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, printed p. 303, for the integral Bockstein preceding
Example 3E.1. Its group-cohomological form is used here. -/
def integral (n : ℕ) : H G (ZMod m) n ⟶ H G ℤ (n + 1) :=
  groupCohomology.δ (intShort G m) n (n + 1) rfl

def reduction (n : ℕ) : H G ℤ n ⟶ H G (ZMod m) n :=
  (groupCohomology.functor ℤ G n).map ((T G).map (castMap m))

/-- **Comparison of the two Bocksteins.** With trivial coefficients, the square-modulus
Bockstein in group cohomology equals the connecting map for multiplication by $m$ on the
integers followed by reduction of the resulting integral class modulo $m$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, printed p. 303, for the comparison preceding Example 3E.1.
The comparison here uses the coefficient sequences on group cochains. -/
theorem integral_reduce (n : ℕ) : integral G m n ≫ reduction G m (n + 1) = beta G m n := by
  have h := groupCohomology.δ_naturality (intShort G m) (modShort G m)
    ((T G).mapShortComplex.map (compare m)) n (n + 1) rfl
  have e : ((T G).mapShortComplex.map (compare m)).τ₃ = 𝟙 _ := (T G).map_id _
  rw [e] at h
  erw [groupCohomology.map_id (B := Rep.trivial ℤ G (ZMod m)) n, Category.id_comp] at h
  exact h

omit [NeZero m] in
private lemma coeffMul (n : ℕ) : (groupCohomology.functor ℤ G n).map ((T G).map (mulMap m)) =
    m • 𝟙 (H G ℤ n) := by
  rw [mulMap, (T G).map_nsmul, (T G).map_id]
  let F := cochainsFunctor ℤ G ⋙ homologyFunctor (ModuleCat ℤ) (.up ℕ) n
  exact (F.map_nsmul (f := 𝟙 ((T G).obj Z)) (n := m)).trans
    (congrArg (m • ·) (F.map_id _))

end General

section Cyclic

open Rep.FiniteCyclicGroup

variable (G : Type) [CommGroup G] [Fintype G] [IsCyclic G] (m : ℕ) [NeZero m]

omit [IsCyclic G] in
private lemma trivialNorm (A : Type) [AddCommGroup A] (x : A) :
    (Rep.trivial ℤ G A).norm.asHom.hom x = Fintype.card G • x := by
  rw [Rep.norm_apply, Representation.norm, LinearMap.sum_apply]
  change (∑ _ : G, x) = _
  simp

omit [Fintype G] [IsCyclic G] in
private lemma trivialSub (A : Type) [AddCommGroup A] (g : G) :
    Rep.applyAsHom (Rep.trivial ℤ G A) g - 𝟙 _ = 0 := by
  rw [sub_eq_zero]; rfl

omit [Fintype G] in
private lemma cyclicOddZero [Finite G] {j : ℕ} (hj : Odd j) : IsZero (H G ℤ j) := by
  let _ := Fintype.ofFinite G
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let A := Rep.trivial ℤ G ℤ
  let S := subCompNormHom A g
  apply IsZero.of_iso _ (groupCohomologyIsoOdd A g hg j hj)
  apply S.exact_iff_isZero_homology.mp
  apply (ShortComplex.moduleCat_exact_iff S).mpr
  intro x hx
  change (Rep.trivial ℤ G ℤ).norm.asHom.hom x = 0 at hx
  rw [trivialNorm] at hx
  have h : (x : ℤ) = 0 := (mul_eq_zero.mp (show (Fintype.card G : ℤ) * x = 0 from hx)).resolve_left
    (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  exact ⟨0, (map_zero S.f.hom).trans h.symm⟩

private def integralEvenIso (hm : Fintype.card G = m) {j : ℕ} [NeZero j] (hj : Even j) :
    H G ℤ j ≅ M m := by
  let g := Classical.choose (IsCyclic.exists_generator (α := G))
  have hg := Classical.choose_spec (IsCyclic.exists_generator (α := G))
  let A := Rep.trivial ℤ G ℤ
  let S := normHomCompSub A g
  have hf : S.f = mulMap m := ModuleCat.hom_ext (LinearMap.ext fun x => by
    change (Rep.trivial ℤ G ℤ).norm.asHom.hom x = m • x; rw [trivialNorm, hm])
  have hzero : S.g = 0 := by dsimp only [S, normHomCompSub]; rw [trivialSub]; rfl
  let q := castMap m
  have he : Function.Exact S.f.hom q.hom := hf ▸
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (intExact m).exact
  let d := ShortComplex.LeftHomologyData.ofIsColimitCokernelCofork S hzero _
    (ModuleCat.isColimitCokernelCofork S.f q he ZMod.intCast_surjective)
  exact groupCohomologyIsoEven A g hg j hj ≪≫ d.homologyIso

/-- **Cohomology of a finite cyclic group with coefficients of the same order.** If $G$
is cyclic of order $m>0$ and acts trivially on $\mathbb Z/m$, then $H^j(G;\mathbb Z/m)$
is isomorphic to $\mathbb Z/m$ for every $j\geq 0$. Primality of $m$ is not required.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.1, printed pp. 303–304, for the calculation on
$K(\mathbb Z/m,1)$. The formulation here is in group cohomology. -/
def modIso (hm : Fintype.card G = m) (j : ℕ) : H G (ZMod m) j ≅ ModuleCat.of ℤ (ZMod m) := by
  let A := Rep.trivial ℤ G (ZMod m)
  let g := Classical.choose (IsCyclic.exists_generator (α := G))
  have hg := Classical.choose_spec (IsCyclic.exists_generator (α := G))
  have hn : ModuleCat.ofHom A.norm.asHom.hom.toLinearMap = 0 := ModuleCat.hom_ext
    (LinearMap.ext fun x => by
      change (Rep.trivial ℤ G (ZMod m)).norm.asHom.hom x = 0
      rw [trivialNorm, hm]; exact (show m • (x : ZMod m) = 0 by simp [nsmul_eq_mul]))
  have hd : ModuleCat.ofHom (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap = 0 := by
    rw [trivialSub]; rfl
  cases j with
  | zero => exact H0IsoOfIsTrivial A
  | succ i =>
    by_cases h : Even (i + 1)
    · exact groupCohomologyIsoEven A g hg _ h ≪≫
        (ShortComplex.LeftHomologyData.ofZeros (normHomCompSub A g) hn hd).homologyIso
    · exact groupCohomologyIsoOdd A g hg _ (Nat.not_even_iff_odd.mp h) ≪≫
        (ShortComplex.LeftHomologyData.ofZeros (subCompNormHom A g) hd hn).homologyIso

private lemma multiple_zero (hm : Fintype.card G = m) {j : ℕ} [NeZero j] (hj : Even j) :
    (groupCohomology.functor ℤ G j).map ((T G).map (mulMap m)) = 0 := by
  rw [coeffMul]; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  change m • x = 0
  let e := (integralEvenIso G m hm hj).toLinearEquiv
  apply e.injective
  rw [map_nsmul, map_zero]; change m • (e x : ZMod m) = 0; simp [nsmul_eq_mul]

private lemma integral_iso_odd (hm : Fintype.card G = m) {n : ℕ} (hn : Odd n) :
    IsIso (integral G m n) := by
  have he : Even (n + 1) := Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hn)
  let S := groupCohomology.mapShortComplex₁ (intShort G m) (i := n) rfl
  have hz : S.g = 0 := multiple_zero G m hm he
  have : Epi (integral G m n) := (S.exact_iff_epi hz).mp
    (groupCohomology.mapShortComplex₁_exact (intShort G m) rfl)
  have : Mono (integral G m n) := groupCohomology.mono_δ_of_isZero (intShort G m) n
    (cyclicOddZero G hn)
  exact isIso_of_mono_of_epi _

omit [Fintype G] in
private lemma integral_zero_even [Finite G] {n : ℕ} (hn : Even n) : integral G m n = 0 :=
  (cyclicOddZero G (Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hn))).eq_of_tgt _ _

omit [Fintype G] in
private lemma reduction_epi_even [Finite G] {n : ℕ} (hn : Even n) : Epi (reduction G m n) := by
  let S := groupCohomology.mapShortComplex₃ (intShort G m) (i := n) rfl
  have hz : S.g = 0 := integral_zero_even G m hn
  exact (S.exact_iff_epi hz).mp (groupCohomology.mapShortComplex₃_exact (intShort G m) rfl)

private lemma reduction_iso_even (hm : Fintype.card G = m) {n : ℕ} [NeZero n] (hn : Even n) :
    IsIso (reduction G m n) := by
  let S := groupCohomology.mapShortComplex₂ (integralSequence G m) n
  have hz : S.f = 0 := multiple_zero G m hm hn
  have : Mono (reduction G m n) := (S.exact_iff_mono hz).mp
    (groupCohomology.mapShortComplex₂_exact (intShort G m) n)
  have := reduction_epi_even G m hn
  exact isIso_of_mono_of_epi _

/-- **Parity of the finite cyclic Bockstein.** For a cyclic group $G$ of positive order $m$
and trivial $\mathbb Z/m$ coefficients, the Bockstein from degree $n$ to degree $n+1$ is
an isomorphism for odd $n$ and is zero for even $n$, including degree zero. This is the
connecting map of the coefficient sequence with middle group $\mathbb Z/m^2$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.1, printed pp. 303–304, for the calculation on
$K(\mathbb Z/m,1)$. The statement here is for the group-cohomological operation. -/
theorem parity (hm : Fintype.card G = m) (n : ℕ) :
    (Odd n → IsIso (beta G m n)) ∧ (Even n → beta G m n = 0) := by
  rw [← integral_reduce]
  constructor
  · intro hn
    have := integral_iso_odd G m hm hn
    have := reduction_iso_even G m hm (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hn))
    infer_instance
  · intro hn; rw [integral_zero_even G m hn, zero_comp]

/-- **Lifting cyclic cohomology classes through the square modulus.** For a cyclic group
of order $m>0$, with trivial action, every even-degree class modulo $m$ lifts to a class
modulo $m^2$. In odd degree only the zero class lifts. The map used for lifting is induced
by coefficient reduction, not by a set-theoretic choice of representatives.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.1, printed pp. 303–304, for the parity of the
Bockstein. The lifting criterion in these degrees is derived here by exactness. -/
theorem lifts_iff (hm : Fintype.card G = m) (n : ℕ) (x : H G (ZMod m) n) :
    (∃ y : H G (ZMod (m * m)) n, (groupCohomology.functor ℤ G n).map
      ((Rep.trivialFunctor ℤ G).map (ModuleCat.ofHom
        (ZMod.castHom (dvd_mul_right m m) (ZMod m)).toAddMonoidHom.toIntLinearMap)) y = x) ↔
      Even n ∨ x = 0 := by
  let S := groupCohomology.mapShortComplex₃ (modShort G m) (i := n) rfl
  have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp
    (groupCohomology.mapShortComplex₃_exact (modShort G m) rfl) x
  change beta G m n x = 0 ↔ _ at he
  refine he.symm.trans ?_
  by_cases h : Even n
  · simp [(parity G m hm n).2 h, h]
  · have := (parity G m hm n).1 (Nat.not_even_iff_odd.mp h)
    rw [or_iff_right h]
    exact map_eq_zero_iff (beta G m n).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)

end Cyclic

section Carry

variable (m : ℕ) [NeZero m]

private abbrev C := Multiplicative (ZMod m)
private abbrev A := Rep.trivial ℤ (C m) (ZMod m)
private abbrev gen : C m := Multiplicative.ofAdd (1 : ZMod m)

private lemma powers (x : C m) : x ∈ Subgroup.zpowers (gen m) := by
  refine ⟨(x.toAdd.val : ℤ), ?_⟩
  change Multiplicative.ofAdd (1 : ZMod m) ^ (x.toAdd.val : ℤ) = x
  rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]

omit [NeZero m] in
private lemma order_gen : orderOf (gen m) = m :=
  (orderOf_ofAdd_eq_addOrderOf _).trans (ZMod.addOrderOf_one _)

private lemma log_val (x : C m) : cyclicLog (gen m) (powers m) (isOfFinOrder_of_finite _) x =
    x.toAdd.val := by
  apply cyclicLog_eq_of_pow_eq_of_lt
  · rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  · rw [order_gen]; exact x.toAdd.val_lt

private abbrev carryFn (a : ZMod m) : C m × C m → ZMod m :=
  carryFun (gen m) (powers m) (isOfFinOrder_of_finite _) (A := A m) a

private lemma carry_val (a : ZMod m) (x y : C m) : carryFn m a (x, y) =
    if m ≤ x.toAdd.val + y.toAdd.val then a else 0 := by
  simp only [carryFn, carryFun, order_gen, log_val]

private def liftOne (x : C m) : ZMod (m * m) := (x.toAdd.val : ℕ)

private lemma carry_d : (coefficientSequence (C m) m).f.hom ∘ carryFn m 1 =
    d₁₂ (coefficientSequence (C m) m).X₂ (liftOne m) := by
  funext ⟨x, y⟩
  change injMap m (carryFn m 1 (x, y)) = (y.toAdd.val : ZMod (m * m)) -
    ((x.toAdd + y.toAdd).val : ZMod (m * m)) + (x.toAdd.val : ZMod (m * m))
  rw [carry_val]; split_ifs with h
  · have eqn := congrArg (fun a : ℕ => (a : ZMod (m * m))) (ZMod.val_add_val_of_le h)
    rw [Nat.cast_add, Nat.cast_add] at eqn
    have he : injMap m 1 = (m : ZMod (m * m)) := by simpa using inj_cast m 1
    rw [he]; linear_combination eqn.symm
  · rw [ZMod.val_add_of_lt (not_le.mp h), Nat.cast_add, map_zero]; abel

/-- **Carry representative for the Bockstein of the residue character.** For $m>0$ take
the cyclic group of residues acting trivially on $\mathbb Z/m$. The two-cochain that takes
value one when the least representatives of its two arguments sum to at least $m$, and zero
otherwise, is a group cocycle. It comes from lifting the identity character through the
square-modulus coefficient sequence.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.1, printed pp. 303–304, for the odd-degree
isomorphism. The explicit group-cochain carry formula is derived here. -/
def carryCocycle : cocycles₂ (Rep.trivial ℤ (Multiplicative (ZMod m)) (ZMod m)) :=
  ⟨carryFn m 1, mem_cocycles₂_of_comp_eq_d₁₂ (modShort (C m) m) (carry_d m)⟩

lemma carryCocycle_apply (x y : Multiplicative (ZMod m)) :
    carryCocycle m (x, y) = if m ≤ x.toAdd.val + y.toAdd.val then 1 else 0 := carry_val m 1 x y

def residue : cocycles₁ (Rep.trivial ℤ (Multiplicative (ZMod m)) (ZMod m)) :=
  ⟨Multiplicative.toAdd, (mem_cocycles₁_iff _).mpr fun g h => by
    change g.toAdd + h.toAdd = h.toAdd + g.toAdd; exact add_comm ..⟩

/-- **The residue character maps to the positive carry class.** In degrees one to two of
the cyclic group of order $m$, the square-modulus coefficient connecting map sends the
identity residue character to the class of the carry cocycle, with a positive sign.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.1, printed pp. 303–304, for the isomorphism. The
identification of these particular group cocycles with the indicated sign is derived here. -/
theorem beta_residue : beta (Multiplicative (ZMod m)) m 1 (H1π _ (residue m)) =
    H2π _ (carryCocycle m) := by
  apply groupCohomology.δ₁_apply (modShort (C m) m) (residue m) (liftOne m) _
    (carryFn m 1) (carry_d m)
  funext g; change reduceMap m (g.toAdd.val : ZMod (m * m)) = g.toAdd
  rw [← Int.cast_natCast, red_cast, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- **Order of the cyclic carry class.** For a positive modulus $m$, the integral additive
order of the carry class in $H^2(\mathbb Z/m;\mathbb Z/m)$ is exactly $m$. In particular,
for composite $m$ this class has full order, not just order a prime divisor of $m$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.1, printed pp. 303–304, for the cyclic groups and
the isomorphism. The order assertion for this explicit carry representative is derived here. -/
theorem carry_order : addOrderOf (H2π _ (carryCocycle m)) = m := by
  have hcard : Fintype.card (C m) = m :=
    (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card m)
  have hIso := (parity (C m) m hcard 1).1 (by decide)
  let a := H1π (A m) (residue m)
  let b := (beta (C m) m 1).hom
  have hba : b a = H2π _ (carryCocycle m) := beta_residue m
  rw [← hba]
  have hb : Function.Injective b := (ModuleCat.mono_iff_injective _).mp inferInstance
  refine (addOrderOf_injective b.toAddMonoidHom hb a).trans ?_
  let e := (H1IsoOfIsTrivial (A m)).toLinearEquiv
  rw [← e.toAddEquiv.addOrderOf_eq a]
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    ext x; change m • (e a x : ZMod m) = 0; simp [nsmul_eq_mul]
  · have h := congrArg (fun f : Additive (C m) →+ A m => f (Additive.ofMul (gen m)))
      (addOrderOf_nsmul_eq_zero (e a))
    change addOrderOf (e a) • (e a (Additive.ofMul (gen m)) : ZMod m) = 0 at h
    have he : e a (Additive.ofMul (gen m)) = (1 : ZMod m) :=
      H1IsoOfIsTrivial_H1π_apply_apply _ _
    rw [he, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h; exact h

end Carry

end groupCohomology.Bockstein
