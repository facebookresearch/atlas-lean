/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Commuting square-zero factors and their four-dimensional summands

For commuting square-zero operators `B,C`, lift the image of `B*C` linearly to vectors `v`.
Their images under `1,B,C,B*C` form a common invariant summand with four independent
coordinates. An explicit retraction commutes with both maps and its kernel is killed by `B*C`.
In the converse direction two intermediate copies of `range T` suffice to factor a square-zero
map `T` when four times its rank does not exceed the dimension.
-/

open Module LinearMap
namespace CommutingSquareZero
private abbrev Four (R : Type*) := (R × R) × (R × R)
variable (K R : Type*) [Field K] [AddCommGroup R] [Module K R]
private def X : End K (Four R) :=
  let l := fst K (R × R) (R × R)
  let r := snd K (R × R) (R × R)
  ((0 : Four R →ₗ[K] R).prod (fst K R R ∘ₗ l)).prod ((0 : Four R →ₗ[K] R).prod (fst K R R ∘ₗ r))
private def Y : End K (Four R) := (0 : Four R →ₗ[K] R × R).prod (fst K (R × R) (R × R))
end CommutingSquareZero

namespace CommutingSquareZero

/-- A linear section of `B * C` generates four independent coordinates on which
`B` and `C` act as `X` and `Y`; the last coordinate is the range itself. -/
private theorem exists_four_embedding {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B C : End K V) (hB : B ^ 2 = 0) (hC : C ^ 2 = 0) (hBC : Commute B C) :
    let R := range (B * C)
    ∃ s : R →ₗ[K] V, Function.RightInverse s (B * C).rangeRestrict ∧
      ∃ I : Four R →ₗ[K] V,
        (∀ a b c d : R, I ((a, b), (c, d)) = s a + B (s b) + C (s c) + (d : V)) ∧
        Function.Injective I ∧
        (∀ z, B (I z) = I (X K R z)) ∧
        (∀ z, C (I z) = I (Y K R z)) ∧
        (∀ d : R, I ((0, 0), (0, d)) = (d : V)) := by
  let R := range (B * C)
  obtain ⟨s, hs⟩ := (B * C).rangeRestrict.exists_rightInverse_of_surjective
    (B * C).range_rangeRestrict
  have hsec : Function.RightInverse s (B * C).rangeRestrict := LinearMap.congr_fun hs
  have hsval (d : R) : B (C (s d)) = (d : V) := congrArg Subtype.val (hsec d)
  have hBB (v : V) : B (B v) = 0 := by
    simpa only [pow_two, mul_apply_eq_comp, LinearMap.zero_apply] using LinearMap.congr_fun hB v
  have hCC (v : V) : C (C v) = 0 := by
    simpa only [pow_two, mul_apply_eq_comp, LinearMap.zero_apply] using LinearMap.congr_fun hC v
  have hCB (v : V) : C (B v) = B (C v) := LinearMap.congr_fun hBC.eq.symm v
  have hBr (d : R) : B (d : V) = 0 := by rw [← hsval d, hBB]
  have hCr (d : R) : C (d : V) = 0 := by rw [← hsval d, hCB, hCC, map_zero]
  let I : Four R →ₗ[K] V :=
    { toFun := fun z => s z.1.1 + B (s z.1.2) + C (s z.2.1) + (z.2.2 : V)
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
        abel
      map_smul' := by intro t z; simp [smul_add] }
  refine ⟨s, hsec, I, fun _ _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨⟨a, b⟩, c, d⟩ hz
    change s a + B (s b) + C (s c) + (d : V) = 0 at hz
    have ha : a = 0 := by
      apply Subtype.ext
      simpa only [Submodule.coe_zero, map_add, map_zero, hCB, hsval, hCC, hCr, hBr, add_zero] using
        congrArg (fun v : V => B (C v)) hz
    subst a
    have hb : b = 0 := by
      apply Subtype.ext
      simpa only [Submodule.coe_zero, map_add, map_zero, hCB, hsval, hCC, hCr, zero_add,
        add_zero] using congrArg C hz
    subst b
    have hc : c = 0 := by
      apply Subtype.ext
      simpa only [Submodule.coe_zero, map_add, map_zero, hsval, hBr, zero_add, add_zero] using
        congrArg B hz
    subst c
    have hd : d = 0 := Subtype.ext (by simpa only [Submodule.coe_zero, map_zero, zero_add] using hz)
    subst d
    rfl
  · rintro ⟨⟨a, b⟩, c, d⟩
    change B (s a + B (s b) + C (s c) + (d : V)) = s 0 + B (s a) + C (s 0) + (c : V)
    simp only [map_add, map_zero, hBB, hsval, hBr, zero_add, add_zero]
  · rintro ⟨⟨a, b⟩, c, d⟩
    change C (s a + B (s b) + C (s c) + (d : V)) = s 0 + B (s 0) + C (s a) + (b : V)
    simp only [map_add, map_zero, hCB, hsval, hCC, hCr, zero_add, add_zero]
  · intro d
    change s 0 + B (s 0) + C (s 0) + (d : V) = d
    simp

end CommutingSquareZero

namespace CommutingSquareZero

/-- A regular four-coordinate summand admits a retraction intertwining both operators,
with kernel annihilated by their product. -/
private theorem exists_compatible_retraction {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B C : End K V) (hB : B ^ 2 = 0) (hC : C ^ 2 = 0) (hBC : Commute B C)
    (I : Four (range (B * C)) →ₗ[K] V) (hI : Function.Injective I)
    (hB_I : ∀ z, B (I z) = I (X K (range (B * C)) z))
    (hC_I : ∀ z, C (I z) = I (Y K (range (B * C)) z))
    (hlast : ∀ d : range (B * C), I ((0, 0), (0, d)) = (d : V)) :
    ∃ P : V →ₗ[K] Four (range (B * C)), Function.LeftInverse P I ∧
      (∀ v, P (B v) = X K (range (B * C)) (P v)) ∧
      (∀ v, P (C v) = Y K (range (B * C)) (P v)) ∧
      ∀ v ∈ ker P, (B * C) v = 0 := by
  let R := ↥(range (B * C))
  let f : V →ₗ[K] R := snd K R R ∘ₗ snd K (R × R) (R × R) ∘ₗ I.leftInverse
  have hf (z : Four R) : f (I z) = z.2.2 := by
    change (I.leftInverse (I z)).2.2 = z.2.2
    rw [leftInverse_apply_of_inj (ker_eq_bot.mpr hI)]
  let P : V →ₗ[K] Four R :=
    ((f ∘ₗ (B * C)).prod (f ∘ₗ C)).prod ((f ∘ₗ B).prod f)
  have hBB (v : V) : B (B v) = 0 := LinearMap.congr_fun (pow_two B ▸ hB) v
  have hCC (v : V) : C (C v) = 0 := LinearMap.congr_fun (pow_two C ▸ hC) v
  have hCB (v : V) : C (B v) = B (C v) := LinearMap.congr_fun hBC.eq.symm v
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro z
    change ((f (B (C (I z))), f (C (I z))), (f (B (I z)), f (I z))) = z
    simp only [hC_I, hB_I, hf]
    rfl
  · intro v
    change ((f (B (C (B v))), f (C (B v))), (f (B (B v)), f (B v))) =
      ((0, f (B (C v))), (0, f (B v)))
    simp only [hCB, hBB, map_zero]
  · intro v
    change ((f (B (C (C v))), f (C (C v))), (f (B (C v)), f (C v))) =
      ((0, 0), (f (B (C v)), f (C v)))
    simp only [hCC, map_zero]
  · intro v hv
    let d : R := ⟨(B * C) v, v, rfl⟩
    have hz : f (d : V) = 0 := congrArg (fun z : Four R => z.1.1) (mem_ker.mp hv)
    have hd : f (d : V) = d := calc
      f (d : V) = f (I ((0, 0), (0, d))) := congrArg f (hlast d).symm
      _ = d := hf _
    exact congrArg Subtype.val (hd.symm.trans hz)

end CommutingSquareZero

namespace CommutingSquareZero

/-- A square-zero map of rank at most one fourth the dimension is the product of
 two commuting square-zero endomorphisms, over any field. -/
private theorem exists_commuting_square_zero_factors
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : End K V) (hT : T ^ 2 = 0) (hdim : 4 * finrank K (range T) ≤ finrank K V) :
    ∃ B C : End K V, B ^ 2 = 0 ∧ C ^ 2 = 0 ∧ Commute B C ∧ B * C = T := by
  classical
  let R := range T
  let i : R →ₗ[K] V := R.subtype
  let t : V →ₗ[K] R := T.rangeRestrict
  have hti (x : R) : t (i x) = 0 := by
    obtain ⟨y, hy⟩ := x.property
    apply Subtype.ext
    change T (x : V) = 0
    rw [← hy]
    rw [pow_two] at hT
    exact LinearMap.congr_fun hT y
  let p : V →ₗ[K] R := i.leftInverse
  have hpi (x : R) : p (i x) = x := leftInverse_apply_of_inj R.ker_subtype x
  -- Two middle copies fit in the joint kernel of the head map and the image projection.
  let q : V →ₗ[K] R × R := t.prod p
  have hroom : finrank K (R × R) ≤ finrank K (ker q) := by
    have hr := q.finrank_range_add_finrank_ker
    have hle : finrank K (range q) ≤ finrank K (R × R) := (range q).finrank_le
    change 4 * finrank K R ≤ finrank K V at hdim
    rw [finrank_prod] at hle ⊢
    omega
  obtain ⟨a, ha⟩ := finrank_le_iff_exists_linearMap.mp hroom
  let j : (R × R) →ₗ[K] V := (ker q).subtype ∘ₗ a
  have hj : Function.Injective j := Subtype.coe_injective.comp ha
  have hqj (u : R × R) : (t (j u), p (j u)) = (0, 0) := (a u).property
  have htj (u : R × R) : t (j u) = 0 := congrArg Prod.fst (hqj u)
  have hpj (u : R × R) : p (j u) = 0 := congrArg Prod.snd (hqj u)
  -- Read the middle coordinates back, first removing any image component.
  let m : V →ₗ[K] R × R := j.leftInverse ∘ₗ (LinearMap.id - i ∘ₗ p)
  have hmj (u : R × R) : m (j u) = u := by
    change j.leftInverse (j u - i (p (j u))) = u
    rw [hpj, map_zero, sub_zero]
    exact leftInverse_apply_of_inj (ker_eq_bot.mpr hj) u
  have hmi (x : R) : m (i x) = 0 := by
    change j.leftInverse (i x - i (p (i x))) = 0
    rw [hpi, sub_self, map_zero]
  have hj0 : j (0, 0) = 0 := j.map_zero
  -- B fills the first middle copy and reads the second; C does the reverse.
  let B : End K V := (j ∘ₗ t.prod 0) + (i ∘ₗ snd K R R ∘ₗ m)
  let C : End K V := (j ∘ₗ (0 : V →ₗ[K] R).prod t) + (i ∘ₗ fst K R R ∘ₗ m)
  have hB (x : V) : B x = j (t x, 0) + i (m x).2 := rfl
  have hC (x : V) : C x = j (0, t x) + i (m x).1 := rfl
  have hBC (x : V) : B (C x) = T x := by
    change B (C x) = i (t x)
    simp [hB, hC, htj, hti, hmj, hmi, hj0]
  have hCB (x : V) : C (B x) = T x := by
    change C (B x) = i (t x)
    simp [hC, hB, htj, hti, hmj, hmi, hj0]
  refine ⟨B, C, ?_, ?_, ?_, LinearMap.ext hBC⟩
  · rw [pow_two]
    apply LinearMap.ext
    intro x
    change B (B x) = 0
    simp [hB, htj, hti, hmj, hmi, hj0]
  · rw [pow_two]
    apply LinearMap.ext
    intro x
    change C (C x) = 0
    simp [hC, htj, hti, hmj, hmi, hj0]
  · exact LinearMap.ext fun x ↦ (hBC x).trans (hCB x).symm

end CommutingSquareZero

namespace Module.End
open LinearMap CommutingSquareZero
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Regular summands for two commuting square-zero maps.**
Let $B,C$ be commuting square-zero endomorphisms over a field and put $R=\operatorname{im}(BC)$.
There is a common invariant subspace $Z$, killed by $BC$, and a linear isomorphism
$R^4\oplus Z\simeq V$ which includes $Z$ by its given inclusion. On the four $R$ coordinates
$B$ acts by $(a,b,c,d)\mapsto(0,a,0,c)$ and $C$ by $(a,b,c,d)\mapsto(0,0,a,b)$.
These are the actions of $x,y$ on the basis $1,x,y,xy$ of $K[x,y]/(x^2,y^2)$, with
coefficients in $R$. In finite dimension this splits off one four-dimensional regular block
for each dimension of $R$. No classification of the action on $Z$ is asserted.

Source: This simultaneous coordinate decomposition for a fixed pair is proved here. -/
public theorem exists_regular_summand_of_commuting_squareZero (B C : End K V)
    (hB : B ^ 2 = 0) (hC : C ^ 2 = 0) (hBC : Commute B C) :
    let R := range (B * C)
    ∃ (Z : Submodule K V) (e : (((R × R) × (R × R)) × Z) ≃ₗ[K] V),
      (∀ z : Z, e (0, z) = z) ∧ (∀ z ∈ Z, B z ∈ Z ∧ C z ∈ Z ∧ (B * C) z = 0) ∧
      (∀ a b c d : R, B (e (((a, b), (c, d)), 0)) = e (((0, a), (0, c)), 0)) ∧
      (∀ a b c d : R, C (e (((a, b), (c, d)), 0)) = e (((0, 0), (a, b)), 0)) ∧
      ∀ d : R, e (((0, 0), (0, d)), 0) = (d : V) := by
  let R := range (B * C)
  obtain ⟨_, _, I, _, hi, hb, hc, hlast⟩ := exists_four_embedding B C hB hC hBC
  obtain ⟨P, hPI, hPB, hPC, hkill⟩ := exists_compatible_retraction B C hB hC hBC I hi hb hc hlast
  let Z := ker P
  let g := I.coprod Z.subtype
  have hg (v : Four R) (z : Z) : g (v, z) = I v + (z : V) := rfl
  have hgi : Function.Injective g := by
    apply ker_eq_bot.mp (ker_eq_bot'.mpr ?_)
    rintro ⟨v, z⟩ hz
    have hp := congrArg P hz
    rw [hg, map_add, hPI, show P (z : V) = 0 from z.property, add_zero, map_zero] at hp
    subst v
    have hzero : (z : V) = 0 := by simpa [hg] using hz
    exact Prod.ext rfl (Subtype.ext hzero)
  have hgs : Function.Surjective g := by
    intro x
    have hz : x - I (P x) ∈ Z := by
      change P (x - I (P x)) = 0
      rw [map_sub, hPI, sub_self]
    refine ⟨(P x, ⟨_, hz⟩), ?_⟩
    change I (P x) + (x - I (P x)) = x
    abel
  let e := LinearEquiv.ofBijective g ⟨hgi, hgs⟩
  have hleft (v : Four R) : e (v, 0) = I v := (hg v 0).trans (add_zero _)
  refine ⟨Z, e, fun z => (hg 0 z).trans (by simp), ?_, ?_, ?_, ?_⟩
  · intro z hz
    change P z = 0 at hz
    refine ⟨?_, ?_, hkill z hz⟩
    · change P (B z) = 0
      rw [hPB, hz, map_zero]
    · change P (C z) = 0
      rw [hPC, hz, map_zero]
  · intro a b c d; rw [hleft, hleft]; exact hb _
  · intro a b c d; rw [hleft, hleft]; exact hc _
  · intro d; rw [hleft]; exact hlast _

/-- **Products of commuting square-zero endomorphisms.**
An endomorphism $T$ of a finite-dimensional vector space $V$ over a field $K$ can be written
as $BC=CB$, with $B^2=C^2=0$, if and only if $T^2=0$ and $4\operatorname{rank}T\le\dim V$.
The condition allows zero operators and applies in characteristic two.

Source: D. Kokol Bukovšek, T. Košir, N. Novak and P. Oblak, *Products of commuting nilpotent
operators*, Electron. J. Linear Algebra 16 (2007), 237–247,
[DOI](https://doi.org/10.13001/1081-3810.1199),
Proposition 2.2, pp. 239–240
([publisher PDF](https://journals.uwyo.edu/index.php/ela/article/download/455/455#page=3)),
state the matrix criterion in terms of Jordan blocks of sizes one and two. Their number of
size-two blocks is the rank of the square-zero product. The coordinate-free formulation over
any field is proved here. -/
public theorem exists_commuting_squareZero_product_iff [FiniteDimensional K V] (T : End K V) :
    (∃ B C : End K V, B ^ 2 = 0 ∧ C ^ 2 = 0 ∧ Commute B C ∧ B * C = T) ↔
      T ^ 2 = 0 ∧ 4 * finrank K (range T) ≤ finrank K V := by
  constructor
  · rintro ⟨B, C, hB, hC, hBC, rfl⟩
    obtain ⟨_, _, I, _, hi, _, _, _⟩ := exists_four_embedding B C hB hC hBC
    have h := LinearMap.finrank_le_finrank_of_injective hi
    change finrank K ((range (B * C) × range (B * C)) × (range (B * C) × range (B * C))) ≤ _ at h
    simp only [finrank_prod] at h
    exact ⟨by rw [hBC.mul_pow, hB, zero_mul], by omega⟩
  · rintro ⟨hT, hd⟩
    exact exists_commuting_square_zero_factors T hT hd

end Module.End
