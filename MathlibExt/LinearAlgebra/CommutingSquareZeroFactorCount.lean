/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod

/-!
# Products of a prescribed number of commuting square-zero endomorphisms

Each commuting factor halves the possible dimension of the product image. Conversely, the
coordinate shifts on the subsets of `Fin k` commute and their full product moves just the empty
coordinate to the full-set coordinate. Taking that coordinate space to be the image of `T`,
adding a zero complement, and transporting along square-zero normal form constructs exactly
`k` factors on the original space.
-/

open LinearMap Module
namespace SquareZeroFactorCount
private abbrev Factors {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : End K V) (k : ℕ) :=
  ∃ L : List (End K V), L.length = k ∧ L.Pairwise Commute ∧ (∀ B ∈ L, B ^ 2 = 0) ∧ L.prod = T
private abbrev Cube (k : ℕ) (R : Type*) := Finset (Fin k) → R
private noncomputable def corner (K R : Type*) [Field K] [AddCommGroup R] [Module K R] (k : ℕ) :
    End K (Cube k R) :=
  LinearMap.single K (fun _ : Finset (Fin k) => R) Finset.univ ∘ₗ proj (∅ : Finset (Fin k))
end SquareZeroFactorCount

namespace LinearMap

universe u v w

variable {K : Type u} [DivisionRing K] {V : Type v} [AddCommGroup V] [Module K V]

/-- In adapted product coordinates a square-zero endomorphism sends `((a, b), z)`
to `((0, a), 0)`. No finiteness hypothesis is needed for these coordinates. -/
private theorem exists_prod_equiv_of_sq_eq_zero (T : Module.End K V) (hT : T ^ 2 = 0) :
    ∃ (Z : Submodule K (ker T)) (e : ((range T × range T) × Z) ≃ₗ[K] V),
      ∀ x, T (e x) = e ((0, x.1.1), 0) := by
  have h : range T ≤ ker T := range_le_ker_iff.mpr (by
    simpa only [pow_two, Module.End.mul_eq_comp] using hT)
  let i := Submodule.inclusion h
  let b := LinearEquiv.ofInjective i (Submodule.inclusion_injective h)
  obtain ⟨Z, hZ⟩ := (range i).exists_isCompl
  let d := (b.prodCongr (LinearEquiv.refl K Z)).trans ((range i).prodEquivOfIsCompl Z hZ)
  obtain ⟨P, hP⟩ := (ker T).exists_isCompl
  let q := T.kerComplementEquivRange hP.symm
  refine ⟨Z, (LinearEquiv.prodAssoc K (range T) (range T) Z).trans
    ((q.symm.prodCongr d).trans (P.prodEquivOfIsCompl (ker T) hP.symm)), ?_⟩
  rintro ⟨⟨a, c⟩, z⟩
  change T ((q.symm a : V) + (d (c, z) : V)) = (q.symm 0 : V) + (d (a, 0) : V)
  have hq : T (q.symm a : V) = (a : V) := congrArg Subtype.val (q.apply_symm_apply a)
  have hd : d (a, 0) = i a := by change i a + 0 = i a; exact add_zero _
  rw [map_add, hq, mem_ker.mp (d (c, z)).property, map_zero, hd]
  simp [i]

/-- Square-zero endomorphisms of finite-dimensional vector spaces of the same dimension
are intertwined by a linear equivalence if their ranges have the same dimension. -/
private theorem exists_linearEquiv_intertwining_of_sq_eq_zero
    {W : Type w} [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    (T : Module.End K V) (U : Module.End K W) (hT : T ^ 2 = 0) (hU : U ^ 2 = 0)
    (hdim : Module.finrank K V = Module.finrank K W)
    (hrank : Module.finrank K (range T) = Module.finrank K (range U)) :
    ∃ e : V ≃ₗ[K] W, ∀ v, e (T v) = U (e v) := by
  obtain ⟨Z, t, ht⟩ := T.exists_prod_equiv_of_sq_eq_zero hT
  obtain ⟨Y, u, hu⟩ := U.exists_prod_equiv_of_sq_eq_zero hU
  have h := t.finrank_eq.trans (hdim.trans u.finrank_eq.symm)
  simp only [Module.finrank_prod, hrank] at h
  let r := LinearEquiv.ofFinrankEq (range T) (range U) hrank
  let s := LinearEquiv.ofFinrankEq Z Y (Nat.add_left_cancel h)
  let m := (r.prodCongr r).prodCongr s
  refine ⟨t.symm.trans (m.trans u), ?_⟩
  intro v
  obtain ⟨x, rfl⟩ := t.surjective v
  change u (m (t.symm (T (t x)))) = U (u (m (t.symm (t x))))
  rw [ht, t.symm_apply_apply, t.symm_apply_apply, hu]
  simp [m]

end LinearMap

namespace SquareZeroFactorCount

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {T : End K V} {S : End K W} {k : ℕ}

/-- Conjugating each factor transports the factorization along an intertwiner. -/
private lemma factors_conj (e : V ≃ₗ[K] W) (he : ∀ v, e (T v) = S (e v))
    (hT : Factors T k) : Factors S k := by
  obtain ⟨L, hlen, hcomm, hsq, hprod⟩ := hT
  let c := e.conjAlgEquiv K
  refine ⟨L.map c, by simpa using hlen, ?_, ?_, ?_⟩
  · exact List.pairwise_map.mpr (hcomm.imp fun h => h.map c)
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    rw [← map_pow, hsq A hA, map_zero]
  · rw [← map_list_prod, hprod]
    ext w
    change e (T (e.symm w)) = S w
    simpa using he (e.symm w)

/-- Zero padding preserves the product of a nonempty list (but not the empty product). -/
private lemma prod_map_prod_zero_cons (A : End K V) (L : List (End K V)) :
    ((A :: L).map fun B => B.prodMap (0 : End K W)).prod =
      (A :: L).prod.prodMap (0 : End K W) := by
  induction L generalizing A with
  | nil => simp
  | cons B L ih =>
    change A.prodMap 0 * ((B :: L).map _).prod = (A * (B :: L).prod).prodMap 0
    rw [ih B, LinearMap.prodMap_mul, zero_mul]

/-- Extend each factor by zero on `W`. Positivity excludes the empty product. -/
private lemma factors_prod_zero (hT : Factors T k) (hk : 0 < k) :
    Factors (T.prodMap (0 : End K W)) k := by
  obtain ⟨L, hlen, hcomm, hsq, hprod⟩ := hT
  refine ⟨L.map (fun B => B.prodMap (0 : End K W)), by simpa using hlen, ?_, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    apply hcomm.imp
    intro A B h
    change A.prodMap 0 * B.prodMap 0 = B.prodMap 0 * A.prodMap 0
    rw [LinearMap.prodMap_mul, LinearMap.prodMap_mul, h.eq]
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    rw [pow_two, LinearMap.prodMap_mul, ← pow_two, hsq A hA, zero_mul]
    rfl
  · cases L with
    | nil => simp_all
    | cons A L => rw [prod_map_prod_zero_cons, hprod]

/-- A nonempty product of pairwise commuting square-zero endomorphisms squares to zero. -/
private lemma factors_sq_zero (hp : 0 < k) (hT : Factors T k) : T ^ 2 = 0 := by
  obtain ⟨L, hlen, hcomm, hsq, rfl⟩ := hT
  cases L with
  | nil => simp_all
  | cons A L =>
    have hc := Commute.list_prod_right L A (List.pairwise_cons.mp hcomm).1
    rw [List.prod_cons, hc.mul_pow, hsq A (by simp), zero_mul]

end SquareZeroFactorCount

namespace SquareZeroFactorCount

variable (K R : Type*) [Field K] [AddCommGroup R] [Module K R] {k : ℕ}

private def cubeShift (i : Fin k) : End K (Cube k R) where
  toFun f t := if i ∈ t then f (t.erase i) else 0
  map_add' f g := by funext t; by_cases h : i ∈ t <;> simp [h]
  map_smul' a f := by funext t; by_cases h : i ∈ t <;> simp [h]

private theorem cubeShift_apply (i : Fin k) (f : Cube k R) (t : Finset (Fin k)) :
    cubeShift K R i f t = if i ∈ t then f (t.erase i) else 0 := rfl

private theorem cubeShift_sq (i : Fin k) : cubeShift K R i ^ 2 = 0 := by
  apply LinearMap.ext
  intro f
  funext t
  by_cases h : i ∈ t <;> simp [pow_two, cubeShift_apply, h]

private theorem cubeShift_commute (i j : Fin k) : Commute (cubeShift K R i) (cubeShift K R j) := by
  change cubeShift K R i * cubeShift K R j = cubeShift K R j * cubeShift K R i
  apply LinearMap.ext
  intro f
  funext t
  rcases eq_or_ne i j with rfl | hij
  · rfl
  by_cases hi : i ∈ t <;> by_cases hj : j ∈ t <;>
    simp [cubeShift_apply, Finset.mem_erase, hi, hj, hij, Ne.symm hij,
      Finset.erase_right_comm]

private theorem prod_cubeShift_apply (l : List (Fin k)) (h : l.Nodup) (f : Cube k R)
    (t : Finset (Fin k)) :
    (l.map (cubeShift K R)).prod f t = if l.toFinset ⊆ t then f (t \ l.toFinset) else 0 := by
  induction l generalizing t with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp h
    by_cases hit : i ∈ t <;>
      simp [List.prod_cons, cubeShift_apply, ih hl, Finset.subset_erase,
        Finset.insert_subset_iff, hi, hit, Finset.erase_sdiff_comm, Finset.sdiff_insert]

/-- The full cube corner is the product of its commuting square-zero coordinate shifts. -/
private theorem factors_corner (k : ℕ) : Factors (corner K R k) k := by
  let l := List.finRange k
  refine ⟨l.map (cubeShift K R), by simp [l], ?_, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    exact List.pairwise_of_forall fun i j => cubeShift_commute K R i j
  · intro B hB
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hB
    exact cubeShift_sq K R i
  · apply LinearMap.ext
    intro f
    funext t
    rw [prod_cubeShift_apply K R l (List.nodup_finRange k)]
    have hl : l.toFinset = Finset.univ := by ext; simp [l]
    rw [hl]
    by_cases ht : t = Finset.univ
    · subst t; simp [corner]
    · simp [corner, ht]

end SquareZeroFactorCount

namespace SquareZeroFactorCount

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- On an invariant subspace, the image of a square-zero endomorphism has at most
half the dimension of the subspace. -/
private theorem two_mul_finrank_map_le (B : End K V) (P : Submodule K V)
    (hB : B ^ 2 = 0) (hP : P.map B ≤ P) :
    2 * finrank K (P.map B) ≤ finrank K P := by
  let f : End K P := B.restrict (fun _ hx => hP (Submodule.mem_map_of_mem hx))
  have hker : f.range ≤ f.ker := by
    rintro _ ⟨x, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact LinearMap.congr_fun (show B * B = 0 by simpa [pow_two] using hB) (x : V)
  have himg : f.range.map P.subtype = P.map B := by
    rw [LinearMap.range_restrict, Submodule.map_comap_subtype, inf_eq_right.mpr hP]
  rw [← himg, Submodule.finrank_map_subtype_eq, two_mul, ← f.finrank_range_add_finrank_ker]
  exact Nat.add_le_add_left (Submodule.finrank_mono hker) _

/-- Exponential image bound on any subspace preserved by all the factors. -/
private theorem pow_length_mul_finrank_map_prod_le (L : List (End K V))
    (hc : L.Pairwise Commute) (hs : ∀ B ∈ L, B ^ 2 = 0) (P : Submodule K V)
    (hP : ∀ B ∈ L, P.map B ≤ P) :
    2 ^ L.length * finrank K (P.map L.prod) ≤ finrank K P := by
  induction L generalizing P with
  | nil =>
    rw [List.length_nil, pow_zero, one_mul, List.prod_nil, Module.End.one_eq_id, Submodule.map_id]
  | cons B L ih =>
    obtain ⟨hBL, hL⟩ := List.pairwise_cons.mp hc
    have hinv : ∀ A ∈ L, (P.map B).map A ≤ P.map B := by
      intro A hA
      rw [← Submodule.map_comp, show A.comp B = B.comp A from (hBL A hA).eq.symm,
        Submodule.map_comp]
      exact Submodule.map_mono (hP A (List.mem_cons_of_mem _ hA))
    have htail := ih hL (fun A hA => hs A (List.mem_cons_of_mem _ hA)) (P.map B) hinv
    rw [List.length_cons, pow_succ', List.prod_cons, (Commute.list_prod_right L B hBL).eq,
      Module.End.mul_eq_comp, Submodule.map_comp, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 htail).trans
      (two_mul_finrank_map_le B P (hs B List.mem_cons_self) (hP B List.mem_cons_self))

/-- A product of `k` pairwise commuting square-zero maps has rank at most the ambient
dimension divided by `2 ^ k`. For the empty product this is equality. -/
private theorem pow_length_mul_finrank_range_prod_le (L : List (End K V))
    (hc : L.Pairwise Commute) (hs : ∀ B ∈ L, B ^ 2 = 0) :
    2 ^ L.length * finrank K (LinearMap.range L.prod) ≤ finrank K V := by
  rw [← Submodule.map_top L.prod, ← finrank_top K V]
  exact pow_length_mul_finrank_map_prod_le L hc hs ⊤ (fun _ _ => le_top)

end SquareZeroFactorCount

namespace SquareZeroFactorCount
open Module LinearMap
variable {K R : Type*} [Field K] [AddCommGroup R] [Module K R]

private lemma corner_rank (k : ℕ) :
    finrank K (range (corner K R k)) = finrank K R := by
  have honto : Function.Surjective (proj (∅ : Finset (Fin k)) : Cube k R →ₗ[K] R) :=
    fun x => ⟨fun _ => x, rfl⟩
  let i : R →ₗ[K] Cube k R := LinearMap.single K (fun _ : Finset (Fin k) => R) Finset.univ
  have hi : Function.Injective i := by
    intro a b h
    have h' := congrFun h Finset.univ
    simpa [i] using h'
  change finrank K (range (i.comp _)) = _
  rw [range_comp_of_range_eq_top _ (range_eq_top.mpr honto), finrank_range_of_inj hi]

private lemma corner_sq (k : ℕ) (hk : 0 < k) : (corner K R k) ^ 2 = 0 := by
  have h : (∅ : Finset (Fin k)) ≠ Finset.univ := by
    intro h
    have hm : (⟨0, hk⟩ : Fin k) ∈ (∅ : Finset (Fin k)) := h ▸ Finset.mem_univ _
    exact Finset.notMem_empty _ hm
  rw [pow_two]; apply LinearMap.ext; intro x
  have hv : (corner K R k x) ∅ = 0 :=
    Pi.single_eq_of_ne (M := fun _ : Finset (Fin k) => R) h _
  change (LinearMap.single K (fun _ : Finset (Fin k) => R) Finset.univ) ((corner K R k x) ∅) = 0
  rw [hv, map_zero]

private lemma padded_corner {Z : Type*} [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    [FiniteDimensional K R] (k : ℕ) (hk : 0 < k) :
    let S := (corner K R k).prodMap (0 : End K Z)
    S ^ 2 = 0 ∧ finrank K (range S) = finrank K R := by
  let D := corner K R k
  refine ⟨?_, ?_⟩
  · have hh := corner_sq (K := K) (R := R) k hk
    rw [pow_two] at hh ⊢
    apply LinearMap.ext
    intro x
    exact Prod.ext (LinearMap.congr_fun hh x.1) rfl
  · rw [range_prodMap, (Submodule.prodEquiv _ _).finrank_eq, finrank_prod, range_zero,
      finrank_bot, add_zero, corner_rank]

end SquareZeroFactorCount

namespace Module.End
open LinearMap SquareZeroFactorCount
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **A prescribed number of commuting square-zero factors.**
Let $T$ be an endomorphism of a finite-dimensional vector space $V$ over a field $K$, and let
$k\ge1$. Then $T$ is a product of exactly $k$ pairwise commuting square-zero endomorphisms if
and only if $T^2=0$ and $2^k\operatorname{rank}(T)\le\dim V$. The factors need not be distinct
or nonzero. For $k=1$ the only needed hypothesis is $T^2=0$: its image lies in its kernel.

Source: D. Kokol Bukovšek, T. Košir, N. Novak and P. Oblak, *Products of commuting nilpotent
operators*, Electron. J. Linear Algebra 16 (2007), 237–247,
[DOI](https://doi.org/10.13001/1081-3810.1199), Theorem 2.3, pp. 240–241
([publisher PDF](https://journals.uwyo.edu/index.php/ela/article/download/455/455#page=4)).
The paper treats $k\ge2$ and gives a Jordan-type criterion for matrices; its construction is
written with complex matrices. Here the rank formulation is proved over any field, and the
single-factor endpoint is included. -/
public theorem exists_list_commuting_squareZero_prod_iff (T : End K V) (k : ℕ) (hk : 0 < k) :
    (∃ L : List (End K V), L.length = k ∧ L.Pairwise Commute ∧
      (∀ B ∈ L, B ^ 2 = 0) ∧ L.prod = T) ↔
      T ^ 2 = 0 ∧ 2 ^ k * finrank K (range T) ≤ finrank K V := by
  constructor
  · intro hf
    refine ⟨factors_sq_zero hk hf, ?_⟩
    obtain ⟨L, rfl, hc, hs, rfl⟩ := hf
    exact pow_length_mul_finrank_range_prod_le L hc hs
  · rintro ⟨hT, hd⟩
    let R := range T
    let Z := Fin (finrank K V - 2 ^ k * finrank K R) → K
    let W := Cube k R × Z
    let A : End K W := (corner K R k).prodMap (0 : End K Z)
    have hdim : finrank K W = finrank K V := by
      simp only [W, Z, Cube, finrank_prod, finrank_pi_fintype, Finset.sum_const,
        Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
        finrank_self, mul_one]
      exact Nat.add_sub_of_le hd
    obtain ⟨hA, hr⟩ := padded_corner (K := K) (R := R) (Z := Z) k hk
    obtain ⟨e, he⟩ :=
      LinearMap.exists_linearEquiv_intertwining_of_sq_eq_zero A T hA hT hdim hr
    exact factors_conj e he (factors_prod_zero (factors_corner K R k) hk)

/-- **Maximum number of commuting square-zero factors of a nonzero square-zero map.**
For a nonzero square-zero endomorphism of a finite-dimensional space over a field, the greatest
positive number of pairwise commuting square-zero factors is the integer base-two logarithm of
$\lfloor\dim V/\operatorname{rank}(T)\rfloor$. Zero is excluded: it has factorizations of every
positive length.

Source: Derived here from the preceding rank criterion. For the matrix criterion with at least
two factors see D. Kokol Bukovšek, T. Košir, N. Novak and P. Oblak, *Products of commuting
nilpotent operators*, Electron. J. Linear Algebra 16 (2007), 237–247,
[Theorem 2.3, pp. 240–241](https://doi.org/10.13001/1081-3810.1199). -/
public theorem isGreatest_commuting_squareZero_factor_count {T : End K V} (hn : T ≠ 0)
    (hs : T ^ 2 = 0) :
    IsGreatest {k : ℕ | 0 < k ∧ ∃ L : List (End K V), L.length = k ∧ L.Pairwise Commute ∧
      (∀ B ∈ L, B ^ 2 = 0) ∧ L.prod = T}
      (Nat.log 2 (finrank K V / finrank K (range T))) := by
  let r := finrank K (range T)
  let n := finrank K V
  have hr : 0 < r := by
    by_contra! h
    exact hn (range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)))
  have h1 : Factors T 1 := ⟨[T], rfl, by simp, by simpa using hs, by simp⟩
  have h2 : 2 ≤ n / r := (Nat.le_div_iff_mul_le hr).mpr (by
    simpa using ((T.exists_list_commuting_squareZero_prod_iff 1 (by decide)).mp h1).2)
  have hpos : 0 < Nat.log 2 (n / r) := Nat.log_pos (by decide) h2
  refine ⟨⟨hpos, (T.exists_list_commuting_squareZero_prod_iff _ hpos).mpr ⟨hs, ?_⟩⟩, ?_⟩
  · exact (Nat.le_div_iff_mul_le hr).mp (Nat.pow_log_le_self 2 (by omega : n / r ≠ 0))
  · rintro k ⟨hk, hf⟩
    exact Nat.le_log_of_pow_le (by decide) ((Nat.le_div_iff_mul_le hr).mpr
      ((T.exists_list_commuting_squareZero_prod_iff k hk).mp hf).2)

end Module.End
