/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Ring

/-!
# Counting inner inverses by rank

In adapted coordinates the original map takes `(u, v)` to `(u, 0)`. Every inner inverse then
has three free blocks `a, b, z`, sending `(u, c)` to `(u + a c, b (u + a c) + z c)`. The first
two blocks do not affect the rank: their shears leave the rank equal to the original rank plus
the rank of `z`. The reflexive condition is precisely `z = 0`.
-/

open Module LinearMap
namespace InnerInverseRank
variable {K R L C : Type*} [Field K] [AddCommGroup R] [Module K R]
  [AddCommGroup L] [Module K L] [AddCommGroup C] [Module K C]
private abbrev E (K R L C : Type*) [Field K] [AddCommGroup R] [Module K R]
    [AddCommGroup L] [Module K L] [AddCommGroup C] [Module K C] : R × L →ₗ[K] R × C :=
  (fst K R L).prod 0
private abbrev H (a : C →ₗ[K] R) (b : R →ₗ[K] L) (z : C →ₗ[K] L) : R × C →ₗ[K] R × L :=
  let top := (LinearMap.id : R →ₗ[K] R).coprod a
  top.prod ((b ∘ₗ top) + z ∘ₗ snd K R C)
private abbrev Inner {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (A : V →ₗ[K] W) (G : W →ₗ[K] V) := A ∘ₗ G ∘ₗ A = A
private abbrev ReflInv {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (A : V →ₗ[K] W) (G : W →ₗ[K] V) := G ∘ₗ A ∘ₗ G = G
private noncomputable abbrev Rank {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (A : V →ₗ[K] W) := finrank K (range A)
private abbrev Coord (K : Type*) (n : ℕ) := Fin n → K
end InnerInverseRank

namespace InnerInverseRank

/-- In suitable coordinates a linear map preserves the range coordinates and kills the rest. -/
private theorem exists_rectangular_normal_form {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (A : V →ₗ[K] W) :
    let r := Rank A
    let l := finrank K V - r
    let c := finrank K W - r
    ∃ (e : V ≃ₗ[K] (Coord K r × Coord K l)) (f : W ≃ₗ[K] (Coord K r × Coord K c)),
      ∀ v, f (A v) = E K _ _ _ (e v) := by
  classical
  obtain ⟨P, hP⟩ := (ker A).exists_isCompl
  obtain ⟨Q, hQ⟩ := (range A).exists_isCompl
  let d := P.prodEquivOfIsCompl (ker A) hP.symm
  let s := (range A).prodEquivOfIsCompl Q hQ
  let t := A.kerComplementEquivRange hP.symm
  let u := (Module.finBasis K (range A)).equivFun
  have hk : finrank K (ker A) = finrank K V - Rank A := by
    rw [← A.finrank_range_add_finrank_ker, Nat.add_sub_cancel_left]
  have hc : finrank K Q = finrank K W - Rank A := by
    rw [← Submodule.finrank_add_eq_of_isCompl hQ, Nat.add_sub_cancel_left]
  let k := (Module.finBasisOfFinrankEq K (ker A) hk).equivFun
  let q := (Module.finBasisOfFinrankEq K Q hc).equivFun
  refine ⟨d.symm.trans ((t.trans u).prodCongr k), s.symm.trans (u.prodCongr q), ?_⟩
  intro v
  obtain ⟨⟨x, y⟩, rfl⟩ := d.surjective v
  have hA : A (d (x, y)) = (t x : W) := by
    change A ((x : V) + (y : V)) = A (x : V)
    rw [map_add, show A (y : V) = 0 from y.property, add_zero]
  change (u.prodCongr q) (s.symm (A (d (x, y)))) = (u (t (d.symm (d (x, y))).1), 0)
  rw [hA, d.symm_apply_apply, Submodule.prodEquivOfIsCompl_symm_apply_left]
  exact Prod.ext rfl (map_zero q)

end InnerInverseRank

namespace InnerInverseRank

variable {K R L C : Type*} [Field K] [AddCommGroup R] [Module K R]
  [AddCommGroup L] [Module K L] [AddCommGroup C] [Module K C]

/-- Evaluating `EGE = E` on the first axis identifies the top-left block. -/
private theorem topLeft_eq_id {G : R × C →ₗ[K] R × L} (hG : Inner (E K R L C) G) :
    fst K R L ∘ₗ G ∘ₗ inl K R C = LinearMap.id := by
  apply LinearMap.ext
  intro r
  exact congrArg (fun f : R × L →ₗ[K] R × C => (f (r, 0)).1) hG

private theorem inner_H (a : C →ₗ[K] R) (b : R →ₗ[K] L) (z : C →ₗ[K] L) :
    Inner (E K R L C) (H a b z) := by
  apply LinearMap.ext
  rintro ⟨r, l⟩
  change (r + a 0, (0 : C)) = (r, 0)
  simp

/-- Read the off-diagonal blocks on the two axes, then subtract `b ∘ₗ a`
from the bottom-right block. -/
private def axisParameters (G : R × C →ₗ[K] R × L) :
    (C →ₗ[K] R) × (R →ₗ[K] L) × (C →ₗ[K] L) :=
  let a := fst K R L ∘ₗ G ∘ₗ inr K R C
  let b := snd K R L ∘ₗ G ∘ₗ inl K R C
  let d := snd K R L ∘ₗ G ∘ₗ inr K R C
  (a, b, d - b ∘ₗ a)

private theorem axisParameters_H (a : C →ₗ[K] R) (b : R →ₗ[K] L) (z : C →ₗ[K] L) :
    axisParameters (H a b z) = (a, b, z) := by
  ext x <;> simp [axisParameters, H]

private theorem H_axisParameters {G : R × C →ₗ[K] R × L} (hG : Inner (E K R L C) G) :
    H (axisParameters G).1 (axisParameters G).2.1 (axisParameters G).2.2 = G := by
  let a := fst K R L ∘ₗ G ∘ₗ inr K R C
  let b := snd K R L ∘ₗ G ∘ₗ inl K R C
  let d := snd K R L ∘ₗ G ∘ₗ inr K R C
  apply LinearMap.ext
  rintro ⟨r, c⟩
  have ht : (G (r, 0)).1 = r := LinearMap.congr_fun (topLeft_eq_id hG) r
  change (r + a c, b (r + a c) + (d c - b (a c))) = G (r, c)
  calc
    _ = (r + a c, b r + d c) := by rw [map_add]; congr 1; abel
    _ = G (r, 0) + G (0, c) := by
      apply Prod.ext
      · change r + a c = (G (r, 0)).1 + a c
        rw [ht]
      · rfl
    _ = G (r, c) := by rw [← map_add]; simp

/-- The three unrestricted linear maps parametrize all inner inverses of `E`. -/
private def parameterEquiv : ((C →ₗ[K] R) × (R →ₗ[K] L) × (C →ₗ[K] L)) ≃
    {G : R × C →ₗ[K] R × L // Inner (E K R L C) G} where
  toFun p := ⟨H p.1 p.2.1 p.2.2, inner_H ..⟩
  invFun g := axisParameters g.val
  left_inv := fun ⟨a, b, z⟩ => axisParameters_H a b z
  right_inv g := Subtype.ext (H_axisParameters g.property)

end InnerInverseRank

namespace InnerInverseRank

variable {K R L C : Type*} [Field K] [AddCommGroup R] [Module K R]
  [AddCommGroup L] [Module K L] [AddCommGroup C] [Module K C]

/-- Both shears preserve rank, so only the two diagonal blocks contribute. -/
private theorem rank_H (a : C →ₗ[K] R) (b : R →ₗ[K] L) (z : C →ₗ[K] L)
    [FiniteDimensional K R] [FiniteDimensional K (range z)] :
    Rank (H a b z) = finrank K R + Rank z := by
  let swap := LinearEquiv.prodComm K R C
  let s := swap ≪≫ₗ (LinearEquiv.refl K C).skewProd (.refl K R) a ≪≫ₗ swap.symm
  let t := (LinearEquiv.refl K R).skewProd (.refl K L) b
  let d := (LinearMap.id : R →ₗ[K] R).prodMap z
  have h : H a b z = t.toLinearMap ∘ₗ (d ∘ₗ s.toLinearMap) := by
    apply LinearMap.ext
    rintro ⟨u, c⟩
    change (u + a c, b (u + a c) + z c) = (u + a c, z c + b (u + a c))
    rw [add_comm (b _)]
  unfold Rank
  rw [h, range_comp, range_comp_of_range_eq_top d (range_eq_top.mpr s.surjective),
    t.finrank_map_eq, show range d = (⊤ : Submodule K R).prod (range z) by simp [d]]
  exact ((Submodule.prodEquiv (⊤ : Submodule K R) (range z)).finrank_eq).trans (by simp)

/-- Reflexivity is equivalent to vanishing of the residual block. -/
private theorem refl_H_iff (a : C →ₗ[K] R) (b : R →ₗ[K] L) (z : C →ₗ[K] L) :
    ReflInv (E K R L C) (H a b z) ↔ z = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro c
    have hc := congrArg Prod.snd (LinearMap.congr_fun h (0, c))
    simpa [H, E] using hc
  · rintro rfl
    apply LinearMap.ext
    rintro ⟨u, c⟩
    simp [H, E]

end InnerInverseRank

namespace InnerInverseRank

variable {K V W V' W' : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
  (e : V ≃ₗ[K] V') (f : W ≃ₗ[K] W')

/-- Carry a candidate inverse into the new coordinates on its domain and codomain. -/
private def transport : (W →ₗ[K] V) ≃ (W' →ₗ[K] V') :=
  (f.arrowCongr e : (W →ₗ[K] V) ≃ₗ[K] (W' →ₗ[K] V')).toEquiv

private theorem transport_apply (G : W →ₗ[K] V) (w' : W') :
    transport e f G w' = e (G (f.symm w')) := rfl

private theorem transport_apply_image (G : W →ₗ[K] V) (w : W) :
    transport e f G (f w) = e (G w) := by simp [transport_apply]

private theorem inner_iff_of_squares {A : V →ₗ[K] W} {A' : V' →ₗ[K] W'}
    {G : W →ₗ[K] V} {G' : W' →ₗ[K] V'} (hA : ∀ v, f (A v) = A' (e v))
    (hG : ∀ w, e (G w) = G' (f w)) : Inner A G ↔ Inner A' G' := by
  calc
    Inner A G ↔ ∀ v, A (G (A v)) = A v := LinearMap.ext_iff
    _ ↔ ∀ v, A' (G' (A' (e v))) = A' (e v) := by simp only [← hA, ← hG, f.injective.eq_iff]
    _ ↔ ∀ v', A' (G' (A' v')) = A' v' := by
      constructor
      · intro h v'
        obtain ⟨v, rfl⟩ := e.surjective v'
        exact h v
      · exact fun h v => h (e v)
    _ ↔ Inner A' G' := (LinearMap.ext_iff (f := A' ∘ₗ G' ∘ₗ A') (g := A')).symm

variable {A : V →ₗ[K] W} {A' : V' →ₗ[K] W'}

private theorem inner_transport_iff (hA : ∀ v, f (A v) = A' (e v)) (G : W →ₗ[K] V) :
    Inner A G ↔ Inner A' (transport e f G) :=
  inner_iff_of_squares e f hA (fun w => (transport_apply_image e f G w).symm)

private theorem reflInv_transport_iff (hA : ∀ v, f (A v) = A' (e v)) (G : W →ₗ[K] V) :
    ReflInv A G ↔ ReflInv A' (transport e f G) :=
  inner_iff_of_squares f e (fun w => (transport_apply_image e f G w).symm) hA

private theorem rank_transport (G : W →ₗ[K] V) : Rank G = Rank (transport e f G) := by
  change finrank K (range G) = finrank K (range (e.toLinearMap ∘ₗ (G ∘ₗ f.symm.toLinearMap)))
  rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top G f.symm.range, e.finrank_map_eq]

end InnerInverseRank

namespace InnerInverseRank

variable {K : Type*} [Field K] {m n : ℕ}

/-- Matrix rank is the finrank of the range of its coordinate map. -/
private theorem matrix_rank_eq (A : Matrix (Fin m) (Fin n) K) : A.rank = Rank A.mulVecLin := rfl

variable (A : Matrix (Fin m) (Fin n) K) (G : Matrix (Fin n) (Fin m) K)

private theorem mulVecLin_sandwich :
    (A * G * A).mulVecLin = A.mulVecLin.comp (G.mulVecLin.comp A.mulVecLin) := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]

/-- The inner inverse identity in standard coordinates. -/
private theorem inner_mulVecLin_iff : Inner A.mulVecLin G.mulVecLin ↔ A * G * A = A := by
  rw [Inner, ← mulVecLin_sandwich]
  exact Matrix.toLin'.injective.eq_iff

/-- The second (reflexive) inverse identity in standard coordinates. -/
private theorem reflInv_mulVecLin_iff : ReflInv A.mulVecLin G.mulVecLin ↔ G * A * G = G :=
  inner_mulVecLin_iff G A

/-- Coordinate transport on inner inverses of the specified rank. -/
private def innerRankMatrixEquiv (r k : ℕ) :
    {G : Matrix (Fin n) (Fin m) K // A * G * A = A ∧ G.rank = r + k} ≃
      {g : Coord K m →ₗ[K] Coord K n // Inner A.mulVecLin g ∧ Rank g = r + k} :=
  Matrix.toLin'.toEquiv.subtypeEquiv fun G =>
    and_congr (inner_mulVecLin_iff A G).symm Iff.rfl

/-- The corresponding natural cardinalities agree. -/
private theorem card_innerRankMatrix (r k : ℕ) :
    Nat.card {G : Matrix (Fin n) (Fin m) K // A * G * A = A ∧ G.rank = r + k} =
      Nat.card {g : Coord K m →ₗ[K] Coord K n // Inner A.mulVecLin g ∧ Rank g = r + k} :=
  Nat.card_congr (innerRankMatrixEquiv A r k)

variable (K)

/-- A residual map of rank `k` is exactly a `p`-by-`q` matrix of rank `k`. -/
private def rankMatrixEquiv (p q k : ℕ) :
    {Z : Matrix (Fin p) (Fin q) K // Z.rank = k} ≃
      {z : Coord K q →ₗ[K] Coord K p // Rank z = k} :=
  Matrix.toLin'.toEquiv.subtypeEquiv fun _ => Iff.rfl

/-- Applies to every rank and all block sizes, including empty residual blocks. -/
private theorem card_rankMatrix (p q k : ℕ) :
    Nat.card {Z : Matrix (Fin p) (Fin q) K // Z.rank = k} =
      Nat.card {z : Coord K q →ₗ[K] Coord K p // Rank z = k} :=
  Nat.card_congr (rankMatrixEquiv K p q k)

end InnerInverseRank

namespace InnerInverseRank
variable {K R L C : Type*} [Field K] [AddCommGroup R] [Module K R]
  [AddCommGroup L] [Module K L] [AddCommGroup C] [Module K C]
  [FiniteDimensional K R] [FiniteDimensional K L] [FiniteDimensional K C]

private abbrev Params (K R L C : Type*) [Field K] [AddCommGroup R] [Module K R]
    [AddCommGroup L] [Module K L] [AddCommGroup C] [Module K C] :=
  (C →ₗ[K] R) × (R →ₗ[K] L) × (C →ₗ[K] L)

omit [FiniteDimensional K L] in
private theorem rank_zero_iff (z : C →ₗ[K] L) : Rank z = 0 ↔ z = 0 := by
  rw [Rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]

/-- Restrict the parameter bijection to one residual-rank stratum. -/
private theorem count_model (k : ℕ)
    (p : Params K R L C ≃ {g // Inner (E K R L C) g})
    (hr : ∀ u, Rank (p u).val = finrank K R + Rank u.2.2) :
    Nat.card {g // Inner (E K R L C) g ∧ Rank g = finrank K R + k} =
      Nat.card K ^ (finrank K R * (finrank K C + finrank K L)) *
        Nat.card {z : C →ₗ[K] L // Rank z = k} := by
  let D := (C →ₗ[K] R) × (R →ₗ[K] L) × {z : C →ₗ[K] L // Rank z = k}
  let lift : D ≃ {u : Params K R L C // Rank u.2.2 = k} :=
    { toFun u := ⟨(u.1, u.2.1, u.2.2.val), u.2.2.property⟩
      invFun u := (u.val.1, u.val.2.1, ⟨u.val.2.2, u.property⟩)
      left_inv _ := rfl
      right_inv _ := rfl }
  let eqv := p.subtypeEquiv (p := fun u => Rank u.2.2 = k)
    (q := fun g => Rank g.val = finrank K R + k) (fun u => by rw [hr, Nat.add_right_inj])
  let flatten := Equiv.subtypeSubtypeEquivSubtypeInter (Inner (E K R L C))
    (fun g => Rank g = finrank K R + k)
  rw [← Nat.card_congr ((lift.trans eqv).trans flatten)]
  simp only [D, Nat.card_prod, Module.natCard_eq_pow_finrank (K := K) (V := C →ₗ[K] R),
    Module.natCard_eq_pow_finrank (K := K) (V := R →ₗ[K] L), Module.finrank_linearMap]
  rw [← Nat.mul_assoc, ← pow_add]; congr 2; ring

end InnerInverseRank

namespace InnerInverseRank
variable {K : Type*} [Field K] {m n : ℕ}

private lemma refl_iff_rank {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (A : V →ₗ[K] W) (G : W →ₗ[K] V)
    (hG : Inner A G) : ReflInv A G ↔ Rank G = Rank A := by
  let r := Rank A
  let R := Coord K r
  let L := Coord K (finrank K V - r)
  let C := Coord K (finrank K W - r)
  obtain ⟨e, f, hf⟩ := exists_rectangular_normal_form A
  have hinner := (inner_transport_iff e f hf G).mp hG
  obtain ⟨⟨a, b, z⟩, hp⟩ := parameterEquiv.surjective
    (⟨transport e f G, hinner⟩ : {g // Inner (E K R L C) g})
  have hH : H a b z = transport e f G := congrArg Subtype.val hp
  rw [reflInv_transport_iff e f hf G, rank_transport e f G, ← hH, refl_H_iff, rank_H]
  have hd : finrank K R = Rank A := finrank_fin_fun _
  rw [hd, ← rank_zero_iff]; omega

private lemma matrix_rank_count (A : Matrix (Fin m) (Fin n) K) (k : ℕ) :
    let r := A.rank
    Nat.card {G : Matrix (Fin n) (Fin m) K // A * G * A = A ∧ G.rank = r + k} =
      Nat.card K ^ (r * (m + n - 2 * r)) *
        Nat.card {Z : Matrix (Fin (n - r)) (Fin (m - r)) K // Z.rank = k} := by
  classical
  let r := A.rank
  let R := Coord K r
  let L := Coord K (n - r)
  let C := Coord K (m - r)
  have normal := exists_rectangular_normal_form A.mulVecLin
  change ∃ (e : (Fin n → K) ≃ₗ[K] (R × Coord K (finrank K (Fin n → K) - r)))
    (f : (Fin m → K) ≃ₗ[K] (R × Coord K (finrank K (Fin m → K) - r))),
    ∀ v, f (A.mulVecLin v) = E K _ _ _ (e v) at normal
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at normal
  obtain ⟨e, f, hf⟩ := normal
  let t := transport e f
  let e' := t.subtypeEquiv (p := fun g => Inner A.mulVecLin g ∧ Rank g = r + k)
    (q := fun g => Inner (E K R L C) g ∧ Rank g = r + k)
    (fun g => and_congr (inner_transport_iff e f hf g) (by rw [rank_transport e f g]))
  have hmodel := count_model (K := K) (R := R) (L := L) (C := C) k parameterEquiv
    (fun u => rank_H u.1 u.2.1 u.2.2)
  have hrm : r ≤ m := by simpa [r] using A.rank_le_card_height
  have hrn : r ≤ n := by simpa [r] using A.rank_le_card_width
  have hsum : m - r + (n - r) = m + n - 2 * r := by omega
  simp only [R, L, C, Coord, finrank_fin_fun, hsum] at hmodel
  exact (card_innerRankMatrix A r k).trans ((Nat.card_congr e').trans
    (hmodel.trans (congrArg _ (card_rankMatrix K (n - r) (m - r) k).symm)))

end InnerInverseRank

namespace Matrix
open InnerInverseRank
variable {K : Type*} [Field K] {m n : ℕ}

/-- **Rank distribution of inner inverses over a finite field.** If $A$ is an $m$ by $n$
matrix of rank $r$ over a field of order $q$, the number of $n$ by $m$ matrices $G$ with
$AGA=A$ and rank $r+k$ is $q^{r(m+n-2r)}$ times the number of rank-$k$ matrices of size
$(n - r)$ by $(m - r)$. The formula asks for no upper bound on $k$: the residual count is zero
when that rank is impossible.

Source: The finite-field count is proved here. I. V. Jovović and B. J. Malešević, *A note on
solutions of the matrix equation $AXB=C$*, Sci. Publ. State Univ. Novi Pazar Ser. A 6 (2014),
no. 1, 45–55, [DOI](https://doi.org/10.5937/spsunp1401045j), read in arXiv:1307.5058v2,
[§1, (3)–(4), p. 2](https://arxiv.org/pdf/1307.5058v2#page=2), give the three free blocks over
$\mathbb C$. They call this Rohde's form and refer to Rohde and Perić; neither work was read.
The finite-field enumeration and the residual-rank formula are derived here. -/
public theorem natCard_innerInverse_rank [Fintype K] (A : Matrix (Fin m) (Fin n) K) (k : ℕ) :
    let r := A.rank
    Nat.card {G : Matrix (Fin n) (Fin m) K // A * G * A = A ∧ G.rank = r + k} =
      Fintype.card K ^ (r * (m + n - 2 * r)) *
        Nat.card {Z : Matrix (Fin (n - r)) (Fin (m - r)) K // Z.rank = k} := by
  simpa only [Nat.card_eq_fintype_card (α := K)] using matrix_rank_count A k

/-- **Reflexive inner inverses are exactly those of the original rank.**
Over any field, if the rectangular matrices $A,G$ satisfy $AGA=A$, then $GAG=G$ is
equivalent to $\operatorname{rank}G=\operatorname{rank}A$. This does not assert that two
arbitrary matrices of equal rank are generalized inverses.

Source: Proved here by eliminating the free off-diagonal blocks. I. V. Jovović and B. J.
Malešević, *A note on solutions of the matrix equation $AXB=C$*, Sci. Publ. State Univ. Novi
Pazar Ser. A 6 (2014), no. 1, 45–55, [DOI](https://doi.org/10.5937/spsunp1401045j), read in
[arXiv:1307.5058v2, §1, (3)–(4), p. 2](https://arxiv.org/pdf/1307.5058v2#page=2), give the
complex block parameterization with references to Rohde and Perić, whose works were not read. -/
public theorem reflexive_iff_rank_eq_of_innerInverse (A : Matrix (Fin m) (Fin n) K)
    (G : Matrix (Fin n) (Fin m) K) (h : A * G * A = A) : G * A * G = G ↔ G.rank = A.rank :=
  (reflInv_mulVecLin_iff A G).symm.trans
    (refl_iff_rank A.mulVecLin G.mulVecLin ((inner_mulVecLin_iff A G).mpr h))

/-- **Counting reflexive generalized inverses over a finite field.** The number of matrices
$G$ satisfying both $AGA=A$ and $GAG=G$ for a fixed $m$ by $n$ matrix $A$ of rank $r$ over
$\mathbb F_q$ is $q^{r(m+n-2r)}$. No transpose or orthogonality condition is imposed.

Source: Derived here from the rank distribution: the only residual block of rank zero is zero.
For the complex free-block form see I. V. Jovović and B. J. Malešević, *A note on solutions of
the matrix equation $AXB=C$*, Sci. Publ. State Univ. Novi Pazar Ser. A 6 (2014), no. 1, 45–55,
[DOI](https://doi.org/10.5937/spsunp1401045j), read in
[arXiv:1307.5058v2, §1, (4), p. 2](https://arxiv.org/pdf/1307.5058v2#page=2). -/
public theorem natCard_reflexiveInverse [Fintype K] (A : Matrix (Fin m) (Fin n) K) :
    Nat.card {G : Matrix (Fin n) (Fin m) K // A * G * A = A ∧ G * A * G = G} =
      Fintype.card K ^ (A.rank * (m + n - 2 * A.rank)) := by
  let r := A.rank
  let Z := Matrix (Fin (n - r)) (Fin (m - r)) K
  let e := Equiv.subtypeEquivRight (fun G : Matrix (Fin n) (Fin m) K =>
    and_congr_right fun h => A.reflexive_iff_rank_eq_of_innerInverse G h)
  let Maps := Coord K (m - r) →ₗ[K] Coord K (n - r)
  let _ : Subsingleton {z : Maps // Rank z = 0} := ⟨fun a b => Subtype.ext
    (((InnerInverseRank.rank_zero_iff _).mp a.property).trans
      ((InnerInverseRank.rank_zero_iff _).mp b.property).symm)⟩
  let _ : Nonempty {z : Maps // Rank z = 0} := ⟨⟨0, (InnerInverseRank.rank_zero_iff _).mpr rfl⟩⟩
  have hz : Nat.card {z : Z // z.rank = 0} = 1 :=
    (card_rankMatrix K (n - r) (m - r) 0).trans (Nat.card_unique (α := {z : Maps // Rank z = 0}))
  have hcount := A.natCard_innerInverse_rank 0
  let s := Fintype.card K ^ (r * (m + n - 2 * r))
  have hstratum : Nat.card {G : Matrix (Fin n) (Fin m) K // A * G * A = A ∧ G.rank = r} =
      s * Nat.card {z : Z // z.rank = 0} := hcount
  exact (Nat.card_congr e).trans (hstratum.trans ((congrArg (s * ·) hz).trans (mul_one _)))

end Matrix
