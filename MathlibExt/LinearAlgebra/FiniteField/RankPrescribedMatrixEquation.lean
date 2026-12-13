/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Projection

/-!
# Solutions of a matrix equation of prescribed rank

For fixed `X` and `Y`, the equation `G * X = Y` prescribes the restriction of `G` to the
image of `X`. On a complementary space its values are free. Projecting those values modulo
the image of `Y` isolates the additional rank of `G`.
-/

namespace Matrix.RankEquation

open Module Submodule LinearMap

variable {K T V W : Type*} [Field K] [AddCommGroup T] [Module K T]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

private noncomputable def prescribed (x : T →ₗ[K] V) (y : T →ₗ[K] W) (h : x.ker ≤ y.ker) :
    x.range →ₗ[K] W := (x.ker.liftQ y h).comp x.quotKerEquivRange.symm.toLinearMap

private theorem prescribed_apply (x : T →ₗ[K] V) (y : T →ₗ[K] W) (h : x.ker ≤ y.ker) (t : T) :
    prescribed x y h (x.rangeRestrict t) = y t := by
  change x.ker.liftQ y h (x.quotKerEquivRange.symm ⟨x t, _⟩) = y t
  rw [LinearMap.quotKerEquivRange_symm_apply_image]; rfl

private theorem prescribed_range (x : T →ₗ[K] V) (y : T →ₗ[K] W) (h : x.ker ≤ y.ker) :
    (prescribed x y h).range = y.range := by
  ext z; constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨t, rfl⟩ := x.surjective_rangeRestrict w
    exact ⟨t, (prescribed_apply x y h t).symm⟩
  · rintro ⟨t, rfl⟩; exact ⟨x.rangeRestrict t, prescribed_apply x y h t⟩

private noncomputable def extensions (x : T →ₗ[K] V) (y : T →ₗ[K] W) (h : x.ker ≤ y.ker)
    (C : Submodule K V) (hc : IsCompl x.range C) :
    (C →ₗ[K] W) ≃ {g : V →ₗ[K] W // g.comp x = y} where
  toFun b := ⟨ofIsCompl hc (prescribed x y h) b, by
    ext t
    change ofIsCompl hc (prescribed x y h) b (x.rangeRestrict t : x.range) = y t
    rw [ofIsCompl_apply_left, prescribed_apply]⟩
  invFun g := g.val.comp C.subtype
  left_inv _ := LinearMap.ext fun t => ofIsCompl_apply_right hc t
  right_inv g := by
    apply Subtype.ext
    apply ofIsCompl_eq hc _ (fun _ => rfl)
    intro w
    obtain ⟨t, rfl⟩ := x.surjective_rangeRestrict w
    rw [prescribed_apply]
    exact (DFunLike.congr_fun g.prop t).symm

/-- Rank gained beyond the prescribed image is measured in the quotient. -/
private theorem rank_mod [FiniteDimensional K W] (U : Submodule K W) (b : V →ₗ[K] W) :
    finrank K (U.mkQ.comp b).range + finrank K U = finrank K (U ⊔ b.range : Submodule K W) := by
  let P := U ⊔ b.range
  have h := (U.mkQ.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, U.ker_mkQ] at h
  have h₁ : P.map U.mkQ = (U.mkQ.comp b).range := by
    rw [LinearMap.range_comp, show P = U ⊔ b.range from rfl, Submodule.map_sup,
      U.mkQ_map_self, bot_sup_eq]
  have h₂ : finrank K (U.comap P.subtype) = finrank K U :=
    (submoduleOfEquivOfLe (show U ≤ P from le_sup_left)).finrank_eq
  rwa [h₁, h₂] at h

private theorem preimage_card (L : V →ₗ[K] W) (hL : Function.Surjective L) (P : W → Prop) :
    Nat.card {x : V // P (L x)} = Nat.card L.ker * Nat.card {z : W // P z} := by
  classical
  choose s hs using hL
  let e : {x : V // P (L x)} ≃ L.ker × {z : W // P z} := {
    toFun := fun x => (⟨x.val - s (L x.val), by simp [LinearMap.mem_ker, hs]⟩, ⟨L x.val, x.prop⟩)
    invFun := fun z => ⟨z.1.val + s z.2.val, by
      simpa [hs, LinearMap.mem_ker.mp z.1.prop] using z.2.prop⟩
    left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
    right_inv := fun ⟨t,z⟩ => by
      apply Prod.ext <;> apply Subtype.ext <;> simp [hs, LinearMap.mem_ker.mp t.prop] }
  rw [Nat.card_congr e, Nat.card_prod]

private theorem count_free [FiniteDimensional K V] [FiniteDimensional K W] (U : Submodule K W)
    (d c v r : ℕ) (hd : finrank K V = d) (hc : finrank K (W ⧸ U) = c) (hv : finrank K U = v)
    (hr : v ≤ r) :
    Nat.card {b : V →ₗ[K] W // finrank K (U ⊔ b.range : Submodule K W) = r} =
      (Nat.card K) ^ (v * d) * Nat.card {D : Matrix (Fin c) (Fin d) K // D.rank = r - v} := by
  classical
  let L : (V →ₗ[K] W) →ₗ[K] (V →ₗ[K] (W ⧸ U)) := LinearMap.compRight _ U.mkQ
  have hL : Function.Surjective L := by
    obtain ⟨s, hs⟩ := U.mkQ.exists_rightInverse_of_surjective U.range_mkQ
    intro b
    refine ⟨s.comp b, ?_⟩
    change U.mkQ.comp (s.comp b) = b
    rw [← LinearMap.comp_assoc, hs, LinearMap.id_comp]
  have eqrank (b : V →ₗ[K] W) : finrank K (U ⊔ b.range : Submodule K W) = r ↔
      finrank K (L b).range = r - v := by
    have h := rank_mod U b
    change finrank K (L b).range + finrank K U = _ at h
    omega
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL, finrank_top, Module.finrank_linearMap,
    Module.finrank_linearMap, hd, hc] at dim
  have hW := U.finrank_quotient_add_finrank
  rw [hc, hv] at hW
  have hker : finrank K L.ker = v * d := by rw [← hW, Nat.mul_add] at dim; nlinarith only [dim]
  simp_rw [eqrank]
  rw [preimage_card L hL (fun z => finrank K z.range = r - v),
    Module.natCard_eq_pow_finrank (K := K) (V := L.ker), hker]
  congr 1
  let s := Module.finBasisOfFinrankEq K V hd
  let t := Module.finBasisOfFinrankEq K (W ⧸ U) hc
  apply Nat.card_congr
  refine (LinearMap.toMatrix s t).toEquiv.subtypeEquiv (fun z => ?_)
  change finrank K z.range = r - v ↔ (LinearMap.toMatrix s t z).rank = r - v
  rw [Matrix.rank_eq_finrank_range_toLin _ t s, Matrix.toLin_toMatrix]

private abbrev Sol (x : T →ₗ[K] V) (y : T →ₗ[K] W) (r : ℕ) :=
  {g : V →ₗ[K] W // g.comp x = y ∧ finrank K g.range = r}

private theorem count_sol [FiniteDimensional K V] [FiniteDimensional K W] (x : T →ₗ[K] V)
    (y : T →ₗ[K] W) (h : x.ker ≤ y.ker) (m n r : ℕ) (hm : finrank K W = m)
    (hn : finrank K V = n) (hr : finrank K y.range ≤ r) :
    let d := n - finrank K x.range
    let c := m - finrank K y.range
    let v := finrank K y.range
    Nat.card (Sol x y r) = (Nat.card K) ^ (v * d) *
      Nat.card {D : Matrix (Fin c) (Fin d) K // D.rank = r - v} := by
  obtain ⟨C, hc⟩ := x.range.exists_isCompl
  have hsum := Submodule.finrank_add_eq_of_isCompl hc
  let he := extensions x y h C hc
  let e : {b : C →ₗ[K] W // finrank K (y.range ⊔ b.range : Submodule K W) = r} ≃ Sol x y r := by
    refine (he.subtypeEquiv (q := fun g => finrank K g.val.range = r) ?_).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun g : V →ₗ[K] W => g.comp x = y)
        (fun g => finrank K g.range = r))
    intro b
    change _ ↔ finrank K (ofIsCompl hc (prescribed x y h) b).range = r
    rw [LinearMap.range_ofIsCompl, prescribed_range]
  rw [← Nat.card_congr e]
  exact count_free y.range _ _ _ r (by omega) (by rw [Submodule.finrank_quotient (R := K), hm])
    rfl hr

private theorem necessary [FiniteDimensional K W] (x : T →ₗ[K] V) (y : T →ₗ[K] W) (r : ℕ)
    (g : Sol x y r) : x.ker ≤ y.ker ∧ finrank K y.range ≤ r := by
  obtain ⟨g, h, hg⟩ := g
  change g.comp x = y at h
  rw [← h, ← hg]
  exact ⟨x.ker_le_ker_comp _, Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)⟩

private def matrixSolEquiv {m n l : ℕ} (X : Matrix (Fin n) (Fin l) K)
    (Y : Matrix (Fin m) (Fin l) K) (r : ℕ) :
    {G : Matrix (Fin m) (Fin n) K // G * X = Y ∧ G.rank = r} ≃ Sol X.mulVecLin Y.mulVecLin r := by
  refine Matrix.toLin'.toEquiv.subtypeEquiv fun G => ?_
  have eqn : G * X = Y ↔ G.mulVecLin.comp X.mulVecLin = Y.mulVecLin := by
    rw [← Matrix.mulVecLin_mul]
    exact (Matrix.toLin'.injective.eq_iff (a := G * X) (b := Y)).symm
  exact eqn.and Iff.rfl

end Matrix.RankEquation

namespace Matrix

open Module RankEquation

/-- **Rank-prescribed solutions of a matrix equation over a finite field.** Fix matrices $X$ and
$Y$ of sizes $n\times\ell$ and $m\times\ell$ over a field of order $q$, of ranks $u$ and $v$.
When $\ker X\subseteq\ker Y$ and $v\le r$, the number of $m\times n$ matrices $G$ of rank $r$
solving $GX=Y$ is

$$q^{v(n-u)}R_q(m-v,n-u,r-v),$$

where $R_q(a,b,j)$ counts $a\times b$ matrices of rank $j$. The count is zero if either condition
fails; unattainable residual ranks also contribute zero. Over any field the same identity holds
for natural-number cardinalities, with infinite sets assigned zero.

Source: R. W. Nóbrega, D. Silva and B. F. Uchôa-Filho, *On the Capacity of Multiplicative
Finite-Field Matrix Channels*, IEEE Transactions on Information Theory 59 (2013), no. 8,
4949–4960, [DOI](https://doi.org/10.1109/TIT.2013.2253542), read in
[arXiv:1105.6115v4](https://arxiv.org/pdf/1105.6115v4#page=8), §VI, Lemmas 10–11, p. 8.
Lemma 11 gives the count with a row-space inclusion test and the completion factor from Lemma 10,
attributed there to Brawley and Carlitz [19]. The kernel test and residual-rank form are derived
here; the statement over an arbitrary field, with infinite sets assigned cardinality zero, is
proved here. -/
public theorem natCard_mul_eq_rank {K : Type*} [Field K] {m n l : ℕ}
    (X : Matrix (Fin n) (Fin l) K) (Y : Matrix (Fin m) (Fin l) K) (r : ℕ) :
    let u := X.rank
    let v := Y.rank
    open Classical in
    Nat.card {G : Matrix (Fin m) (Fin n) K // G * X = Y ∧ G.rank = r} =
      if X.mulVecLin.ker ≤ Y.mulVecLin.ker ∧ v ≤ r then
        (Nat.card K) ^ (v * (n - u)) *
          Nat.card {D : Matrix (Fin (m - v)) (Fin (n - u)) K // D.rank = r - v}
      else 0 := by
  classical
  dsimp only
  rw [Nat.card_congr (matrixSolEquiv X Y r)]
  split_ifs with h
  · exact count_sol X.mulVecLin Y.mulVecLin h.1 m n r (finrank_fin_fun K) (finrank_fin_fun K) h.2
  · have : IsEmpty (Sol X.mulVecLin Y.mulVecLin r) :=
      ⟨fun g => h (necessary X.mulVecLin Y.mulVecLin r g)⟩
    exact Nat.card_of_isEmpty

end Matrix
