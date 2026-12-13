/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
public import Mathlib.SetTheory.Cardinal.Finite
import MathlibExt.Combinatorics.Enumerative.SubspaceCount
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.FieldTheory.Finiteness

/-!
# Joint rank of a matrix and its square

For an endomorphism with image `W` and kernel `P`, rank–nullity on `W` determines the rank
of its square from the dimension of `W ⊓ P`. We count such pairs of subspaces, then the
isomorphisms from the quotient by `P` onto `W`.
-/

namespace Matrix.RankSquareCount

open Module Submodule LinearMap MathlibExt

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem rank_split [FiniteDimensional K V] (f : End K V) (L : Submodule K V) :
    finrank K (L.map f) + finrank K (L ⊓ f.ker : Submodule K V) = finrank K L := by
  have h := (f.domRestrict L).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  convert h using 2
  exact (f.ker.submoduleOfEquivInf L).finrank_eq.symm

private theorem rank_subspace {S P : Submodule K V} (h : S ≤ P) :
    finrank K (S.submoduleOf P) = finrank K S := (submoduleOfEquivOfLe h).finrank_eq

/-- The subspace correspondence for the quotient `P/T`, viewed in the original ambient space. -/
private def intervalIso {T P : Submodule K V} (hTP : T ≤ P) :
    Submodule K (P ⧸ T.submoduleOf P) ≃o Set.Icc T P := by
  let t : Set.Iic P := ⟨T, hTP⟩
  let e := P.mapIic
  have ht : e (T.submoduleOf P) = t := e.apply_symm_apply t
  let g : Set.Ici (T.submoduleOf P) ≃o Set.Icc T P := {
    toFun := fun u => ⟨(e u.val).val, show t ≤ e u.val from ht ▸ e.monotone u.prop, (e u.val).prop⟩
    invFun := fun w => ⟨e.symm ⟨w.val, w.prop.2⟩, e.symm.monotone (show t ≤ _ from w.prop.1)⟩
    left_inv := fun u => Subtype.ext (e.symm_apply_apply u.val)
    right_inv := fun w => Subtype.ext (congrArg (fun z : Set.Iic P => z.val)
      (e.apply_symm_apply ⟨w.val, w.prop.2⟩))
    map_rel_iff' := fun {u v} => show e u.val ≤ e v.val ↔ u.val ≤ v.val from e.le_iff_le }
  exact (T.submoduleOf P).comapMkQRelIso.trans g

private theorem interval_rank [FiniteDimensional K V] {T P : Submodule K V} (hTP : T ≤ P)
    (Z : Submodule K (P ⧸ T.submoduleOf P)) :
    finrank K (intervalIso hTP Z).val = finrank K Z + finrank K T := by
  let Q := T.submoduleOf P
  let L := Z.comap Q.mkQ
  change finrank K (L.map P.subtype) = _
  rw [P.finrank_map_subtype_eq]
  have h := (Q.mkQ.domRestrict L).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Q.ker_mkQ,
    show L.map Q.mkQ = Z from Submodule.map_comap_eq_of_le (by simp)] at h
  have hQL : Q ≤ L := fun x hx => by
    change Q.mkQ x ∈ Z
    rw [show Q.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero Q).mpr hx]
    exact Z.zero_mem
  rw [show finrank K (Q.comap L.subtype) = finrank K Q from rank_subspace hQL,
    show finrank K Q = finrank K T from rank_subspace hTP] at h
  exact h.symm

private theorem card_middle [Finite K] [FiniteDimensional K V] {S H : Submodule K V}
    (hSH : S ≤ H) (u : ℕ) (hu : finrank K S ≤ u) :
    Nat.card {T : Set.Icc S H // finrank K T.val = u} =
      gaussBinom (Nat.card K) (finrank K H - finrank K S) (u - finrank K S) := by
  let e := intervalIso hSH
  have hdim : finrank K (H ⧸ S.submoduleOf H) = finrank K H - finrank K S := by
    rw [Submodule.finrank_quotient (R := K), rank_subspace hSH]
  rw [← hdim, ← Submodule.card_submodule_finrank_eq_gaussBinom]
  symm
  apply Nat.card_congr
  refine e.toEquiv.subtypeEquiv fun Z => ?_
  change finrank K Z = u - finrank K S ↔ finrank K (e Z).val = u
  rw [interval_rank hSH Z]; omega

private noncomputable def mapsToCompl {E : Type*} [AddCommGroup E] [Module K E]
    (U C : Submodule K E) (h : IsCompl U C) : (C →ₗ[K] U) ≃ {L // IsCompl U L} := by
  let e : (C →ₗ[K] U) ≃ {p : E →ₗ[K] U // ∀ u : U, p (u : E) = u} := {
    toFun := fun f => ⟨LinearMap.ofIsCompl h LinearMap.id f, fun u => ofIsCompl_apply_left h u⟩
    invFun := fun p => p.val.comp C.subtype
    left_inv := fun _ => LinearMap.ext fun x => ofIsCompl_apply_right h x
    right_inv := fun p => Subtype.ext (ofIsCompl_eq h (fun x => (p.prop x).symm) (fun _ => rfl)) }
  exact e.trans U.isComplEquivProj.symm

private theorem relative_count [FiniteDimensional K V] {T H P : Submodule K V}
    (hTH : T ≤ H) (hHP : H ≤ P) :
    Nat.card {L : Submodule K V // L ⊓ H = T ∧ L ⊔ H = P} =
      (Nat.card K) ^ ((finrank K P - finrank K H) * (finrank K H - finrank K T)) := by
  classical
  let hTP := hTH.trans hHP
  let _ : Fact (T ≤ P) := ⟨hTP⟩
  let e := intervalIso hTP
  let H' : Set.Icc T P := ⟨H, hTH, hHP⟩
  let U := e.symm H'
  obtain ⟨C, hc⟩ := U.exists_isCompl
  have e₀ : {D // IsCompl U D} ≃ {L : Submodule K V // L ⊓ H = T ∧ L ⊔ H = P} := by
    let g : {Z : Set.Icc T P // IsCompl H' Z} ≃
        {L : Submodule K V // L ⊓ H = T ∧ L ⊔ H = P} := {
      toFun := fun Z => ⟨Z.val.val, by
        obtain ⟨hi, hs⟩ := Set.Icc.isCompl_iff.mp Z.prop
        exact ⟨(inf_comm _ _).trans hi, (sup_comm _ _).trans hs⟩⟩
      invFun := fun L => ⟨⟨L.val, L.prop.1.ge.trans inf_le_left, le_sup_left.trans L.prop.2.le⟩,
        Set.Icc.isCompl_iff.mpr ⟨(inf_comm _ _).trans L.prop.1, (sup_comm _ _).trans L.prop.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    refine (e.toEquiv.subtypeEquiv (q := fun Z => IsCompl H' Z) ?_).trans g
    intro Z
    change IsCompl U Z ↔ IsCompl H' (e Z)
    simpa only [U, e.apply_symm_apply] using (e.isCompl_iff (x := U) (y := Z))
  have hd := interval_rank hTP U
  change finrank K (e U).val = _ at hd
  rw [show e U = H' from e.apply_symm_apply H'] at hd
  change finrank K H = _ at hd
  have he : finrank K (P ⧸ T.submoduleOf P) = finrank K P - finrank K T := by
    rw [Submodule.finrank_quotient (R := K), rank_subspace hTP]
  have hsum := Submodule.finrank_add_eq_of_isCompl hc
  rw [he] at hsum
  rw [← Nat.card_congr ((mapsToCompl U C hc).trans e₀), Module.natCard_eq_pow_finrank (K := K),
    Module.finrank_linearMap, show finrank K C = finrank K P - finrank K H by omega,
    show finrank K U = finrank K H - finrank K T by omega]

private abbrev Fiber (P W : Submodule K V) :=
  {f : End K V // f.ker = P ∧ f.range = W}

private noncomputable def fiberEquiv (P W : Submodule K V) :
    Fiber P W ≃ ((V ⧸ P) ≃ₗ[K] W) where
  toFun f := ((Submodule.quotEquivOfEq P _ f.property.1.symm).trans
    f.val.quotKerEquivRange).trans (LinearEquiv.ofEq _ W f.property.2)
  invFun e := ⟨W.subtype.comp (e.toLinearMap.comp P.mkQ), by
    constructor
    · ext x
      change (e (P.mkQ x) : V) = 0 ↔ x ∈ P
      simp
    · simp [LinearMap.range_comp]⟩
  left_inv f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    rfl
  right_inv e := by
    apply LinearEquiv.ext
    intro q
    refine Submodule.Quotient.induction_on P q fun x => ?_
    apply Subtype.ext
    rfl

private theorem gauss_codim {q n r : ℕ} (hq : 1 < q) (hr : r ≤ n) :
    gaussBinom q n (n - r) = gaussBinom q n r := by
  have castG (m k : ℕ) : ((gaussBinom q m k : ℕ) : ℤ) = gaussBinom (q : ℤ) m k := by
    induction m generalizing k <;> cases k <;> simp_all [gaussBinom_succ_succ]
  have hQ : 1 < (q : ℤ) := by exact_mod_cast hq
  have nz (k : ℕ) : qPochFin (q : ℤ) k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    sub_ne_zero_of_ne (one_lt_pow₀ hQ (Nat.succ_ne_zero i)).ne
  have left := gaussBinom_mul_qPochFin_mul_qPochFin (q : ℤ) n (n - r) (Nat.sub_le ..)
  have right := gaussBinom_mul_qPochFin_mul_qPochFin (q : ℤ) n r hr
  rw [Nat.sub_sub_self hr, mul_right_comm] at left
  apply Nat.cast_injective (R := ℤ)
  rw [castG, castG]
  exact mul_right_cancel₀ (nz r) (mul_right_cancel₀ (nz (n - r)) (left.trans right.symm))

private theorem card_iso (K E F : Type*) [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    (r : ℕ) (he : finrank K E = r) (hf : finrank K F = r) :
    Nat.card (E ≃ₗ[K] F) = Nat.card (GL (Fin r) K) := by
  classical
  let b := (finBasisOfFinrankEq K E he).equivFun
  let d := (finBasisOfFinrankEq K F hf).equivFun
  let e : (E ≃ₗ[K] F) ≃ ((Fin r → K) ≃ₗ[K] (Fin r → K)) := {
    toFun := fun f => (b.symm.trans f).trans d
    invFun := fun f => (b.trans f).trans d.symm
    left_inv := fun _ => LinearEquiv.ext fun _ => by simp
    right_inv := fun _ => LinearEquiv.ext fun _ => by simp }
  let g : GL (Fin r) K ≃ ((Fin r → K) ≃ₗ[K] (Fin r → K)) :=
    (Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin r → K))).toEquiv
  exact Nat.card_congr (e.trans g.symm)

private abbrev Plane (V : Type*) [AddCommGroup V] [Module K V] (r : ℕ) :=
  {W : Submodule K V // finrank K W = r}

private abbrev Kernels (W : Submodule K V) (k t : ℕ) :=
  {P : Submodule K V // finrank K P = k ∧ finrank K (P ⊓ W : Submodule K V) = t}

private abbrev Between (A B : Submodule K V) (d : ℕ) :=
  {U : Set.Icc A B // finrank K U.val = d}

/-- Classify a possible kernel by its intersection and its sum with the fixed image. -/
private def kernelEquiv [FiniteDimensional K V] (W : Submodule K V) (k t : ℕ)
    (ht : t ≤ finrank K W) : Kernels W k t ≃
      Σ D : Between ⊥ W t, Σ U : Between W ⊤ (k + finrank K W - t),
        {P : Submodule K V // P ⊓ W = D.val.val ∧ P ⊔ W = U.val.val} := by
  let tag (P : Kernels W k t) : Σ D : Between ⊥ W t,
      Σ U : Between W ⊤ (k + finrank K W - t),
        {P : Submodule K V // P ⊓ W = D.val.val ∧ P ⊔ W = U.val.val} := by
    have h := P.val.finrank_sup_add_finrank_inf_eq W
    rw [P.prop.1, P.prop.2] at h
    have hu : finrank K (P.val ⊔ W : Submodule K V) = k + finrank K W - t := by omega
    exact ⟨⟨⟨P.val ⊓ W, bot_le, inf_le_right⟩, P.prop.2⟩,
      ⟨⟨P.val ⊔ W, le_sup_right, le_top⟩, hu⟩, ⟨P.val, rfl, rfl⟩⟩
  let forget (z : Σ D : Between ⊥ W t, Σ U : Between W ⊤ (k + finrank K W - t),
      {P : Submodule K V // P ⊓ W = D.val.val ∧ P ⊔ W = U.val.val}) : Kernels W k t := by
    obtain ⟨D, U, P⟩ := z
    have h := P.val.finrank_sup_add_finrank_inf_eq W
    rw [P.prop.1, P.prop.2, D.prop, U.prop] at h
    exact ⟨P.val, by omega, by rw [P.prop.1, D.prop]⟩
  refine ⟨tag, forget, fun _ => rfl, ?_⟩
  rintro ⟨⟨⟨D, hD⟩, hd⟩, ⟨⟨U, hU⟩, hu⟩, ⟨P, h₁, h₂⟩⟩
  change P ⊓ W = D at h₁
  change P ⊔ W = U at h₂
  subst D U
  rfl

private theorem card_kernels [Finite K] [FiniteDimensional K V] {n r s : ℕ}
    (hn : finrank K V = n) (W : Submodule K V) (hw : finrank K W = r) (hr : r ≤ n)
    (hs : s ≤ r) (h₂ : 2 * r ≤ n + s) :
    Nat.card (Kernels W (n - r) (r - s)) = gaussBinom (Nat.card K) r s *
      gaussBinom (Nat.card K) (n - r) (r - s) * (Nat.card K) ^ (s * ((n - r) - (r - s))) := by
  classical
  let q := Nat.card K
  let k := n - r
  let t := r - s
  let j := k + finrank K W - t
  have : _root_.Finite V := Module.finite_of_finite K
  have : _root_.Finite (Submodule K V) := _root_.Finite.of_injective _ SetLike.coe_injective
  let _ := Fintype.ofFinite (Between (⊥ : Submodule K V) W t)
  let _ := Fintype.ofFinite (Between W (⊤ : Submodule K V) j)
  let _ := Fintype.ofFinite K
  have hq : 1 < q := by
    simpa only [q, Nat.card_eq_fintype_card] using (Fintype.one_lt_card (α := K))
  have hd : Nat.card (Between (⊥ : Submodule K V) W t) = gaussBinom q r s := by
    refine Eq.trans ?_ (gauss_codim hq hs)
    simpa only [Between, finrank_bot, Nat.sub_zero, hw, t, q] using
      card_middle (bot_le : (⊥ : Submodule K V) ≤ W) t (by simp)
  have hJ : finrank K W ≤ j := by dsimp only [j, k, t]; omega
  have hj : j - finrank K W = (n - r) - (r - s) := by dsimp only [j, k, t]; omega
  have hu : Nat.card (Between W (⊤ : Submodule K V) j) = gaussBinom q (n - r) (r - s) := by
    rw [Between, card_middle le_top j hJ, finrank_top, hn, hj, hw]
    exact gauss_codim hq (by omega)
  let rel (D U : Submodule K V) := {P : Submodule K V // P ⊓ W = D ∧ P ⊔ W = U}
  have hc (D : Between ⊥ W t) (U : Between W ⊤ j) : Nat.card (rel D.val.val U.val.val) =
      q ^ (s * ((n - r) - (r - s))) := by
    dsimp only [rel]
    rw [relative_count D.val.prop.2 U.val.prop.1, D.prop, U.prop, hj, hw]
    dsimp only [t]; rw [Nat.sub_sub_self hs, mul_comm]
  have hinner (D : Between ⊥ W t) : Nat.card (Σ U : Between W ⊤ j, rel D.val.val U.val.val) =
      gaussBinom q (n - r) (r - s) * q ^ (s * ((n - r) - (r - s))) := by
    rw [Nat.card_sigma, Finset.sum_const_nat (fun U _ => hc D U), Finset.card_univ,
      Fintype.card_eq_nat_card, hu]
  have hfin (D : Between ⊥ W t) : _root_.Finite (Σ U : Between W ⊤ j, rel D.val.val U.val.val) :=
    inferInstanceAs (_root_.Finite (Σ U : Between W ⊤ j, {P : Submodule K V // _}))
  rw [Nat.card_congr (kernelEquiv W k t (by dsimp only [t]; omega)), Nat.card_sigma,
    Finset.sum_const_nat (fun D _ => hinner D), Finset.card_univ, Fintype.card_eq_nat_card, hd,
    mul_assoc]

private theorem rank_square [FiniteDimensional K V] (f : End K V) :
    finrank K (f ^ 2).range + finrank K (f.ker ⊓ f.range : Submodule K V) = finrank K f.range := by
  rw [pow_two, End.mul_eq_comp, LinearMap.range_comp, inf_comm]; exact rank_split f f.range

private def endEquiv [FiniteDimensional K V] {n : ℕ} (hn : finrank K V = n) (r s : ℕ)
    (hs : s ≤ r) : {f : End K V // finrank K f.range = r ∧ finrank K (f ^ 2).range = s} ≃
      Σ W : Plane (K := K) V r, Σ P : Kernels W.val (n - r) (r - s), Fiber P.val W.val := by
  let tag (F : {f : End K V // finrank K f.range = r ∧ finrank K (f ^ 2).range = s}) :
      Σ W : Plane (K := K) V r, Σ P : Kernels W.val (n - r) (r - s), Fiber P.val W.val := by
    have hk := F.val.finrank_range_add_finrank_ker
    have hi := rank_square F.val
    rw [F.prop.1, hn] at hk
    rw [F.prop.1, F.prop.2] at hi
    exact ⟨⟨F.val.range, F.prop.1⟩, ⟨F.val.ker, by omega, by
      change finrank K (F.val.ker ⊓ F.val.range : Submodule K V) = _; omega⟩, ⟨F.val, rfl, rfl⟩⟩
  let forget (z : Σ W : Plane (K := K) V r, Σ P : Kernels W.val (n - r) (r - s),
      Fiber P.val W.val) :
      {f : End K V // finrank K f.range = r ∧ finrank K (f ^ 2).range = s} := by
    obtain ⟨W, P, F⟩ := z
    have h := rank_square F.val
    rw [F.prop.1, F.prop.2, W.prop, P.prop.2] at h
    exact ⟨F.val, by rw [F.prop.2, W.prop], by omega⟩
  refine ⟨tag, forget, fun _ => rfl, ?_⟩
  rintro ⟨⟨W, hw⟩, ⟨P, hp⟩, ⟨F, hk, hr⟩⟩
  change F.ker = P at hk
  change F.range = W at hr
  subst P W
  rfl

private def matrixEquiv (n r s : ℕ) :
    {A : Matrix (Fin n) (Fin n) K // A.rank = r ∧ (A ^ 2).rank = s} ≃
      {f : End K (Fin n → K) // finrank K f.range = r ∧ finrank K (f ^ 2).range = s} := by
  refine toLinAlgEquiv'.toEquiv.subtypeEquiv (fun A => ?_)
  have h : (A ^ 2).rank = finrank K ((toLinAlgEquiv' A) ^ 2).range :=
    congrArg (fun f : End K (Fin n → K) => finrank K f.range) (map_pow toLinAlgEquiv' A 2)
  change A.rank = r ∧ (A ^ 2).rank = s ↔ A.rank = r ∧ finrank K ((toLinAlgEquiv' A) ^ 2).range = s
  rw [h]

private theorem feasible [FiniteDimensional K V] (f : End K V) {n r s : ℕ}
    (hn : finrank K V = n) (hr : finrank K f.range = r) (hs : finrank K (f ^ 2).range = s) :
    s ≤ r ∧ r ≤ n ∧ 2 * r ≤ n + s := by
  have h := rank_square f
  have h₁ := Submodule.finrank_mono (show f.ker ⊓ f.range ≤ f.ker from inf_le_left)
  have h₂ := f.finrank_range_add_finrank_ker
  omega

end Matrix.RankSquareCount

namespace Matrix

open Module MathlibExt RankSquareCount

/-- **Joint rank of a matrix and its square.** Over a field of order $q$, the number of
$n$-by-$n$ matrices $A$ for which $\operatorname{rank} A=r$ and $\operatorname{rank}(A^2)=s$ is

$$\binom nr_q\binom rs_q\binom{n-r}{r-s}_q\,q^{s(n-2r+s)}|\mathrm{GL}_r(q)|$$

when $s\le r\le n$ and $2r\le n+s$, and zero otherwise. At $s=0$ this is the count of
square-zero matrices of rank $r$. At $s=r$, the image meets the kernel trivially.

Source: M. Gadouleau and Z. Yan, *Packing and Covering Properties of Subspace Codes for Error
Control in Random Linear Network Coding*, listed on arXiv as to appear in IEEE Transactions on
Information Theory, May 2010, read in [arXiv:0811.4163v4](https://arxiv.org/pdf/0811.4163v4#page=3),
§III-A, Lemma 2, p. 3. They count subspaces of given dimension and subspace distance from a fixed
subspace, and attribute an implicit form to Etzion and Vardy [10, Theorem 5]. For a fixed image
of dimension $r$, take kernel dimension $n-r$ and intersection dimension $r-s$. The joint matrix
count is derived here. -/
public theorem natCard_rank_square_rank (K : Type*) [Field K] [Finite K] (n r s : ℕ) :
    Nat.card {A : Matrix (Fin n) (Fin n) K // A.rank = r ∧ (A ^ 2).rank = s} =
      if s ≤ r ∧ r ≤ n ∧ 2 * r ≤ n + s then
        gaussBinom (Nat.card K) n r * gaussBinom (Nat.card K) r s *
          gaussBinom (Nat.card K) (n - r) (r - s) *
          (Nat.card K) ^ (s * ((n - r) - (r - s))) * Nat.card (GL (Fin r) K)
      else 0 := by
  classical
  let V := Fin n → K
  let q := Nat.card K
  let G := Nat.card (GL (Fin r) K)
  have hn : finrank K V = n := finrank_fin_fun K
  rw [Nat.card_congr (matrixEquiv (K := K) n r s)]
  split_ifs with h
  · obtain ⟨hs, hr, h₂⟩ := h
    have : _root_.Finite (Submodule K V) := _root_.Finite.of_injective _ SetLike.coe_injective
    have : _root_.Finite (End K V) := _root_.Finite.of_injective
      (fun f : End K V => (f : V → V)) DFunLike.coe_injective
    let _ := Fintype.ofFinite (Plane (K := K) V r)
    let (W : Plane (K := K) V r) : Fintype (Kernels W.val (n - r) (r - s)) := Fintype.ofFinite _
    have hW : Nat.card (Plane (K := K) V r) = gaussBinom q n r := by
      rw [Plane, Submodule.card_submodule_finrank_eq_gaussBinom, hn]
    have hF (W : Plane (K := K) V r) (P : Kernels W.val (n - r) (r - s)) :
        Nat.card (Fiber P.val W.val) = G := by
      rw [Nat.card_congr (fiberEquiv P.val W.val)]
      apply card_iso K _ _ r _ W.prop
      rw [Submodule.finrank_quotient (R := K), hn, P.prop.1]; omega
    have hP (W : Plane (K := K) V r) : Nat.card (Σ P : Kernels W.val (n - r) (r - s),
        Fiber P.val W.val) = (gaussBinom q r s * gaussBinom q (n - r) (r - s) *
          q ^ (s * ((n - r) - (r - s)))) * G := by
      rw [Nat.card_sigma, Finset.sum_const_nat (fun P _ => hF W P), Finset.card_univ,
        Fintype.card_eq_nat_card, card_kernels hn W.val W.prop hr hs h₂]
    have fin (W : Plane (K := K) V r) : _root_.Finite
        (Σ P : Kernels W.val (n - r) (r - s), Fiber P.val W.val) := by
      let (P : Kernels W.val (n - r) (r - s)) : Fintype (Fiber P.val W.val) := Fintype.ofFinite _
      exact Finite.of_fintype _
    rw [Nat.card_congr (endEquiv hn r s hs), Nat.card_sigma, Finset.sum_const_nat (fun W _ => hP W),
      Finset.card_univ, Fintype.card_eq_nat_card, hW]
    simp only [q, G, mul_assoc]
  · have : IsEmpty {f : End K V // finrank K f.range = r ∧ finrank K (f ^ 2).range = s} :=
      ⟨fun f => h (feasible f.val hn f.prop.1 f.prop.2)⟩
    exact Nat.card_of_isEmpty

end Matrix
