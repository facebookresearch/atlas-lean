/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
public import Mathlib.SetTheory.Cardinal.Finite
import MathlibExt.Combinatorics.Enumerative.SubspaceCount
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.FieldTheory.Finiteness

/-!
# Invariant subspaces of a square-zero map

Fix the image of a plane under the operator, then its intersection with the kernel.
The remaining choices are complements in a quotient space.
-/

namespace Module.End.SquareZeroPlanes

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

private theorem image_eq_iff (f : End K V) (S L : Submodule K V) (hs : S ≤ f.range) :
    L.map f = S ↔ L ⊔ f.ker = S.comap f := by
  constructor
  · intro h; rw [← h, comap_map_eq]
  · intro h
    rw [← map_comap_eq_of_le hs, ← h, ← comap_map_eq, map_comap_eq_of_le map_le_range]

private abbrev Plane (N : End K V) (k s : ℕ) :=
  {L : Submodule K V // L.map N ≤ L ∧ finrank K L = k ∧ finrank K (L.map N) = s}

private abbrev ImageSpace (N : End K V) (s : ℕ) :=
  {S : Set.Icc (⊥ : Submodule K V) N.range // finrank K S.val = s}

private abbrev KernelSpace (N : End K V) (S : Submodule K V) (t : ℕ) :=
  {T : Set.Icc S N.ker // finrank K T.val = t}

private abbrev Lift (N : End K V) (S T : Submodule K V) :=
  {L : Submodule K V // L ⊓ N.ker = T ∧ L ⊔ N.ker = S.comap N}

private theorem feasible [FiniteDimensional K V] (N : End K V) (hN : N ^ 2 = 0) (k s : ℕ)
    (L : Plane N k s) : s ≤ finrank K N.range ∧ 2 * s ≤ k ∧ k - s ≤ finrank K N.ker := by
  obtain ⟨hi, hk, hs⟩ := L.prop
  have hker : N.range ≤ N.ker := LinearMap.range_le_ker_iff.mpr (by
    simpa only [pow_two, End.mul_eq_comp] using hN)
  have h₁ := Submodule.finrank_mono (show L.val.map N ≤ N.range from map_le_range)
  have h₂ := Submodule.finrank_mono (show L.val.map N ≤ L.val ⊓ N.ker from
    le_inf hi (map_le_range.trans hker))
  have h₃ := Submodule.finrank_mono (show L.val ⊓ N.ker ≤ N.ker from inf_le_right)
  have hd := rank_split N L.val
  omega

private def flagEquiv [FiniteDimensional K V] (N : End K V) (hN : N ^ 2 = 0) (k s : ℕ)
    (hs : s ≤ k) : Plane N k s ≃
      (Σ S : ImageSpace N s, Σ T : KernelSpace N S.val.val (k - s),
        Lift N S.val.val T.val.val) := by
  have hker : N.range ≤ N.ker := LinearMap.range_le_ker_iff.mpr (by
    simpa only [pow_two, End.mul_eq_comp] using hN)
  let tag (L : Plane N k s) :
      Σ S : ImageSpace N s, Σ T : KernelSpace N S.val.val (k - s), Lift N S.val.val T.val.val := by
    let S := L.val.map N
    let T := L.val ⊓ N.ker
    have hST : S ≤ T := le_inf L.prop.1 (map_le_range.trans hker)
    have ht := rank_split N L.val
    rw [L.prop.2.1, L.prop.2.2] at ht
    exact ⟨⟨⟨S, bot_le, map_le_range⟩, L.prop.2.2⟩, ⟨⟨T, hST, inf_le_right⟩, by
        change finrank K (L.val ⊓ N.ker : Submodule K V) = k - s; omega⟩,
      ⟨L.val, rfl, (image_eq_iff N S L.val map_le_range).mp rfl⟩⟩
  let forget (z : Σ S : ImageSpace N s, Σ T : KernelSpace N S.val.val (k - s),
      Lift N S.val.val T.val.val) : Plane N k s := by
    obtain ⟨S, T, L⟩ := z
    have hi := (image_eq_iff N S.val.val L.val S.val.prop.2).mpr L.prop.2
    have ht := rank_split N L.val
    rw [hi, L.prop.1, S.prop, T.prop] at ht
    exact ⟨L.val, hi.le.trans (T.val.prop.1.trans (L.prop.1.ge.trans inf_le_left)), by omega,
      (congrArg (fun D : Submodule K V => finrank K D) hi).trans S.prop⟩
  refine ⟨tag, forget, fun _ => rfl, ?_⟩
  rintro ⟨⟨⟨S, _, hS⟩, hsd⟩, ⟨⟨T, hST, hTK⟩, htd⟩, ⟨L, hT, hP⟩⟩
  change L ⊓ N.ker = T at hT
  change L ⊔ N.ker = S.comap N at hP
  have hLS := (image_eq_iff N S L hS).mpr hP
  subst S T
  rfl

private theorem lift_count [FiniteDimensional K V] (N : End K V) (S T : Submodule K V)
    (hS : S ≤ N.range) (hT : T ≤ N.ker) :
    Nat.card (Lift N S T) = (Nat.card K) ^ (finrank K S * (finrank K N.ker - finrank K T)) := by
  let P := S.comap N
  have hHP : N.ker ≤ P := fun x hx => by
    change N x ∈ S
    rw [LinearMap.mem_ker.mp hx]; exact S.zero_mem
  have hd := rank_split N P
  rw [show P.map N = S from map_comap_eq_of_le hS, inf_eq_right.mpr hHP] at hd
  rw [relative_count hT hHP, show finrank K P - finrank K N.ker = finrank K S by omega]

end Module.End.SquareZeroPlanes

namespace Module.End

open Module Submodule LinearMap MathlibExt SquareZeroPlanes

/-- **Invariant subspaces of a square-zero operator, by dimension and restricted rank.**
Let $N$ have rank $r$ on an $n$-dimensional space over a field of order $q$, with $N^2=0$.
For fixed $k,s$, count the $k$-planes $L$ such that $N(L)\subseteq L$ and $\dim N(L)=s$.
Their number is

$$\binom rs_q\binom{n-r-s}{k-2s}_q\,q^{s((n-r)-(k-s))}$$

if $s\le r$, $2s\le k$ and $k-s\le n-r$, and zero otherwise. At $s=0$ these are precisely
the $k$-planes in $\ker N$.

Source: C. Feng, R. W. Nóbrega, F. R. Kschischang and D. Silva, *Communication over
Finite-Chain-Ring Matrix Channels*, IEEE Transactions on Information Theory 60 (2014),
no. 10, 5899–5917, [DOI](https://doi.org/10.1109/TIT.2014.2346079), read in
[arXiv:1304.2523v2](https://arxiv.org/pdf/1304.2523v2#page=7), §III-B, (4)–(5), p. 7.
Their (5), attributed to Honold and Landjev [21], counts submodules by shape. Letting
$\varepsilon$ act as $N$ over $K[\varepsilon]/(\varepsilon^2)$ gives ambient shape $(r,n-r)$
and submodule shape $(s,k-s)$. The operator formulation and the flag count are derived here. -/
public theorem natCard_invariant_squareZero_rank (K V : Type*) [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (N : End K V) (hN : N ^ 2 = 0)
    (k s : ℕ) :
    let n := finrank K V
    let r := finrank K N.range
    let q := Nat.card K
    Nat.card {L : Submodule K V // L.map N ≤ L ∧ finrank K L = k ∧ finrank K (L.map N) = s} =
      if s ≤ r ∧ 2 * s ≤ k ∧ k - s ≤ n - r then
        gaussBinom q r s * gaussBinom q (n - r - s) (k - 2 * s) * q ^ (s * ((n - r) - (k - s)))
      else 0 := by
  classical
  dsimp only
  let q := Nat.card K
  let n := finrank K V
  let r := finrank K N.range
  have hn := N.finrank_range_add_finrank_ker
  have hdim : finrank K N.ker = n - r := by dsimp only [n, r]; omega
  split_ifs with h
  · have hs : s ≤ k := by omega
    have hu : k - s - s = k - 2 * s := by omega
    have hker : N.range ≤ N.ker := LinearMap.range_le_ker_iff.mpr (by
      simpa only [pow_two, End.mul_eq_comp] using hN)
    have : _root_.Finite V := Module.finite_of_finite K
    have : _root_.Finite (Submodule K V) := _root_.Finite.of_injective _ SetLike.coe_injective
    let _ := Fintype.ofFinite (ImageSpace N s)
    let (S : ImageSpace N s) : Fintype (KernelSpace N S.val.val (k - s)) := Fintype.ofFinite _
    have htop : Nat.card (ImageSpace N s) = gaussBinom q r s := by
      simpa [ImageSpace, q, r] using
        card_middle (bot_le : (⊥ : Submodule K V) ≤ N.range) s (by simp)
    have hmiddle (S : ImageSpace N s) : Nat.card (KernelSpace N S.val.val (k - s)) =
        gaussBinom q (n - r - s) (k - 2 * s) := by
      have hSK : S.val.val ≤ N.ker := S.val.prop.2.trans hker
      have hrS := S.prop
      exact (card_middle hSK (k - s) (by rw [hrS]; omega)).trans (by rw [hdim, hrS, hu])
    have inner (S : ImageSpace N s) (T : KernelSpace N S.val.val (k - s)) :
        Nat.card (Lift N S.val.val T.val.val) = q ^ (s * ((n - r) - (k - s))) := by
      rw [lift_count N _ _ S.val.prop.2 T.val.prop.2, S.prop, T.prop, hdim]
    have mid (S : ImageSpace N s) : Nat.card (Σ T : KernelSpace N S.val.val (k - s),
        Lift N S.val.val T.val.val) = gaussBinom q (n - r - s) (k - 2 * s) *
          q ^ (s * ((n - r) - (k - s))) := by
      rw [Nat.card_sigma, Finset.sum_const_nat (fun T _ => inner S T), Finset.card_univ,
        Fintype.card_eq_nat_card, hmiddle]
    have finiteFlags (S : ImageSpace N s) : _root_.Finite
        (Σ T : KernelSpace N S.val.val (k - s), Lift N S.val.val T.val.val) := by
      let (T : KernelSpace N S.val.val (k - s)) : Fintype (Lift N S.val.val T.val.val) :=
        Fintype.ofFinite _
      exact Finite.of_fintype _
    rw [Nat.card_congr (flagEquiv N hN k s hs), Nat.card_sigma,
      Finset.sum_const_nat (fun S _ => mid S), Finset.card_univ, Fintype.card_eq_nat_card, htop,
      mul_assoc]
  · have : IsEmpty (Plane N k s) := ⟨fun L => h (by simpa only [hdim] using feasible N hN k s L)⟩
    exact Nat.card_of_isEmpty

end Module.End
