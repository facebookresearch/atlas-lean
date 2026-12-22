/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Four pairwise complementary labeled subspaces

Three of the four labels give coordinates: two axes and a diagonal. The fourth then records
an endomorphism, up to similarity rather than equality. All comparisons below are algebraic
and preserve labels; they do not preserve angles or allow permutations.
-/

open Module LinearMap

namespace FourSubspaces

variable {K : Type*} [Field K] {E F X : Type*} [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F] [AddCommGroup X] [Module K X]

private abbrev horiz (K X Y : Type*) [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] := (⊤ : Submodule K X).prod (⊥ : Submodule K Y)

private abbrev vert (K X Y : Type*) [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] := (⊥ : Submodule K X).prod (⊤ : Submodule K Y)

/-- **Graph model of a labeled quadruple.** The four subspaces of $X\oplus X$, in order, are
$X\oplus0$, $0\oplus X$, the diagonal, and the graph of $T:X\to X$.

Source: M. Enomoto and Y. Watatani, *Relative position of four subspaces in a Hilbert space*,
read in [arXiv:math/0404545v2, §8](https://arxiv.org/abs/math/0404545v2). Their model has
the graph third and the diagonal fourth; here the last two labels are interchanged. -/
@[expose] public def model (T : End K X) : Fin 4 → Submodule K (X × X) :=
  ![(⊤ : Submodule K X).prod (⊥ : Submodule K X), (⊥ : Submodule K X).prod (⊤ : Submodule K X),
    (1 : End K X).graph, T.graph]

/-- **Isomorphism preserving all four labels.** One linear equivalence of the ambient spaces
must carry each whole subspace to its counterpart with the same index.

Source: M. Enomoto and Y. Watatani, *Relative position of four subspaces in a Hilbert space*,
read in [arXiv:math/0404545v2, §8, Proposition 8.5](https://arxiv.org/abs/math/0404545v2),
for labeled isomorphism of operator systems. Here no topology is imposed. -/
@[expose] public def LabelIso (P : Fin 4 → Submodule K E) (Q : Fin 4 → Submodule K F) : Prop :=
  ∃ e : E ≃ₗ[K] F, ∀ i, (P i).map e.toLinearMap = Q i

private abbrev Comp (P : Fin 4 → Submodule K E) := Pairwise (fun i j => IsCompl (P i) (P j))

end FourSubspaces

namespace FourSubspaces

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- Normalize the first three labelled subspaces to the two axes and the diagonal. -/
private theorem exists_axes_diagonal (P : Fin 4 → Submodule K E) (hP : Comp P) :
    ∃ e : E ≃ₗ[K] ((P 0) × (P 0)),
      (P 0).map e.toLinearMap = horiz K (P 0) (P 0) ∧
      (P 1).map e.toLinearMap = vert K (P 0) (P 0) ∧
      (P 2).map e.toLinearMap = (1 : End K (P 0)).graph := by
  have h01 : IsCompl (P 0) (P 1) := hP (by decide : (0 : Fin 4) ≠ 1)
  have h02 : IsCompl (P 0) (P 2) := hP (by decide : (0 : Fin 4) ≠ 2)
  have h12 : IsCompl (P 1) (P 2) := hP (by decide : (1 : Fin 4) ≠ 2)
  -- The restrictions of the coordinate projections are equivalences via their common quotients.
  let a := ((P 1).quotientEquivOfIsCompl (P 2) h12).symm.trans
    ((P 1).quotientEquivOfIsCompl (P 0) h01.symm)
  let b := ((P 0).quotientEquivOfIsCompl (P 2) h02).symm.trans
    ((P 0).quotientEquivOfIsCompl (P 1) h01)
  let c := b.symm.trans a
  let e := ((P 0).prodEquivOfIsCompl (P 1) h01).symm.trans ((LinearEquiv.refl K (P 0)).prodCongr c)
  have he₀ (x : P 0) : e (x : E) = (x, 0) := by simp [e]
  have he₁ (x : P 1) : e (x : E) = (0, c x) := by simp [e]
  have he₂ (x : P 2) : e (x : E) = (a x, a x) := by
    dsimp only [e, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply]
    rw [Submodule.prodEquivOfIsCompl_symm_apply]
    change (a x, c (b x)) = (a x, a x)
    simp [c]
  refine ⟨e, le_antisymm ?_ ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change e x ∈ horiz K (P 0) (P 0)
    rw [he₀ ⟨x, hx⟩]
    simp [horiz]
  · rintro ⟨u, v⟩ huv
    have hv : v = 0 := huv.2
    subst v
    exact ⟨u, u.property, he₀ u⟩
  · rintro _ ⟨x, hx, rfl⟩
    change e x ∈ vert K (P 0) (P 0)
    rw [he₁ ⟨x, hx⟩]
    simp [vert]
  · rintro ⟨u, v⟩ huv
    have hu : u = 0 := huv.1
    subst u
    exact ⟨c.symm v, (c.symm v).property, (he₁ _).trans (by rw [c.apply_symm_apply])⟩
  · rintro _ ⟨x, hx, rfl⟩
    change e x ∈ (1 : End K (P 0)).graph
    rw [he₂ ⟨x, hx⟩]
    rfl
  · rintro ⟨u, v⟩ huv
    have hv : v = u := huv
    subst v
    exact ⟨a.symm u, (a.symm u).property, (he₂ _).trans (by rw [a.apply_symm_apply])⟩

end FourSubspaces

namespace FourSubspaces

variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- Every complement to the vertical axis is the graph of a linear map. -/
private theorem exists_eq_graph_of_isCompl_vert (H : Submodule K (X × Y))
    (h : IsCompl H (vert K X Y)) :
    ∃ T : X →ₗ[K] Y, H = T.graph := by
  have hsurj : Function.Surjective (Prod.fst ∘ H.subtype) := by
    intro x
    have hx : (x, (0 : Y)) ∈ H ⊔ vert K X Y := h.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    have hb₁ : b.1 = 0 := hb.1
    refine ⟨⟨a, ha⟩, ?_⟩
    change a.1 = x
    simpa only [Prod.fst_add, hb₁, add_zero] using congrArg Prod.fst hab
  have hfiber (a b : H) (hab : (H.subtype a).1 = (H.subtype b).1) :
      (H.subtype a).2 = (H.subtype b).2 := by
    have hv : a.val - b.val ∈ vert K X Y := ⟨sub_eq_zero.mpr hab, Submodule.mem_top⟩
    have hz := Submodule.disjoint_def.mp h.disjoint _ (H.sub_mem a.property b.property) hv
    exact sub_eq_zero.mp (congrArg Prod.snd hz)
  simpa only [Submodule.range_subtype] using
    LinearMap.exists_range_eq_graph (f := H.subtype) hsurj hfiber

end FourSubspaces

namespace FourSubspaces

variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- Two graphs are complementary precisely when the difference of the maps is bijective. -/
private theorem isCompl_graph_graph_iff (f g : X →ₗ[K] Y) :
    IsCompl f.graph g.graph ↔ Function.Bijective (f - g) := by
  constructor
  · intro h
    constructor
    · apply (injective_iff_map_eq_zero (f - g)).2
      intro x hx
      have hfg : f x = g x := sub_eq_zero.mp hx
      have hz := Submodule.disjoint_def.mp h.disjoint (x, f x) rfl hfg
      exact congrArg Prod.fst hz
    · intro z
      obtain ⟨⟨a, b⟩, ⟨c, d⟩, hb, hd, hs⟩ :=
        Submodule.codisjoint_iff_exists_add_eq.mp h.codisjoint (0, z)
      have hac : a + c = 0 := congrArg Prod.fst hs
      have hbd : b + d = z := congrArg Prod.snd hs
      have hc : c = -a := by simpa using congrArg (fun t : X => -a + t) hac
      change b = f a at hb
      change d = g c at hd
      exact ⟨a, by simpa [hb, hd, hc, sub_eq_add_neg] using hbd⟩
  · rintro ⟨hinj, hsurj⟩
    constructor
    · apply Submodule.disjoint_def.mpr
      rintro ⟨x, y⟩ hf hg
      change y = f x at hf
      change y = g x at hg
      have hx : x = 0 := (injective_iff_map_eq_zero (f - g)).1 hinj x
        (sub_eq_zero.mpr (hf.symm.trans hg))
      exact Prod.ext hx (by simpa [hx] using hf)
    · apply Submodule.codisjoint_iff_exists_add_eq.mpr
      rintro ⟨x, y⟩
      obtain ⟨a, ha⟩ := hsurj (y - g x)
      change f a - g a = y - g x at ha
      refine ⟨(a, f a), (x - a, g (x - a)), rfl, rfl, Prod.ext ?_ ?_⟩
      · change a + (x - a) = x
        abel
      · change f a + g (x - a) = y
        calc
          f a + g (x - a) = (f a - g a) + g x := by rw [map_sub]; abel
          _ = y := by rw [ha, sub_add_cancel]

/-- Splitting off the first coordinate gives a complement to the vertical axis. -/
private theorem isCompl_vert_graph (f : X →ₗ[K] Y) : IsCompl (vert K X Y) f.graph := by
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro ⟨x, y⟩ hv hg
    have hx : x = 0 := hv.1
    change y = f x at hg
    exact Prod.ext hx (by simpa [hx] using hg)
  · apply Submodule.codisjoint_iff_exists_add_eq.mpr
    rintro ⟨x, y⟩
    exact ⟨(0, y - f x), (x, f x), ⟨rfl, trivial⟩, rfl,
      Prod.ext (zero_add _) (sub_add_cancel _ _)⟩

/-- **When all six pairs in a graph model are complementary.** Over a field, the quadruple of
two axes, the diagonal, and the graph of $T$ has complementary subspaces at every two distinct
labels if and only if $T$ and $T-I$ are both invertible.

Source: J.-P. Burelle, *Rigidity of diagonally embedded triangle groups*, Canad. Math. Bull. 64
(2021), no. 3, 560–579, [DOI](https://doi.org/10.4153/S000843952000065X), §2, printed p. 562,
for the graph and transversality criterion over the reals. The all-six-pairs formulation is
derived here by testing the difference of two graph maps. -/
public theorem comp_model_iff (T : End K X) :
    Pairwise (fun i j => IsCompl (model T i) (model T j)) ↔ IsUnit T ∧ IsUnit (T - 1) := by
  have hzero : (0 : End K X).graph = horiz K X X := by ext p; simp [horiz]
  have hhor (S : End K X) : IsCompl S.graph (horiz K X X) ↔ IsUnit S := by
    rw [← hzero, isCompl_graph_graph_iff, sub_zero, Module.End.isUnit_iff]
  have hdiag : IsCompl T.graph (1 : End K X).graph ↔ IsUnit (T - 1) :=
    (isCompl_graph_graph_iff T 1).trans (Module.End.isUnit_iff _).symm
  constructor
  · intro h
    exact ⟨(hhor T).1 (@h 3 0 (by decide)), hdiag.1 (@h 3 2 (by decide))⟩
  · rintro ⟨hT, hT1⟩
    suffices up : ∀ i j : Fin 4, i < j → IsCompl (model T i) (model T j) by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact up i j h
      · exact (up j i h).symm
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · change IsCompl (horiz K X X) (vert K X X)
      rw [← hzero]
      exact (isCompl_vert_graph (0 : End K X)).symm
    · exact ((hhor 1).2 isUnit_one).symm
    · exact ((hhor T).2 hT).symm
    · exact isCompl_vert_graph (1 : End K X)
    · exact isCompl_vert_graph T
    · exact (hdiag.2 hT1).symm

end FourSubspaces

namespace FourSubspaces

variable {K : Type*} [Field K] {E F X Y : Type*} [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

private theorem labelIso_iff_mem (P : Fin 4 → Submodule K E) (Q : Fin 4 → Submodule K F) :
    LabelIso P Q ↔ ∃ e : E ≃ₗ[K] F, ∀ i (x : E), x ∈ P i ↔ e x ∈ Q i := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, fun i x => ?_⟩
    rw [← he i, Submodule.mem_map_equiv, e.symm_apply_apply]
  · rintro ⟨e, he⟩
    refine ⟨e, fun i => ?_⟩
    ext y
    rw [Submodule.mem_map_equiv, he i, e.apply_symm_apply]

/-- Two labeled graph models are isomorphic exactly when their operators are similar. -/
private theorem labelIso_model_iff (T : End K X) (S : End K Y) :
    LabelIso (model T) (model S) ↔ ∃ f : X ≃ₗ[K] Y, ∀ x, f (T x) = S (f x) := by
  rw [labelIso_iff_mem]
  constructor
  · rintro ⟨e, he⟩
    let a : X →ₗ[K] Y := fst K Y Y ∘ₗ e.toLinearMap ∘ₗ inl K X X
    let b (x : X) := (e (0, x)).2
    have hl (x : X) : e (x, 0) = (a x, 0) := by
      have h := (he 0 (x, 0)).mp (show (x, 0) ∈ horiz K X X by simp [horiz, Submodule.mem_prod])
      exact Prod.ext rfl h.2
    have hr (x : X) : e (0, x) = (0, b x) := by
      have h := (he 1 (0, x)).mp (show (0, x) ∈ vert K X X by simp [vert, Submodule.mem_prod])
      exact Prod.ext h.1 rfl
    have split (x y : X) : e (x, y) = (a x, b y) := calc
      e (x, y) = e ((x, 0) + (0, y)) := by simp
      _ = (a x, b y) := by rw [map_add, hl, hr]; simp
    have diag (x : X) : b x = a x := by
      have h := (he 2 (x, x)).mp rfl
      change (e (x, x)).2 = (e (x, x)).1 at h
      simpa only [split] using h
    have inj : Function.Injective a := by
      intro x y h
      exact congrArg Prod.fst (e.injective (show e (x, 0) = e (y, 0) by rw [hl, hl, h]))
    have surj : Function.Surjective a := by
      intro y
      obtain ⟨⟨x, z⟩, h⟩ := e.surjective (y, 0)
      rw [split] at h
      exact ⟨x, congrArg Prod.fst h⟩
    refine ⟨LinearEquiv.ofBijective a ⟨inj, surj⟩, fun x => ?_⟩
    have h := (he 3 (x, T x)).mp rfl
    change (e (x, T x)).2 = S (e (x, T x)).1 at h
    change a (T x) = S (a x)
    simpa only [split, diag] using h
  · rintro ⟨f, hf⟩
    refine ⟨f.prodCongr f, fun i ⟨x, y⟩ => ?_⟩
    fin_cases i
    · change (x, y) ∈ horiz K X X ↔ (f x, f y) ∈ horiz K Y Y
      simp [horiz, Submodule.mem_prod]
    · change (x, y) ∈ vert K X X ↔ (f x, f y) ∈ vert K Y Y
      simp [vert, Submodule.mem_prod]
    · change y = x ↔ f y = f x
      simp
    · change y = T x ↔ f y = S (f x)
      rw [← hf x, f.injective.eq_iff]

end FourSubspaces

namespace FourSubspaces
variable {K : Type*} [Field K] {E F H X Y : Type*} [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F] [AddCommGroup H] [Module K H]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

private theorem label_symm {P : Fin 4 → Submodule K E} {Q : Fin 4 → Submodule K F}
    (h : LabelIso P Q) : LabelIso Q P := by
  obtain ⟨e, he⟩ := (labelIso_iff_mem P Q).mp h
  exact (labelIso_iff_mem Q P).mpr ⟨e.symm, fun i y => by simpa using (he i (e.symm y)).symm⟩

private theorem label_trans {P : Fin 4 → Submodule K E} {Q : Fin 4 → Submodule K F}
    {R : Fin 4 → Submodule K H} (hp : LabelIso P Q) (hq : LabelIso Q R) : LabelIso P R := by
  obtain ⟨e, he⟩ := (labelIso_iff_mem P Q).mp hp
  obtain ⟨f, hf⟩ := (labelIso_iff_mem Q R).mp hq
  exact (labelIso_iff_mem P R).mpr ⟨e.trans f, fun i z => (he i z).trans (hf i (e z))⟩

/-- **Graph normal form of four pairwise complementary labeled subspaces.** If every two distinct
members of an ordered family $(P_0,P_1,P_2,P_3)$ are complementary over a field, write $X=P_0$.
A single linear equivalence $E\simeq X\oplus X$ sends the four labels, in order, to the two
axes, the diagonal, and the graph of an endomorphism $T$ with both $T$ and $T-I$ invertible.
Here complementary means zero intersection and sum the entire space. No dimension assumption
is needed; in finite dimension all four subspaces have half the ambient dimension.

Source: J.-P. Burelle, *Rigidity of diagonally embedded triangle groups*, Canad. Math. Bull. 64
(2021), no. 3, 560–579, [DOI](https://doi.org/10.4153/S000843952000065X), §2, pp. 562–563;
also read in arXiv:1906.03120v1,
[§2, Proposition 2.1, p. 3](https://arxiv.org/pdf/1906.03120v1#page=3).
Burelle gives graph coordinates and the cross-ratio formula for real planes. The all-field
normalization with both invertibility conditions is proved here. -/
public theorem exists_graph_model (P : Fin 4 → Submodule K E)
    (hP : Pairwise (fun i j => IsCompl (P i) (P j))) :
    ∃ T : End K (P 0), IsUnit T ∧ IsUnit (T - 1) ∧ LabelIso P (model T) := by
  obtain ⟨e, e₀, e₁, e₂⟩ := exists_axes_diagonal P hP
  have hcomp := Submodule.isCompl_map e (hP (by decide : (3 : Fin 4) ≠ 1))
  rw [e₁] at hcomp
  obtain ⟨T, e₃⟩ := exists_eq_graph_of_isCompl_vert _ hcomp
  have he (i : Fin 4) : (P i).map e.toLinearMap = model T i := by
    fin_cases i
    · exact e₀
    · exact e₁
    · exact e₂
    · exact e₃
  have hc : Comp (model T) := fun i j hij => by
    change IsCompl (model T i) (model T j)
    rw [← he i, ← he j]; exact Submodule.isCompl_map e (hP hij)
  obtain ⟨hT, hT₁⟩ := (comp_model_iff T).mp hc
  exact ⟨T, hT, hT₁, e, he⟩

/-- **The similarity class classifies graph-normalized ordered quadruples.** Suppose the
labeled systems $P,Q$ have graph models with operators $T,S$. There is a linear isomorphism
sending each subspace of $P$ to the corresponding one of $Q$ if and only if there is an
isomorphism $f$ of the coordinate spaces with $fT=Sf$. In particular, a different choice of
normalizing coordinates gives a similar operator. No permutation of labels is allowed.

Source: M. Enomoto and Y. Watatani, *Relative position of four subspaces in a Hilbert space*,
read in [arXiv:math/0404545v2, §8, Proposition 8.5](https://arxiv.org/abs/math/0404545v2),
prove the graph-system similarity criterion for bounded operators, with graph and diagonal
as their third and fourth labels. The purely algebraic equivalence over any field, with both
systems using the order axes, diagonal, graph, is proved here. -/
public theorem labelIso_iff_similar_of_models {P : Fin 4 → Submodule K E}
    {Q : Fin 4 → Submodule K F} {T : End K X} {S : End K Y}
    (hP : LabelIso P (model T)) (hQ : LabelIso Q (model S)) :
    LabelIso P Q ↔ ∃ f : X ≃ₗ[K] Y, ∀ x, f (T x) = S (f x) := by
  rw [← labelIso_model_iff]
  exact ⟨fun h => label_trans (label_symm hP) (label_trans h hQ),
    fun h => label_trans hP (label_trans h (label_symm hQ))⟩

end FourSubspaces
