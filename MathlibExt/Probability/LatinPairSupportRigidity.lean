/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Support rigidity for two independent Latin readings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, Theorem 6.18, p. 179. Vadhan relates hashing to a seed and an extracted output. The
active-alphabet and mass constraints for the reversible Latin pair are local.
-/

@[expose] public section

namespace MathlibExt.Probability.LatinPairSupportRigidity
open Function Finset

private theorem activeNonempty {Z : Type*} [Fintype Z] (w : Z → ℝ) (nw : ∀ z, 0 ≤ w z) (sw : ∑
    z, w z = 1) :
      Nonempty {i // 0<w i} := by
    by_contra h; have zero (i) : w i=0 := le_antisymm (le_of_not_gt (fun v ↦ h ⟨⟨i,v⟩⟩)) (nw i)
    simp [zero] at sw

private theorem rowFlat {I J U V : Type*} [Finite J] [Finite U] [Finite V]
    [Nonempty J] (f : I → J → U) (g : I → J → V) (bf : ∀ i, Bijective (f i))
    (bg : ∀ i, Bijective (g i)) (a : I → ℝ) (b : J → ℝ) (c : U → ℝ) (d : V → ℝ)
    (pa : ∀ i, 0 < a i) (pb : ∀ j, 0 < b j) (eq : ∀ i j, a i * b j = c (f i j) * d (g i j)) :
    ∀ i i',a i=a i' := by
  let _ := Fintype.ofFinite J
  let _ := Fintype.ofFinite U
  let _ := Fintype.ofFinite V
  have all (i) : a i^Fintype.card J*(∏ j,b j)=(∏ s,c s)*(∏ t,d t) := by
    have e := Finset.prod_congr (s₁:=univ) rfl (fun j _ ↦ eq i j)
    simp only [prod_mul_distrib,prod_const,card_univ] at e
    rw [←(Equiv.ofBijective (f i) (bf i)).prod_comp c,←(Equiv.ofBijective (g i) (bg i)).prod_comp d]
    exact e
  intro i j; apply (pow_left_inj₀ (pa i).le (pa j).le (Fintype.card_pos (α:=J)).ne').1
  exact mul_right_cancel₀ (prod_pos (fun j _ ↦ pb j)).ne' ((all i).trans (all j).symm)

/-- **Independence on both sides of a reversible two-symbol shuffle forces flat active alphabets.**
Let $I$, $J$, $U$, $V$ be finite alphabets and $E : I \times J \to U \times V$ a bijection
such that, in each fixed input row and in each fixed input column, each output coordinate of
$E$ is injective in the free input. Let $a$ and $b$ be probability mass functions on $I$ and
$J$, and let $c$ and $d$ be nonnegative functions on $U$ and $V$ (no normalization is
assumed) with $a(i)\,b(j) = c(E(i,j)_1)\,d(E(i,j)_2)$ for all $i$ and $j$. Then the positive
supports of $a$, $b$, $c$ and $d$ all have the same size, and each of the four functions is
constant on its positive support. Moreover, for each $i$ with $a(i) > 0$, every $u$ with
$c(u) > 0$ is the first coordinate of $E(i,j)$ for exactly one $j$ with $b(j) > 0$, and every
$v$ with $d(v) > 0$ is the second coordinate of $E(i,j)$ for exactly one $j$ with $b(j) > 0$.
Zeros are allowed in all four tables, and no group operation or ordering of the symbols is
assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, Theorem 6.18, p. 179. Vadhan discusses independence of a seed and extracted output. The
support and probability rigidity of a reversible pair of Latin readings is derived here. -/
theorem rigid {I J U V : Type*} [Fintype I] [Fintype J] [Finite U] [Finite V]
    (E : I × J ≃ U × V)
    (row : ∀ i, Injective (fun j ↦ (E (i, j)).1) ∧ Injective (fun j ↦ (E (i, j)).2))
    (col : ∀ j, Injective (fun i ↦ (E (i, j)).1) ∧ Injective (fun i ↦ (E (i, j)).2))
    (a : I → ℝ) (b : J → ℝ) (c : U → ℝ) (d : V → ℝ)
    (na : ∀ i, 0 ≤ a i) (nb : ∀ j, 0 ≤ b j) (nc : ∀ u, 0 ≤ c u) (nd : ∀ v, 0 ≤ d v)
    (ea : ∑ i, a i = 1) (eb : ∑ j, b j = 1)
    (eq : ∀ i j, a i * b j = c (E (i, j)).1 * d (E (i, j)).2) :
    let P := {i // 0<a i}; let Q := {j // 0<b j}; let S := {u // 0<c u}; let T := {v // 0<d v}
    Nat.card P=Nat.card Q ∧ Nat.card P=Nat.card S ∧ Nat.card P=Nat.card T ∧
    (∀ i j : P,a i=a j) ∧ (∀ i j : Q,b i=b j) ∧ (∀ i j : S,c i=c j) ∧ (∀ i j : T,d i=d j) ∧
    ∀ i : P,(∀ u : S,∃! j : Q,(E (i.val,j.val)).1=u.val) ∧
      (∀ v : T,∃! j : Q,(E (i.val,j.val)).2=v.val) := by
  classical
  let _ := Fintype.ofFinite U
  let _ := Fintype.ofFinite V
  intro P Q S T
  let _ : Nonempty P := activeNonempty a na ea; let _ : Nonempty Q := activeNonempty b nb eb
  have active (i j) : 0<a i ∧ 0<b j ↔ 0<c (E (i,j)).1 ∧ 0<d (E (i,j)).2 := by
    have iffPos (x y : ℝ) (nx : 0≤x) (ny : 0≤y) : 0<x*y ↔ 0<x ∧ 0<y := by
      constructor
      · intro h; obtain ⟨ux,uy⟩ := mul_ne_zero_iff.mp h.ne'
        exact ⟨nx.lt_of_ne' ux,ny.lt_of_ne' uy⟩
      · exact fun h ↦ mul_pos h.1 h.2
    rw [←iffPos _ _ (na i) (nb j),eq,iffPos _ _ (nc _) (nd _)]
  let F := fun (i : P) (j : Q) ↦ (⟨(E (i.val,j.val)).1,((active _ _).1
      ⟨i.property,j.property⟩).1⟩ : S)
  let G := fun (i : P) (j : Q) ↦ (⟨(E (i.val,j.val)).2,((active _ _).1
      ⟨i.property,j.property⟩).2⟩ : T)
  let a' := fun i : P ↦ a i; let b' := fun j : Q ↦ b j
  let c' := fun u : S ↦ c u; let d' := fun v : T ↦ d v
  have rF (i) : Injective (F i) := fun _ _ h ↦ Subtype.ext ((row i).1 (congrArg Subtype.val h))
  have rG (i) : Injective (G i) := fun _ _ h ↦ Subtype.ext ((row i).2 (congrArg Subtype.val h))
  have cF (j) : Injective (fun i ↦ F i j) := fun _ _ h ↦ Subtype.ext ((col j).1 (congrArg
      Subtype.val h))
  have cG (j) : Injective (fun i ↦ G i j) := fun _ _ h ↦ Subtype.ext ((col j).2 (congrArg
      Subtype.val h))
  let L := fun z : P × Q ↦ (F z.1 z.2,G z.1 z.2)
  have onto : Surjective L := by
    rintro ⟨u,v⟩; let z := E.symm (u.val,v.val); have e : E z=(u.val,v.val) := E.apply_symm_apply _
    have positive : 0 < c (E z).1 ∧ 0 < d (E z).2 := by
      rw [e]; exact ⟨u.property,v.property⟩
    have ok := (active z.1 z.2).2 positive
    refine ⟨(⟨z.1,ok.1⟩,⟨z.2,ok.2⟩),Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  obtain ⟨i₀⟩ := (inferInstance : Nonempty P); obtain ⟨j₀⟩ := (inferInstance : Nonempty Q)
  have ij := Fintype.card_le_of_surjective L onto; rw [Fintype.card_prod,Fintype.card_prod] at ij
  have ac := Fintype.card_le_of_injective _ (cF j₀)
  have bd := Fintype.card_le_of_injective _ (rG i₀)
  have bc := Fintype.card_le_of_injective _ (rF i₀)
  have ad := Fintype.card_le_of_injective _ (cG j₀)
  have ip := Fintype.card_pos (α:=P); have jp := Fintype.card_pos (α:=Q)
  have exactC : Fintype.card P=Fintype.card S := by
    apply ac.antisymm
    by_contra! bad
    exact ij.not_gt (Nat.mul_lt_mul_of_lt_of_le bad bd (jp.trans_le bd))
  have exactD : Fintype.card Q=Fintype.card T := by
    rw [←exactC] at ij; exact bd.antisymm ((Nat.le_of_mul_le_mul_left ij ip))
  have pq : Fintype.card P=Fintype.card Q := le_antisymm (ad.trans_eq exactD.symm) (bc.trans_eq
      exactC.symm)
  have bf (i) := (Fintype.bijective_iff_injective_and_card (F i)).2 ⟨rF i,pq.symm.trans exactC⟩
  have bg (i) := (Fintype.bijective_iff_injective_and_card (G i)).2 ⟨rG i,exactD⟩
  have pflat := rowFlat F G bf bg a' b' c' d' (fun i ↦ i.property) (fun j ↦ j.property) (fun i
      j ↦ eq i j)
  have qflat := rowFlat (fun j i ↦ F i j) (fun j i ↦ G i j)
    (fun j ↦ (Fintype.bijective_iff_injective_and_card _).2 ⟨cF j,exactC⟩)
    (fun j ↦ (Fintype.bijective_iff_injective_and_card _).2 ⟨cG j,pq.trans exactD⟩)
    b' a' c' d' (fun j ↦ j.property) (fun i ↦ i.property) (fun j i ↦ by
      simpa only [mul_comm (b' j) (a' i)] using eq i j)
  have uniform (u : S) (v : T) : c' u*d' v=a' i₀*b' j₀ := by
    obtain ⟨⟨i,j⟩,h⟩ := onto (u,v); change (F i j,G i j)=(u,v) at h
    rw [←(Prod.mk.inj h).1,←(Prod.mk.inj h).2]
    exact (eq i j).symm.trans (congrArg₂ _ (pflat i i₀) (qflat j j₀))
  have cc (u z : S) : c' u=c' z := mul_right_cancel₀ (G i₀ j₀).property.ne' ((uniform u (G i₀
      j₀)).trans (uniform z _).symm)
  have dd (v z : T) : d' v=d' z := mul_left_cancel₀ (F i₀ j₀).property.ne' ((uniform (F i₀ j₀)
      v).trans (uniform _ z).symm)
  simp only [Nat.card_eq_fintype_card]; refine ⟨pq,exactC,pq.trans exactD,pflat,qflat,cc,dd,?_⟩
  intro i; constructor
  · intro u
    obtain ⟨j,h⟩ := (bf i).2 u
    exact ⟨j,congrArg Subtype.val h,fun k e ↦ (rF i) ((Subtype.ext e).trans h.symm)⟩
  · intro v
    obtain ⟨j,h⟩ := (bg i).2 v
    exact ⟨j,congrArg Subtype.val h,fun k e ↦ (rG i) ((Subtype.ext e).trans h.symm)⟩

end MathlibExt.Probability.LatinPairSupportRigidity
