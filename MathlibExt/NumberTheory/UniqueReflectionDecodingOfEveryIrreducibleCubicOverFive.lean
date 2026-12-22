/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Unique reflection reconstruction of every irreducible cubic over five -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def ev (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) (x : ZMod 5) : ZMod 5 :=
  ((f.1 * x + f.2.1) * x + f.2.2.1) * x + f.2.2.2

private noncomputable def poly (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :
    Polynomial (ZMod 5) :=
  Polynomial.C f.1 * Polynomial.X ^ 3 + Polynomial.C f.2.1 * Polynomial.X ^ 2 +
      Polynomial.C f.2.2.1 * Polynomial.X +
    Polynomial.C f.2.2.2

private def cub : Finset (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
  univ.filter (fun f ↦ f.1 ≠ 0)

private def irr (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : Bool :=
  (List.finRange 5).all (fun i ↦ ev f i.val != 0)

private def H : Finset (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
  cub.filter (fun f ↦ irr f = true)

private def params : Finset (Finset (ZMod 5) × ZMod 5 × ZMod 5) :=
  ((univ : Finset (ZMod 5)).powersetCard 2).product ((univ.erase 0).product (univ.erase 0))

private def axis (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) (r : ZMod 5) : Bool :=
  (List.finRange 5).all (fun k ↦ (ev f (2 * r - (k.val : ZMod 5))) ^ 2 == (ev f k.val) ^ 2)

private def center (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : ZMod 5 :=
  (((List.range 5).find? (fun r : ℕ ↦ axis f (r : ZMod 5))).getD 0 : ℕ)

private def anti (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : Finset (ZMod 5) :=
  univ.filter (fun x ↦ ev f (2 * center f - x) = -ev f x)

private def recover (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :
    Finset (ZMod 5) × ZMod 5 × ZMod 5 :=
  (anti f, f.1, f.2.1 - 2 * center f * f.1)

private noncomputable def build (t : Finset (ZMod 5) × ZMod 5 × ZMod 5) :
    Polynomial (ZMod 5) :=
  Polynomial.C t.2.1 * (∏ y ∈ t.1ᶜ, (Polynomial.X - Polynomial.C y)) +
    Polynomial.C t.2.2 * (∏ y ∈ t.1, (Polynomial.X - Polynomial.C y))

private def atX (t : Finset (ZMod 5) × ZMod 5 × ZMod 5) (x : ZMod 5) : ZMod 5 :=
  t.2.1 * (∏ y ∈ t.1ᶜ, (x - y)) + t.2.2 * (∏ y ∈ t.1, (x - y))

private instance primeFive : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private theorem evEq (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) (x : ZMod 5) :
    (poly f).eval x = ev f x := by simp [poly, ev]; ring

private theorem ir {f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5} (h : f ∈ cub) :
    Irreducible (poly f) ↔ irr f = true := by
  have dg : (poly f).natDegree = 3 := Polynomial.natDegree_cubic (mem_filter.mp h).2
  have nz : poly f ≠ 0 := by intro e; rw [e, Polynomial.natDegree_zero] at dg; omega
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem];
  simp only [irr, List.all_eq_true, List.mem_finRange, true_implies, bne_iff_ne]; constructor
  · intro q i e; exact q _ ((Polynomial.mem_roots nz).mpr ((evEq f _).trans e))
  · intro q x hx; have v := (Polynomial.mem_roots nz).mp hx; change (poly f).eval x = 0 at v;
    rw [evEq] at v; exact q ⟨x.val, ZMod.val_lt x⟩ (by simpa using v)

private theorem sizeH : H.card = 160 := by decide +kernel

private theorem sizeS : params.card = 160 := by decide +kernel

private theorem valid : ∀ f ∈ H, recover f ∈ params := by decide +kernel

private theorem axisResult :
    ∀ f ∈ H, axis f (center f) = true ∧ ∀ r : ZMod 5, axis f r = true → r = center f := by
  decide +kernel

private theorem evalCheck : ∀ f ∈ H, ∀ x : ZMod 5, atX (recover f) x = ev f x := by
  decide +kernel

private theorem atEq (t : Finset (ZMod 5) × ZMod 5 × ZMod 5) (x : ZMod 5) :
    (build t).eval x = atX t x := by simp [build, atX, Polynomial.eval_prod]

private theorem degreeB (t : Finset (ZMod 5) × ZMod 5 × ZMod 5) (ht : t ∈ params) :
    (build t).natDegree ≤ 3 := by
  have h := mem_product.mp ht; have e := mem_powersetCard.mp h.1;
  have k : (t.1ᶜ).card = 3 := by rw [Finset.card_compl, e.2]; decide
  apply (Polynomial.natDegree_add_le _ _).trans;
  apply max_le <;> apply (Polynomial.natDegree_C_mul_le _ _).trans <;>
      apply (Polynomial.natDegree_prod_le _ _).trans <;>
    simp [k, e.2]

private theorem reconstruction (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) (hf : f ∈ H) :
    build (recover f) = poly f := by
  apply sub_eq_zero.mp; apply Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero univ
  · have d :=
      (Polynomial.natDegree_sub_le (build (recover f)) (poly f)).trans
        (max_le (degreeB _ (valid _ hf))
          (le_of_eq (Polynomial.natDegree_cubic ((mem_filter.mp (mem_filter.mp hf).1).2))))
    apply lt_of_le_of_lt (Polynomial.natDegree_le_iff_degree_le.mp d);
    change (3 : WithBot ℕ) < (5 : WithBot ℕ); decide
  · intro x _; rw [Polynomial.eval_sub, atEq, evEq, evalCheck _ hf, sub_self]

private theorem polyInj : Function.Injective poly := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  have z (k : ℕ) := congrArg (fun f : Polynomial (ZMod 5) ↦ f.coeff k) h
  have A := z 3; have B := z 2; have C := z 1; have D := z 0
  simp [poly, Polynomial.coeff_C] at A B C D
  simp [A, B, C, D]

private theorem emb : Set.InjOn recover H := by
  intro f hf g hg e; apply polyInj
  rw [← reconstruction _ hf, ← reconstruction _ hg, e]

private theorem cover : H.image recover = params := by
  apply
    Finset.eq_of_subset_of_card_le
      (by intro t ht; obtain ⟨f, hf, rfl⟩ := mem_image.mp ht; exact valid _ hf)
  rw [Finset.card_image_of_injOn emb, sizeH, sizeS]

private theorem bij : Set.BijOn recover H params := by
  refine ⟨valid, emb, ?_⟩; intro t ht
  have u : t ∈ H.image recover := cover.symm ▸ ht; exact mem_image.mp u

private theorem facts :
    H.card = 160 ∧
      params.card = 160 ∧
        H.image recover = params ∧
          (∀ f ∈ H, axis f (center f) = true ∧ ∀ r : ZMod 5, axis f r = true → r = center f) ∧
            (∀ r : ZMod 5, (H.filter (fun f ↦ center f = r)).card = 32) ∧
              (center (2, 4, 0, 1) = 4 ∧
                recover (2, 4, 0, 1) = ({ 1, 2 }, 2, 3) ∧
                  center (2, 4, 0, 2) = 3 ∧ recover (2, 4, 0, 2) = ({0, 1}, 2, 2)) :=
  ⟨sizeH, sizeS, cover, axisResult, by decide +kernel, by decide +kernel⟩

/-- **Unique reflection reconstruction of every irreducible cubic over five**

Let $h=aX^3+bX^2+cX+d$ over $\mathbb F_5$ with $a\ne0$. For each irreducible $h$ there
is exactly one $r$ with $h(2r-x)^2=h(x)^2$ for all $x$. Put
$Z=\{x:h(2r-x)=-h(x)\}$, $s=a$ and $t=b-2ra$. This gives a bijection with choices
of a two-element $Z$ and two nonzero scalars $s,t$. The inverse is the polynomial
$s\prod_{y\notin Z}(X-y)+t\prod_{z\in Z}(X-z)$. Of the 160 irreducible cubics exactly
32 have each center. For $2X^3-X^2+1$ the data $(r,Z,s,t)$ are $(4,\{1,2\},2,3)$;
for $2X^3-X^2+2$ they are $(3,\{0,1\},2,2)$.

Source: Hendrik Lenstra, [Irreducible cubics modulo five](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/2010a/cubics.pdf#page=2),
pp. 817–821, the bijection and Figure 2. The count by center is derived here. -/
public theorem unique_reflection_reconstruction_of_every_irreducible_cubic_over_five :
    let ev (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) (x : ZMod 5) : ZMod 5 :=
      ((f.1 * x + f.2.1) * x + f.2.2.1) * x + f.2.2.2
    let poly (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : Polynomial (ZMod 5) :=
      Polynomial.C f.1 * Polynomial.X ^ 3 + Polynomial.C f.2.1 * Polynomial.X ^ 2 +
          Polynomial.C f.2.2.1 * Polynomial.X +
        Polynomial.C f.2.2.2
    let cub : Finset (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) := univ.filter (fun f ↦ f.1 ≠ 0)
    let irr (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : Bool :=
      (List.finRange 5).all (fun i ↦ ev f i.val != 0)
    let H : Finset (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) := cub.filter (fun f ↦ irr f = true)
    let params : Finset (Finset (ZMod 5) × ZMod 5 × ZMod 5) :=
      ((univ : Finset (ZMod 5)).powersetCard 2).product
        ((univ.erase 0).product (univ.erase 0))
    let axis (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) (r : ZMod 5) : Bool :=
      (List.finRange 5).all
        (fun k ↦ (ev f (2 * r - (k.val : ZMod 5))) ^ 2 == (ev f k.val) ^ 2)
    let center (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : ZMod 5 :=
      (((List.range 5).find? (fun r : ℕ ↦ axis f (r : ZMod 5))).getD 0 : ℕ)
    let anti (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : Finset (ZMod 5) :=
      univ.filter (fun x ↦ ev f (2 * center f - x) = -ev f x)
    let recover (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : Finset (ZMod 5) × ZMod 5 × ZMod 5 :=
      (anti f, f.1, f.2.1 - 2 * center f * f.1)
    let build (t : Finset (ZMod 5) × ZMod 5 × ZMod 5) : Polynomial (ZMod 5) :=
      Polynomial.C t.2.1 * (∏ y ∈ t.1ᶜ, (Polynomial.X - Polynomial.C y)) +
        Polynomial.C t.2.2 * (∏ y ∈ t.1, (Polynomial.X - Polynomial.C y))
    let _atX (t : Finset (ZMod 5) × ZMod 5 × ZMod 5) (x : ZMod 5) : ZMod 5 :=
      t.2.1 * (∏ y ∈ t.1ᶜ, (x - y)) + t.2.2 * (∏ y ∈ t.1, (x - y))
    (H.card = 160 ∧
        params.card = 160 ∧
          H.image recover = params ∧
            (∀ f ∈ H,
                axis f (center f) = true ∧ ∀ r : ZMod 5, axis f r = true → r = center f) ∧
              (∀ r : ZMod 5, (H.filter (fun f ↦ center f = r)).card = 32) ∧
                (center (2, 4, 0, 1) = 4 ∧
                  recover (2, 4, 0, 1) = ({ 1, 2 }, 2, 3) ∧
                    center (2, 4, 0, 2) = 3 ∧ recover (2, 4, 0, 2) = ({0, 1}, 2, 2))) ∧
      (∀ f, f ∈ H ↔ f ∈ cub ∧ Irreducible (poly f)) ∧
        Set.BijOn recover H params ∧ ∀ f ∈ H, build (recover f) = poly f := by
  intro ev poly cub irr H params axis center anti recover build _atX
  refine ⟨facts, ?_, bij, reconstruction⟩; intro f; change f ∈ MetaMathlibExt.H ↔ _;
  change f ∈ Finset.filter _ MetaMathlibExt.cub ↔ _; constructor
  · intro h; obtain ⟨u, v⟩ := mem_filter.mp h; exact ⟨u, (ir u).mpr v⟩
  · rintro ⟨u, v⟩; exact mem_filter.mpr ⟨u, (ir u).mp v⟩

end MetaMathlibExt
