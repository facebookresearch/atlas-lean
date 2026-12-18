/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.LinearAlgebra.FiniteCoprimeOperatorProduct
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Actual finite Chinese remainder maps of coefficient-linear operators

For an $R$-module $M$, where $R$ may be noncommutative, and a commutative-ring
representation $\rho:S\to\operatorname{End}_R(M)$, a finite family $p_i$
defines the original quotient map from $M/\rho(\prod_i p_i)M$ to the native
finite product of the quotients $M/\rho(p_i)M$. Pairwise coprimality proves
injectivity and surjectivity. The latter is constructed recursively from the
original binary Bezout joining map, including the empty finite family.

Source: derived here.
-/

@[expose] public section

noncomputable section

namespace LinearMap.CoprimeOperators

universe uR uS uM

variable {R : Type uR} [Ring R] {S : Type uS} [CommRing S]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (ρ : S →+* Module.End R M)

/-- **Every original finite product image lies in every factor image.** For
an original representation $\rho$ and $p:\operatorname{Fin}(n)\to S$, the
product operator factors through each actual $p_i$.

Source: derived here.
-/
theorem finiteProduct_image_le {n : ℕ} (p : Fin n → S) (i : Fin n) :
    image ρ (∏ j, p j) ≤ image ρ (p i) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
      rw [Fin.prod_univ_succAbove p i]
      exact image_mul_le_left ρ (p i) (∏ j : Fin n, p (i.succAbove j))

/-- **The original finite Chinese remainder map.** For a representation
$\rho:S\to\operatorname{End}_R(M)$ and a finite family $p_i$, read all actual
classes $[x]_{p_i}$ from the original product-image quotient class $[x]$.

Source: derived here.
-/
def finiteQuotientMap {n : ℕ} (p : Fin n → S) :
    quotient ρ (∏ i, p i) →ₗ[R] ((i : Fin n) → quotient ρ (p i)) :=
  (image ρ (∏ i, p i)).liftQ (LinearMap.pi (fun i => (image ρ (p i)).mkQ)) (by
    intro x hx
    change (fun i => (image ρ (p i)).mkQ x) = 0
    funext i
    exact Submodule.Quotient.mk_eq_zero.2 (finiteProduct_image_le ρ p i hx))

/-- **Every finite reading retains the original representative.** For a
representation $\rho$, finite labels $p_i$ and $x\in M$, the $i$th component
of the finite Chinese remainder map is the original class $[x]_{p_i}$.

Source: derived here.
-/
@[simp] theorem finiteQuotientMap_mk {n : ℕ} (p : Fin n → S) (x : M) (i : Fin n) :
    finiteQuotientMap ρ p ((image ρ (∏ j, p j)).mkQ x) i =
      (image ρ (p i)).mkQ x := rfl

/-- **The finite Chinese remainder map is injective for pairwise-coprime
labels.** For an original representation $\rho$ and a finite pairwise-coprime
family, the product image equals the intersection of all actual factor images.

Source: derived here.
-/
theorem finiteQuotientMap_injective {n : ℕ} (p : Fin n → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j))) :
    Function.Injective (finiteQuotientMap ρ p) := by
  apply LinearMap.ker_eq_bot.1
  apply LinearMap.ker_eq_bot'.2
  intro ξ hξ
  obtain ⟨x, rfl⟩ := (image ρ (∏ i, p i)).mkQ_surjective ξ
  apply Submodule.Quotient.mk_eq_zero.2
  apply (mem_image_product ρ p Finset.univ (fun i _ j _ hij => h hij) x).2
  intro i _
  exact Submodule.Quotient.mk_eq_zero.1 (congrFun hξ i)

/-- **Pairwise coprimality passes to the actual tail labels.** For original
labels on $\operatorname{Fin}(n+1)$, the labels at successor indices form a
pairwise-coprime family on $\operatorname{Fin}(n)$.

Source: derived here.
-/
theorem pairwise_tail {n : ℕ} (p : Fin (n + 1) → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j))) :
    Pairwise (fun i j : Fin n => IsCoprime (p i.succ) (p j.succ)) := by
  intro i j hij
  apply h
  intro he
  exact hij (Fin.succ_injective he)

/-- **The first label is coprime to the actual finite tail product.** For
pairwise-coprime labels on $\operatorname{Fin}(n+1)$, $p_0$ is coprime to the
product of all successor-index labels.

Source: derived here.
-/
theorem first_coprime_tail_product {n : ℕ} (p : Fin (n + 1) → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j))) :
    IsCoprime (p 0) (∏ j : Fin n, p j.succ) := by
  apply IsCoprime.prod_right
  intro j _
  apply h
  exact fun he => Fin.succ_ne_zero j he.symm

/-- **The original finite map is surjective by recursive Bezout joining.**
For an original representation $\rho$ and finite pairwise-coprime labels, first
lift the tail readings and then join the first reading with that actual tail
class using the original binary map. Every requested finite reading is retained.

Source: derived here.
-/
theorem finiteQuotientMap_surjective {n : ℕ} (p : Fin n → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j))) :
    Function.Surjective (finiteQuotientMap ρ p) := by
  induction n generalizing p with
  | zero =>
      intro ξ
      refine ⟨0, ?_⟩
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      intro ξ
      obtain ⟨η, hη⟩ := ih (fun j => p j.succ) (pairwise_tail p h) (fun j => ξ j.succ)
      obtain ⟨ζ, hζ⟩ := quotientMap_surjective ρ (p 0) (∏ j : Fin n, p j.succ)
        (first_coprime_tail_product p h) (ξ 0, η)
      obtain ⟨x, hx⟩ := (image ρ (p 0 * ∏ j : Fin n, p j.succ)).mkQ_surjective ζ
      rw [← hx, quotientMap_mk] at hζ
      refine ⟨(image ρ (∏ i, p i)).mkQ x, ?_⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact congrArg Prod.fst hζ
      · have hh := congrArg
          (fun v => finiteQuotientMap ρ (fun k : Fin n => p k.succ) v j)
          (congrArg Prod.snd hζ)
        rw [hη] at hh
        exact hh

end LinearMap.CoprimeOperators
