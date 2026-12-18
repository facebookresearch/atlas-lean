/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Tactic.Ring

/-!
# Images of coprime coefficient-linear operators

Let $M$ be a module over a possibly noncommutative ring $R$, and let
$\rho:S\to\operatorname{End}_R(M)$ be a ring representation of a commutative
ring $S$. A Bezout identity for $p,q\in S$ computes the intersection and sum of
their operator images. The representation is original data; no scalar
extension or exactness condition is needed.

Source: derived here.
-/

@[expose] public section

namespace LinearMap.CoprimeOperators

universe uR uS uM

variable {R : Type uR} [Ring R] {S : Type uS} [CommRing S]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (ρ : S →+* Module.End R M)

/-- **The image of an original coefficient-linear operator.** For an $R$-module
$M$ and a representation $\rho:S\to\operatorname{End}_R(M)$ of a commutative ring,
write $I_p=\rho(p)M$ for $p\in S$.

Source: derived here.
-/
def image (p : S) : Submodule R M := LinearMap.range (ρ p)

/-- **Multiplication acts by composition.** For an original ring representation
$\rho:S\to\operatorname{End}_R(M)$, $p,q\in S$ and $x\in M$, one has
$\rho(pq)x=\rho(p)(\rho(q)x)$.

Source: derived here.
-/
theorem eval_mul (p q : S) (x : M) : ρ (p * q) x = ρ p (ρ q x) := by
  rw [map_mul]
  rfl

/-- **Addition acts by pointwise addition.** For an original representation
$\rho:S\to\operatorname{End}_R(M)$, the operator $\rho(p+q)$ sends $x$ to
$\rho(p)x+\rho(q)x$.

Source: derived here.
-/
theorem eval_add (p q : S) (x : M) : ρ (p + q) x = ρ p x + ρ q x := by
  rw [map_add]
  rfl

/-- **The original unit acts as the identity.** For a ring representation
$\rho:S\to\operatorname{End}_R(M)$ and $x\in M$, $\rho(1)x=x$.

Source: derived here.
-/
@[simp] theorem eval_one (x : M) : ρ 1 x = x := by simp

/-- **Operators in the commutative representation commute.** For
$\rho:S\to\operatorname{End}_R(M)$ with $S$ commutative and $p,q\in S$,
$\rho(p)\rho(q)x=\rho(q)\rho(p)x$. The coefficient ring $R$ may be noncommutative.

Source: derived here.
-/
theorem eval_comm (p q : S) (x : M) : ρ p (ρ q x) = ρ q (ρ p x) := by
  rw [← eval_mul, ← eval_mul, mul_comm p q]

/-- **A Bezout identity gives an actual operator identity.** For an original
representation $\rho:S\to\operatorname{End}_R(M)$ and $up+vq=1$ in the commutative
ring $S$, $\rho(u)\rho(p)x+\rho(v)\rho(q)x=x$ for every $x\in M$.

Source: derived here.
-/
theorem bezout_eval (p q u v : S) (h : u * p + v * q = 1) (x : M) :
    ρ u (ρ p x) + ρ v (ρ q x) = x := by
  rw [← eval_mul, ← eval_mul, ← eval_add, h, eval_one]

/-- **The same Bezout identity with the image factors first.** For a
representation $\rho:S\to\operatorname{End}_R(M)$ and $up+vq=1$,
$\rho(p)\rho(u)x+\rho(q)\rho(v)x=x$ for all $x\in M$.

Source: derived here.
-/
theorem bezout_eval_right (p q u v : S) (h : u * p + v * q = 1) (x : M) :
    ρ p (ρ u x) + ρ q (ρ v x) = x := by
  rw [eval_comm ρ p u x, eval_comm ρ q v x]
  exact bezout_eval ρ p q u v h x

/-- **The product image lies in the first factor image.** For a ring
representation $\rho:S\to\operatorname{End}_R(M)$, $I_{pq}\subseteq I_p$.

Source: derived here.
-/
theorem image_mul_le_left (p q : S) : image ρ (p * q) ≤ image ρ p := by
  rintro x ⟨y, rfl⟩
  exact ⟨ρ q y, (eval_mul ρ p q y).symm⟩

/-- **The product image lies in both factor images.** For a representation
$\rho:S\to\operatorname{End}_R(M)$ of a commutative ring,
$I_{pq}\subseteq I_p\cap I_q$.

Source: derived here.
-/
theorem image_mul_le_inf (p q : S) : image ρ (p * q) ≤ image ρ p ⊓ image ρ q := by
  refine le_inf (image_mul_le_left ρ p q) ?_
  simpa only [mul_comm p q] using image_mul_le_left ρ q p

/-- **Coprime operator images intersect in the product image.** For an
$R$-module $M$, a representation $\rho:S\to\operatorname{End}_R(M)$ of a
commutative ring, and coprime $p,q\in S$, $I_p\cap I_q=I_{pq}$. If
$x=\rho(p)a=\rho(q)b$ and $up+vq=1$, its product-image primitive is
$\rho(u)b+\rho(v)a$.

Source: derived here.
-/
theorem image_mul_eq_inf (p q : S) (h : IsCoprime p q) :
    image ρ (p * q) = image ρ p ⊓ image ρ q := by
  refine le_antisymm (image_mul_le_inf ρ p q) ?_
  rintro x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rcases h with ⟨u, v, huv⟩
  refine ⟨ρ u b + ρ v a, ?_⟩
  have h₁ : p * q * u = u * p * q := by ring
  have h₂ : p * q * v = v * q * p := by ring
  calc
    ρ (p * q) (ρ u b + ρ v a) = ρ (u * p) (ρ q b) + ρ (v * q) (ρ p a) := by
      simp only [map_add, ← eval_mul, h₁, h₂]
    _ = ρ (u * p) x + ρ (v * q) x := by rw [ha, hb]
    _ = x := by rw [← eval_add, huv, eval_one]

/-- **Coprime operator images generate the original module.** For an
$R$-module $M$ and a representation $\rho:S\to\operatorname{End}_R(M)$ of a
commutative ring, coprime $p,q$ satisfy $I_p+I_q=M$. A Bezout identity supplies
both image components of every $x\in M$.

Source: derived here.
-/
theorem image_sup_eq_top (p q : S) (h : IsCoprime p q) :
    image ρ p ⊔ image ρ q = ⊤ := by
  apply top_unique
  intro x _
  rcases h with ⟨u, v, huv⟩
  exact Submodule.mem_sup.2 ⟨ρ p (ρ u x), ⟨ρ u x, rfl⟩,
    ρ q (ρ v x), ⟨ρ v x, rfl⟩, bezout_eval_right ρ p q u v huv x⟩

end LinearMap.CoprimeOperators
