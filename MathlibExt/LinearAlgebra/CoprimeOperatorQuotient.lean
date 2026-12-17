/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.LinearAlgebra.CoprimeOperatorImage
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Tactic.Abel

/-!
# Chinese remainder maps for coefficient-linear operator quotients

Let $M$ be an $R$-module, where $R$ may be noncommutative, and let
$\rho:S\to\operatorname{End}_R(M)$ be a representation of a commutative ring.
For coprime $p,q\in S$, the canonical map from the quotient by $\rho(pq)M$ to
the product of the two factor-image quotients is an $R$-linear equivalence.
A Bezout identity gives an explicit inverse, with both round trips computed.

Source: derived here.
-/

@[expose] public section

noncomputable section

namespace LinearMap.CoprimeOperators

universe uR uS uM

variable {R : Type uR} [Ring R] {S : Type uS} [CommRing S]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (ρ : S →+* Module.End R M)

/-- **The original operator-image quotient.** For an $R$-module $M$ and a
representation $\rho:S\to\operatorname{End}_R(M)$, write $Q_p=M/\rho(p)M$.

Source: derived here.
-/
abbrev quotient (p : S) := M ⧸ image ρ p

/-- **The canonical Chinese remainder map.** For a representation
$\rho:S\to\operatorname{End}_R(M)$, send $[x]\in Q_{pq}$ to
$([x]\in Q_p,[x]\in Q_q)$. Product-image containment makes this $R$-linear map
well defined, without a coprimality condition.

Source: derived here.
-/
def quotientMap (p q : S) : quotient ρ (p * q) →ₗ[R] quotient ρ p × quotient ρ q :=
  (image ρ (p * q)).liftQ ((image ρ p).mkQ.prod (image ρ q).mkQ) (by
    intro x hx
    change ((image ρ p).mkQ x, (image ρ q).mkQ x) = (0, 0)
    apply Prod.ext
    · exact Submodule.Quotient.mk_eq_zero.2 ((image_mul_le_inf ρ p q hx).1)
    · exact Submodule.Quotient.mk_eq_zero.2 ((image_mul_le_inf ρ p q hx).2))

/-- **Both original quotient coordinates.** For a representation
$\rho:S\to\operatorname{End}_R(M)$ and $x\in M$, the Chinese remainder map reads
$([x],[x])$ from the original class in $Q_{pq}$.

Source: derived here.
-/
@[simp] theorem quotientMap_mk (p q : S) (x : M) :
    quotientMap ρ p q ((image ρ (p * q)).mkQ x) =
      ((image ρ p).mkQ x, (image ρ q).mkQ x) := rfl

/-- **Injectivity from the actual product-image intersection.** For an
$R$-module $M$, a representation $\rho:S\to\operatorname{End}_R(M)$ and coprime
$p,q\in S$, the canonical map $Q_{pq}\to Q_p\times Q_q$ is injective.

Source: derived here.
-/
theorem quotientMap_injective (p q : S) (h : IsCoprime p q) :
    Function.Injective (quotientMap ρ p q) := by
  apply LinearMap.ker_eq_bot.1
  apply LinearMap.ker_eq_bot'.2
  intro ξ hξ
  obtain ⟨x, rfl⟩ := (image ρ (p * q)).mkQ_surjective ξ
  have hp : (image ρ p).mkQ x = 0 := congrArg Prod.fst hξ
  have hq : (image ρ q).mkQ x = 0 := congrArg Prod.snd hξ
  apply Submodule.Quotient.mk_eq_zero.2
  rw [image_mul_eq_inf ρ p q h]
  exact ⟨Submodule.Quotient.mk_eq_zero.1 hp, Submodule.Quotient.mk_eq_zero.1 hq⟩

/-- **The original first-factor joining map.** For an $R$-module $M$ and a
commutative-ring representation $\rho$, multiplication by $vq$ gives an
$R$-linear map $Q_p\to Q_{pq}$ for any $v\in S$.

Source: derived here.
-/
def joinLeft (p q v : S) : quotient ρ p →ₗ[R] quotient ρ (p * q) :=
  (image ρ p).liftQ ((image ρ (p * q)).mkQ.comp (ρ (v * q))) (by
    rintro x ⟨y, rfl⟩
    change (image ρ (p * q)).mkQ (ρ (v * q) (ρ p y)) = 0
    apply Submodule.Quotient.mk_eq_zero.2
    refine ⟨ρ v y, ?_⟩
    rw [← eval_mul ρ (p * q) v y, ← eval_mul ρ (v * q) p y]
    have hmul : p * q * v = v * q * p := by ring
    rw [hmul])

/-- **The original second-factor joining map.** For an $R$-module $M$ and a
commutative-ring representation $\rho$, multiplication by $up$ gives an
$R$-linear map $Q_q\to Q_{pq}$ for any $u\in S$.

Source: derived here.
-/
def joinRight (p q u : S) : quotient ρ q →ₗ[R] quotient ρ (p * q) :=
  (image ρ q).liftQ ((image ρ (p * q)).mkQ.comp (ρ (u * p))) (by
    rintro x ⟨y, rfl⟩
    change (image ρ (p * q)).mkQ (ρ (u * p) (ρ q y)) = 0
    apply Submodule.Quotient.mk_eq_zero.2
    refine ⟨ρ u y, ?_⟩
    rw [← eval_mul ρ (p * q) u y, ← eval_mul ρ (u * p) q y]
    have hmul : p * q * u = u * p * q := by ring
    rw [hmul])

/-- **The first joining map on original representatives.** For a
representation $\rho$, $[x]\in Q_p$ is sent to $[\rho(vq)x]\in Q_{pq}$.

Source: derived here.
-/
@[simp] theorem joinLeft_mk (p q v : S) (x : M) :
    joinLeft ρ p q v ((image ρ p).mkQ x) =
      (image ρ (p * q)).mkQ (ρ (v * q) x) := rfl

/-- **The second joining map on original representatives.** For a
representation $\rho$, $[y]\in Q_q$ is sent to $[\rho(up)y]\in Q_{pq}$.

Source: derived here.
-/
@[simp] theorem joinRight_mk (p q u : S) (y : M) :
    joinRight ρ p q u ((image ρ q).mkQ y) =
      (image ρ (p * q)).mkQ (ρ (u * p) y) := rfl

/-- **The actual Bezout joining operator.** For a representation $\rho$ and
coefficients $u,v\in S$, join the two quotient classes by
$([x],[y])\mapsto[\rho(vq)x+\rho(up)y]\in Q_{pq}$.

Source: derived here.
-/
def join (p q u v : S) : quotient ρ p × quotient ρ q →ₗ[R] quotient ρ (p * q) :=
  (joinLeft ρ p q v).coprod (joinRight ρ p q u)

/-- **The joining formula on both original classes.** For a representation
$\rho:S\to\operatorname{End}_R(M)$ and $x,y\in M$, the joining operator has
literal representative $\rho(vq)x+\rho(up)y$.

Source: derived here.
-/
@[simp] theorem join_mk (p q u v : S) (x y : M) :
    join ρ p q u v ((image ρ p).mkQ x, (image ρ q).mkQ y) =
      (image ρ (p * q)).mkQ (ρ (v * q) x + ρ (u * p) y) := by
  simp only [join, LinearMap.coprod_apply, joinLeft_mk, joinRight_mk, ← map_add]

/-- **Joining the two readings returns the original quotient class.** For a
representation $\rho$ and an actual Bezout identity $up+vq=1$, joining after
$Q_{pq}\to Q_p\times Q_q$ is the identity on $Q_{pq}$.

Source: derived here.
-/
theorem join_quotientMap (p q u v : S) (h : u * p + v * q = 1)
    (ξ : quotient ρ (p * q)) : join ρ p q u v (quotientMap ρ p q ξ) = ξ := by
  obtain ⟨x, rfl⟩ := (image ρ (p * q)).mkQ_surjective ξ
  rw [quotientMap_mk, join_mk, ← eval_add, add_comm (v * q) (u * p), h, eval_one]

/-- **Reading a joined pair returns both original classes.** For an
$R$-module $M$, a commutative-ring representation $\rho$ and $up+vq=1$, the
canonical map sends the joining operator back to its original input pair.

Source: derived here.
-/
theorem quotientMap_join (p q u v : S) (h : u * p + v * q = 1)
    (ξ : quotient ρ p × quotient ρ q) : quotientMap ρ p q (join ρ p q u v ξ) = ξ := by
  obtain ⟨x, hx⟩ := (image ρ p).mkQ_surjective ξ.1
  obtain ⟨y, hy⟩ := (image ρ q).mkQ_surjective ξ.2
  have hξ : ξ = ((image ρ p).mkQ x, (image ρ q).mkQ y) := Prod.ext hx.symm hy.symm
  rw [hξ, join_mk, quotientMap_mk]
  have hid (z : M) : ρ (v * q) z + ρ (u * p) z = z := by
    rw [← eval_add, add_comm (v * q) (u * p), h, eval_one]
  apply Prod.ext
  · apply sub_eq_zero.mp
    rw [← map_sub]
    apply Submodule.Quotient.mk_eq_zero.2
    refine ⟨ρ u (y - x), ?_⟩
    calc
      ρ p (ρ u (y - x)) = ρ (u * p) (y - x) := by
        rw [eval_comm ρ p u (y - x), ← eval_mul ρ u p (y - x)]
      _ = ρ (u * p) y - ρ (u * p) x := by rw [map_sub]
      _ = (ρ (v * q) x + ρ (u * p) y) -
          (ρ (v * q) x + ρ (u * p) x) := by abel
      _ = (ρ (v * q) x + ρ (u * p) y) - x := by rw [hid]
  · apply sub_eq_zero.mp
    rw [← map_sub]
    apply Submodule.Quotient.mk_eq_zero.2
    refine ⟨ρ v (x - y), ?_⟩
    calc
      ρ q (ρ v (x - y)) = ρ (v * q) (x - y) := by
        rw [eval_comm ρ q v (x - y), ← eval_mul ρ v q (x - y)]
      _ = ρ (v * q) x - ρ (v * q) y := by rw [map_sub]
      _ = (ρ (v * q) x + ρ (u * p) y) -
          (ρ (v * q) y + ρ (u * p) y) := by abel
      _ = (ρ (v * q) x + ρ (u * p) y) - y := by rw [hid]

/-- **Surjectivity from the original Bezout joining operator.** For a
commutative-ring representation $\rho$ and coprime $p,q\in S$, every pair of
factor-image quotient classes comes from an original class in $Q_{pq}$.

Source: derived here.
-/
theorem quotientMap_surjective (p q : S) (h : IsCoprime p q) :
    Function.Surjective (quotientMap ρ p q) := by
  rcases h with ⟨u, v, huv⟩
  intro ξ
  exact ⟨join ρ p q u v ξ, quotientMap_join ρ p q u v huv ξ⟩

end LinearMap.CoprimeOperators
