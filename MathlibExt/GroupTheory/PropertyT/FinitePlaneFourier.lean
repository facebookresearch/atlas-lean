/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.PropertyT.LeftTranslate
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import MathlibExt.Analysis.Fourier.ZModAddCharSum
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Fourier decomposition along the image of an additive map of the finite plane

Let `φ : ZMod p × ZMod p → G` turn sums into products. Its image is an abelian subgroup of the
finite group `G`, which acts on functions `G → ℂ` by left translation. With the characters
`v ↦ stdAddChar (planeDot ξ v)` of the plane, `planeDot ξ v = ξ.1 * v.1 + ξ.2 * v.2`, every
function `F : G → ℂ` splits into the components
`planeComponent φ ξ F g = p⁻² * ∑ v, stdAddChar (-planeDot ξ v) * F (φ v * g)`.

* `sum_sq_norm_toLp_planeComponent` (Plancherel): `∑ ξ, ‖planeComponent φ ξ F‖² = ‖F‖²` for the
  `L²` norms;
* `planeComponent_leftTranslate_of_add`: translating by `φ w` multiplies the `ξ`-component by
  `stdAddChar (planeDot ξ w)`;
* `planeComponent_leftTranslate_of_conj`: if `t * φ v = φ (A v) * t` for all `v`, translating by
  `t` maps the `ξ'`-component to the `ξ`-component when `planeDot ξ' (A v) = planeDot ξ v` for all
  `v`.

The orthogonality relation `sum_stdAddChar_planeDot` is the case `ι = Fin 2` of
`MetaMathlibExt.sum_stdAddChar_dot`. Plancherel is proved directly from it, for any `φ` (not
necessarily injective), rather than through a Fourier transform on the dual group.
-/

namespace MathlibExt.GroupTheory.PropertyT

open Finset ComplexConjugate

variable {p : ℕ}

/-- **Dot product on the plane over $\mathbb{Z}/p\mathbb{Z}$.** For $p \in \mathbb{N}$, the map
$(\mathbb{Z}/p\mathbb{Z})^2 \times (\mathbb{Z}/p\mathbb{Z})^2 \to \mathbb{Z}/p\mathbb{Z}$,
$(\xi, v) \mapsto \xi \cdot v = \xi_1 v_1 + \xi_2 v_2$; for $p = 0$, $\mathbb{Z}/0\mathbb{Z}$ is
$\mathbb{Z}$.

Source: defined here. -/
def planeDot (ξ v : ZMod p × ZMod p) : ZMod p :=
  ξ.1 * v.1 + ξ.2 * v.2

theorem planeDot_add (ξ v w : ZMod p × ZMod p) :
    planeDot ξ (v + w) = planeDot ξ v + planeDot ξ w := by
  simp only [planeDot, Prod.fst_add, Prod.snd_add]
  ring

theorem planeDot_sub (ξ v w : ZMod p × ZMod p) :
    planeDot ξ (v - w) = planeDot ξ v - planeDot ξ w := by
  simp only [planeDot, Prod.fst_sub, Prod.snd_sub]
  ring

variable [NeZero p]

/-- **Orthogonality of the characters of the plane.** Let $p$ be a positive integer and
$e_p(a) = \exp(2 \pi i a / p)$ for $a \in \mathbb{Z}/p\mathbb{Z}$. For every
$c \in (\mathbb{Z}/p\mathbb{Z})^2$,
$\sum_{\xi \in (\mathbb{Z}/p\mathbb{Z})^2} e_p(\xi \cdot c)$ equals $p^2$ if $c = 0$ and $0$
otherwise, where $\xi \cdot c = \xi_1 c_1 + \xi_2 c_2$.

This is a direct corollary of the orthogonality of the characters of
$(\mathbb{Z}/N\mathbb{Z})^{\iota}$ for a finite index set $\iota$: the sum
$\sum_{\xi} e_N(\xi \cdot c)$, with $e_N(a) = \exp(2 \pi i a / N)$, is $N^{\lvert \iota \rvert}$
if $c = 0$ and $0$ otherwise. Here
$N = p$ and $\iota$ has two elements, and the vectors are reindexed as pairs. -/
-- Corollary of `MetaMathlibExt.sum_stdAddChar_dot`.
theorem sum_stdAddChar_planeDot (c : ZMod p × ZMod p) :
    ∑ ξ : ZMod p × ZMod p, ZMod.stdAddChar (planeDot ξ c) = if c = 0 then (p : ℂ) ^ 2 else 0 := by
  have h := MetaMathlibExt.sum_stdAddChar_dot (N := p) ![c.1, c.2]
  rw [← (piFinTwoEquiv fun _ => ZMod p).symm.sum_comp] at h
  simp only [Fin.sum_univ_two, Fintype.card_fin, Matrix.cons_val_zero, Matrix.cons_val_one,
    piFinTwoEquiv_symm_apply, Matrix.cons_val_fin_one] at h
  have hc : (![c.1, c.2] = 0) ↔ c = 0 := by
    simp [funext_iff, Fin.forall_fin_two, Prod.ext_iff]
  simp only [hc] at h
  rw [← h]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  simp only [planeDot, mul_comm]
  rfl

variable {G : Type*} [Group G]

/-- **Fourier component along a map of the plane.** Let $p$ be a positive integer,
$e_p(a) = \exp(2 \pi i a / p)$ for $a \in \mathbb{Z}/p\mathbb{Z}$, $G$ a group,
$\varphi : (\mathbb{Z}/p\mathbb{Z})^2 \to G$ a map, $\xi \in (\mathbb{Z}/p\mathbb{Z})^2$ and
$F : G \to \mathbb{C}$. The $\xi$-component of $F$ along $\varphi$ is the function
$F_\xi : G \to \mathbb{C}$ given by

$$F_\xi(g) = p^{-2} \sum_{v \in (\mathbb{Z}/p\mathbb{Z})^2} e_p(-\xi \cdot v)\, F(\varphi(v)\, g),$$

where $\xi \cdot v = \xi_1 v_1 + \xi_2 v_2$.

Source: defined here. -/
noncomputable def planeComponent (φ : ZMod p × ZMod p → G) (ξ : ZMod p × ZMod p) (F : G → ℂ) :
    G → ℂ :=
  fun g => ((p : ℂ) ^ 2)⁻¹ * ∑ v, ZMod.stdAddChar (-planeDot ξ v) * F (φ v * g)

theorem planeComponent_sub (φ : ZMod p × ZMod p → G) (ξ : ZMod p × ZMod p) (F H : G → ℂ) :
    planeComponent φ ξ (F - H) = planeComponent φ ξ F - planeComponent φ ξ H := by
  funext g
  simp [planeComponent, mul_sub, Finset.sum_sub_distrib]

/-- **Fourier components of a translate along an additive map.** Let $p$ be a positive integer,
$e_p(a) = \exp(2 \pi i a / p)$ for $a \in \mathbb{Z}/p\mathbb{Z}$, $G$ a group and
$\varphi : (\mathbb{Z}/p\mathbb{Z})^2 \to G$ with $\varphi(v + w) = \varphi(v) \varphi(w)$ for all
$v, w$. For $F : G \to \mathbb{C}$ and $\xi$ in the plane, let $F_\xi$ be the $\xi$-component
$F_\xi(g) = p^{-2} \sum_{v} e_p(-\xi \cdot v)\, F(\varphi(v)\, g)$, where
$\xi \cdot v = \xi_1 v_1 + \xi_2 v_2$. Then for all $\xi, w \in (\mathbb{Z}/p\mathbb{Z})^2$, the
$\xi$-component of the left translate $g \mapsto F(\varphi(w)\, g)$ is
$e_p(\xi \cdot w)\, F_\xi$. -/
theorem planeComponent_leftTranslate_of_add (φ : ZMod p × ZMod p → G)
    (hφ : ∀ v w, φ (v + w) = φ v * φ w) (ξ w : ZMod p × ZMod p) (F : G → ℂ) :
    planeComponent φ ξ (leftTranslate (φ w) F) =
      ZMod.stdAddChar (planeDot ξ w) • planeComponent φ ξ F := by
  funext g
  simp only [planeComponent, leftTranslate_apply, Pi.smul_apply, smul_eq_mul]
  have : ∑ v, ZMod.stdAddChar (-planeDot ξ v) * F (φ w * (φ v * g)) =
      ∑ v, ZMod.stdAddChar (planeDot ξ w) * (ZMod.stdAddChar (-planeDot ξ v) * F (φ v * g)) := by
    rw [← Equiv.sum_comp (Equiv.subRight w)]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Equiv.subRight_apply]
    have hv : φ w * (φ (v - w) * g) = φ v * g := by
      rw [← mul_assoc, ← hφ, add_sub_cancel]
    rw [hv, planeDot_sub, neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  rw [this, ← Finset.mul_sum]
  ring

/-- **Fourier components of a translate by a conjugating element.** Let $p$ be a positive integer,
$e_p(a) = \exp(2 \pi i a / p)$ for $a \in \mathbb{Z}/p\mathbb{Z}$, $G$ a group,
$\varphi : (\mathbb{Z}/p\mathbb{Z})^2 \to G$ a map, and for $F : G \to \mathbb{C}$ and $\xi$ in
the plane let $F_\xi$ be the $\xi$-component
$F_\xi(g) = p^{-2} \sum_{v} e_p(-\xi \cdot v)\, F(\varphi(v)\, g)$, where
$\xi \cdot v = \xi_1 v_1 + \xi_2 v_2$. Let $t \in G$, $A$ a bijection of
$(\mathbb{Z}/p\mathbb{Z})^2$ with $t\, \varphi(v) = \varphi(A v)\, t$ for all $v$, and $\xi, \xi'$
points of the plane with $\xi' \cdot A v = \xi \cdot v$ for all $v$. Then for every
$F : G \to \mathbb{C}$, the $\xi$-component of the left translate $g \mapsto F(t g)$ is the left
translate $g \mapsto F_{\xi'}(t g)$ of the $\xi'$-component of $F$. -/
theorem planeComponent_leftTranslate_of_conj (φ : ZMod p × ZMod p → G) (t : G)
    (A : ZMod p × ZMod p ≃ ZMod p × ZMod p) (ht : ∀ v, t * φ v = φ (A v) * t)
    (ξ ξ' : ZMod p × ZMod p) (hdot : ∀ v, planeDot ξ' (A v) = planeDot ξ v) (F : G → ℂ) :
    planeComponent φ ξ (leftTranslate t F) = leftTranslate t (planeComponent φ ξ' F) := by
  funext g
  simp only [planeComponent, leftTranslate_apply]
  have : ∑ v, ZMod.stdAddChar (-planeDot ξ v) * F (t * (φ v * g)) =
      ∑ u, ZMod.stdAddChar (-planeDot ξ' u) * F (φ u * (t * g)) := by
    refine Fintype.sum_equiv A _ _ fun v => ?_
    rw [hdot, ← mul_assoc, ← mul_assoc, ht]
  rw [this]

/-- Parseval on the plane: for `u : ZMod p × ZMod p → ℂ`,
$\sum_\xi \lvert \sum_v \overline{\chi_\xi(v)} u(v) \rvert^2 = p^2 \sum_v \lvert u(v) \rvert^2$. -/
private theorem sum_sq_norm_fourier (u : ZMod p × ZMod p → ℂ) :
    ∑ ξ : ZMod p × ZMod p, ‖∑ v, ZMod.stdAddChar (-planeDot ξ v) * u v‖ ^ 2 =
      (p : ℝ) ^ 2 * ∑ v, ‖u v‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj']
  have key : ∀ ξ : ZMod p × ZMod p,
      (∑ v, ZMod.stdAddChar (-planeDot ξ v) * u v) *
          conj (∑ v, ZMod.stdAddChar (-planeDot ξ v) * u v) =
        ∑ v, ∑ w, ZMod.stdAddChar (planeDot ξ (w - v)) * (u v * conj (u w)) := by
    intro ξ
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, ← AddChar.map_neg_eq_conj, neg_neg, planeDot_sub, sub_eq_add_neg,
      AddChar.map_add_eq_mul]
    ring
  simp only [key]
  rw [Finset.sum_comm]
  simp only [fun v => Finset.sum_comm (s := (univ : Finset (ZMod p × ZMod p)))
    (t := (univ : Finset (ZMod p × ZMod p)))
    (f := fun ξ w => ZMod.stdAddChar (planeDot ξ (w - v)) * (u v * conj (u w))),
    ← Finset.sum_mul, sum_stdAddChar_planeDot, sub_eq_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]

variable [Fintype G]

/-- **Plancherel formula along a map of the plane.** Let $p$ be a positive integer,
$e_p(a) = \exp(2 \pi i a / p)$ for $a \in \mathbb{Z}/p\mathbb{Z}$, $G$ a finite group,
$\varphi : (\mathbb{Z}/p\mathbb{Z})^2 \to G$ any map and $F : G \to \mathbb{C}$. For $\xi$ in the
plane let $F_\xi(g) = p^{-2} \sum_{v} e_p(-\xi \cdot v)\, F(\varphi(v)\, g)$, where
$\xi \cdot v = \xi_1 v_1 + \xi_2 v_2$. Then

$$\sum_{\xi \in (\mathbb{Z}/p\mathbb{Z})^2} \Vert F_\xi \Vert_2^2 = \Vert F \Vert_2^2,$$

where $\lVert H \rVert_2^2 = \sum_{g \in G} \lvert H(g) \rvert^2$. -/
theorem sum_sq_norm_toLp_planeComponent (φ : ZMod p × ZMod p → G) (F : G → ℂ) :
    ∑ ξ, ‖WithLp.toLp 2 (planeComponent φ ξ F)‖ ^ 2 = ‖WithLp.toLp 2 F‖ ^ 2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [PiLp.norm_sq_eq_of_L2, planeComponent]
  rw [Finset.sum_comm]
  have hg : ∀ g, ∑ ξ : ZMod p × ZMod p,
      ‖((p : ℂ) ^ 2)⁻¹ * ∑ v, ZMod.stdAddChar (-planeDot ξ v) * F (φ v * g)‖ ^ 2 =
        ((p : ℝ) ^ 2)⁻¹ * ∑ v, ‖F (φ v * g)‖ ^ 2 := by
    intro g
    simp only [norm_mul, mul_pow, norm_inv, norm_pow, Complex.norm_natCast]
    rw [← Finset.mul_sum, sum_sq_norm_fourier (fun v => F (φ v * g))]
    field_simp
  simp only [hg, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hv : ∀ v : ZMod p × ZMod p, ∑ g, ‖F (φ v * g)‖ ^ 2 = ∑ g, ‖F g‖ ^ 2 := fun v =>
    Equiv.sum_comp (Equiv.mulLeft (φ v)) (fun g => ‖F g‖ ^ 2)
  simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  push_cast
  field_simp

end MathlibExt.GroupTheory.PropertyT

end
