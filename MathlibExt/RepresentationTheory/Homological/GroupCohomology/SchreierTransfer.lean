/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
-- AI-assisted original formalization: Avocado; responsible human author: @toskua.
module

public import MathlibExt.GroupTheory.SchreierTransversal
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Schreier transfer in degrees zero and one

Let k be a commutative ring, A a k-linear representation of G, H ≤ G a finite-index subgroup
and T a right transversal. Write tg = a(t,g)r(t,g), with a(t,g) ∈ H and r(t,g) ∈ T. The
degree-zero norm is N_T(x) = ∑ₜ ρ(t⁻¹)x, and the degree-one transfer of c : H → A is
cor_T(c)(g) = ∑ₜ ρ(t⁻¹)c(a(t,g)).

The representative permutation and Schreier factor identity give cor_T(d⁰x) = d⁰(N_T(x)) and
preserve the one-cocycle equation c(h₁h₂) = ρ(h₁)c(h₂) + c(h₁). Thus the chosen-transversal
formula induces a linear map H¹(H,A|H) → H¹(G,A), computed by transferring a cocycle
representative.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]
variable {H : Subgroup G}

/-- **Finite representatives for low-degree transfer**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(N_T\) be the
norm, \(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain
differentials. The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology;
\(\overline L^n_T\) is the map induced by the formula on classes.

\[
|T| = [G:H]<\infty.
\]

Source: derived here.
-/
noncomputable local instance corestrictionRightTransversalFintype
    (T : H.RightTransversal) [H.FiniteIndex] : Fintype (T : Set G) :=
  @Fintype.ofFinite (T : Set G) (T.2.finite_right)

/-- **Degree-zero norm of a right transversal**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(N_T\) be the
norm, \(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain
differentials. The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology;
\(\overline L^n_T\) is the map induced by the formula on classes.

\[
N_T(x) = \sum_{t\in T}\rho(t^{-1})x.
\]

Source: J. S. Milne, *Class Field Theory*, version 4.03 (2020),
Chapter II, Example 1.29, p. 70 (not read; unverified).
-/
noncomputable def corestrictionZero (A : Rep k G)
    (T : H.RightTransversal) [H.FiniteIndex] : A →ₗ[k] A := by
  exact ∑ t : (T : Set G), A.ρ (t : G)⁻¹

/-- **Representative sum for the degree-zero norm**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(N_T\) be the
norm, \(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain
differentials. The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology;
\(\overline L^n_T\) is the map induced by the formula on classes.

\[
N_T(x) = \sum_{t\in T}\rho(t^{-1})x.
\]

Source: derived here.
-/
@[simp]
theorem corestrictionZero_apply (A : Rep k G)
    (T : H.RightTransversal) [H.FiniteIndex] (a : A) :
    corestrictionZero A T a =
      ∑ t : (T : Set G), A.ρ (t : G)⁻¹ a := by
  simp [corestrictionZero]

/-- **Degree-one Schreier cochain transfer**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(N_T\) be the
norm, \(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain
differentials. The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology;
\(\overline L^n_T\) is the map induced by the formula on classes.

\[
L^1_T(c)(g) = \sum_{t\in T}\rho(t^{-1})c(a_T(t, g)).
\]

Source: J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*,
2nd ed., electronic edition 2.3, Chapter I, §5, subsection 4, "Corestriction",
p. 47 (not read; unverified).
-/
noncomputable def corestrictionCochainOne (A : Rep k G)
    (T : H.RightTransversal) [H.FiniteIndex] :
    (H → A) →ₗ[k] (G → A) where
  toFun f g := by
    exact ∑ t : (T : Set G),
      A.ρ (t : G)⁻¹ (f (T.schreierFactor t g))
  map_add' f₁ f₂ := by
    funext g
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r f := by
    funext g
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    rw [Finset.smul_sum]

/-- **Values of the degree-one Schreier transfer**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(N_T\) be the
norm, \(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain
differentials. The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology;
\(\overline L^n_T\) is the map induced by the formula on classes.

\[
L^1_T(c)(g) = \sum_{t\in T}\rho(t^{-1})c(a_T(t, g)).
\]

Source: derived here.
-/
@[simp]
theorem corestrictionCochainOne_apply (A : Rep k G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (f : H → A) (g : G) :
    corestrictionCochainOne A T f g =
      ∑ t : (T : Set G),
        A.ρ (t : G)⁻¹ (f (T.schreierFactor t g)) := by
  rfl

/-- **Transferred degree-zero differential summand**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Let \(N_T\) be the norm, \(L^1_T,L^2_T\) the stated cochain transfers, and
\(d^0,d^1\) the group-cochain differentials. The symbols \(\pi_H,\pi_G\) denote projection of
cocycles to cohomology; \(\overline L^n_T\) is the map induced by the formula on classes.

\[
\rho(t^{-1})(\rho(a_T(t, g))x-x) = \rho(g r_T(t, g)^{-1})x-\rho(t^{-1})x.
\]

Source: derived here.
-/
theorem corestrictionCochainOne_d₀₁_term (A : Rep k G)
    (T : H.RightTransversal) (a : A) (t : (T : Set G)) (g : G) :
    A.ρ (t : G)⁻¹
        ((Rep.res (Subgroup.subtype H) A).ρ (T.schreierFactor t g) a - a) =
      A.ρ (g * (T.schreierRep t g : G)⁻¹) a -
        A.ρ (t : G)⁻¹ a := by
  rw [map_sub]
  congr 1
  change A.ρ (t : G)⁻¹
      (A.ρ (T.schreierFactor t g : G) a) = _
  rw [← mul_apply_eq_comp, ← map_mul,
    T.inv_mul_schreierFactor t g]

/-- **Reindexing the leading norm term by a representative permutation**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(N_T\) be the
norm, \(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain
differentials. The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology;
\(\overline L^n_T\) is the map induced by the formula on classes.

\[
\sum_{t\in T}\rho(g r_T(t, g)^{-1})x = \sum_{t\in T}\rho(g t^{-1})x.
\]

Source: derived here.
-/
theorem sum_rho_mul_schreierRep_inv (A : Rep k G)
    (T : H.RightTransversal) [H.FiniteIndex] (a : A) (g : G) :
    ∑ t : (T : Set G), A.ρ (g * (T.schreierRep t g : G)⁻¹) a =
      ∑ t : (T : Set G), A.ρ (g * (t : G)⁻¹) a :=
  (T.schreierRepEquiv g).sum_comp
    (fun t : (T : Set G) => A.ρ (g * (t : G)⁻¹) a)

/-- **Transfer commutes with the first cochain differential**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(N_T\) be the
norm, \(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain
differentials. The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology;
\(\overline L^n_T\) is the map induced by the formula on classes.

\[
L^1_T(d^0x) = d^0N_T(x).
\]

Source: derived here.
-/
theorem corestrictionCochainOne_d₀₁ (A : Rep k G)
    (T : H.RightTransversal) [H.FiniteIndex] (a : A) :
    corestrictionCochainOne A T
        ((groupCohomology.d₀₁ (Rep.res (Subgroup.subtype H) A)).hom a) =
      (groupCohomology.d₀₁ A).hom (corestrictionZero A T a) := by
  funext g
  rw [corestrictionCochainOne_apply]
  simp only [d₀₁_hom_apply, corestrictionZero_apply]
  change
    (∑ t : (T : Set G),
      A.ρ (t : G)⁻¹
        ((Rep.res (Subgroup.subtype H) A).ρ
          (T.schreierFactor t g) a - a)) =
      A.ρ g (∑ t : (T : Set G), A.ρ (t : G)⁻¹ a) -
        ∑ t : (T : Set G), A.ρ (t : G)⁻¹ a
  have hterms :
      (∑ t : (T : Set G),
        A.ρ (t : G)⁻¹
          ((Rep.res (Subgroup.subtype H) A).ρ
            (T.schreierFactor t g) a - a)) =
        ∑ t : (T : Set G),
          (A.ρ (g * (T.schreierRep t g : G)⁻¹) a -
            A.ρ (t : G)⁻¹ a) := by
    apply Finset.sum_congr rfl
    intro t _
    exact corestrictionCochainOne_d₀₁_term A T a t g
  rw [hterms]
  rw [Finset.sum_sub_distrib, sum_rho_mul_schreierRep_inv]
  rw [map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [← mul_apply_eq_comp, ← map_mul]

/-- **Schreier summand of the one-cocycle equation**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Let \(N_T\) be the norm, \(L^1_T,L^2_T\) the stated cochain transfers, and
\(d^0,d^1\) the group-cochain differentials. The symbols \(\pi_H,\pi_G\) denote projection of
cocycles to cohomology; \(\overline L^n_T\) is the map induced by the formula on classes. Here
\(c\in Z^1(H,A|_H)\).

\[
\rho(t^{-1})c(a_T(t, g_1g_2)) = \rho(g_1r_T(t, g_1)^{-1})c(a_T(r_T(t, g_1),
g_2))+\rho(t^{-1})c(a_T(t, g_1)).
\]

Source: derived here.
-/
theorem corestrictionCochainOne_mul_term (A : Rep k G)
    (T : H.RightTransversal)
    (f : groupCohomology.cocycles₁ (Rep.res (Subgroup.subtype H) A))
    (t : (T : Set G)) (g₁ g₂ : G) :
    A.ρ (t : G)⁻¹ (f (T.schreierFactor t (g₁ * g₂))) =
      A.ρ (g₁ * (T.schreierRep t g₁ : G)⁻¹)
          (f (T.schreierFactor (T.schreierRep t g₁) g₂)) +
        A.ρ (t : G)⁻¹ (f (T.schreierFactor t g₁)) := by
  rw [T.schreierFactor_mul t g₁ g₂]
  have hf := (groupCohomology.mem_cocycles₁_iff f).mp f.property
    (T.schreierFactor t g₁)
    (T.schreierFactor (T.schreierRep t g₁) g₂)
  rw [hf, map_add]
  congr 1
  change A.ρ (t : G)⁻¹
      (A.ρ (T.schreierFactor t g₁ : G)
        (f (T.schreierFactor (T.schreierRep t g₁) g₂))) = _
  rw [← mul_apply_eq_comp, ← map_mul,
    T.inv_mul_schreierFactor t g₁]

/-- **Reindexing the leading one-cocycle sum**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(N_T\) be the
norm, \(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain
differentials. The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology;
\(\overline L^n_T\) is the map induced by the formula on classes.

Let \(f:H\to A\) be any function.

\[
\sum_{t\in T}\rho(g_1r_T(t, g_1)^{-1})f(a_T(r_T(t, g_1), g_2)) = \rho(g_1)L^1_T(f)(g_2).
\]

Source: derived here.
-/
theorem sum_rho_mul_schreierRep_inv_factor (A : Rep k G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (f : H → A) (g₁ g₂ : G) :
    (∑ t : (T : Set G),
      A.ρ (g₁ * (T.schreierRep t g₁ : G)⁻¹)
        (f (T.schreierFactor (T.schreierRep t g₁) g₂))) =
      A.ρ g₁
        (∑ t : (T : Set G),
          A.ρ (t : G)⁻¹ (f (T.schreierFactor t g₂))) := by
  calc
    (∑ t : (T : Set G),
        A.ρ (g₁ * (T.schreierRep t g₁ : G)⁻¹)
          (f (T.schreierFactor (T.schreierRep t g₁) g₂))) =
      ∑ t : (T : Set G),
        A.ρ (g₁ * (t : G)⁻¹) (f (T.schreierFactor t g₂)) :=
      (T.schreierRepEquiv g₁).sum_comp
        (fun t : (T : Set G) =>
          A.ρ (g₁ * (t : G)⁻¹) (f (T.schreierFactor t g₂)))
    _ = ∑ t : (T : Set G),
        A.ρ g₁ (A.ρ (t : G)⁻¹ (f (T.schreierFactor t g₂))) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← mul_apply_eq_comp, ← map_mul]
    _ = A.ρ g₁
        (∑ t : (T : Set G),
          A.ρ (t : G)⁻¹ (f (T.schreierFactor t g₂))) := by
      rw [map_sum]

/-- **Degree-one transfer preserves cocycles**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(N_T\) be the
norm, \(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain
differentials. The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology;
\(\overline L^n_T\) is the map induced by the formula on classes. Here \(c\in Z^1(H,A|_H)\).

\[
c\in Z^1(H, A|_H)\Longrightarrow L^1_T(c)\in Z^1(G, A).
\]

Source: derived here.
-/
theorem corestrictionCochainOne_mem_cocycles₁ (A : Rep k G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (f : groupCohomology.cocycles₁ (Rep.res (Subgroup.subtype H) A)) :
    corestrictionCochainOne A T f ∈ groupCohomology.cocycles₁ A := by
  rw [groupCohomology.mem_cocycles₁_iff]
  intro g₁ g₂
  rw [corestrictionCochainOne_apply,
    corestrictionCochainOne_apply, corestrictionCochainOne_apply]
  have hterms :
      (∑ t : (T : Set G),
        A.ρ (t : G)⁻¹ (f (T.schreierFactor t (g₁ * g₂)))) =
      ∑ t : (T : Set G),
        (A.ρ (g₁ * (T.schreierRep t g₁ : G)⁻¹)
            (f (T.schreierFactor (T.schreierRep t g₁) g₂)) +
          A.ρ (t : G)⁻¹ (f (T.schreierFactor t g₁))) := by
    apply Finset.sum_congr rfl
    intro t _
    exact corestrictionCochainOne_mul_term A T f t g₁ g₂
  rw [hterms, Finset.sum_add_distrib,
    sum_rho_mul_schreierRep_inv_factor]

/-- **Linear transfer map on one-cocycles**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(N_T\) be the
norm, \(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain
differentials. The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology;
\(\overline L^n_T\) is the map induced by the formula on classes. Here \(c\in Z^1(H,A|_H)\).

\[
L^1_T:Z^1(H, A|_H)\longrightarrow Z^1(G, A)\quad\text{is }k\text{-linear}.
\]

Source: J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*,
2nd ed., electronic edition 2.3, Chapter I, §5, subsection 4, "Corestriction",
p. 47 (not read; unverified).
-/
noncomputable def corestrictionCocyclesOne (A : Rep k G)
    (T : H.RightTransversal) [H.FiniteIndex] :
    groupCohomology.cocycles₁ (Rep.res (Subgroup.subtype H) A) →ₗ[k]
      groupCohomology.cocycles₁ A where
  toFun f := ⟨corestrictionCochainOne A T f,
    corestrictionCochainOne_mem_cocycles₁ A T f⟩
  map_add' f₁ f₂ := by
    apply Subtype.ext
    change corestrictionCochainOne A T
        ((f₁ + f₂ : groupCohomology.cocycles₁
          (Rep.res (Subgroup.subtype H) A)) : H → A) = _
    exact map_add (corestrictionCochainOne A T) (f₁ : H → A) (f₂ : H → A)
  map_smul' r f := by
    apply Subtype.ext
    change corestrictionCochainOne A T
        ((r • f : groupCohomology.cocycles₁
          (Rep.res (Subgroup.subtype H) A)) : H → A) = _
    exact map_smul (corestrictionCochainOne A T) r (f : H → A)

/-- **Cochain underlying a transferred one-cocycle**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(N_T\) be the
norm, \(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain
differentials. The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology;
\(\overline L^n_T\) is the map induced by the formula on classes. Here \(c\in Z^1(H,A|_H)\).

\[
L^1_T(c)(g) = \sum_{t\in T}\rho(t^{-1})c(a_T(t, g)).
\]

Source: derived here.
-/
@[simp]
theorem coe_corestrictionCocyclesOne (A : Rep k G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (f : groupCohomology.cocycles₁ (Rep.res (Subgroup.subtype H) A)) :
    (corestrictionCocyclesOne A T f : G → A) =
      corestrictionCochainOne A T f :=
  rfl

/-- **Class of a transferred one-cocycle**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(N_T\) be the
norm, \(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain
differentials. The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology;
\(\overline L^n_T\) is the map induced by the formula on classes. Here \(c\in Z^1(H,A|_H)\).

\[
c\longmapsto\pi_G(L^1_T(c))\in H^1(G, A).
\]

Source: J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*,
2nd ed., electronic edition 2.3, Chapter I, §5, subsection 4, "Corestriction",
p. 47 (not read; unverified).
-/
noncomputable def corestrictionCocycleOneClass (A : Rep k G)
    (T : H.RightTransversal) [H.FiniteIndex] :
    groupCohomology.cocycles₁ (Rep.res (Subgroup.subtype H) A) →ₗ[k]
      groupCohomology.H1 A :=
  (groupCohomology.H1π A).hom.comp (corestrictionCocyclesOne A T)

/-- **Coboundaries vanish under the transferred class map**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(N_T\) be the
norm, \(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain
differentials. The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology;
\(\overline L^n_T\) is the map induced by the formula on classes.

\[
\ker\pi_H\subseteq\ker(\pi_G\circ L^1_T).
\]

Source: derived here.
-/
theorem corestrictionCocycleOneClass_ker (A : Rep k G)
    (T : H.RightTransversal) [H.FiniteIndex] :
    LinearMap.ker
        (groupCohomology.H1π (Rep.res (Subgroup.subtype H) A)).hom ≤
      LinearMap.ker (corestrictionCocycleOneClass A T) := by
  intro f hf
  rw [LinearMap.mem_ker] at hf ⊢
  apply (groupCohomology.H1π_eq_zero_iff _).2
  have hboundary : (f : H → A) ∈
      groupCohomology.coboundaries₁
        (Rep.res (Subgroup.subtype H) A) :=
    (groupCohomology.H1π_eq_zero_iff f).1 hf
  rcases hboundary with ⟨a, ha⟩
  refine ⟨corestrictionZero A T a, ?_⟩
  change (groupCohomology.d₀₁ A).hom (corestrictionZero A T a) =
    corestrictionCochainOne A T f
  rw [← corestrictionCochainOne_d₀₁]
  exact congrArg (corestrictionCochainOne A T) ha

/-- **Degree-one cohomology map of a right transversal**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(N_T\) be the
norm, \(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain
differentials. The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology;
\(\overline L^n_T\) is the map induced by the formula on classes.

\[
\overline L^1_T:H^1(H, A|_H)\longrightarrow H^1(G, A), \qquad[c]\longmapsto[L^1_T(c)].
\]

Source: J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*,
2nd ed., electronic edition 2.3, Chapter I, §5, subsection 4, "Corestriction",
p. 47 (not read; unverified).
-/
noncomputable def corestrictionH1OfRightTransversal (A : Rep k G)
    (T : H.RightTransversal) [H.FiniteIndex] :
    groupCohomology.H1 (Rep.res (Subgroup.subtype H) A) →ₗ[k]
      groupCohomology.H1 A :=
  let q := (LinearMap.ker
      (groupCohomology.H1π (Rep.res (Subgroup.subtype H) A)).hom).liftQ
    (corestrictionCocycleOneClass A T)
    (corestrictionCocycleOneClass_ker A T)
  let e :=
    (groupCohomology.H1π (Rep.res (Subgroup.subtype H) A)).hom
      |>.quotKerEquivOfSurjective
        ((ModuleCat.epi_iff_surjective
          (groupCohomology.H1π (Rep.res (Subgroup.subtype H) A))).1
            inferInstance)
  q.comp e.symm.toLinearMap

/-- **Degree-one transfer on a represented class**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(N_T\) be the
norm, \(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain
differentials. The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology;
\(\overline L^n_T\) is the map induced by the formula on classes. Here \(c\in Z^1(H,A|_H)\).

\[
\overline L^1_T(\pi_H(c)) = \pi_G(L^1_T(c)).
\]

Source: derived here.
-/
@[simp]
theorem corestrictionH1OfRightTransversal_H1π (A : Rep k G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (f : groupCohomology.cocycles₁ (Rep.res (Subgroup.subtype H) A)) :
    corestrictionH1OfRightTransversal A T
        (groupCohomology.H1π (Rep.res (Subgroup.subtype H) A) f) =
      groupCohomology.H1π A (corestrictionCocyclesOne A T f) := by
  change (LinearMap.ker
      (groupCohomology.H1π (Rep.res (Subgroup.subtype H) A)).hom).liftQ
        (corestrictionCocycleOneClass A T)
        (corestrictionCocycleOneClass_ker A T)
        (((groupCohomology.H1π (Rep.res (Subgroup.subtype H) A)).hom
          |>.quotKerEquivOfSurjective
            ((ModuleCat.epi_iff_surjective
              (groupCohomology.H1π
                (Rep.res (Subgroup.subtype H) A))).1 inferInstance)).symm
          (groupCohomology.H1π (Rep.res (Subgroup.subtype H) A) f)) = _
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

end groupCohomology
