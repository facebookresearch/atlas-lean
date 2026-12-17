/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua, Avocado
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransfer

/-!
# The explicit boundary comparing degree-one transfers

Two right transversals T and U match by their right cosets. Write t = c(t)u(t) with c(t) ∈ H
and u(t) ∈ U. Matching commutes with right multiplication, and the Schreier factors satisfy
a_T(t,g)c(r_T(t,g)) = c(t)a_U(u(t),g).

For finite-index H and an H-one-cocycle z with coefficients in a G-representation, set B⁰(z) =
∑ₜ ρ(t⁻¹)z(c(t)). Then cor_T¹(z) − cor_U¹(z) = d⁰(−B⁰(z)). Thus both transferred cocycles have
the same class in H¹(G,A), and the chosen degree-one cohomology maps agree.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace Subgroup.RightTransversal

universe u

variable {G : Type u} [Group G] {H : Subgroup G}

/-- **Matching representative in another right transversal**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Let \(U\) be another right transversal and write \(t=b_{T,U}(t)q_{T,U}(t)\),
with \(b_{T,U}(t)\in H\) and \(q_{T,U}(t)\in U\). In formulas abbreviate these maps to
\(b,q\). Put \(B_{T,U}(c)=\sum_{t\in T}\rho(t^{-1})c(b_{T,U}(t))\). Let \(N_T\) be the norm,
\(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain differentials.
The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology; \(\overline L^n_T\)
is the map induced by the formula on classes.

\[
q_{T, U}(t) = \text{the representative in }U\text{ of }Ht.
\]

Source: J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*,
2nd ed., electronic edition 2.3, Chapter I, §5, subsection 4, "Corestriction",
p. 47 (not read; unverified).
-/
noncomputable def changeRep (T U : H.RightTransversal)
    (t : (T : Set G)) : (U : Set G) :=
  (U.2.equiv (t : G)).2

/-- **Subgroup factor comparing two representatives**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Let \(U\) be another right transversal and write \(t=b_{T,U}(t)q_{T,U}(t)\),
with \(b_{T,U}(t)\in H\) and \(q_{T,U}(t)\in U\). In formulas abbreviate these maps to
\(b,q\). Put \(B_{T,U}(c)=\sum_{t\in T}\rho(t^{-1})c(b_{T,U}(t))\). Let \(N_T\) be the norm,
\(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain differentials.
The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology; \(\overline L^n_T\)
is the map induced by the formula on classes.

\[
t = b_{T, U}(t)q_{T, U}(t), \qquad b_{T, U}(t)\in H.
\]

Source: J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*,
2nd ed., electronic edition 2.3, Chapter I, §5, subsection 4, "Corestriction",
p. 47 (not read; unverified).
-/
noncomputable def changeFactor (T U : H.RightTransversal)
    (t : (T : Set G)) : H :=
  (U.2.equiv (t : G)).1

/-- **Change-of-representative decomposition**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Let \(U\) be another right transversal and write \(t=b_{T,U}(t)q_{T,U}(t)\),
with \(b_{T,U}(t)\in H\) and \(q_{T,U}(t)\in U\). In formulas abbreviate these maps to
\(b,q\). Put \(B_{T,U}(c)=\sum_{t\in T}\rho(t^{-1})c(b_{T,U}(t))\). Let \(N_T\) be the norm,
\(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain differentials.
The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology; \(\overline L^n_T\)
is the map induced by the formula on classes.

\[
b_{T, U}(t)q_{T, U}(t) = t.
\]

Source: derived here.
-/
theorem changeFactor_mul_changeRep (T U : H.RightTransversal)
    (t : (T : Set G)) :
    (changeFactor T U t : G) * (changeRep T U t : G) = (t : G) :=
  U.2.equiv_fst_mul_equiv_snd (t : G)

/-- **Inverse identity for representative change**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Let \(U\) be another right transversal and write \(t=b_{T,U}(t)q_{T,U}(t)\),
with \(b_{T,U}(t)\in H\) and \(q_{T,U}(t)\in U\). In formulas abbreviate these maps to
\(b,q\). Put \(B_{T,U}(c)=\sum_{t\in T}\rho(t^{-1})c(b_{T,U}(t))\). Let \(N_T\) be the norm,
\(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain differentials.
The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology; \(\overline L^n_T\)
is the map induced by the formula on classes.

\[
t^{-1}b_{T, U}(t) = q_{T, U}(t)^{-1}.
\]

Source: derived here.
-/
theorem inv_mul_changeFactor (T U : H.RightTransversal)
    (t : (T : Set G)) :
    (t : G)⁻¹ * (changeFactor T U t : G) =
      (changeRep T U t : G)⁻¹ := by
  rw [← changeFactor_mul_changeRep T U t]
  group

/-- **Right-coset matching equivalence of transversals**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Let \(U\) be another right transversal and write \(t=b_{T,U}(t)q_{T,U}(t)\),
with \(b_{T,U}(t)\in H\) and \(q_{T,U}(t)\in U\). In formulas abbreviate these maps to
\(b,q\). Put \(B_{T,U}(c)=\sum_{t\in T}\rho(t^{-1})c(b_{T,U}(t))\). Let \(N_T\) be the norm,
\(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain differentials.
The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology; \(\overline L^n_T\)
is the map induced by the formula on classes.

\[
q_{T, U}:T\overset{\sim}{\longrightarrow}U.
\]

Source: J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*,
2nd ed., electronic edition 2.3, Chapter I, §5, subsection 4, "Corestriction",
p. 47 (not read; unverified).
-/
noncomputable def changeRepEquiv (T U : H.RightTransversal) :
    (T : Set G) ≃ (U : Set G) where
  toFun := changeRep T U
  invFun := changeRep U T
  left_inv t := by
    change (T.2.equiv (((U.2.equiv (t : G)).2 : G))).2 = t
    have hcoset : RightCosetEquivalence H
        ((U.2.equiv (t : G)).2 : G) (t : G) :=
      (U.2.rightCosetEquivalence_equiv_snd (t : G)).symm
    have h := T.2.equiv_snd_eq_iff_rightCosetEquivalence.mpr hcoset
    rw [T.2.equiv_snd_eq_self_of_mem_of_one_mem H.one_mem t.property] at h
    exact h
  right_inv u := by
    change (U.2.equiv (((T.2.equiv (u : G)).2 : G))).2 = u
    have hcoset : RightCosetEquivalence H
        ((T.2.equiv (u : G)).2 : G) (u : G) :=
      (T.2.rightCosetEquivalence_equiv_snd (u : G)).symm
    have h := U.2.equiv_snd_eq_iff_rightCosetEquivalence.mpr hcoset
    rw [U.2.equiv_snd_eq_self_of_mem_of_one_mem H.one_mem u.property] at h
    exact h

/-- **Values of the right-coset matching equivalence**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Let \(U\) be another right transversal and write \(t=b_{T,U}(t)q_{T,U}(t)\),
with \(b_{T,U}(t)\in H\) and \(q_{T,U}(t)\in U\). In formulas abbreviate these maps to
\(b,q\). Put \(B_{T,U}(c)=\sum_{t\in T}\rho(t^{-1})c(b_{T,U}(t))\). Let \(N_T\) be the norm,
\(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain differentials.
The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology; \(\overline L^n_T\)
is the map induced by the formula on classes.

\[
q_{T, U}(t) = \text{the }U\text{-representative of }Ht.
\]

Source: derived here.
-/
@[simp]
theorem changeRepEquiv_apply (T U : H.RightTransversal)
    (t : (T : Set G)) :
    changeRepEquiv T U t = changeRep T U t :=
  rfl

/-- **Compatibility of representative change with a Schreier step**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Let \(U\) be another right transversal and write \(t=b_{T,U}(t)q_{T,U}(t)\),
with \(b_{T,U}(t)\in H\) and \(q_{T,U}(t)\in U\). In formulas abbreviate these maps to
\(b,q\). Put \(B_{T,U}(c)=\sum_{t\in T}\rho(t^{-1})c(b_{T,U}(t))\). Let \(N_T\) be the norm,
\(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain differentials.
The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology; \(\overline L^n_T\)
is the map induced by the formula on classes.

\[
(a_T(t, g)b_{T, U}(r_T(t, g)), q_{T, U}(r_T(t, g))) = (b_{T, U}(t)a_U(q_{T, U}(t), g),
r_U(q_{T, U}(t), g)).
\]

Source: derived here.
-/
theorem changeDecomposition (T U : H.RightTransversal)
    (t : (T : Set G)) (g : G) :
    (T.schreierFactor t g * changeFactor T U (T.schreierRep t g),
        changeRep T U (T.schreierRep t g)) =
      (changeFactor T U t * U.schreierFactor (changeRep T U t) g,
        U.schreierRep (changeRep T U t) g) := by
  calc
    (T.schreierFactor t g * changeFactor T U (T.schreierRep t g),
        changeRep T U (T.schreierRep t g)) =
        U.2.equiv
          ((T.schreierFactor t g : G) * (T.schreierRep t g : G)) := by
      rw [U.2.equiv_mul_left]
      rfl
    _ = U.2.equiv ((t : G) * g) := by
      rw [T.schreierFactor_mul_schreierRep]
    _ = U.2.equiv
        ((changeFactor T U t : G) * ((changeRep T U t : G) * g)) := by
      rw [← mul_assoc, changeFactor_mul_changeRep]
    _ = (changeFactor T U t * U.schreierFactor (changeRep T U t) g,
        U.schreierRep (changeRep T U t) g) := by
      rw [U.2.equiv_mul_left]
      rfl

/-- **Representative matching commutes with right multiplication**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Let \(U\) be another right transversal and write \(t=b_{T,U}(t)q_{T,U}(t)\),
with \(b_{T,U}(t)\in H\) and \(q_{T,U}(t)\in U\). In formulas abbreviate these maps to
\(b,q\). Put \(B_{T,U}(c)=\sum_{t\in T}\rho(t^{-1})c(b_{T,U}(t))\). Let \(N_T\) be the norm,
\(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain differentials.
The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology; \(\overline L^n_T\)
is the map induced by the formula on classes.

\[
q_{T, U}(r_T(t, g)) = r_U(q_{T, U}(t), g).
\]

Source: derived here.
-/
theorem changeRep_schreierRep (T U : H.RightTransversal)
    (t : (T : Set G)) (g : G) :
    changeRep T U (T.schreierRep t g) =
      U.schreierRep (changeRep T U t) g := by
  have h := congrArg (fun p : H × (U : Set G) => p.2)
    (changeDecomposition T U t g)
  exact h

/-- **Factor identity for changing transversals**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Let \(U\) be another right transversal and write \(t=b_{T,U}(t)q_{T,U}(t)\),
with \(b_{T,U}(t)\in H\) and \(q_{T,U}(t)\in U\). In formulas abbreviate these maps to
\(b,q\). Put \(B_{T,U}(c)=\sum_{t\in T}\rho(t^{-1})c(b_{T,U}(t))\). Let \(N_T\) be the norm,
\(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain differentials.
The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology; \(\overline L^n_T\)
is the map induced by the formula on classes.

\[
a_T(t, g)b_{T, U}(r_T(t, g)) = b_{T, U}(t)a_U(q_{T, U}(t), g).
\]

Source: derived here.
-/
theorem schreierFactor_mul_changeFactor (T U : H.RightTransversal)
    (t : (T : Set G)) (g : G) :
    T.schreierFactor t g * changeFactor T U (T.schreierRep t g) =
      changeFactor T U t * U.schreierFactor (changeRep T U t) g := by
  have h := congrArg (fun p : H × (U : Set G) => p.1)
    (changeDecomposition T U t g)
  exact h

end Subgroup.RightTransversal

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]
variable {H : Subgroup G}

/-- **Finite representatives for the unary change-of-transversal sum**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(U\) be
another right transversal and write \(t=b_{T,U}(t)q_{T,U}(t)\), with \(b_{T,U}(t)\in H\) and
\(q_{T,U}(t)\in U\). In formulas abbreviate these maps to \(b,q\). Put \(B_{T,U}(c)=\sum_{t\in
T}\rho(t^{-1})c(b_{T,U}(t))\). Let \(N_T\) be the norm, \(L^1_T,L^2_T\) the stated cochain
transfers, and \(d^0,d^1\) the group-cochain differentials. The symbols \(\pi_H,\pi_G\) denote
projection of cocycles to cohomology; \(\overline L^n_T\) is the map induced by the formula on
classes.

\[
|T| = [G:H]<\infty.
\]

Source: derived here.
-/
noncomputable local instance corestrictionIndependenceRightTransversalFintype
    (T : H.RightTransversal) [H.FiniteIndex] : Fintype (T : Set G) :=
  @Fintype.ofFinite (T : Set G) (T.2.finite_right)

/-- **Degree-zero change-of-transversal coefficient**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(U\) be
another right transversal and write \(t=b_{T,U}(t)q_{T,U}(t)\), with \(b_{T,U}(t)\in H\) and
\(q_{T,U}(t)\in U\). In formulas abbreviate these maps to \(b,q\). Put \(B_{T,U}(c)=\sum_{t\in
T}\rho(t^{-1})c(b_{T,U}(t))\). Let \(N_T\) be the norm, \(L^1_T,L^2_T\) the stated cochain
transfers, and \(d^0,d^1\) the group-cochain differentials. The symbols \(\pi_H,\pi_G\) denote
projection of cocycles to cohomology; \(\overline L^n_T\) is the map induced by the formula on
classes.

\[
B_{T, U}(c) = \sum_{t\in T}\rho(t^{-1})c(b_{T, U}(t)).
\]

Source: J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*,
2nd ed., electronic edition 2.3, Chapter I, §5, subsection 4, "Corestriction",
p. 47 (not read; unverified).
-/
noncomputable def corestrictionChangeZero (A : Rep k G)
    (T U : H.RightTransversal) [H.FiniteIndex] :
    (H → A) →ₗ[k] A where
  toFun f := ∑ t : (T : Set G),
    A.ρ (t : G)⁻¹ (f (T.changeFactor U t))
  map_add' f₁ f₂ := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    rw [Finset.smul_sum]

/-- **Representative formula for the degree-zero comparison**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(U\) be
another right transversal and write \(t=b_{T,U}(t)q_{T,U}(t)\), with \(b_{T,U}(t)\in H\) and
\(q_{T,U}(t)\in U\). In formulas abbreviate these maps to \(b,q\). Put \(B_{T,U}(c)=\sum_{t\in
T}\rho(t^{-1})c(b_{T,U}(t))\). Let \(N_T\) be the norm, \(L^1_T,L^2_T\) the stated cochain
transfers, and \(d^0,d^1\) the group-cochain differentials. The symbols \(\pi_H,\pi_G\) denote
projection of cocycles to cohomology; \(\overline L^n_T\) is the map induced by the formula on
classes.

\[
B_{T, U}(c) = \sum_{t\in T}\rho(t^{-1})c(b_{T, U}(t)).
\]

Source: derived here.
-/
@[simp]
theorem corestrictionChangeZero_apply (A : Rep k G)
    (T U : H.RightTransversal) [H.FiniteIndex]
    (f : H → A) :
    corestrictionChangeZero A T U f =
      ∑ t : (T : Set G),
        A.ρ (t : G)⁻¹ (f (T.changeFactor U t)) :=
  rfl

/-- **One-cocycle transfer term after representative change**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Let \(U\) be another right transversal and write \(t=b_{T,U}(t)q_{T,U}(t)\),
with \(b_{T,U}(t)\in H\) and \(q_{T,U}(t)\in U\). In formulas abbreviate these maps to
\(b,q\). Put \(B_{T,U}(c)=\sum_{t\in T}\rho(t^{-1})c(b_{T,U}(t))\). Let \(N_T\) be the norm,
\(L^1_T,L^2_T\) the stated cochain transfers, and \(d^0,d^1\) the group-cochain differentials.
The symbols \(\pi_H,\pi_G\) denote projection of cocycles to cohomology; \(\overline L^n_T\)
is the map induced by the formula on classes. Here \(c\in Z^1(H,A|_H)\).

\[
\rho(t^{-1})c(a_T(t, g)) = \rho(q(t)^{-1})c(a_U(q(t), g))+\rho(t^{-1})c(b(t))-\rho(g r_T(t,
g)^{-1})c(b(r_T(t, g))).
\]

Source: derived here.
-/
theorem corestrictionCochainOne_change_term (A : Rep k G)
    (T U : H.RightTransversal)
    (f : groupCohomology.cocycles₁
      (Rep.res (Subgroup.subtype H) A))
    (t : (T : Set G)) (g : G) :
    A.ρ (t : G)⁻¹ (f (T.schreierFactor t g)) =
      A.ρ (T.changeRep U t : G)⁻¹
          (f (U.schreierFactor (T.changeRep U t) g)) +
        A.ρ (t : G)⁻¹ (f (T.changeFactor U t)) -
        A.ρ (g * (T.schreierRep t g : G)⁻¹)
          (f (T.changeFactor U (T.schreierRep t g))) := by
  let R := Rep.res (Subgroup.subtype H) A
  let hT := T.schreierFactor t g
  let t' := T.schreierRep t g
  let a := T.changeFactor U t
  let a' := T.changeFactor U t'
  let u := T.changeRep U t
  let hU := U.schreierFactor u g
  have hfactor : hT * a' = a * hU :=
    T.schreierFactor_mul_changeFactor U t g
  have hvalues : R.ρ hT (f a') + f hT =
      R.ρ a (f hU) + f a := by
    calc
      R.ρ hT (f a') + f hT = f (hT * a') :=
        ((mem_cocycles₁_iff f).mp f.property hT a').symm
      _ = f (a * hU) := congrArg f hfactor
      _ = R.ρ a (f hU) + f a :=
        (mem_cocycles₁_iff f).mp f.property a hU
  have hf : f hT = R.ρ a (f hU) + f a - R.ρ hT (f a') := by
    rw [← hvalues]
    abel
  change A.ρ (t : G)⁻¹ (f hT) = _
  rw [hf, map_sub, map_add]
  change A.ρ (t : G)⁻¹ (A.ρ (a : G) (f hU)) +
      A.ρ (t : G)⁻¹ (f a) -
      A.ρ (t : G)⁻¹ (A.ρ (hT : G) (f a')) = _
  rw [← mul_apply_eq_comp, ← map_mul,
    ← mul_apply_eq_comp, ← map_mul,
    T.inv_mul_changeFactor U t,
    T.inv_mul_schreierFactor t g]

/-- **Reindexing unary transfer by matching right cosets**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(U\) be
another right transversal and write \(t=b_{T,U}(t)q_{T,U}(t)\), with \(b_{T,U}(t)\in H\) and
\(q_{T,U}(t)\in U\). In formulas abbreviate these maps to \(b,q\). Put \(B_{T,U}(c)=\sum_{t\in
T}\rho(t^{-1})c(b_{T,U}(t))\). Let \(N_T\) be the norm, \(L^1_T,L^2_T\) the stated cochain
transfers, and \(d^0,d^1\) the group-cochain differentials. The symbols \(\pi_H,\pi_G\) denote
projection of cocycles to cohomology; \(\overline L^n_T\) is the map induced by the formula on
classes.

Let \(f:H\to A\) be any function.

\[
\sum_{t\in T}\rho(q(t)^{-1})f(a_U(q(t), g)) = \sum_{u\in U}\rho(u^{-1})f(a_U(u, g)).
\]

Source: derived here.
-/
theorem sum_changeRep_corestriction_term (A : Rep k G)
    (T U : H.RightTransversal) [H.FiniteIndex]
    (f : H → A) (g : G) :
    (∑ t : (T : Set G),
      A.ρ (T.changeRep U t : G)⁻¹
        (f (U.schreierFactor (T.changeRep U t) g))) =
      ∑ u : (U : Set G),
        A.ρ (u : G)⁻¹ (f (U.schreierFactor u g)) :=
  (T.changeRepEquiv U).sum_comp
    (fun u : (U : Set G) =>
      A.ρ (u : G)⁻¹ (f (U.schreierFactor u g)))

/-- **Reindexing the translated change-of-transversal coefficient**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(U\) be
another right transversal and write \(t=b_{T,U}(t)q_{T,U}(t)\), with \(b_{T,U}(t)\in H\) and
\(q_{T,U}(t)\in U\). In formulas abbreviate these maps to \(b,q\). Put \(B_{T,U}(c)=\sum_{t\in
T}\rho(t^{-1})c(b_{T,U}(t))\). Let \(N_T\) be the norm, \(L^1_T,L^2_T\) the stated cochain
transfers, and \(d^0,d^1\) the group-cochain differentials. The symbols \(\pi_H,\pi_G\) denote
projection of cocycles to cohomology; \(\overline L^n_T\) is the map induced by the formula on
classes.

Let \(f:H\to A\) be any function.

\[
\sum_{t\in T}\rho(g r_T(t, g)^{-1})f(b(r_T(t, g))) = \rho(g)B_{T, U}(f).
\]

Source: derived here.
-/
theorem sum_schreierRep_changeFactor (A : Rep k G)
    (T U : H.RightTransversal) [H.FiniteIndex]
    (f : H → A) (g : G) :
    (∑ t : (T : Set G),
      A.ρ (g * (T.schreierRep t g : G)⁻¹)
        (f (T.changeFactor U (T.schreierRep t g)))) =
      A.ρ g
        (∑ t : (T : Set G),
          A.ρ (t : G)⁻¹ (f (T.changeFactor U t))) := by
  calc
    (∑ t : (T : Set G),
        A.ρ (g * (T.schreierRep t g : G)⁻¹)
          (f (T.changeFactor U (T.schreierRep t g)))) =
      ∑ t : (T : Set G),
        A.ρ (g * (t : G)⁻¹) (f (T.changeFactor U t)) :=
      (T.schreierRepEquiv g).sum_comp
        (fun t : (T : Set G) =>
          A.ρ (g * (t : G)⁻¹) (f (T.changeFactor U t)))
    _ = ∑ t : (T : Set G),
        A.ρ g (A.ρ (t : G)⁻¹ (f (T.changeFactor U t))) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← mul_apply_eq_comp, ← map_mul]
    _ = A.ρ g
        (∑ t : (T : Set G),
          A.ρ (t : G)⁻¹ (f (T.changeFactor U t))) := by
      rw [map_sum]

/-- **Degree-one transfer difference is a signed boundary**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(U\) be
another right transversal and write \(t=b_{T,U}(t)q_{T,U}(t)\), with \(b_{T,U}(t)\in H\) and
\(q_{T,U}(t)\in U\). In formulas abbreviate these maps to \(b,q\). Put \(B_{T,U}(c)=\sum_{t\in
T}\rho(t^{-1})c(b_{T,U}(t))\). Let \(N_T\) be the norm, \(L^1_T,L^2_T\) the stated cochain
transfers, and \(d^0,d^1\) the group-cochain differentials. The symbols \(\pi_H,\pi_G\) denote
projection of cocycles to cohomology; \(\overline L^n_T\) is the map induced by the formula on
classes. Here \(c\in Z^1(H,A|_H)\).

\[
L^1_T(c)-L^1_U(c) = d^0(-B_{T, U}(c)).
\]

Source: derived here.
-/
theorem corestrictionCochainOne_sub_eq_d₀₁_change (A : Rep k G)
    (T U : H.RightTransversal) [H.FiniteIndex]
    (f : groupCohomology.cocycles₁
      (Rep.res (Subgroup.subtype H) A)) :
    corestrictionCochainOne A T f - corestrictionCochainOne A U f =
      (groupCohomology.d₀₁ A).hom
        (-corestrictionChangeZero A T U f) := by
  funext g
  rw [Pi.sub_apply, corestrictionCochainOne_apply,
    corestrictionCochainOne_apply, d₀₁_hom_apply,
    corestrictionChangeZero_apply, map_neg]
  have hterms :
      (∑ t : (T : Set G),
        A.ρ (t : G)⁻¹ (f (T.schreierFactor t g))) =
      ∑ t : (T : Set G),
        (A.ρ (T.changeRep U t : G)⁻¹
              (f (U.schreierFactor (T.changeRep U t) g)) +
          A.ρ (t : G)⁻¹ (f (T.changeFactor U t)) -
          A.ρ (g * (T.schreierRep t g : G)⁻¹)
            (f (T.changeFactor U (T.schreierRep t g)))) := by
    apply Finset.sum_congr rfl
    intro t _
    exact corestrictionCochainOne_change_term A T U f t g
  rw [hterms, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_changeRep_corestriction_term,
    sum_schreierRep_changeFactor]
  abel

/-- **Transferred one-cocycles have transversal-independent classes**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(U\) be
another right transversal and write \(t=b_{T,U}(t)q_{T,U}(t)\), with \(b_{T,U}(t)\in H\) and
\(q_{T,U}(t)\in U\). In formulas abbreviate these maps to \(b,q\). Put \(B_{T,U}(c)=\sum_{t\in
T}\rho(t^{-1})c(b_{T,U}(t))\). Let \(N_T\) be the norm, \(L^1_T,L^2_T\) the stated cochain
transfers, and \(d^0,d^1\) the group-cochain differentials. The symbols \(\pi_H,\pi_G\) denote
projection of cocycles to cohomology; \(\overline L^n_T\) is the map induced by the formula on
classes. Here \(c\in Z^1(H,A|_H)\).

\[
\pi_G(L^1_T(c)) = \pi_G(L^1_U(c)).
\]

Source: derived here.
-/
theorem corestrictionCocyclesOne_H1π_independent (A : Rep k G)
    (T U : H.RightTransversal) [H.FiniteIndex]
    (f : groupCohomology.cocycles₁
      (Rep.res (Subgroup.subtype H) A)) :
    groupCohomology.H1π A (corestrictionCocyclesOne A T f) =
      groupCohomology.H1π A (corestrictionCocyclesOne A U f) := by
  rw [← sub_eq_zero, ← map_sub]
  apply (groupCohomology.H1π_eq_zero_iff _).2
  refine ⟨-corestrictionChangeZero A T U f, ?_⟩
  change (groupCohomology.d₀₁ A).hom
      (-corestrictionChangeZero A T U f) =
    corestrictionCochainOne A T f - corestrictionCochainOne A U f
  exact (corestrictionCochainOne_sub_eq_d₀₁_change A T U f).symm

/-- **Transferred degree-one class map is independent of the transversal**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(U\) be
another right transversal and write \(t=b_{T,U}(t)q_{T,U}(t)\), with \(b_{T,U}(t)\in H\) and
\(q_{T,U}(t)\in U\). In formulas abbreviate these maps to \(b,q\). Put \(B_{T,U}(c)=\sum_{t\in
T}\rho(t^{-1})c(b_{T,U}(t))\). Let \(N_T\) be the norm, \(L^1_T,L^2_T\) the stated cochain
transfers, and \(d^0,d^1\) the group-cochain differentials. The symbols \(\pi_H,\pi_G\) denote
projection of cocycles to cohomology; \(\overline L^n_T\) is the map induced by the formula on
classes.

\[
\pi_G\circ L^1_T = \pi_G\circ L^1_U\quad\text{on }Z^1(H, A|_H).
\]

Source: derived here.
-/
theorem corestrictionCocycleOneClass_independent (A : Rep k G)
    (T U : H.RightTransversal) [H.FiniteIndex] :
    corestrictionCocycleOneClass A T =
      corestrictionCocycleOneClass A U := by
  apply LinearMap.ext
  intro f
  exact corestrictionCocyclesOne_H1π_independent A T U f

/-- **Degree-one cohomology transfer is independent of the transversal**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\), and \(T\) a
right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), and write \(\rho\) for the
action on \(A\). Assume \([G:H]<\infty\), so every displayed sum is finite. Let \(U\) be
another right transversal and write \(t=b_{T,U}(t)q_{T,U}(t)\), with \(b_{T,U}(t)\in H\) and
\(q_{T,U}(t)\in U\). In formulas abbreviate these maps to \(b,q\). Put \(B_{T,U}(c)=\sum_{t\in
T}\rho(t^{-1})c(b_{T,U}(t))\). Let \(N_T\) be the norm, \(L^1_T,L^2_T\) the stated cochain
transfers, and \(d^0,d^1\) the group-cochain differentials. The symbols \(\pi_H,\pi_G\) denote
projection of cocycles to cohomology; \(\overline L^n_T\) is the map induced by the formula on
classes.

\[
\overline L^1_T = \overline L^1_U:H^1(H, A|_H)\longrightarrow H^1(G, A).
\]

Source: derived here.
-/
theorem corestrictionH1OfRightTransversal_independent (A : Rep k G)
    (T U : H.RightTransversal) [H.FiniteIndex] :
    corestrictionH1OfRightTransversal A T =
      corestrictionH1OfRightTransversal A U := by
  apply LinearMap.ext
  intro x
  induction x using groupCohomology.H1_induction_on with
  | _ f =>
      rw [corestrictionH1OfRightTransversal_H1π,
        corestrictionH1OfRightTransversal_H1π]
      exact corestrictionCocyclesOne_H1π_independent A T U f

end groupCohomology
