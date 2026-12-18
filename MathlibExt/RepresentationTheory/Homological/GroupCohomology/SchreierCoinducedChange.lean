/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferNaturality

/-!
# **The coinduced boundary for a change of Schreier transversal**

For two right transversals \(T,U\) of \(H\le G\), write
\(t=b(t)q(t)\) with \(q(t)\in U\), and write \(x=h_xt_x\) through
\(T\). For an \(H\)-one-cocycle \(c\), the actual coinduced vector
\(B_{T,U}(x)=-h_xc(b(t_x))\) satisfies
\(\widetilde c_T-\widetilde c_U=d^0B_{T,U}\).
It is coefficient-natural and gives an explicit witness for equality
of the two coinduced one-cocycle classes. No finite-index hypothesis is used.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] {H : Subgroup G}

/-- **Changing the decomposition of an ambient element.** If
\(x=h_xt_x\) through \(T\) and \(t_x=b(t_x)q(t_x)\), then the
\(U\)-decomposition is \(x=h_xb(t_x)q(t_x)\).

Source: derived here.
-/
private theorem transversal_equiv_change (T U : H.RightTransversal) (x : G) :
    U.2.equiv x =
      ((T.2.equiv x).1 * T.changeFactor U (T.2.equiv x).2,
        T.changeRep U (T.2.equiv x).2) := by
  apply U.2.1
  calc
    ((U.2.equiv x).1 : G) * ((U.2.equiv x).2 : G) = x :=
      U.2.equiv_fst_mul_equiv_snd x
    _ = ((T.2.equiv x).1 : G) * ((T.2.equiv x).2 : G) :=
      (T.2.equiv_fst_mul_equiv_snd x).symm
    _ = _ := by
      rw [← T.changeFactor_mul_changeRep U (T.2.equiv x).2,
        Subgroup.coe_mul, mul_assoc]

/-- **The actual coinduced comparison vector.** For a cochain \(c:H\to A\),
put \(B_{T,U}(x)=-h_xc(b(t_x))\). The native coinduction condition
follows from the \(H\)-equivariance of the transversal decomposition.

Source: derived here.
-/
def schreierCoinducedChangeZero (A : Rep k G) (T U : H.RightTransversal)
    (f : H → A) : coind H.subtype (res H.subtype A) := by
  refine ⟨fun x => -(A.ρ ((T.2.equiv x).1 : G)
    (f (T.changeFactor U (T.2.equiv x).2))), ?_⟩
  intro h x
  rw [T.2.equiv_mul_left]
  change -(A.ρ ((h : G) * ((T.2.equiv x).1 : G)) _) =
    A.ρ (h : G) (-(A.ρ ((T.2.equiv x).1 : G) _))
  rw [map_mul, mul_apply_eq_comp, map_neg]

/-- **The comparison-vector reader.** At \(x=h_xt_x\),
\(B_{T,U}(x)=-h_xc(b(t_x))\).

Source: derived here.
-/
@[simp]
theorem schreierCoinducedChangeZero_apply (A : Rep k G) (T U : H.RightTransversal)
    (f : H → A) (x : G) :
    (schreierCoinducedChangeZero A T U f).1 x =
      -(A.ρ ((T.2.equiv x).1 : G) (f (T.changeFactor U (T.2.equiv x).2))) := rfl

/-- **Changing a transversal changes the lifted cocycle by this boundary.**
For \(c\in Z^1(H,A|_H)\), the native coinduced one-cochains satisfy
\(\widetilde c_T-\widetilde c_U=d^0B_{T,U}(c)\).

Source: derived here.
-/
theorem schreierCoinducedCochainOne_sub_eq_boundary (A : Rep k G)
    (T U : H.RightTransversal) (f : cocycles₁ (res H.subtype A)) :
    schreierCoinducedCochainOne A T f - schreierCoinducedCochainOne A U f =
      (d₀₁ (coind H.subtype (res H.subtype A))).hom
        (schreierCoinducedChangeZero A T U f) := by
  funext g
  apply Subtype.ext
  funext x
  have hxg : T.2.equiv (x * g) =
      ((T.2.equiv x).1 * T.schreierFactor (T.2.equiv x).2 g,
        T.schreierRep (T.2.equiv x).2 g) := by
    calc
      T.2.equiv (x * g) =
          T.2.equiv (((T.2.equiv x).1 : G) * (((T.2.equiv x).2 : G) * g)) := by
        congr 1
        rw [← mul_assoc, T.2.equiv_fst_mul_equiv_snd]
      _ = _ := by rw [T.2.equiv_mul_left]; rfl
  change A.ρ ((T.2.equiv x).1 : G)
      (f (T.schreierFactor (T.2.equiv x).2 g)) -
    A.ρ ((U.2.equiv x).1 : G)
      (f (U.schreierFactor (U.2.equiv x).2 g)) =
    -(A.ρ ((T.2.equiv (x * g)).1 : G)
      (f (T.changeFactor U (T.2.equiv (x * g)).2))) +
      A.ρ ((T.2.equiv x).1 : G) (f (T.changeFactor U (T.2.equiv x).2))
  rw [transversal_equiv_change, hxg]
  have hf := (mem_cocycles₁_iff _).1 f.2
  have hfactor := T.schreierFactor_mul_changeFactor U (T.2.equiv x).2 g
  have hc :
      (res H.subtype A).ρ (T.schreierFactor (T.2.equiv x).2 g)
          (f (T.changeFactor U (T.schreierRep (T.2.equiv x).2 g))) +
        f (T.schreierFactor (T.2.equiv x).2 g) =
      (res H.subtype A).ρ (T.changeFactor U (T.2.equiv x).2)
          (f (U.schreierFactor (T.changeRep U (T.2.equiv x).2) g)) +
        f (T.changeFactor U (T.2.equiv x).2) := by
    rw [← hf, ← hf, hfactor]
  have hw := congrArg (A.ρ ((T.2.equiv x).1 : G)) hc
  simp only [map_add] at hw
  change
    A.ρ ((T.2.equiv x).1 : G)
        (A.ρ (T.schreierFactor (T.2.equiv x).2 g : G)
          (f (T.changeFactor U (T.schreierRep (T.2.equiv x).2 g)))) +
      A.ρ ((T.2.equiv x).1 : G) (f (T.schreierFactor (T.2.equiv x).2 g)) =
    A.ρ ((T.2.equiv x).1 : G)
        (A.ρ (T.changeFactor U (T.2.equiv x).2 : G)
          (f (U.schreierFactor (T.changeRep U (T.2.equiv x).2) g))) +
      A.ρ ((T.2.equiv x).1 : G) (f (T.changeFactor U (T.2.equiv x).2)) at hw
  rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul] at hw
  change _ - _ = -(_ : A) + _
  apply sub_eq_zero.1
  calc
    _ =
        (A.ρ (((T.2.equiv x).1 : G) *
          (T.schreierFactor (T.2.equiv x).2 g : G))
            (f (T.changeFactor U (T.schreierRep (T.2.equiv x).2 g))) +
          A.ρ ((T.2.equiv x).1 : G) (f (T.schreierFactor (T.2.equiv x).2 g))) -
        (A.ρ (((T.2.equiv x).1 : G) * (T.changeFactor U (T.2.equiv x).2 : G))
            (f (U.schreierFactor (T.changeRep U (T.2.equiv x).2) g)) +
          A.ρ ((T.2.equiv x).1 : G) (f (T.changeFactor U (T.2.equiv x).2))) := by
      abel
    _ = 0 := sub_eq_zero.2 hw

/-- **The lifted one-cocycle classes are independent of the transversal.**
Their equality in the native coinduced \(H^1\) has the explicit witness
\(B_{T,U}(c)\): \([\widetilde c_T]=[\widetilde c_U]\) in
\(H^1(G,\operatorname{Coind}_H^G(A|_H))\).

Source: derived here.
-/
theorem schreierCoinducedCocycleOne_class_independent (A : Rep k G)
    (T U : H.RightTransversal) (f : cocycles₁ (res H.subtype A)) :
    H1π (coind H.subtype (res H.subtype A)) (schreierCoinducedCocycleOne A T f) =
      H1π (coind H.subtype (res H.subtype A)) (schreierCoinducedCocycleOne A U f) := by
  apply (H1π_eq_iff _ _).2
  refine ⟨schreierCoinducedChangeZero A T U f, ?_⟩
  exact (schreierCoinducedCochainOne_sub_eq_boundary A T U f).symm

/-- **The explicit boundary witness is coefficient-natural.** For
\(\phi:A\to A\prime\),
\(\operatorname{Coind}(\phi)B_{T,U}^A(c)=B_{T,U}^{A\prime}(\phi c)\).

Source: derived here.
-/
theorem schreierCoinducedChangeZero_coefficient {A A' : Rep k G}
    (φ : A ⟶ A') (T U : H.RightTransversal) (f : H → A) :
    (coindMap H.subtype ((resFunctor H.subtype).map φ)).hom
        (schreierCoinducedChangeZero A T U f) =
      schreierCoinducedChangeZero A' T U (fun h => φ.hom (f h)) := by
  apply Subtype.ext
  funext x
  change φ.hom (-(A.ρ ((T.2.equiv x).1 : G)
      (f (T.changeFactor U (T.2.equiv x).2)))) =
    -(A'.ρ ((T.2.equiv x).1 : G) (φ.hom (f (T.changeFactor U (T.2.equiv x).2))))
  rw [map_neg, hom_comm_apply]

/-- **Change factors compose through the middle transversal.** For
three right transversals \(T,U,V\),
\(b_{T,V}(t)=b_{T,U}(t)b_{U,V}(q_{T,U}(t))\).

Source: derived here.
-/
theorem changeFactor_comp (T U V : H.RightTransversal) (t : (T : Set G)) :
    T.changeFactor V t = T.changeFactor U t * U.changeFactor V (T.changeRep U t) := by
  unfold Subgroup.RightTransversal.changeFactor
  rw [← T.changeFactor_mul_changeRep U t, V.2.equiv_mul_left]
  rfl

/-- **Representative changes compose.** The actual coset representatives
satisfy \(q_{T,V}=q_{U,V}\circ q_{T,U}\).

Source: derived here.
-/
theorem changeRep_comp (T U V : H.RightTransversal) (t : (T : Set G)) :
    T.changeRep V t = U.changeRep V (T.changeRep U t) := by
  unfold Subgroup.RightTransversal.changeRep
  rw [← T.changeFactor_mul_changeRep U t, V.2.equiv_mul_left]
  rfl

/-- **The explicit coinduced boundary witnesses compose additively.**
For a one-cocycle \(c\), \(B_{T,V}(c)=B_{T,U}(c)+B_{U,V}(c)\).
The middle term uses its actual \(U\)-decomposition.

Source: derived here.
-/
theorem schreierCoinducedChangeZero_comp (A : Rep k G)
    (T U V : H.RightTransversal) (f : cocycles₁ (res H.subtype A)) :
    schreierCoinducedChangeZero A T V f =
      schreierCoinducedChangeZero A T U f + schreierCoinducedChangeZero A U V f := by
  apply Subtype.ext
  funext x
  change -(A.ρ ((T.2.equiv x).1 : G) (f (T.changeFactor V (T.2.equiv x).2))) =
    -(A.ρ ((T.2.equiv x).1 : G) (f (T.changeFactor U (T.2.equiv x).2))) +
      -(A.ρ ((U.2.equiv x).1 : G) (f (U.changeFactor V (U.2.equiv x).2)))
  rw [changeFactor_comp T U V, transversal_equiv_change T U]
  have hf := (mem_cocycles₁_iff _).1 f.2
    (T.changeFactor U (T.2.equiv x).2)
    (U.changeFactor V (T.changeRep U (T.2.equiv x).2))
  rw [hf, map_add, neg_add, map_mul, mul_apply_eq_comp]
  abel

end groupCohomology
