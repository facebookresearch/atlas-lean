/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.GroupRing.OrbitFiniteDual
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Finsupp.SumProd

/-!
# Lifted cells and finitely supported integral cochains

The choice of one lift per base cell identifies translates with pairs $(i,g)$. The chain
coordinates use $g$ itself, while the regular coefficient read at $(i,g)$ uses $g^{-1}$.
Finite support on the whole lifted basis uses finiteness of the base labels, not of the deck group.
-/

public noncomputable section

open MonoidAlgebra

namespace CoverCochains

variable {G I J : Type*} [Group G]
abbrev Chains (G I : Type*) [Group G] := I →₀ A G
abbrev FiniteCochains (G I : Type*) := I × G →₀ ℤ
abbrev lifted (i : I) (g : G) : Chains G I := Finsupp.single i (unitAt g)

/-- **Integral coordinates of the chains on lifted cells.** For a group $G$ and a set $I$
of chosen cell lifts, a free left $\mathbb Z[G]$-chain is a finite integer chain on
$I\times G$. The coefficient at $(i,g)$ is the coefficient of $g$ in the group-ring entry at
$i$. Neither the group nor the set of cell labels needs to be finite.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, proof of Proposition 3H.5, printed p. 335, for the translated
cell basis. The equivalence in free-module coordinates is derived here. -/
def chainCoords : Chains G I ≃+ FiniteCochains G I :=
  (Finsupp.mapRange.addEquiv MonoidAlgebra.coeffAddEquiv).trans Finsupp.curryAddEquiv.symm

lemma chainCoords_apply (x : Chains G I) (i : I) (g : G) : chainCoords x (i,g) = (x i).coeff g :=
  by rfl

lemma chainCoords_lifted (i : I) (g : G) : chainCoords (lifted i g) = Finsupp.single (i,g) 1 := by
  classical
  ext ⟨j,h⟩; by_cases e : i = j <;> by_cases d : g = h <;>
    simp [chainCoords_apply, lifted, unitAt, e, d]

@[expose] def evaluate (w : FiniteCochains G I) : Chains G I →+ ℤ :=
  ((Finsupp.lift ℤ ℤ (I × G)) w).toAddMonoidHom.comp chainCoords.toAddMonoidHom

lemma evaluate_lifted (w : FiniteCochains G I) (i : I) (g : G) : evaluate w (lifted i g) =
    w (i,g) := by simp [evaluate, chainCoords_lifted, Finsupp.lift_apply]

lemma scalar_ext {N : Type*} [AddCommGroup N] {f h : Chains G I →+ N}
    (e : ∀ i g, f (lifted i g) = h (lifted i g)) : f = h := by
  apply AddMonoidHom.ext; intro x
  obtain ⟨v,rfl⟩ := (chainCoords (G := G) (I := I)).symm.surjective x
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v u hv hu => simp [hv, hu]
  | single p z =>
    obtain ⟨i,g⟩ := p
    have H : Finsupp.single (i,g) z = z • chainCoords (lifted i g) := by
      rw [chainCoords_lifted, Finsupp.smul_single]; simp
    rw [H, map_zsmul, AddEquiv.symm_apply_apply, map_zsmul, map_zsmul, e]

private def reversed : A G ≃+ (G →₀ ℤ) :=
  MonoidAlgebra.coeffAddEquiv.trans (Finsupp.domCongr (Equiv.inv G))

/-- **Group-ring cochains as finite integer tables on all lifts.** For finitely many base
cell labels $I$, left group-ring-linear maps from the free $\mathbb Z[G]$-module on $I$ to
$\mathbb Z[G]$ are additively isomorphic to finitely supported integer cochains on $I\times G$.
The group $G$ can be infinite. On the $g$-translate of $i$ the table reads the coefficient of
$g^{-1}$ in the value on the chosen lift.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Proposition 3H.5, printed pp. 334–335, for the finite-cell
cochain comparison and recovery at the identity. -/
def finiteTable [Finite I] : Regular G (Chains G I) ≃+ FiniteCochains G I :=
  (Finsupp.lift (A G) (A G) I).symm.trans <| (AddEquiv.piCongrRight (fun _ => reversed)).trans <|
    (Finsupp.linearEquivFunOnFinite ℤ (G →₀ ℤ) I).symm.toAddEquiv.trans Finsupp.curryAddEquiv.symm

lemma table_apply [Finite I] (F : Regular G (Chains G I)) (i : I) (g : G) :
    finiteTable F (i,g) = (F (Finsupp.single i 1)).coeff g⁻¹ := by rfl

lemma translated_basis (g : G) (i : I) : translate g (Finsupp.single i (1 : A G)) = lifted i g :=
  by simp [translate, lifted, Finsupp.smul_single, smul_eq_mul]

lemma extract_lifted [Finite I] (F : Regular G (Chains G I)) (i : I) (g : G) :
    extract F (lifted i g) = finiteTable F (i,g) := by
  rw [← translated_basis, table_apply, ← coefficient, inv_inv]

/-- **Pairing with a lifted chain recovers its identity coefficient.** For finitely many
base cells, evaluating the finite integer table of a regular cochain on any lifted integral
chain gives the identity coefficient of its group-ring value. This includes chains with
several noncommuting translates in the same base coordinate.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, proof of Proposition 3H.5, printed p. 335, for evaluation at
the group identity on cellular chains. -/
theorem pairing [Finite I] (F : Regular G (Chains G I)) : evaluate (finiteTable F) = extract F := by
  have h (i : I) (g : G) : evaluate (finiteTable F) (lifted i g) = extract F (lifted i g) :=
    (evaluate_lifted ..).trans (extract_lifted ..).symm
  exact scalar_ext h

variable [Finite I] [Finite J]

-- Pullback of finite lifted cochains by a group-ring-linear map on cellular chains.
def transpose (u : Chains G I →ₗ[A G] Chains G J) : FiniteCochains G J →ₗ[ℤ] FiniteCochains G I :=
  finiteTable.toIntLinearEquiv.toLinearMap.comp <| (LinearMap.lcomp ℤ _ u).comp
    finiteTable.symm.toIntLinearEquiv.toLinearMap

lemma transpose_table (u : Chains G I →ₗ[A G] Chains G J) (F : Regular G (Chains G J)) :
    transpose u (finiteTable F) = finiteTable (F.comp u) := by simp [transpose]; rfl

lemma transpose_lifted (u : Chains G I →ₗ[A G] Chains G J) (w : FiniteCochains G J) (i : I)
    (g : G) : transpose u w (i,g) = evaluate w (u (lifted i g)) := by
  obtain ⟨F,rfl⟩ := finiteTable.surjective w
  rw [transpose_table, ← extract_lifted, pairing, extract_apply, extract_apply]; rfl

lemma evaluate_transpose (u : Chains G I →ₗ[A G] Chains G J) (w : FiniteCochains G J) :
    evaluate (transpose u w) = (evaluate w).comp u.toAddMonoidHom :=
  scalar_ext fun i g => (evaluate_lifted _ i g).trans (transpose_lifted u w i g)

-- Re-mark a chosen basis cell by left translating its chosen lift.
@[expose] def shiftBasis (a : I → G) : Chains G I →ₗ[A G] Chains G I :=
  Finsupp.lift _ _ _ (fun i => lifted i (a i))

omit [Finite I] in
lemma shiftBasis_lifted (a : I → G) (i : I) (g : G) :
    shiftBasis a (lifted i g) = lifted i (g * a i) := by
  classical
  change (Finsupp.lift _ _ _ _) (Finsupp.single i (unitAt g)) = _
  rw [Finsupp.lift_apply, Finsupp.sum_single_index (by simp)]
  change unitAt g • Finsupp.single i (unitAt (a i)) = Finsupp.single i (unitAt (g*a i))
  rw [Finsupp.smul_single, smul_eq_mul, ← map_mul]

/-- **Change of reference lift acts on the right sheet index.** For finitely many base
cells, replace the chosen lift of cell $i$ by its $a_i$-translate. The finite cochain table
pulled back by the resulting change of basis has entry $w(i,g a_i)$ at $(i,g)$. The order
of these factors matters for a nonabelian deck group.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, proof of Proposition 3H.5, printed p. 335, for the use of
left deck translates. This change-of-marking formula is derived here. -/
theorem shift_read (a : I → G) (w : FiniteCochains G I) (i : I) (g : G) :
    transpose (shiftBasis a) w (i,g) = w (i,g*a i) := by
  rw [transpose_lifted, shiftBasis_lifted, evaluate_lifted]

omit [Finite I] in
/-- **Orbitwise finiteness need not be global for infinitely many base cells.** For any
infinite set of base labels $I$, the free left group-ring module on $I$ admits a regular
cochain whose identity coefficient is nonzero on the reference lift of every base label.
No finitely supported integer table on $I\times G$ can give all its lifted values.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, proof of Proposition 3H.5, printed p. 335, for finiteness of
the cells downstairs. The infinite-rank counterexample is derived here. -/
theorem infinite_obstruction (G I : Type*) [Group G] [Infinite I] :
    ∃ F : Regular G (Chains G I), (∀ i, extract F (lifted i 1) = 1) ∧
      ¬∃ w : FiniteCochains G I, ∀ i g, w (i,g) = extract F (lifted i g) := by
  classical
  let F := Finsupp.lift (A G) (A G) I (fun _ => 1)
  have H (i : I) : extract F (lifted i 1) = 1 := by
    rw [extract_apply]; change ((Finsupp.lift (A G) (A G) I (fun _ => 1))
      (Finsupp.single i (unitAt (1 : G)))).coeff 1 = _
    simp [Finsupp.lift_apply, unitAt, smul_eq_mul]
  refine ⟨F,H,?_⟩; rintro ⟨w,hw⟩
  have h (i : I) : (i,(1 : G)) ∈ w.support := Finsupp.mem_support_iff.mpr (by rw [hw, H]; decide)
  have hs : (Set.univ : Set I).Finite := ((w.support.finite_toSet).image Prod.fst).subset
    (fun i _ => ⟨(i,1), h i,rfl⟩)
  exact Set.infinite_univ hs

end CoverCochains
