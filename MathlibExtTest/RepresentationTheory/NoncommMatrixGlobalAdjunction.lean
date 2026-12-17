/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Rep.InvariantsRingEvaluation
public import MathlibExtTest.RepresentationTheory.NoncommMatrixNormalInvariants

/-!
# A genuine noncommutative global fixed vector and trivial-source adjunction

For $R=M_2(\mathbf F_2)$ and the original $C_2\times C_2$ right-transvection
action, the vector $(T,T)$ is nonzero and fixed by the whole group. The map
$r\mapsto(rT,rT)$ from the trivial left regular module has that vector as
its actual adjunct at $1$. The original coefficient map
$\beta(X,Y)=(XT,YT)$ kills it. The nonidentity source projection $r\mapsto rP$
and coefficient map obey the original additive-evaluation interchange square.

Source: derived here.
-/

@[expose] public section

namespace Rep.NoncommMatrixGlobalAdjunction

open CategoryTheory Representation NoncommMatrixRightInvolution
open Rep.NoncommMatrixNormalInvariants

noncomputable section

/-- **The global fixed vector is the original nilpotent pair.** For the
original matrix representation $A$, every group element fixes $(T,T)$.

Source: derived here. -/
def globalFixedVector : (invariantsRingFunctor R (C2 × C2)).obj A :=
  ⟨(T, T), (mem_invariantsRing _ _).2 (fun g => by
    change (actionLinear g.1 T, actionLinear g.2 T) = (T, T)
    exact Prod.ext (actionLinear_T _) (actionLinear_T _))⟩

/-- **The original global fixed vector is nonzero.** The first coordinate
of $(T,T)$ is the genuine nonzero matrix $T$.

Source: derived here. -/
lemma globalFixedVector_ne_zero : globalFixedVector ≠ 0 := by
  intro h
  have hh := congrArg (fun x => x.val.1) h
  change T = 0 at hh
  exact T_square_zero_and_nonzero.2 hh

/-- **The coefficient map kills the original global fixed vector.** On the
actual global invariant submodule, $\beta^G(T,T)=(0,0)$ because $T^2=0$.

Source: derived here. -/
lemma coefficient_global_fixed_zero :
    ((invariantsRingFunctor R (C2 × C2)).map coefficient).hom globalFixedVector = 0 := by
  apply Subtype.ext
  change (T * T, T * T) = (0, 0)
  exact Prod.ext T_square_zero_and_nonzero.1 T_square_zero_and_nonzero.1

/-- **The original trivial-source map sends a coefficient to its fixed vector.**
The map $f:R_{\mathrm{triv}}\to A$, $f(r)=(rT,rT)$, is $R$-linear and
equivariant for the original group action, using only right multiplication.

Source: derived here. -/
def vectorMap : (trivialFunctor R (C2 × C2)).obj (ModuleCat.of R R) ⟶ A :=
  ofHom ⟨{
    toFun := fun r => (r * T, r * T)
    map_add' := fun r s => Prod.ext (add_mul r s T) (add_mul r s T)
    map_smul' := fun r s => Prod.ext (mul_assoc r s T) (mul_assoc r s T) }, fun g => by
    apply LinearMap.ext
    intro r
    change (r * T, r * T) =
      (actionLinear g.1 (r * T), actionLinear g.2 (r * T))
    apply Prod.ext
    · simpa only [smul_eq_mul, actionLinear_T] using ((actionLinear g.1).map_smul r T).symm
    · simpa only [smul_eq_mul, actionLinear_T] using ((actionLinear g.2).map_smul r T).symm⟩

/-- **The original vector map and coefficient map compose to zero.** On the
trivial source module, $(f\,;\,\beta)(r)=(rT^2,rT^2)=0$.

Source: derived here. -/
lemma vectorMap_comp_coefficient : vectorMap ≫ coefficient = 0 := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro r
  change ((r * T) * T, (r * T) * T) = (0, 0)
  apply Prod.ext <;> simp only [mul_assoc, T_square_zero_and_nonzero.1, mul_zero]

/-- **The actual global adjunct sends one to the nonzero fixed vector.**
The original adjunct $\widehat f:R\to A^G$ satisfies $\widehat f(1)=(T,T)$.

Source: derived here. -/
lemma vectorMap_adjunct_one :
    (globalInvariantsRingAdjunction.homEquiv (ModuleCat.of R R) A vectorMap).hom 1 =
      globalFixedVector := by
  apply Subtype.ext
  change ((1 : R) * T, (1 : R) * T) = (T, T)
  exact Prod.ext (one_mul T) (one_mul T)

/-- **The original global adjunction recovers the vector map.** Applying
the inverse adjunct to $\widehat f$ gives the same original map $f$.

Source: derived here. -/
lemma vectorMap_adjunction_roundtrip :
    (globalInvariantsRingAdjunction.homEquiv (ModuleCat.of R R) A).symm
      (globalInvariantsRingAdjunction.homEquiv (ModuleCat.of R R) A vectorMap) = vectorMap :=
  (globalInvariantsRingAdjunction.homEquiv (ModuleCat.of R R) A).symm_apply_apply vectorMap

/-- **The additive evaluator reads the genuine fixed vector at one.** The
original global evaluation of $f$ at $1$ equals $(T,T)$ in $A^G$.

Source: derived here. -/
lemma vectorMap_evaluation_one :
    globalInvariantsRingEvaluation (ModuleCat.of R R) A (1 : R) vectorMap =
      globalFixedVector := vectorMap_adjunct_one

/-- **The source projection is original right multiplication by a matrix unit.**
The module map $a:R\to R$, $a(r)=rP$, is linear over the noncommutative ring.

Source: derived here. -/
def sourceProjection : ModuleCat.of R R ⟶ ModuleCat.of R R := ModuleCat.ofHom (rightMul P)

/-- **The actual source projection is nonidentity.** Since $a(1)=P\ne1$,
right multiplication by $P$ differs from the identity on the original module.

Source: derived here. -/
lemma sourceProjection_ne_identity : sourceProjection ≠ 𝟙 (ModuleCat.of R R) := by
  intro h
  have hh := congrArg (fun f => f.hom (1 : R)) h
  change 1 * P = 1 at hh
  have hp : P ≠ 1 := by decide
  exact hp ((one_mul P).symm.trans hh)

/-- **The nonidentity source route has the same genuine fixed value.** The
original evaluator satisfies $\widehat{a_{\mathrm{triv}}\,;\,f}(1)=(T,T)$,
because $PT=T$.

Source: derived here. -/
lemma sourceProjection_evaluation_one :
    globalInvariantsRingEvaluation (ModuleCat.of R R) A (1 : R)
      ((trivialFunctor R (C2 × C2)).map sourceProjection ≫ vectorMap) = globalFixedVector := by
  rw [globalInvariantsRingEvaluation_source]
  apply Subtype.ext
  change ((1 * P) * T, (1 * P) * T) = (T, T)
  simpa only [one_mul] using
    (Prod.ext matrix_noncommutative_witness.1 matrix_noncommutative_witness.1)

/-- **The original coefficient evaluation route is zero.** Evaluation of
$f\,;\,\beta$ at $1$ is zero in the actual global invariant module.

Source: derived here. -/
lemma coefficient_evaluation_one_zero :
    globalInvariantsRingEvaluation (ModuleCat.of R R) A (1 : R)
      (vectorMap ≫ coefficient) = 0 := by
  rw [globalInvariantsRingEvaluation_coeff, vectorMap_evaluation_one,
    coefficient_global_fixed_zero]

/-- **The nonidentity source and coefficient routes give the same zero.**
The actual interchange square has
$\widehat{a_{\mathrm{triv}}\,;\,f\,;\,\beta}(1)=\beta^G(\widehat f(P))=0$.

Source: derived here. -/
lemma source_coefficient_interchange_zero :
    globalInvariantsRingEvaluation (ModuleCat.of R R) A (1 : R)
      ((trivialFunctor R (C2 × C2)).map sourceProjection ≫ vectorMap ≫ coefficient) = 0 := by
  rw [← Category.assoc, globalInvariantsRingEvaluation_coeff,
    sourceProjection_evaluation_one, coefficient_global_fixed_zero]

end

end Rep.NoncommMatrixGlobalAdjunction
