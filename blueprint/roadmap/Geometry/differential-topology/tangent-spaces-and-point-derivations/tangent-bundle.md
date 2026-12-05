# The classical tangent bundle

Let 𝕜 be a nontrivially normed field, E a normed 𝕜-vector space,
H a topological space, I: ModelWithCorners 𝕜 E H a model with corners,
and M a topological space with a charted-space structure modeled on H.
The type **TangentBundle I M** is

$$
 \operatorname{Bundle.TotalSpace}\bigl(E,
              x\mapsto\operatorname{TangentSpace}(I,x)\bigr).
$$

Its elements are pairs (x,v), with x ∈ M and v ∈ TangentSpace I x;
the bundle projection sends (x,v) to x. Each TangentSpace I x is a type
synonym for E, retaining the base point in its type. The total-space type
is empty when M is empty.

This abbreviation requires no IsManifold hypothesis, finite-dimensionality,
Hausdorffness or second countability. It does not by itself construct the
topology or smooth vector-bundle structure of the classical tangent bundle;
those are supplied separately under differentiability hypotheses on M.

## Sources

- Mathlib v4.36.0, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
  [TangentBundle](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/Basic.lean#L1083 "TangentBundle"),
  in Mathlib.Geometry.Manifold.IsManifold.Basic. The fiber type is
  [TangentSpace](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/Basic.lean#L1033 "TangentSpace").
