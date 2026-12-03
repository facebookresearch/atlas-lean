# State domination from self-adjoint family estimates

Let A,B be nonzero unital complex C*-algebras, W:A_sa×B_sa→R a bounded real bilinear form, and C≥0. If |sum_i W(a_i,b_i)|≤C||sum_i a_i²||^(1/2)||sum_i b_i²||^(1/2) for every finite self-adjoint family, then there are states phi,psi with |W(a,b)|≤Cphi(a²)^(1/2)psi(b²)^(1/2).

## Proof sketch

On the compact convex product of state spaces, consider the affine constraints C(phi(a²)+psi(b²))/2−W(a,b)≥0. If finitely many cannot hold simultaneously, separate their convex evaluation image from the nonnegative orthant in finite-dimensional real space. The resulting nonnegative weights rescale a_i,b_i by their square roots; the assumed family estimate and norming states contradict the strict separation. Compactness gives one pair satisfying every constraint. Rescale a,b reciprocally and replace their signs to get the product bound. This is a finite-dimensional Hahn–Banach version of the source’s cone/Radon-measure argument.

## Depends on

- [States on complex C*-algebras](../../../../../operator-algebras/gns-construction/cstar-state.md)

## Proof depends on

- [Weak-star compactness of a unital state space](../../../../../operator-algebras/operator-k-theory/cstar-algebra-structure/states-and-positivity/unital-state-space-compactness.md)
- [A state norms a positive element](../../../../../operator-algebras/operator-k-theory/cstar-algebra-structure/states-and-positivity/positive-element-norming-state.md)
- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../../duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)

## Sources

- Uffe Haagerup, The Grothendieck inequality for bilinear forms on C*-algebras, Advances in Mathematics 56 (1985), 93–116, DOI 10.1016/0001-8708(85)90026-X; scan of the published original — [source edition](https://www.isibang.ac.in/~soumyashant/misc/collected-works-of-haagerup/1980s/1985_The_Grothendieck_inequality_for_bilinear_forms_on_C-star_algebras.pdf), Lemma3.4 and proof, printed pp.104–105.
