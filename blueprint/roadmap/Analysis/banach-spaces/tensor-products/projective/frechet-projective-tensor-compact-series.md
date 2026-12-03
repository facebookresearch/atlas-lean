# Compact projective tensors have a common summable series model

For Fréchet E,F and compact K⊆E completed_tensor_pi F, there are fixed sequences x_n→0 in E and y_n→0 in F and a compact coefficient set C⊆l1 such that every z∈K has z=sum_n lambda_n x_n tensor y_n for some lambda∈C. The series converges in the completed projective topology.

## Proof sketch

Use the weighted l1 coefficient space on pairs of nonzero factor vectors. Finite-support quotient seminorms are exactly the projective seminorms, so the dense finite-support coefficient map is a topological homomorphism. Lemma4bis extends that property to the complete Fréchet coefficient space. Its closed-kernel quotient is complete, so the dense image in the completed tensor is closed and hence onto. Only then lift K compactly; reduce its lift to countably many coordinates and use the positive stronger-weight lemma to obtain the fixed null factor sequences. In the final factor rescaling use positive majorants a_i,b_i and the zero-safe square-root scalars; the compact coefficient set is { (lambda_i w_i) : lambda in the compact lift } in ordinary l1, so no seminorm value is divided by zero.

## Depends on

- [Fréchet spaces](../../duality-and-weak-topologies/locally-convex-spaces/theory/foundations/frechet-space.md)
- [Completion](../../duality-and-weak-topologies/locally-convex-spaces/completion.md)

## Proof depends on

- [The finite-sum formula for the projective tensor seminorm](projective-tensor-seminorm-formula.md)
- [Compact sets lift through Fréchet surjections](../../duality-and-weak-topologies/locally-convex-spaces/theory/inductive-limits/frechet-surjection-compact-lifting.md)
- [A compact family of weighted summable sequences admits one stronger weight](weighted-l-one-compact-domination.md)
- [Open mapping theorem for Fréchet spaces](../../duality-and-weak-topologies/f-spaces/open-mapping-frechet.md)
- [A dense-subspace topological homomorphism extends](../../duality-and-weak-topologies/locally-convex-spaces/theory/duality/dense-subspace-topological-homomorphism.md)
- [A zero-safe balanced rescaling of tensor sequences](tensor-series-positive-rescaling.md)
- [Closed quotients of Fréchet spaces are Fréchet](../../duality-and-weak-topologies/locally-convex-spaces/theory/inductive-limits/frechet-closed-quotient-completeness.md)

## Sources

- Alexandre Grothendieck, Produits tensoriels topologiques et espaces nucléaires, Memoirs of the American Mathematical Society16 (1955), fourth printing1966 — [source edition](https://webusers.imj-prg.fr/~leila.schneps/grothendieckcircle/PTT.pdf), ChapterI §2.1, Theorem1(2) and proof, pp.51–57.
