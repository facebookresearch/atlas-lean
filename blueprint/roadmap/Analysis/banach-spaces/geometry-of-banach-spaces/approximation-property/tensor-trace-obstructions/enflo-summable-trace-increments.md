# Summable normalized trace increments obstruct AP

Let $E$ be a real or complex reflexive Banach space with a total contractive biorthogonal system and a sequence of pairwise disjoint nonempty finite blocks $M_n$. Suppose every bounded finite-expansion $T:E\to E$ satisfies $|\operatorname{tr}_{M_{n+1}}(T)-\operatorname{tr}_{M_n}(T)|\le\varepsilon_n\|T\|$ for some nonnegative summable sequence $(\varepsilon_n)$ independent of $T$. Then $E$ fails the approximation property.

## Proof sketch

Norm density extends each inequality to every bounded T. Reflexive projective trace duality gives $||u_{n+1}−u_n||_pi≤epsilon_n$. On finite-expansion operators the pairing with the normalized block tensor is exactly the normalized diagonal trace. These tensors have trace $1$ and their associated operators converge pointwise to zero. Apply the Cauchy trace criterion.

## Depends on

- [Enflo's normalized diagonal trace](enflo-normalized-diagonal-trace.md)
- [Contractive biorthogonal coordinate systems](contractive-biorthogonal-system.md)
- [Normalized Enflo block tensors](enflo-normalized-block-tensors.md)
- [Reflexive real and complex Banach spaces](../../../duality-and-weak-topologies/weak-topology-and-weak-convergence/reflexive-compactness-and-minimization/reflexive-banach-space.md)

## Proof depends on

- [Finite-expansion operators are norm dense](row-finite-operator-density.md)
- [Projective norm from operators in a reflexive space](reflexive-projective-trace-duality.md)
- [Cauchy tensor sequences produce the trace obstruction](cauchy-tensor-trace-obstruction.md)

## Sources

- P. Enflo, A counterexample to the approximation problem in Banach spaces, Acta Mathematica130 (1973),309–317 — [source edition](https://doi.org/10.1007/BF02392270), Lemma3 hypotheses, printed p311; tensor reformulation.
- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica147 (1981),89–108 — [source edition](https://doi.org/10.1007/BF02392870), Enflo criterion, printed p92.
