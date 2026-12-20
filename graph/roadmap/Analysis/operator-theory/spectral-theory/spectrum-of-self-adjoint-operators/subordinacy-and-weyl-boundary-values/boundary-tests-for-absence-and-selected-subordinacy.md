# Boundary tests for absence of subordinacy and for the selected solution

In the same regular-left, limit-point-right problem let $\lambda$ be real, and use sequential subordinacy at $b$. There is no subordinate solution at this energy exactly when both conditions hold:

$$\liminf_{\varepsilon\downarrow0}\operatorname{Im}m_\alpha(\lambda+i\varepsilon)>0,\qquad \limsup_{\varepsilon\downarrow0}|m_\alpha(\lambda+i\varepsilon)|<\infty.$$

The particular solution $s_\alpha(\lambda,\cdot)$ selected by the left boundary condition is subordinate exactly when $\limsup_{\varepsilon\downarrow0}|m_\alpha(\lambda+i\varepsilon)|=\infty$.

## Depends on

- [Endpoint normalization of the Weyl solution](endpoint-normalization-of-the-weyl-solution.md)
- [Truncated norms and sequential subordinacy](truncated-norms-and-sequential-subordinacy.md)

## Proof depends on

- [Two-sided estimate at the matching norm scale](two-sided-estimate-at-the-matching-norm-scale.md): for the selected direction the two-sided comparison tests whether $S_x/C_x$ approaches zero along a subsequence.
- [Real projective cluster values and subordinate solutions](real-projective-cluster-values-and-subordinate-solutions.md): excluding finite real cluster values and infinity gives the two simultaneous inequalities.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md) and [Sequences in a compact set have convergent subsequences](../../../../../Topology/topological-spaces/tendsto-subseq.md): when the modulus stays bounded, values along heights for which the imaginary part tends to zero lie in a compact complex disc and have a real subsequential limit.

## Expansion

Attach the upper-half-plane positivity of the normalized Weyl coefficient from Lemma 9.14, (9.56), p. 235, used with the real projective cluster-value test in Corollary 9.25.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=256), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.5, definitions (9.94)–(9.95), p. 243, and Corollary 9.25, p. 244, using Lemma 9.24 and (9.92)–(9.93), p. 243. For positivity see §9.3, Lemma 9.14, (9.56), p. 235.
