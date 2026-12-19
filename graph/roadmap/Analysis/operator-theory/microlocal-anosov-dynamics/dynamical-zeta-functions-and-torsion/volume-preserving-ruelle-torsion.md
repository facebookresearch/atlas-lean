# Local constancy and torsion for volume-preserving Anosov flows in dimension three

Let $N$ be a closed connected oriented smooth three-manifold. Let $F$ be a flat
Hermitian bundle with unitary holonomy $\rho:\pi_1(N)\to U(r)$ and vanishing twisted
de Rham cohomology in every degree. Suppose $X_0$ is a smooth Anosov vector field
preserving a smooth volume form.

For a smooth Anosov vector field $X$ use the meromorphic continuation of

$$
\zeta_X(s)=\prod_{\gamma}\det(I-\varepsilon_\gamma\rho([\gamma])e^{-s\ell_\gamma}),
$$

where $\gamma$ ranges over primitive closed orbits of $X$, $\ell_\gamma$ is the
period, $[\gamma]$ is the loop class up to conjugacy, and $\varepsilon_\gamma$ is
$1$ if the unstable bundle along $\gamma$ is orientable and $-1$ otherwise.

Write $E_s,E_u$ for the stable and unstable bundles and $o(E)$ for the flat
real line whose transition functions are the signs of the determinants of the transition
maps of $E$. The signed product here is the unsigned Ruelle product with
coefficients $F\otimes_{\mathbb R}o(E_u)$, whose orbit holonomy is
$\varepsilon_\gamma\rho([\gamma])$. In the oriented splitting
$TN=\mathbb RX\oplus E_s\oplus E_u$, the flow line is oriented by $X$ and
$o(E_u)\simeq o(E_s)$. Thus the stable orientation twist in the continuation
formula gives coefficients $F\otimes_{\mathbb R}o(E_u)\otimes_{\mathbb R}o(E_s)\simeq F$
on the forms annihilated by contraction with $X$.

There is a $C^\infty$ neighbourhood of $X_0$ in which every $X$ has
$\zeta_X(0)=\zeta_{X_0}(0)\ne 0$. Moreover, suppose that either the first Betti
number of $N$ is nonzero or there is a closed orbit $\gamma$ of $X_0$ for which
neither $1$ nor $\varepsilon_\gamma$ is an eigenvalue of $\rho([\gamma])$.
Then throughout this neighbourhood $|\zeta_X(0)|^{-1}$ equals the positive
Reidemeister torsion of $(N,F)$ in the Ray–Singer convention.

## Depends on

- [Anosov flows and their invariant splittings](../anosov-and-contact-flows/anosov-flow-and-hyperbolic-splitting.md)
- [Primitive orbits and the Ruelle product before the orientation twist](ruelle-dynamical-zeta-function.md)
- [Meromorphic continuation](meromorphic-continuation-of-ruelle-zeta-function.md)
- [Ray–Singer torsion](ray-singer-analytic-torsion.md)

## Proof depends on

- [Resonant states and their wavefront sets](../pollicott-ruelle-resonances-and-mixing/pollicott-ruelle-resonant-states-and-wavefront-set.md)

## Expansion

Separate the zero-resonance criterion for volume-preserving flows, the variation
of the value at zero, and the analytic approximation and holonomy argument for
the torsion identity. The holonomy alternative belongs only to the last conclusion.

## Sources

- N. V. Dang, C. Guillarmou, G. Rivière and S. Shen, [*The Fried conjecture in small dimensions*](https://arxiv.org/pdf/1807.01189v3), Invent. Math. 220 (2020), arXiv:1807.01189v3, (1.1), Theorem 1 and §7.2, pp. 1–3 and 30–31; (4.1) and Remark 3, p. 11, and §5, p. 16, for the orientation sign with flat coefficients.
- Y. Borns-Weil and S. Shen, [*Dynamical zeta functions in the nonorientable case*](https://webusers.imj-prg.fr/~shu.shen/publication/nonlinearity_ruelle_zeta_nonorientable.pdf), Nonlinearity 34 (2021), Definition 1.5 and (2), p. 7325 (orientation line and transport), §2, (7)–(9) and Lemma 2.2, pp. 7326–7328 (the stable line in the unsigned product).
