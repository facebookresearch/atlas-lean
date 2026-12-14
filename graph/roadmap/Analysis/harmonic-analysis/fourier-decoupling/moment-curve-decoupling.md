# Bourgain–Demeter–Guth $\ell^2$ decoupling for the moment curve

The $\ell^2$ decoupling theorem for the $k$-dimensional moment curve $\gamma_k(t) = (t, t^2, \dots, t^k)$ achieves subpolynomial loss $\delta^{-\varepsilon}$ at the critical exponent $p = k(k+1)$.

Let $k \ge 2$ be an integer and let $\gamma_k(t) = (t, t^2, \dots, t^k)$. For an interval $I \subseteq [0, 1]$ and $g \in L^1([0, 1])$, define the extension operator

$$E_I g(x) = \int_I g(t)\, e^{2\pi i\, x \cdot \gamma_k(t)}\,dt, \qquad x \in \mathbb{R}^k.$$

Let $p = k(k+1)$. Then for every $\varepsilon > 0$ there exists a constant $C_{\varepsilon, k} > 0$ such that for every $\delta \in (0, 1]$ with $\delta^{-1} \in \mathbb{N}$, every ball $B \subset \mathbb{R}^k$ of radius $\delta^{-k}$ and every $g \in L^1([0, 1])$,

$$\|E_{[0,1]} g\|_{L^p(w_B)} \le C_{\varepsilon, k}\, \delta^{-\varepsilon} \left( \sum_{\Delta} \|E_\Delta g\|_{L^p(w_B)}^2 \right)^{1/2},$$

where $\Delta$ ranges over the partition of $[0, 1]$ into intervals of length $\delta$ and $w_B$ is the weight adapted to $B$ used in the source.

## Depends on

- [The moment curve](../../../Combinatorics/polytopes-simplicial-complexes/cyclic-polytopes/moment-curve.md)
- [Extension operator for the moment curve](moment-curve-extension-operator.md)
- [Moment-curve extension decoupling constant](moment-curve-extension-decoupling-constant.md)
- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)

## Proof depends on

- [Subinterval rescaling for moment-curve decoupling](moment-curve-subinterval-rescaling.md)
- [Orthogonality decoupling for moment-curve intervals](moment-curve-l2-orthogonality.md)
- [Lower-dimensional decoupling for moment-curve arcs](moment-curve-lower-dimensional-decoupling.md)
- [Multiscale decoupling quantity for separated moment-curve intervals](moment-curve-multiscale-decoupling-quantity.md)
- [Averaged decoupling quantity for the moment curve](moment-curve-averaged-decoupling-quantity.md)
- [Multiscale iteration for moment-curve decoupling](moment-curve-multiscale-iteration.md)
- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)
- [Bourgain–Demeter $\ell^2$ decoupling theorem for the paraboloid](bourgain-demeter-paraboloid-decoupling.md)
- [Bennett–Carbery–Tao multilinear Fourier restriction theorem](../oscillatory-integrals-and-restriction/bennett-carbery-tao-multilinear-restriction.md)
- [Transversal hypersurfaces and the multilinear extension operator](../oscillatory-integrals-and-restriction/transversal-multilinear-restriction-setup.md)
- Section 6, Theorem 6.1, Proposition 6.2, and Theorems 6.5 and 6.6.
- Section 7, Theorem 7.4, including its multilinear constant.
- Section 9, Theorem 9.1, closing the induction.

## Expansion

Decompose the Bourgain–Demeter–Guth proof into: (1) affine rescaling invariance of $\gamma_k$ on subintervals of $[0, 1]$, (2) multilinear Kakeya and Brascamp–Lieb inequalities for transversal $k$-tuples of arcs of $\gamma_k$, (3) induction on dimension $k$ handling narrow tuples via lower-degree moment curves, and (4) multiscale ball inflation closing at $p = k(k+1)$.
The extension operator, its weight and norms, and the extension decoupling constant are recorded on separate pages. Lemma 7.3, Lemmas 8.1 and 8.2, the quantities $D_t$ and $A_p$, and Theorem 8.3 have separate pages with their unresolved inputs.

The following source steps are required:

- State the full [Brascamp–Lieb](../../../Combinatorics/extremal-set-theory/loomis-whitney-and-brascamp-lieb-inequalities/README.md) finiteness criterion of Section 6, Theorem 6.1, including the definitions of the subspaces $V_j$ and maps $\pi_j$. State Proposition 6.2 with its coefficient and plate-family conventions.
- State the moment-curve multilinear inequalities and ball-inflation input of Section 6, Theorems 6.5 and 6.6, and every cited result used in their proofs. The separated family used in Sections 7 and 8 has $M_n=n!$ intervals.
- Complete the proof dependencies of Lemma 7.3 and Lemmas 8.1 and 8.2, including the cited rescaling proof, weighted-to-local comparison, Fourier-support orthogonality, and mollification transfer. Resolve the interval conventions and the general-radius scale comparison in Lemma 8.2.
- Define the multilinear constant $V_{p,n}(\delta,K)$ on its own page and state Section 7, Theorem 7.4, with its scale-range convention and the proof input compared there to Theorem 8.1 of [BD6].
- Complete the interval and cover conventions for $D_t$ and $A_p$, state the ball-inflation and remaining iteration steps needed by Theorem 8.3, and state its precise range of $p<n(n+1)$.
- State Section 9, Theorem 9.1, and the steps that close the lower-dimensional induction and reach the critical exponent $p=n(n+1)$.


## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Theorem 1.2, [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).
