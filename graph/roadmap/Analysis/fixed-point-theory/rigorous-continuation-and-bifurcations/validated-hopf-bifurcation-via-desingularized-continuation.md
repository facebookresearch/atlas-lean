# Validated nondegenerate Hopf bifurcation via desingularized continuation

A computer-assisted criterion for a Hopf bifurcation in a polynomial ODE: continue the branch of periodic orbits of the [desingularized blow-up problem](desingularized-hopf-blow-up-vector-field.md) together with its first and second derivatives along the branch; finitely many sign conditions at the two ends of one validated step, checked against the uniform error bound $\hat{r}$, then, once the continuation step has been validated, prove that the amplitude changes sign and the parameter has a single nondegenerate turning point at the same place, which is a nondegenerate Hopf bifurcation.

**Nondegenerate Hopf bifurcation (van den Berg–Lessard–Queirolo, Definition 5.1).** Let $f : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}^n$ be polynomial, let $\breve{y}(\mu)$, $\mu \in [\mu_1, \mu_2]$, be a smooth family of equilibria, $f(\breve{y}(\mu), \mu) = 0$, and let $s \mapsto (\mathring{u}(\cdot\,; s), \mathring{\tau}(s), \mathring{\mu}(s))$, $s \in [0, 1]$, be a smooth curve, with $\mathring{\tau}(s) > 0$, of $2\pi\mathring{\tau}(s)$-periodic solutions of $\dot{u} = f(u, \mathring{\mu}(s))$ (constant solutions allowed). The curve has a nondegenerate Hopf bifurcation with respect to $\mu$ at $\mu_* \in (\mu_1, \mu_2)$ if for some $s_* \in (0, 1)$ we have $\mathring{\mu}(s_*) = \mu_*$, $\mathring{u}(\cdot\,; s_*) \equiv \breve{y}(\mu_*)$, the solution $\mathring{u}(\cdot\,; s)$ is not stationary for $s \ne s_*$, and

$$
\mathring{\mu}'(s_*) = 0, \qquad \mathring{\mu}''(s_*) \ne 0 .
$$

**Theorem (van den Berg–Lessard–Queirolo, Proposition 5.4).** Apply the uniform-contraction continuation theorem of the source (Theorem 2.5) to the Fourier form of the desingularized Hopf problem, extended by the equations for the first and second $s$-derivatives of all unknowns (Section 3), along the segment $\hat{x}_s = (1 - s)\hat{x}_0 + s\hat{x}_1$, obtaining a solution curve $\mathring{x}(s)$ within distance $\hat{r}$ of $\hat{x}_s$ for $s \in [0, 1]$, and assume the smoothness condition (3.1). Write $\hat{\tau}^{[i]}_j$, $\hat{\mu}^{[i]}_j$ and $\hat{a}^{[i]}_j$ for the $\tau$-, $\mu$- and $a$-components of the $i$-th derivative block ($i = 0, 1, 2$) of the end point $\hat{x}_j$ ($j = 0, 1$), and write $(\mathring{\tau}(s), \mathring{a}(s), \mathring{y}(s), \mathring{\mu}(s))$ for the finite-dimensional components and $\mathring{\bar{u}}_s$ for the $2\pi$-periodic function with the Fourier coefficients of the zeroth block of $\mathring{x}(s)$. Assume that the period stays positive, $\min\{\hat{\tau}^{[0]}_0, \hat{\tau}^{[0]}_1\} - \hat{r} > 0$, so that $\mathring{\tau}(s) > 0$ for every $s \in [0, 1]$. If

$$
\hat{\mu}^{[1]}_0 + \hat{r} < 0, \qquad \hat{\mu}^{[1]}_1 - \hat{r} > 0, \qquad \min\{\hat{\mu}^{[2]}_0, \hat{\mu}^{[2]}_1\} - \hat{r} > 0, \qquad \hat{a}^{[0]}_0 + \hat{r} < 0, \qquad \hat{a}^{[0]}_1 - \hat{r} > 0,
$$

then the curve of solutions of $\dot{u} = f(u, \mathring{\mu}(s))$ reconstructed in physical time,

$$
u_s(t) := \mathring{y}(s) + \mathring{a}(s)\, \mathring{\bar{u}}_s\bigl(t / \mathring{\tau}(s)\bigr), \qquad s \in [0, 1],
$$

which are $2\pi\mathring{\tau}(s)$-periodic because $\frac{d}{dt}\bigl(y + a\bar{u}\bigr) = \tau f(y + a\bar{u}, \mu)$ in the normalized time of (1.2) and (5.2), goes through exactly one nondegenerate Hopf bifurcation with respect to $\mu$ for $s \in [0, 1]$, folding to the right ($\mathring{\mu}'' > 0$); at it, $D_u f$ is invertible at the equilibrium, which therefore lies on a smooth family of equilibria. The conclusion persists when the two amplitude conditions are replaced by $\hat{a}^{[0]}_0 - \hat{r} > 0$ and $\hat{a}^{[0]}_1 + \hat{r} < 0$. If the three conditions on $\hat{\mu}$ are replaced by

$$
\hat{\mu}^{[1]}_0 - \hat{r} > 0, \qquad \hat{\mu}^{[1]}_1 + \hat{r} < 0, \qquad \max\{\hat{\mu}^{[2]}_0, \hat{\mu}^{[2]}_1\} + \hat{r} < 0,
$$

the same conclusion holds with the curve folding to the left ($\mathring{\mu}'' < 0$).

## Depends on

- [Desingularized blow-up vector field for Hopf bifurcations](desingularized-hopf-blow-up-vector-field.md)

## Proof depends on

- [Desingularized blow-up vector field for Hopf bifurcations](desingularized-hopf-blow-up-vector-field.md)
- [Validated pseudo-arclength continuation segments](validated-pseudo-arclength-continuation-segments.md)
- [Implicit function theorem on open product neighbourhoods](../../not-yet-classified/exists-unique-implicit-graph.md)

## Expansion

A sound expansion has separate pages for: (1) the Fourier-space continuation setting of the source's Section 2 for polynomial vector fields with affine phase, amplitude and continuation equations, conjugation symmetry and the uniform-contraction continuation theorem (Theorem 2.5) with the injectivity of the Jacobian along the curve (Remark 2.6); (2) the smoothness criterion (3.1) and the derivative-extended system (3.4)–(3.5) with Lemma 3.6, which identifies its solution blocks with the first and second derivatives of the curve; (3) the validated fold criterion for curves of periodic orbits (Definition 3.1 and Proposition 3.7), proved from the bound (3.8) and the intermediate value theorem; (4) the kernel analysis at $a = 0$ (Section 5, (5.6)–(5.10) and Remark 5.3), showing that a zero of the amplitude forces $\mathring{\mu}' = 0$, that only the Fourier modes $\pm k_0$ are active and that the equilibrium Jacobian is invertible; and (5) the assembly of these into Proposition 5.4 and Remark 5.5.

## Sources

- J. B. van den Berg, J.-P. Lessard, and E. Queirolo, *Rigorous verification of Hopf bifurcations via desingularization and continuation*, SIAM J. Appl. Dyn. Syst. 20(2) (2021), 573–607, Section 2, (2.11)–(2.15), Theorem 2.5 and Remark 2.6; Section 3, (3.1)–(3.8), Definition 3.1, Lemma 3.6 and Proposition 3.7; and Section 5, Definition 5.1, (5.2)–(5.11), Remark 5.3, Proposition 5.4 and Remark 5.5, [DOI:10.1137/20M1343464](https://doi.org/10.1137/20M1343464). Numbering follows the authors' version of the article; the reversed conditions with safety margins follow (3.9a)–(3.9c) and Remark 5.5.
