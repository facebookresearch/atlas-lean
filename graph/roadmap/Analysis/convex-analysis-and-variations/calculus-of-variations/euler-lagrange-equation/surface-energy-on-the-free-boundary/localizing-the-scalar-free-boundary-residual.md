# Localizing the scalar free boundary residual

**Lemma (boundary test in Ivrii, §10.4.1, (10.4.5)–(10.4.6), p. 311).** Let $\Omega$ be a domain with smooth boundary, $\Sigma$ its prescribed boundary part, and $\Gamma$ a relatively open patch of $\partial\Omega$ disjoint from $\Sigma$. For a smooth scalar field $u$, write $b=M_z-L_p\cdot\nu$ on $\Gamma$, where $L_p$ is the derivative of the bulk integrand with respect to the gradient, evaluated at $(x,u,\nabla u)$, $M_z$ is the derivative of the surface integrand with respect to the field value, evaluated at the trace of $u$, and $\nu$ is the inward unit normal. Assume $b$ is continuous on $\Gamma$. If

$$\int_\Gamma b\varphi\,d\sigma=0$$

for every smooth variation $\varphi$ on $\overline\Omega$ vanishing on $\Sigma$, where $d\sigma$ is surface measure, then $b=0$ on $\Gamma$.

**Proof.** Use the local sign argument of Lemma 10.3.1 (p. 308), which Ivrii invokes for the boundary integral in §10.4.1 (p. 310). If $b(x_0)>0$ at a point $x_0$ of $\Gamma$, choose an ambient ball about $x_0$ whose boundary intersection lies entirely in the part of $\Gamma$ where $b>0$. Take a smooth nonnegative cutoff supported in that ball and positive at $x_0$. Its restriction to $\overline\Omega$ vanishes on $\Sigma$, and its trace is positive near $x_0$ in the smooth patch. The surface integral is strictly positive, contrary to the hypothesis. Applying the same argument to $-b$ rules out negative values. This uses only localized traces of cutoffs, not an extension of arbitrary boundary data.

## Depends on

- [Scalar domain functional with a free boundary term](scalar-domain-functional-with-a-free-boundary-term.md)
- [Stationarity with fixed values on part of the boundary](stationarity-with-fixed-values-on-part-of-the-boundary.md)

## Proof depends on

- [Smooth cutoffs on `ℝⁿ`](../../../../../Probability/stochastic-calculus/fokker-planck-equation/exists-cutoff.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=321), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), Lemma 10.3.1, p. 308 (local sign test); §10.4.1, (10.4.1)–(10.4.3), p. 310 (admissible variations and boundary testing), and (10.4.5)–(10.4.6), p. 311 (surface-energy residual).
