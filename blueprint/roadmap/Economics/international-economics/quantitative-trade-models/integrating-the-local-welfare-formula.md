# Integrating the local welfare formula

Let $\varepsilon < 0$, and let $s \mapsto \lambda(s) > 0$ and $s \mapsto W(s) > 0$ be continuous on $[0, 1]$ and differentiable on $(0, 1)$, with

$$\frac{d\ln W}{ds}(s) = \frac{1}{\varepsilon}\,\frac{d\ln\lambda}{ds}(s) \qquad (0 < s < 1).$$

**Theorem.** $W(1)/W(0) = \bigl(\lambda(1)/\lambda(0)\bigr)^{1/\varepsilon}$.

**Proof.** The function $u = \ln W - \varepsilon^{-1}\ln\lambda$ is continuous on $[0, 1]$ and has zero derivative on $(0, 1)$. By the mean value theorem $u(1) = u(0)$, that is $\ln W(1) - \ln W(0) = \varepsilon^{-1}(\ln\lambda(1) - \ln\lambda(0))$. Exponentiate.

## Depends on

No page: the statement is self-contained.

## Proof depends on

- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?", *American Economic Review* 102(1):94–130, 2012, <https://doi.org/10.1257/aer.102.1.94>: Section I, p. 99 ("Integrating the previous expression between the initial equilibrium ... and the new equilibrium"), and Appendix A, Proof of Proposition 1, Step 5, p. 122 ("Since $\varepsilon$ is constant across all equilibria, we can integrate Equation (A14) between the initial and new equilibrium"). The page isolates this step: $W$ is real income and $\lambda$ the domestic share along a path of equilibria; the existence of such a path is not addressed here. Read in the published version.
