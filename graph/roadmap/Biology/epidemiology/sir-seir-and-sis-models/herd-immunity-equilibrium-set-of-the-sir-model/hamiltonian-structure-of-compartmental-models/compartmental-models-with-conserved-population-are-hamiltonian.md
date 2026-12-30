# Compartmental models with conserved population are Hamiltonian

Let $x^1, \dots, x^M$ be the sizes (or fractions) of the $M$ compartments of an epidemiological model, governed by

$$\dot x^\mu = f^\mu(x^1, \dots, x^{M-1}), \qquad \mu = 1, \dots, M,$$

with arbitrary rate functions $f^1, \dots, f^M$ depending on $(x^1, \dots, x^{M-1})$ (no smoothness assumption is needed for the algebraic bracket identities) and the total population conserved, $\dot x^1 + \dots + \dot x^M = 0$, so that $f^M = -(f^1 + \dots + f^{M-1})$.

**Theorem (Proposition 2 and Corollary 1 of the source).** The system is Hamiltonian with Hamiltonian the total population

$$H = \sum_{\mu=1}^{M} x^\mu$$

and the Poisson structure defined by the fundamental brackets

$$\{x^\mu, x^\nu\} = 0 \quad (\mu, \nu \le M-1), \qquad \{x^\mu, x^M\} = f^\mu(x^1, \dots, x^{M-1}) \quad (\mu \le M - 1).$$

That is, $\dot x^\mu = \{x^\mu, H\}$ for every $\mu$.

For the generalized SIR model $\dot S = -\beta S I + \varphi_1(S, I)$, $\dot I = \beta S I - \alpha I + \varphi_2(S, I)$, $\dot R = \alpha I - \varphi_1 - \varphi_2$, this gives $H = S + I + R$ with $\{S, I\} = 0$, $\{S, R\} = -\beta S I + \varphi_1$, $\{I, R\} = -\alpha I + \beta S I + \varphi_2$ (Proposition 1 of the source).

## Sources

- A. Ballesteros, A. Blasco and I. Gutierrez-Sagredo, *Hamiltonian structure of compartmental epidemiological models*, Physica D 413 (2020), 132656. DOI: <https://doi.org/10.1016/j.physd.2020.132656>. PMCID: PMC7375975.
