# Exact discretization of logistic equations with piecewise constant arguments

**Setting.** Population models with piecewise constant arguments freeze the interaction terms at the last integer time: for a vector of densities $y(t) = (y_1, \dots, y_k)$ each component obeys, on every interval $n \le t < n+1$,

$$x'(t) = x(t)\big(A(y(n)) - b\, x(t)\big), \qquad b > 0,$$

where $x = y_i$ and $A$ is a given function (intrinsic growth plus interaction terms evaluated at $t = n$). Write $A_n = A(y(n))$.

**Proposition (exact one-step map).** For $x(n) > 0$ the solution on $[n, n+1)$ is positive, and at $t = n+1$

$$x(n+1) = \frac{A_n\, x(n)}{b\, x(n) + \big(A_n - b\, x(n)\big) e^{-A_n}} \qquad (A_n \ne 0),$$

with the limit $x(n+1) = x(n)/(1 + b\,x(n))$ when $A_n = 0$. Hence the continuous-time system is equivalent to an explicit system of difference equations whose global behavior is that of the original model at integer times.

**Proposition (diagonal multiplier).** If $A$ does not depend on $x$ and $A > 0$, the one-dimensional map $f(x) = A x / (b x + (A - bx) e^{-A})$ has the positive fixed point $x^* = A/b$ with $f'(x^*) = e^{-A} \in (0,1)$, so $x^*$ is locally asymptotically stable.

**Proposition (Jacobian of a five-class model).** In the source's model of the spread of a coronavirus from its natural host to humans, five densities $S$, $C_1$, $C_2$, $M$ and $N$ each follow the setting above, with $b$ equal to $\alpha_1 r_1$, $\alpha_2 r_2$, $\alpha_3$, $\alpha_4 r_3$ and $\alpha_5 r_4$ respectively. The frozen growth terms of $S$, $C_2$ and $N$ do not involve their own density, and that of $M$ is $r_3 - \sigma_2 - \gamma N/(1 + \kappa M)$, with $\kappa$ the constant of this saturating term. Let $\Lambda = (\bar S, \bar C_1, \bar C_2, \bar M, \bar N)$ be a positive equilibrium of the exact one-step system, and $\bar\psi_1, \dots, \bar\psi_5$ the frozen growth terms of the five densities at $\Lambda$. The Jacobian of the system at $\Lambda$ has the form

$$J(\Lambda) = \begin{pmatrix} a_{11} & a_{12} & 0 & a_{14} & 0 \\ a_{21} & a_{22} & 0 & a_{24} & 0 \\ a_{31} & a_{32} & a_{33} & a_{34} & 0 \\ 0 & 0 & 0 & a_{44} & a_{45} \\ 0 & 0 & 0 & a_{54} & a_{55} \end{pmatrix}$$

with

$$a_{11} = e^{-\bar\psi_1}, \qquad a_{33} = e^{-\bar\psi_3}, \qquad a_{55} = e^{-\bar\psi_5}, \qquad a_{44} = \frac{\kappa \gamma \bar N + \big(\alpha_4 r_3 (1 + \kappa \bar M)^2 - \kappa \gamma \bar N\big) e^{-\bar\psi_4}}{\alpha_4 r_3 (1 + \kappa \bar M)^2},$$

so its eigenvalues are $e^{-\bar\psi_3}$ and the roots of $(a_{11} - \lambda)(a_{22} - \lambda) - a_{12} a_{21}$ and of $(a_{44} - \lambda)(a_{55} - \lambda) - a_{45} a_{54}$.

**Lemma (second-order Schur–Cohn test).** The roots of $\lambda^2 - p\lambda - q = 0$ with real $p, q$ satisfy $|\lambda_{1,2}| < 1$ if and only if

$$|p| < 1 - q < 2 .$$

For a Jacobian with block-triangular structure the characteristic polynomial factors into such quadratics and linear factors, and the test is applied block by block.

## Depends on

- [Explicit solution of the logistic equation](../logistic.md)

## Expansion

On $[n, n+1)$ the equation is a Bernoulli equation. Setting $u = 1/x$ gives the linear equation $u' = -A_n u + b$, so $u(t) = b/A_n + (u(n) - b/A_n) e^{-A_n (t-n)}$, which stays positive when $u(n) > 0$; inverting at $t = n + 1$ gives the map. Differentiating $f$ and substituting $b x^* = A$ makes the denominator equal $A$ and leaves $f'(x^*) = e^{-A}$. The quadratic test follows from the Jury conditions $1 - p - q > 0$, $1 + p - q > 0$, $|q| < 1$ for $\lambda^2 - p \lambda - q$. These facts are the backbone of the local and global stability analysis of a five-class bat, intermediate host and human coronavirus spillover model with piecewise constant arguments.

## Remarks

The source displays the entry $a_{22}$ as $(\theta + \alpha_2 r_2) e^{-\bar\psi_2}/(\alpha_2 r_2)$; the layout of its display is uncertain there, and the statement does not give $a_{22}$. Its display of $\bar\psi_4$ also shows $\bar S$ after $\sigma_2$, which its equation for $M$ does not contain; the statement follows the equation.

## Sources

- F. Bozkurt, A. Yousef, D. Baleanu, J. Alzabut, "A mathematical model of the evolution and spread of pathogenic coronaviruses from natural host to human host", Chaos, Solitons and Fractals 138 (2020) 109931, Section 3: Equations (3)–(5) (positivity and the difference system), Equations (6)–(8) (the Jacobian at the co-existing equilibrium and its characteristic equation) and Theorem 1 (the quadratic test, stated there for $p, q \in \mathbb{R}^+$); journal version at <https://pmc.ncbi.nlm.nih.gov/articles/PMC7280153/> (PMCID PMC7280153; doi:10.1016/j.chaos.2020.109931).
