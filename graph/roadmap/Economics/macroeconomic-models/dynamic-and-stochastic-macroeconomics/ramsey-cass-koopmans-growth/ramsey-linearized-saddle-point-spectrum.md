# Saddle-point eigenvalues of the linearized Ramsey system

Linearizing the two-dimensional discrete-time Ramsey–Cass–Koopmans capital–consumption dynamics at the modified golden-rule steady state produces a $2 \times 2$ Jacobian with one stable eigenvalue in $(0, 1)$ and one unstable eigenvalue greater than $1$.

Let $(k^*, c^*)$ be the unique positive [modified golden-rule steady state](ramsey-euler-equation-and-modified-golden-rule.md) of a discrete-time Ramsey–Cass–Koopmans economy, with $1 + f'(k^*) - \delta = 1/\beta > 1$, $f''(k^*) < 0$, and $u''(c^*) < 0$. Define the strictly positive curvature ratio

$$
\gamma = \frac{\beta u'(c^*) f''(k^*)}{u''(c^*)} > 0.
$$

**Lemma (Stokey–Lucas–Prescott Section 6.3).** The $2 \times 2$ Jacobian $J$ of the local transition map $(k_t, c_t) \mapsto (k_{t+1}, c_{t+1})$ defined implicitly by the resource constraint and Euler equation at $(k^*, c^*)$ satisfies

$$
\det(J) = \frac{1}{\beta} > 1, \qquad \operatorname{tr}(J) = 1 + \frac{1}{\beta} + \gamma > 1 + \det(J).
$$

Consequently, the characteristic polynomial $p(\lambda) = \lambda^2 - \operatorname{tr}(J)\lambda + \det(J)$ satisfies $p(0) = 1/\beta > 0$ and $p(1) = -\gamma < 0$, so $J$ has two distinct real positive eigenvalues satisfying $0 < \lambda_1 < 1 < \lambda_2$.

**Proof sketch.** Differentiating $k_{t+1} = f(k_t) + (1-\delta)k_t - c_t$ gives $\partial k_{t+1}/\partial k_t = 1/\beta$ and $\partial k_{t+1}/\partial c_t = -1$. Differentiating the Euler equation $u'(c_t) = \beta u'(c_{t+1})(1 + f'(k_{t+1}) - \delta)$ implicitly around $(k^*, c^*)$ gives $dc_{t+1} = dc_t - \gamma\, dk_{t+1}$, so $J$ has rows $(1/\beta, -1)$ and $(-\gamma/\beta, 1 + \gamma)$, yielding $\det(J) = 1/\beta$ and $\operatorname{tr}(J) = 1 + 1/\beta + \gamma$. Since $p(0) > 0$, $p(1) < 0$, and $\lim_{\lambda \to \infty} p(\lambda) = +\infty$, $J$ has one root in $(0, 1)$ and one in $(1, \infty)$.

## Depends on

- [Ramsey Euler equation and the modified golden rule](ramsey-euler-equation-and-modified-golden-rule.md)

## Proof depends on

- [Ramsey Euler equation and the modified golden rule](ramsey-euler-equation-and-modified-golden-rule.md)

## Sources

- Nancy L. Stokey, Robert E. Lucas Jr., and Edward C. Prescott, *Recursive Methods in Economic Dynamics*, Harvard University Press, 1989, [doi:10.2307/j.ctvjnrt76](https://doi.org/10.2307/j.ctvjnrt76), Sections 6.3–6.4 (linearized stability around the steady state, pp. 142–150).
