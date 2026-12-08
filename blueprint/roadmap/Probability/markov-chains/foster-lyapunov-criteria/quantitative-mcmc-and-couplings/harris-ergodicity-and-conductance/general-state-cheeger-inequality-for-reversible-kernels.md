# General-state Cheeger inequality for reversible Markov kernels

The Lawler–Sokal generalization of Cheeger's inequality sandwiches the $L^2(\pi)$ spectral gap $\gamma$ of any reversible Markov kernel on a general probability space between $k^2 / 8$ and $k$ in terms of its product-normalized conductance $k$ (hence $\Phi^2 / 8 \le \gamma \le 2\Phi$).

Let $(\mathcal{X}, \mathcal{B}, \pi)$ be a probability space and let $P$ be a Markov transition kernel reversible with respect to $\pi$. Let $\mathcal{E}(f, f) = \frac{1}{2} \iint (f(x) - f(y))^2 \, \pi(dx) P(x, dy)$ be its Dirichlet form on $L^2(\pi)$, let $\gamma = \inf\{\mathcal{E}(f, f) / \operatorname{Var}_\pi(f) : f \in L^2(\pi), \, \operatorname{Var}_\pi(f) > 0\}$ be the right spectral gap of $I - P$, and define the **Lawler–Sokal conductance** $k$ and the standard **conductance** $\Phi$ by

$$
k := \inf \left\{ \frac{\int_A P(x, A^c) \, \pi(dx)}{\pi(A)\pi(A^c)} : A \in \mathcal{B}, \; 0 < \pi(A) < 1 \right\}, \qquad \Phi := \inf \left\{ \frac{\int_A P(x, A^c) \, \pi(dx)}{\pi(A)} : A \in \mathcal{B}, \; 0 < \pi(A) \le \frac{1}{2} \right\}.
$$

Then

$$
\frac{k^2}{8} \le \gamma \le k, \qquad \text{and consequently} \qquad \frac{\Phi^2}{8} \le \gamma \le 2\Phi,
$$

since $\Phi \le k \le 2\Phi$. For a nonnegative-definite (e.g., lazy) reversible kernel where the spectrum of $P$ lies in $[0, 1]$, the absolute spectral gap equals $\gamma$ and satisfies the same two-sided bounds.

## Proof sketch

For the upper bound $\gamma \le k$, substitute $f = \mathbf{1}_A - \pi(A)$ for any $0 < \pi(A) < 1$ into the Rayleigh quotient, giving $\mathcal{E}(f, f) / \operatorname{Var}_\pi(f) = Q(A, A^c) / (\pi(A)\pi(A^c))$. For the lower bound $\gamma \ge k^2 / 8$, shift any nonconstant $f \in L^2(\pi)$ by a median $m$ so that $\pi(f > m) \le 1/2$ and $\pi(f < m) \le 1/2$, decompose into positive and negative parts $g_+ = (f - m)_+$ and $g_- = (m - f)_+$, and apply the coarea formula with Cauchy–Schwarz on the reversible edge measure $\pi(dx)P(x, dy)$. Because $\pi(A^c) \in [1/2, 1)$ whenever $0 < \pi(A) \le 1/2$, $\Phi \le k \le 2\Phi$ yields $\Phi^2 / 8 \le \gamma \le 2\Phi$.

## Depends on

- [s-Conductance and M-warm initial distributions](s-conductance-and-warm-start-mixing.md)
- [Spectral gap of a finite Markov kernel, in Dirichlet-form terms](../../../dirichlet-forms/spectral-gap.md)
- [Conductance of a set for a Markov kernel](../../../canonical-paths-and-multicommodity-flow/cheeger-s-inequality-the-easy-direction/conductance.md)

## Proof depends on

- [s-Conductance and M-warm initial distributions](s-conductance-and-warm-start-mixing.md)
- [Spectral gap of a finite Markov kernel, in Dirichlet-form terms](../../../dirichlet-forms/spectral-gap.md)
- [Conductance of a set for a Markov kernel](../../../canonical-paths-and-multicommodity-flow/cheeger-s-inequality-the-easy-direction/conductance.md)
- [Easy direction of Cheeger's inequality](../../../canonical-paths-and-multicommodity-flow/cheeger-s-inequality-the-easy-direction/gap-le-two-mul-conductance.md)

## Sources

- G. F. Lawler and A. D. Sokal, *Bounds on the $L^2$ spectrum for Markov chains and Markov processes: a generalization of Cheeger's inequality*, Transactions of the American Mathematical Society 309(2) (1988), 557–580, Theorem 2.1, [DOI:10.1090/S0002-9947-1988-0930082-9](https://doi.org/10.1090/S0002-9947-1988-0930082-9).
