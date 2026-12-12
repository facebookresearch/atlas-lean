# Spectral algorithm for learning hidden Markov models

Hsu, Kakade and Zhang gave a spectral algorithm that learns hidden Markov models from low-order moments of observation sequences in polynomial time, under a rank condition on the transition and observation matrices.

**Theorem (Hsu–Kakade–Zhang, 2012).** Consider a hidden Markov model with $m$ hidden states and $n \ge m$ observation symbols, initial distribution $\pi \in \Delta_m$, column-stochastic transition matrix $T \in \mathbb{R}^{m \times m}$ ($T_{ij} = \Pr[h_{t+1} = i \mid h_t = j]$) and observation matrix $O \in \mathbb{R}^{n \times m}$ ($O_{xj} = \Pr[x_t = x \mid h_t = j]$). Assume $\pi > 0$ entrywise and that $T$ and $O$ have rank $m$. Let $P_1 \in \mathbb{R}^n$, $P_{2,1} \in \mathbb{R}^{n \times n}$ and $P_{3,x,1} \in \mathbb{R}^{n \times n}$ ($x \in [n]$) be the probabilities of the first symbol, of the first two symbols, and of the first three symbols with the middle one equal to $x$, computed from independent copies of the process started from $\pi$. Let $U$ be the top-$m$ left singular vectors of $P_{2,1}$, and define $b_1 = U^{\mathsf T}P_1$, $b_\infty = (P_{2,1}^{\mathsf T}U)^+P_1$ and $B_x = (U^{\mathsf T}P_{3,x,1})(U^{\mathsf T}P_{2,1})^+$. Then $U^{\mathsf T}O$ is invertible and, with $A_x = T\operatorname{diag}(O_{x,\cdot})$, one has $B_x = (U^{\mathsf T}O)A_x(U^{\mathsf T}O)^{-1}$ and $\Pr[x_1, \ldots, x_t] = b_\infty^{\mathsf T}B_{x_t}\cdots B_{x_1}b_1$ for every $t$ and word. When the moments are estimated from $N$ independent triples, the following holds, with $\sigma_m$ the $m$-th largest singular value. For a threshold $\varepsilon_0 > 0$ let $n_0(\varepsilon_0)$ be the least $j$ such that some set of $n - j$ observation symbols has total probability at most $\varepsilon_0$ under the law of $x_2$ (so $n_0(\varepsilon_0) \le n$). There is an absolute constant $C$ such that for all $0 < \varepsilon, \eta < 1$ and $t \ge 1$, with $\varepsilon_0 = \sigma_m(O)\sigma_m(P_{2,1})\varepsilon/(4t\sqrt m)$, if

$$
N \ge C\,\frac{t^2}{\varepsilon^2}\left(\frac{m}{\sigma_m(O)^2\sigma_m(P_{2,1})^4} + \frac{m\,n_0(\varepsilon_0)}{\sigma_m(O)^2\sigma_m(P_{2,1})^2}\right)\log\frac1\eta ,
$$

then with probability at least $1 - \eta$ the learned model satisfies $\sum_{x_1, \ldots, x_t}|\Pr[x_{1:t}] - \widehat{\Pr}[x_{1:t}]| \le \varepsilon$. Replacing $n_0(\varepsilon_0)$ by $n$ gives a conservative bound in terms of the alphabet size.

## Expansion

The observable-operator representation follows from $P_{2,1} = OT\operatorname{diag}(\pi)O^{\mathsf T}$ and $P_{3,x,1} = OA_xT\operatorname{diag}(\pi)O^{\mathsf T}$: the rank conditions make $U^{\mathsf T}O$ invertible and $(U^{\mathsf T}P_{2,1})^+$ a right inverse of the relevant factor, which yields the similarity $B_x = (U^{\mathsf T}O)A_x(U^{\mathsf T}O)^{-1}$ and hence the product formula. The finite-sample bound propagates the estimation error of the empirical moment matrices through the singular value decomposition (Wedin's theorem) and through the product of $t$ estimated operators, controlling the summed absolute error by induction on $t$.

Key unstated prerequisites needed before this node is ready for formalization:

- Observable operator representations of hidden Markov models and the similarity transform by $U^{\mathsf T}O$.
- Low-order moment matrices from independent triples and their factorizations.
- Wedin's perturbation theorem and error propagation through products of operators.

## Depends on

- [Scaled forward recursion: exact log-likelihood and filtering identities](../../probabilistic-graphical-models/hidden-markov-models/scaled-forward-recursion-and-log-likelihood-with.md)

## Proof depends on

- [Scaled forward recursion: exact log-likelihood and filtering identities](../../probabilistic-graphical-models/hidden-markov-models/scaled-forward-recursion-and-log-likelihood-with.md)

## Sources

- D. Hsu, S. M. Kakade and T. Zhang, "A spectral algorithm for learning hidden Markov models", Journal of Computer and System Sciences 78(5) (2012), 1460–1480, [doi:10.1016/j.jcss.2011.12.025](https://doi.org/10.1016/j.jcss.2011.12.025) (the rank condition, Condition 1; the observable representation, Lemma 3; the finite-sample theorem with the effective alphabet size $n_0(\varepsilon_0)$, Theorem 6).
