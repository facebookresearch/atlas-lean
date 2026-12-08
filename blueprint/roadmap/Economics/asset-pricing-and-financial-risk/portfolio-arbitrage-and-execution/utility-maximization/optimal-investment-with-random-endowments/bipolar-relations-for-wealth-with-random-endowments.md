# Bipolar relations for terminal wealth with random endowments

For the [utility maximization with random endowments](utility-maximization-with-random-endowments.md), let

$$\mathcal C(x, q) = \{g \ge 0 : g \le X_T + \langle q, f\rangle \text{ for some } X \in \mathcal X(x, q)\}$$

for $(x, q) \in \mathcal K$ and

$$\mathcal D(y, r) = \{h \ge 0 : h \le Y_T \text{ for some } Y \in \mathcal Y(y, r)\}$$

for $(y, r) \in \mathcal L$. Then:

1. each $\mathcal C(x, q)$ contains a strictly positive constant, and a nonnegative $g$ belongs to $\mathcal C(x, q)$ if and only if $E[gh] \le xy + \langle q, r\rangle$ for all $(y, r) \in \mathcal L$ and $h \in \mathcal D(y, r)$;
2. each $\mathcal D(y, r)$ contains a strictly positive random variable, and a nonnegative $h$ belongs to $\mathcal D(y, r)$ if and only if $E[gh] \le xy + \langle q, r\rangle$ for all $(x, q) \in \mathcal K$ and $g \in \mathcal C(x, q)$.

## Depends on

- [Utility maximization with random endowments](utility-maximization-with-random-endowments.md)

## Proof depends on

- [Integrability condition for random endowments](integrability-condition-for-random-endowments.md)

## Proof route

Take a maximal nonnegative wealth process $X'$ with $X'_T \ge \sum_i |f_i|$ and the set $\mathcal M'$ of measures in $\mathcal M$ under which $X'$ is a uniformly integrable martingale, which is dense in $\mathcal M$ in variation. Every $X \in \mathcal X(x, q)$ is a $Q$-supermartingale for $Q \in \mathcal M'$, since $X + (\max_i|q_i|)X'$ is a nonnegative wealth process. Conversely, a claim bounded below by a multiple of $-X'_T$ whose $Q$-expectations over $\mathcal M'$ are bounded by $\alpha$ is dominated by the terminal value of an acceptable process started at $\alpha$. Fatou limits and the optional decomposition show that the closure of $\mathcal K$ is the set of $(x, q)$ with $\mathcal X(x, q) \ne \emptyset$; the vectors of prices $E_Q[f]$ for $Q \in \mathcal M'$ fill exactly $\mathcal P$, and the density processes of such $Q$ belong to $\mathcal Y(1, E_Q[f])$. These facts give the two polar characterizations.

## Sources

- J. Hugonnier and D. Kramkov, "Optimal investment with random endowments in incomplete markets", *The Annals of Applied Probability* 14(2):845–864, 2004, <https://doi.org/10.1214/105051604000000134>, read from the IMS electronic reprint arXiv:math/0405293v1, which differs from the original only in pagination and typographic detail: Section 3, (22)–(25), Proposition 1, and Lemmas 4–10 with their proofs.
