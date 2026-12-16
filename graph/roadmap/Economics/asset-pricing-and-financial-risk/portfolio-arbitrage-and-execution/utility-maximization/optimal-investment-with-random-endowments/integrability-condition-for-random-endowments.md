# Integrability condition for random endowments

For the [utility maximization with random endowments](utility-maximization-with-random-endowments.md) (without assuming the standing condition on $\mathcal K$), the following are equivalent:

1. $(x, 0) \in \mathcal K$ for every $x > 0$;
2. for every $q \in \mathbb R^N$ there is $x \in \mathbb R$ with $\mathcal X(x, q) \ne \emptyset$;
3. some nonnegative wealth process $X$ satisfies $X_T \ge \sum_i |f_i|$;
4. $\sup_{Q \in \mathcal M} E_Q|f_i| < \infty$ for every $i$.

## Depends on

- [Utility maximization with random endowments](utility-maximization-with-random-endowments.md)

## Proof route

The equivalence of the first three conditions follows from the definitions of $\mathcal X(x, q)$ and $\mathcal K$. The equivalence of the last two is the duality between terminal values of nonnegative wealth processes and equivalent local martingale measures: a nonnegative claim is superreplicable from initial capital $x$ exactly when its expectation under every $Q \in \mathcal M$ is at most $x$.

## Sources

- J. Hugonnier and D. Kramkov, "Optimal investment with random endowments in incomplete markets", *The Annals of Applied Probability* 14(2):845–864, 2004, <https://doi.org/10.1214/105051604000000134>, read from the IMS electronic reprint arXiv:math/0405293v1, which differs from the original only in pagination and typographic detail: Section 2, Lemma 1 and its proof.
