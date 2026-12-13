# Generic determinacy of equilibrium under quadratic concavity

Let $\mathcal{E}$ be a [basic economy](basic-economy-with-a-vector-lattice-of-commodities.md) with social endowment $\bar e$ and suppose that for each consumer $i$ there is a norm $\|\cdot\|_i$ on $X$ that is [adapted to $U_i$](adapted-norm-and-quadratic-concavity.md) on weakly compact subsets of $P_i'(\bar e)$, and that $U_i$ is [quadratically concave](adapted-norm-and-quadratic-concavity.md) with respect to $\|\cdot\|_i$ on weakly compact subsets of $P_i'(\bar e)$.

Let $D_0(\bar e)$ be the set of endowment profiles $e \in X_+^m$ with $\sum_i e_i = \bar e$ and every $e_i \ne 0$, and write $\mathcal{E}(e)$ for the economy with endowments $e$. It is *determinate* if it has finitely many equilibria and the correspondence from $D_0(\bar e)$ to $X_+^m$ taking a profile to its equilibrium allocations is continuous at $e$. Fix $e^* \in X^m$ with $\sum_i e^*_i = \bar e$ and $v \in X_+ \setminus \{0\}$, and put

$$A(e^*, v) = \Big\{\alpha \in \mathbb{R}^m : \sum_i \alpha_i = 0,\ e^*_i + \alpha_i v > 0 \text{ for all } i\Big\},$$

with $e^\alpha_i = e^*_i + \alpha_i v$.

**Theorem.** The set of $\alpha \in A(e^*, v)$ for which $\mathcal{E}(e^\alpha)$ is determinate has full $(m-1)$-dimensional Lebesgue measure in $A(e^*, v)$.

## Depends on

- [Basic economy with a vector lattice of commodities](basic-economy-with-a-vector-lattice-of-commodities.md)
- [Adapted norm and quadratic concavity](adapted-norm-and-quadratic-concavity.md)

## Proof depends on

None.

## Proof sketch

A proof must:

- parametrize Pareto optima by welfare weights $\lambda$ in the simplex $\Lambda$: the planner's problem of maximizing $\sum_i \lambda_i U_i(x_i)$ over feasible allocations has a unique solution $x(\lambda)$, weakly continuous in $\lambda$, with $x(\Lambda^0) = P'(\bar e)$ for the strictly positive weights $\Lambda^0$;
- show that a nonzero price supports a Pareto optimum with no zero bundle exactly when it is a positive multiple of $p(\lambda) = \bigvee_i \lambda_i DU_i(x_i(\lambda))$ for the weights that produce it, so that, as in the source's Lemmas 4.2 and 4.3, the equilibria of $\mathcal{E}(e)$ correspond to the zeros in $\Lambda^0$ of the excess spending map $S_i(\lambda, e) = p(\lambda) \cdot (x_i(\lambda) - e_i)$, $i < m$;
- use the adapted norms and quadratic concavity to show that $x(\cdot)$ and $S(\cdot, e)$ are locally Lipschitz on $\Lambda^0$, uniformly in $e \in D_0(\bar e)$, and that $S$ is jointly continuous;
- normalize $\hat p(\lambda) = p(\lambda)/(p(\lambda) \cdot v)$, note that the normalized map satisfies $\hat S(\lambda, e^\alpha) = \sigma(\lambda) - \alpha_{-m}$ for $\sigma = \hat S(\cdot, e^*)$ and $\alpha_{-m} = (\alpha_1, \dots, \alpha_{m-1})$, and apply Sard's theorem for locally Lipschitz maps (Rader) to conclude that $0$ is a regular value of $\hat S(\cdot, e^\alpha)$ for almost every $\alpha$;
- at such $\alpha$, show that the equilibrium weights are locally unique and lie in the compact set of individually rational weights inside $\Lambda^0$, hence finitely many, and that the equilibrium correspondence is upper hemicontinuous by joint continuity of $S$ and lower hemicontinuous by invariance of the Brouwer degree under small perturbations.

## Sources

- C. Shannon and W. R. Zame, "Quadratic concavity and determinacy of equilibrium", *Econometrica*, 2002, <https://doi.org/10.1111/1468-0262.00298>: Section 4 (Lemmas 4.1–4.3 and the excess spending map), Sections 5–6 (Lemmas 5.1 and 6.1) and Section 7 (the definition of determinacy and Theorem 7.1 with its proof). Read from the working paper dated September 22, 1999, revised January 12, 2001, on the first author's university page; the published version is not held, and differences from it are unassessed.
