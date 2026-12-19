# Initial simplex law of the finite-type lookdown directing process

**Lemma (finite-type specialization of Donnelly and Kurtz, equation (I.1) and proof of Theorem 4.1).** Let $K\ge 1$ be an integer, let $E=\{1,\ldots,K\}$ be the finite discrete type space, and let $\nu$ be a probability law on the simplex $\Delta_{K-1}=\{p\in[0,1]^K:\sum_{i=1}^K p_i=1\}$. Draw $P=(P_1,\ldots,P_K)$ with law $\nu$. Conditional on $P$, let the initial lookdown types $(X_j(0))_{j\ge 1}$ be independent and identically distributed in $E$, with $\mathbb P(X_j(0)=i\mid P)=P_i$ for each $i\in E$. Let $(X_j(t))_{j\ge 1,\,t\ge 0}$ be the infinite-level lookdown process on $E$ started from $(X_j(0))_{j\ge 1}$. Write $\delta_x$ for the point mass at $x\in E$, and let $Z$ be the common continuous directing process of this lookdown process, satisfying

$$
Z(t)=\lim_{n\to\infty}\frac{1}{n}\sum_{j=1}^n\delta_{X_j(t)}
$$

almost surely for each fixed $t\ge 0$, with the limit taken in the weak topology. Then

$$
Z(0)=\sum_{i=1}^K P_i\delta_i
$$

almost surely. In particular, $(Z(0)(\{i\}))_{i=1}^K$ has law $\nu$.

## Proof

Conditional on $P$, the joint law of the initial sequence is invariant under finite permutations because its entries are independent and identically distributed. Averaging over $P$ preserves this invariance, so $(X_j(0))_{j\ge 1}$ is exchangeable. The directing-process result linked below therefore supplies $Z$ with the stated empirical-limit property.

Conditional on $P$, for each $i\in E$ the indicators $\mathbf{1}_{\{X_j(0)=i\}}$, $j\ge 1$, are independent Bernoulli variables with common mean $P_i$. By the strong law of large numbers,

$$
\lim_{n\to\infty}\frac{1}{n}\sum_{j=1}^n \mathbf{1}_{\{X_j(0)=i\}}=P_i
$$

with conditional probability one. Since $E$ is finite, all $K$ limits hold together with conditional probability one and hence with unconditional probability one. These are the masses of the empirical measures at the singletons of $E$, so they imply weak convergence of the measures to $\sum_{i=1}^K P_i\delta_i$. By the defining empirical-limit property of $Z$ at $t=0$, the same measures converge almost surely to $Z(0)$. Uniqueness of the limit gives $Z(0)=\sum_{i=1}^K P_i\delta_i$ almost surely. Thus the vector of its masses equals $P$ almost surely and has law $\nu$.

## Depends on

- [The infinite-level lookdown process on a finite type space](../infinite-level-lookdown-process-finite-type-spac.md)
- [A common continuous directing process for the finite-type lookdown](../common-directing-process-of-the-infinite-lookdow.md)

## Sources

- P. Donnelly and T. G. Kurtz, “A countable representation of the Fleming–Viot measure-valued diffusion”, *Annals of Probability* 24(2):698–742, 1996, Introduction, equation (I.1), p. 698, and §4, proof of Theorem 4.1, p. 726, <https://doi.org/10.1214/aop/1039639359>.
