# Duality for the optimal Skorokhod embedding problem

In the setting of the [optimal Skorokhod embedding problem](optimal-skorokhod-embedding-problem.md), let $\gamma : S \to \mathbb R$ be lower semicontinuous and bounded from below. Let $D_\gamma$ be the supremum of $\int \psi\,d\mu$ over continuous $\psi : \mathbb R \to \mathbb R$ for which there is a continuous $(\mathcal G_t)$-martingale $M$ with $M_0 = 0$ almost surely and $M_t + \psi(B_t) \le \gamma((B_s)_{s \le t}, t)$ for all $t \ge 0$, where for some $a, b, c > 0$, $|M_t| \le a + bt + cB_t^2$ and $|\psi(y)| \le a + by^2$. Then $P_\gamma = D_\gamma$.

## Depends on

- [The optimal Skorokhod embedding problem](optimal-skorokhod-embedding-problem.md)

## Proof depends on

- [Existence of optimal Skorokhod embeddings](existence-of-optimal-skorokhod-embeddings.md)

## Proof route

Integrating the constraint along a solution $\tau$ of (SEP) gives $D_\gamma \le P_\gamma$. For the converse, randomized stopping times embedding $\mu$ are identified with couplings of Wiener measure on paths and stopping times with $\mu$ that satisfy an adaptedness constraint, and a duality theorem for transport problems with lower semicontinuous, predictable costs is combined with a min-max argument that adds the adaptedness constraint through martingales.

## Sources

- M. Beiglböck, A. M. G. Cox and M. Huesmann, "Optimal transport and Skorokhod embedding", *Inventiones Mathematicae* 208(2):327–400, 2017, <https://doi.org/10.1007/s00222-016-0692-2>, read from the published open-access version: Section 1, Theorem 1.2; Section 4, Theorem 4.2, Proposition 4.3 and Theorem 4.4.
