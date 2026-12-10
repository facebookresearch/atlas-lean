# Reparameterization of the Gaussian experiment with a finite identified set

In the [Gaussian process experiment](weakly-identified-gmm-and-its-gaussian-process-experiment.md) with a finite identified set $\Theta_0 = \{\theta_1, \dots, \theta_r\}$, let $\Sigma$ be the symmetric positive definite $rk \times rk$ covariance matrix of $g = (g(\theta_1)', \dots, g(\theta_r)')'$. For a vector $v \in \mathbb R^{rk}$ write $v(\theta_j)$ for its $j$-th block of $k$ entries, and for a $k \times rk$ matrix $M$ write $M_j$ for its $j$-th $k \times k$ block of columns. Let $A$ be a $k \times rk$ matrix such that every block $(A\Sigma)_j$, $j = 1, \dots, r$, is nonsingular, and put

$$
P = I - \Sigma A' (A \Sigma A')^{-1} A, \qquad \tilde\Sigma = P \Sigma, \qquad \xi = A g, \qquad h = P g.
$$

**Theorem.**

1. $A\Sigma A'$ is nonsingular, $P^2 = P$, $P \Sigma A' = 0$, $\tilde\Sigma$ is symmetric, and the range $\mathcal H_\mu$ of $P$ equals the range of $\tilde\Sigma$ and has dimension $(r - 1)k$.
2. The map $(\theta^*, m) \mapsto (\theta^*, P m)$ is a bijection from

    $$
    \{(\theta_j, m) : 1 \le j \le r,\ m \in \mathbb R^{rk},\ m(\theta_j) = 0\}
    $$

    onto $\Theta_0 \times \mathcal H_\mu$. Its inverse sends $(\theta_j, \mu)$ to $m = \mu - \Sigma A' \bigl((A\Sigma)_j'\bigr)^{-1} \mu(\theta_j)$.

3. If $g$ has mean $m$ and covariance $\Sigma$, then $\xi$ has mean $A m$ and covariance $A \Sigma A'$, $h$ has mean $\mu = P m$ and covariance $\tilde\Sigma$, and $\mathrm{Cov}(h, \xi) = 0$.

So the parameter space, whose $m$-component is the non-convex union of the subspaces $\{m(\theta_j) = 0\}$, becomes the product of $\Theta_0$ with a single linear subspace, and the observation splits into $\xi$, whose mean carries $\theta^*$, and $h$, whose mean is the nuisance parameter $\mu$.

**Proof.** (1.) Each block $(A\Sigma)_j$ has rank $k$, so $A\Sigma$ and hence $A$ have rank $k$; since $\Sigma$ is positive definite, $A\Sigma A'$ is positive definite. Put $Q = \Sigma A'(A\Sigma A')^{-1} A$. Then $Q^2 = \Sigma A'(A\Sigma A')^{-1}(A\Sigma A')(A\Sigma A')^{-1}A = Q$, so $P^2 = I - 2Q + Q^2 = P$. Also $P\Sigma A' = \Sigma A' - \Sigma A'(A\Sigma A')^{-1} A \Sigma A' = 0$, and $\tilde\Sigma = \Sigma - \Sigma A'(A\Sigma A')^{-1} A \Sigma$ is symmetric. Since $\Sigma$ is invertible, $P\Sigma$ and $P$ have the same range. As $P$ is idempotent, its rank is its trace,

$$
rk - \operatorname{tr}\bigl((A\Sigma A')^{-1} A \Sigma A'\bigr) = rk - k.
$$

(2.) The map lands in $\Theta_0 \times \mathcal H_\mu$. Because $\Sigma$ is symmetric, the $j$-th block of rows of $\Sigma A'$ is $(A\Sigma)_j'$, which is nonsingular.

*Injective.* Let $m(\theta_j) = 0$ and $\mu = Pm$. Then $m = \mu + \Sigma A' c$ with $c = (A\Sigma A')^{-1} A m$. Taking the $j$-th block gives $0 = \mu(\theta_j) + (A\Sigma)_j' c$, so $c = -((A\Sigma)_j')^{-1} \mu(\theta_j)$, and $m$ is determined by $(\theta_j, \mu)$.

*Surjective.* For $\mu \in \mathcal H_\mu$, the vector $m = \mu - \Sigma A'((A\Sigma)_j')^{-1} \mu(\theta_j)$ has $m(\theta_j) = \mu(\theta_j) - \mu(\theta_j) = 0$. Moreover $Pm = P\mu - P\Sigma A'(\cdots) = \mu$, because $P\mu = \mu$ for $\mu$ in the range of the idempotent $P$, and $P\Sigma A' = 0$.

(3.) For matrices $M$ and $N$, $Mg$ has mean $Mm$, and $\mathrm{Cov}(Mg, Ng) = M\Sigma N'$ by bilinearity of covariance. Hence $\mathrm{Var}(\xi) = A\Sigma A'$ and $\mathrm{Cov}(h, \xi) = P\Sigma A' = 0$. Moreover

$$
\mathrm{Var}(h) = P\Sigma P' = P\Sigma - P\Sigma A'(A\Sigma A')^{-1} A\Sigma = P\Sigma = \tilde\Sigma,
$$

using $P' = I - A'(A\Sigma A')^{-1} A \Sigma$.

The source states this case of its Lemma 1 in the finite-$\Theta$ example on p. 724 and draws from part 3 the independence of $\xi$ and $h$, which holds because $(\xi, h)$ is a linear image of a Gaussian vector; this page states the covariance identity. The source's Lemma 1 covers a general compact $\Theta_0$ and any linear functional $A$ with $\mathrm{Cov}(A(g), g(\theta))$ nonsingular for all $\theta$; that general case is not stated here.

## Depends on

- [Weakly identified GMM and its Gaussian process experiment](weakly-identified-gmm-and-its-gaussian-process-experiment.md)

## Proof depends on

No page prerequisites beyond those under Depends on: the proof is linear algebra written out on the page.

## Sources

- I. Andrews and A. Mikusheva, "Optimal decision rules for weak GMM", *Econometrica* 90(2):715–748, 2022, <https://doi.org/10.3982/ECTA18678>: Section 3.1.1, Lemma 1 and the finite-$\Theta$ special case on p. 724.
