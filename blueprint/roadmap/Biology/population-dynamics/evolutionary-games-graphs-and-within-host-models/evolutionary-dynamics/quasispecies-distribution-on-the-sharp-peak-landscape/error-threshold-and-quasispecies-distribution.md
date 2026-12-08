# Error threshold and quasispecies distribution

This page is about the stationary Hamming-class concentrations of Eigen's quasispecies model on the sharp peak landscape in the long-chain limit. It asks when the limiting system has a solution with a positive concentration of the master sequence, and what that solution is.

**Model.** Genotypes are binary sequences of length $\ell$. Each site mutates independently with probability $q$ at replication, so $M(u,v)=q^{d(u,v)}(1-q)^{\ell-d(u,v)}$, where the Hamming distance $d(u,v)$ is the number of sites where $u$ and $v$ differ. On the sharp peak landscape a master sequence $w^*$ has fitness $\sigma>1$ and all other genotypes have fitness $1$. Stationary concentrations $x(u)\ge0$, $\sum_ux(u)=1$, solve Eigen's system

$$
x(u)\sum_{v}x(v)f(v)=\sum_{v}x(v)f(v)M(v,u).
$$

Lumping by Hamming class $\mathcal H_k$ (distance $k$ from $w^*$), the class concentrations $y(k)=\sum_{u\in\mathcal H_k}x(u)$ satisfy the same type of system with a class mutation kernel $M_H(b,c)$. As motivation, this kernel tends to a Poisson weight in the long-chain limit, see [Long-chain limit of the Hamming class kernel](long-chain-limit-of-the-hamming-class-kernel.md).

**Limiting system.** In the long-chain regime $\ell\to\infty$, $q\to0$, $\ell q\to a\in(0,\infty)$, passing to the limit in the class system gives the infinite system

$$
y(k)\bigl((\sigma-1)y(0)+1\bigr)=\sum_{0\le h\le k}y(h)f_H(h)e^{-a}\frac{a^{k-h}}{(k-h)!},\qquad k\ge0,
$$

where $f_H(0)=\sigma$ and $f_H(h)=1$ for $h\ge1$ are the class fitnesses. Under the normalization, $(\sigma-1)y(0)+1$ is the mean fitness. A solution is a sequence $(y(k))_{k\ge0}$ with $y(k)\ge0$ and $\sum_ky(k)=1$. Its master concentration is $y(0)$.

**Theorem.** Let $\sigma>1$ and $a\in(0,\infty)$. The limiting system admits a solution with positive master concentration if and only if $\sigma e^{-a}>1$ (error threshold). Then $y(0)=(\sigma e^{-a}-1)/(\sigma-1)$ and for all $k\ge0$

$$
y(k)=(\sigma e^{-a}-1)\frac{a^k}{k!}\sum_{h\ge1}\frac{h^k}{\sigma^h},
$$

which defines a probability distribution on $\{0,1,2,\dots\}$, the *quasispecies distribution* with parameters $(\sigma,a)$. Its generating function in a formal variable $X$ is $\sum_ky(k)X^k=(\sigma e^{-a}-1)\,e^{aX}/(\sigma-e^{aX})$. Equivalently, for $k\ge1$,

$$
y(k)=(\sigma e^{-a}-1)\frac{a^k}{k!}\frac{\sigma}{(\sigma-1)^{k+1}}\sum_{h=0}^{k-1}\Bigl\langle {k \atop h}\Bigr\rangle\sigma^h
=(\sigma e^{-a}-1)\frac{a^k}{k!}\frac{\sigma}{\sigma-1}\sum_{h=1}^{k}\frac{h!\,\left\{ {k \atop h} \right\}}{(\sigma-1)^h},
$$

where $\langle{k\atop h}\rangle$ is the number of permutations of $\{1,\dots,k\}$ with exactly $h$ ascents (Eulerian numbers), and $\{{k\atop h}\}$ is the number of partitions of a $k$-set into $h$ nonempty blocks (Stirling numbers of the second kind).

## Depends on

- [Eigen's error threshold](../../../eigen-s-quasispecies-error-threshold/master-equilibrium-exp-pos-iff.md)

## Proof depends on

None.

## Expansion

Since mean fitness equals $(\sigma-1)y(0)+1$ under the normalization, the limiting system is triangular. The $k=0$ equation $y(0)((\sigma-1)y(0)+1)=\sigma e^{-a}y(0)$ fixes $y(0)$, which is positive exactly above the error threshold. The higher equations give the recursion $\sigma y(k)=\sigma y(0)a^k/k!+\sum_{1\le h\le k}y(h)a^{k-h}/(k-h)!$. Multiplying by $X^k$ and summing turns this into $g(X)e^{aX}=\sigma g(X)-y(0)(\sigma-1)e^{aX}$. Expanding $e^{aX}/(\sigma-e^{aX})$ as a geometric series in $e^{aX}/\sigma$ gives the series formula. The finite forms follow from the classical identities $\sum_{h\ge1}h^ks^h=s(1-s)^{-k-1}\sum_h\langle{k\atop h}\rangle s^h$ with $s=1/\sigma$, the symmetry $\langle{k\atop h}\rangle=\langle{k\atop k-1-h}\rangle$, and $\sum_{h\ge j}\langle{k\atop h}\rangle\binom{h}{j}=(k-j)!\{{k\atop k-j}\}$.

## Sources

- Raphaël Cerf, Joseba Dalmau, *The quasispecies distribution*, arXiv (2016). Section 6 (Long chain regime: the system $(\mathcal S_{sp})$ and the error threshold), Section 7 (The distribution of the quasispecies, Definition 7.1), Section 8 (Eulerian numbers), Section 9 (Stirling numbers). <https://doi.org/10.48550/arXiv.1609.05738> Published version: R. Cerf and J. Dalmau, The Quasispecies Equation and Classical Population Models, Springer (2022), <https://doi.org/10.1007/978-3-031-08663-2>.
