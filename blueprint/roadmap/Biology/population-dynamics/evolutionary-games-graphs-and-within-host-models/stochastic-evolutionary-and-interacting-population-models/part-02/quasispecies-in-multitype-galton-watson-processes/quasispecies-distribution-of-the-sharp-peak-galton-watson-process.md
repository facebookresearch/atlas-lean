# Quasispecies distribution of the sharp-peak Galton–Watson process

Fix a finite alphabet $\mathcal A$ with $\kappa$ letters and a sequence length $\ell \ge 1$. Individuals are genotypes $u \in \mathcal A^\ell$. On the **sharp peak landscape** a master sequence $w^*$ has fitness $A(w^*) = \sigma$ and every other sequence has fitness $1$. Mutations act independently at each locus: with probability $q \in (0,1)$ a letter is replaced by one of the other $\kappa - 1$ letters chosen uniformly, so the mutation kernel is

$$M(u,v) = \prod_{i=1}^{\ell}\Big((1-q)\mathbf 1_{u(i)=v(i)} + \frac{q}{\kappa-1}\mathbf 1_{u(i)\neq v(i)}\Big).$$

In the multitype Galton–Watson process $(X_n)_{n\ge0}$ on $\mathbb N^{\mathcal A^\ell}$, the population starts from a single individual of some genotype $u_0$; each individual of type $u$ independently has a Poisson$(A(u))$ number of children, and each child then mutates according to $M$, all offspring counts and mutations being independent. Write $|X_n|_1$ for the total population size and $\mathcal C_k$ for the set of sequences at Hamming distance $k$ from $w^*$.

The page assumes $\kappa \ge 2$, $\sigma > 1$, $a \in (0,\infty)$.

**Theorem.** The process survives with positive probability. Consider the joint limit $\ell \to \infty$, $q \to 0$, $\ell q \to a$, along a sequence of such processes, and fix $k \ge 0$. For each process, conditionally on non-extinction, the class frequency $\frac{1}{|X_n|_1}\sum_{u \in \mathcal C_k} X_n(u)$ converges almost surely as $n \to \infty$ to a deterministic number $L$, and in the joint limit:

- if $\sigma e^{-a} \le 1$, then $L \to 0$;
- if $\sigma e^{-a} > 1$, then

    $$L \to (\sigma e^{-a} - 1)\,\frac{a^k}{k!}\sum_{i \ge 1}\frac{i^k}{\sigma^i}.$$

## Remarks

**The source's claims beyond the statement above.** Dalmau's model section writes "κ ≥ 1" and "σ ≥ 1" (arXiv:1411.4488v4, p. 4), and his theorem takes "ℓq → a ∈ [0, ∞]" (p. 6). He calls the limit law on $\{0,1,2,\dots\}$ the quasispecies distribution $\mathcal Q(\sigma,a)$ and reads the condition $\sigma e^{-a} > 1$ as the error threshold.

## Sources

- Joseba Dalmau, "The distribution of the quasispecies for a Galton–Watson process on the sharp peak landscape", Journal of Applied Probability 53(2) (2016), 606–613, <https://doi.org/10.1017/jpr.2016.25>; arXiv:1411.4488v4, §2 pp. 4–5, Theorem 1 §3 p. 6, <https://doi.org/10.48550/arXiv.1411.4488>.
