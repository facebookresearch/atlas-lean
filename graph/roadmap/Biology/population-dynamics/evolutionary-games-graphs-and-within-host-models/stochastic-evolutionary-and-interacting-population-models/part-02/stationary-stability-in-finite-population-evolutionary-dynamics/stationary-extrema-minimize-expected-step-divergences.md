# Stationary extrema and expected-step divergences

**Incentive process.** A population of fixed size $N$ consists of $a_i$ individuals of type $A_i$, $i = 1,\dots,n$; write $\bar a = a/N$. An *incentive* $\varphi(\bar a) = (\varphi_1(\bar a), \dots, \varphi_n(\bar a))$, positive at interior states (e.g. the replicator incentive $\varphi_i = \bar a_i f_i(\bar a)$ for a fitness landscape $f$), and a mutation matrix $M$ define the reproduction probabilities

$$ p_i(\bar a) = \frac{\sum_k \varphi_k(\bar a) M_{ki}}{\sum_k \varphi_k(\bar a)}. $$

In each step an individual reproduces with type distribution $p(\bar a)$ and a uniformly chosen individual dies, so $T_a^{a + i_{\alpha\beta}} = p_\alpha(\bar a)\,\bar a_\beta$ for $\alpha \ne \beta$, where $i_{\alpha\beta}$ adds one $A_\alpha$ and removes one $A_\beta$. The Wright–Fisher variant samples the next generation multinomially from $p(\bar a)$. Let $s$ be the stationary distribution, $E(\bar a)$ the expected distribution after one step, and for $0 \le d \le 1$

$$ \hat D_d(x, y) = \frac{1}{1-d}\sum_i\Big[\frac{x_i^{2-d} - y_i^{2-d}}{2-d} - y_i^{1-d}(x_i - y_i)\Big] \quad (0 < d < 1), $$

with $\hat D_0(x,y) = \frac12\|x-y\|^2$ and $\hat D_1(x,y) = \sum_i x_i\log(x_i/y_i)$ the relative entropy; put $D_d(a) = \hat D_d(E(\bar a), \bar a)$. A state is an *ISS candidate* if $\bar a = p(\bar a)$, and *stationary stable* if $s$ has a local maximum there.

The [expected-step characterization](../../../stationary-stability-of-the-incentive-process/tfae-expected-dist.md) relates the ISS-candidate equation to the expected next state and the divergences. In the two-type incentive process, the [stationary-extrema theorem](../../../stationary-stability-of-the-incentive-process/abs-reproduction-prob-sub-lt-of-is-stati.md) gives the hypotheses under which stationary extrema nearly satisfy the ISS-candidate equation for large populations.

## Remarks

The source's claims beyond the statement above. For two types and a continuous incentive and mutation matrix, Harper and Fryer claim that once $N$ is large enough, each state where $s$ has a local maximum or minimum locally minimizes $D_d$ for $0 \le d < 1$, and each such state in the interior locally minimizes $D_1$ (Section 4, Theorem 1). They claim the same for the $k$-fold process, the chain whose transition matrix is the $k$-th power of that of the incentive process (Section 4.1, Corollary 7). The authors call a state probability-flow neutral when its unweighted incoming and outgoing transition sums agree. Proposition 8 and the proof of Theorem 2 instead use approximate equality. For $n$ types and a continuous incentive and mutation matrix, Theorem 2 claims that once $N$ is large enough, every flow-neutral state is a local minimum of $D_d$ for $0 \le d < 1$, and every interior stationary extremum a local minimum of $D_1$ (Section 5). For the Wright–Fisher process with a continuous incentive and mutation matrix, Theorem 4 (Section 6) supposes that $a$ is a global maximizer of $s$, that $s$ is symmetric around $a$ and that, when $a$ is not the centre, $s$ is negligible away from $a$. It then claims that once $N$ is large, $a$ satisfies the ISS-candidate equation and minimizes $D_d$. For the Moran process with two types, linear fitness landscapes and a mutation rate that tends to $0$ as $N \to \infty$, they claim that in this limit no more than one interior state can be stationary stable (Section 4, Corollary 4).

## Sources

- Marc Harper, Dashiell Fryer, "Stationary stability for evolutionary dynamics in finite populations", arXiv:1311.0941v3, Section 2 (incentive process, Wright–Fisher process, stationary distributions), Section 3 (distance functions, Propositions 1–3), Section 4 (Lemma 1, Theorem 1, Corollary 4, Propositions 5–6, Corollary 7), Section 5 (Proposition 8, Theorems 2–3), Section 6 (Theorem 4). <https://doi.org/10.48550/arXiv.1311.0941>. Published version: Entropy 18(9) (2016), article 316, <https://doi.org/10.3390/e18090316>; locators above refer to the arXiv version.
