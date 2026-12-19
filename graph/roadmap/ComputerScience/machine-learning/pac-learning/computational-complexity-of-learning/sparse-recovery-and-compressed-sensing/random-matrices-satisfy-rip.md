# Random subgaussian matrices satisfy the restricted isometry property

Random matrices whose norm concentration holds with exponentially small failure probability satisfy the restricted isometry property of order $s$ with high probability once $m \ge C s\log(eN/s)$.

Let $\Phi$ be an $m \times N$ random matrix such that for some function $c_0 : (0,1) \to (0, \infty)$, every nonzero $x \in \mathbb{R}^N$ and every $\varepsilon \in (0,1)$,

$$
\Pr\big( \big|\|\Phi x\|_2^{2} - \|x\|_2^{2}\big| > \varepsilon\|x\|_2^{2} \big) \le 2e^{-m\,c_0(\varepsilon)}
$$

(for example i.i.d. Gaussian or symmetric Bernoulli entries of variance $1/m$). For $1 \le s \le N$, $\Phi$ satisfies the restricted isometry property of order $s$ with constant $\delta \in (0,1)$ if $(1 - \delta)\|x\|_2^2 \le \|\Phi x\|_2^2 \le (1 + \delta)\|x\|_2^2$ for all $s$-sparse $x$.

**Theorem (Baraniuk-Davenport-DeVore-Wakin).** For every $\delta \in (0,1)$ there are constants $c_1, c_2 > 0$, depending only on $\delta$ and on the function $c_0$, such that if $m \ge c_1 s\log(eN/s)$, then $\Phi$ satisfies the restricted isometry property of order $s$ with constant $\delta$ with probability at least $1 - 2e^{-c_2m}$.

## Expansion

For a fixed support $T$ of size $s$, a $\delta/4$-net of the unit sphere of $\mathbb{R}^T$ has at most $(12/\delta)^s$ points; the concentration inequality and a union bound give near-isometry on the net, which extends to the whole sphere by a standard bootstrapping argument. A union bound over the $\binom{N}{s} \le (eN/s)^s$ supports then requires $m c_0(\delta/2) \gtrsim s\log(eN/s) + s\log(12/\delta)$. A good expansion adds pages for the net argument on a fixed support and the union bound over supports.

## Depends on

- [The restricted isometry property of order $s$ with constant $\delta$](../../../../../Analysis/approximation-theory/sparse-recovery-under-the-restricted-isometry-pr/has-rip.md)
- [Distributional Johnson–Lindenstrauss lemma](../../../../randomized-algorithms/probabilistic-analysis-tools/distributional-johnsonlindenstrauss-lemma.md)

## Proof depends on

- [Distributional Johnson–Lindenstrauss lemma](../../../../randomized-algorithms/probabilistic-analysis-tools/distributional-johnsonlindenstrauss-lemma.md)
- [The restricted isometry property of order $s$ with constant $\delta$](../../../../../Analysis/approximation-theory/sparse-recovery-under-the-restricted-isometry-pr/has-rip.md)

## Sources

- Richard Baraniuk, Mark Davenport, Ronald DeVore, Michael Wakin, *A simple proof of the restricted isometry property for random matrices*, Constructive Approximation 28(3) (2008), Theorem 5.2 and Section 5 (RIP from concentration of measure). <https://doi.org/10.1007/s00365-007-9003-x>
