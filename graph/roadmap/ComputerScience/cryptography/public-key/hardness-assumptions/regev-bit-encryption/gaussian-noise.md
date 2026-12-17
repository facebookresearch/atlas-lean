# Subset-noise tails for Regev’s Gaussian parameters

For dimension $n$ tending to infinity, take a prime $q$ between $n^2$ and $2n^2$, a fixed $\varepsilon>0$, and $m=\lceil(1+\varepsilon)(n+1)\log_2 q\rceil$ samples. Let $\alpha=\alpha(n)>0$ satisfy $\alpha\sqrt n\log n\to 0$. Draw a centered real normal variable of standard deviation $\alpha/\sqrt{2\pi}$, reduce it modulo one into $[0,1)$, multiply by $q$, and round to the nearest integer modulo $q$ (round ties to the smaller integer). Denote this law on $\mathbb Z_q$ by $\bar\Psi_\alpha$.

There is a negligible function $\delta(n)>0$ such that, for every sufficiently large $n$ and **every** $0\le k\le m$, the sum $E_k$ modulo $q$ of $k$ independent samples from $\bar\Psi_\alpha$ satisfies

$$
\Pr\!\left[|E_k|_q<\tfrac12\lfloor q/2\rfloor\right]>1-\delta(n).
$$

Here $E_0=0$, and $|x|_q$ is the distance of $x$ to zero modulo $q$. Negligibility means $n^c\delta(n)\to0$ for every constant $c>0$.

## Proof sketch

Regev compares the sum of the rounded samples with the sum before rounding. The total rounding displacement is at most $k\le m<q/32$ for sufficiently large $n$. For $k>0$ the unrounded sum on the unit circle is a wrapped normal of width $\sqrt{k}\,\alpha$. Since this width is $o(1/\sqrt{\log n})$ uniformly in $k\le m$, its distance from zero is less than $1/16$ except with negligible probability.

## Depends on

- [LWE error distribution](../lwe-errors.md)
- [Negligible advantage](../../../security-games/asymptotic-security/negligible-adv.md)

## Proof depends on

- [Convolution powers of a Gaussian are Gaussian](../../../../../Probability/infinite-divisibility-regular-variation/stable-distributions-and-domains-of-attraction/conv-pow-gaussian-real.md)
- [Two-sided Gaussian tail](../../../../../Probability/high-dimensional-probability/generic-chaining-and-gaussian-processes/gaussian-real-abs-tail.md)

## Sources

- O. Regev, [“On lattices, learning with errors, random linear codes, and cryptography”](https://arxiv.org/abs/2401.03703v1), *Journal of the ACM* 56(6), Article 34 (2009), §2, equations (7)–(8), and §5, parameter choice and Claim 5.2 with its proof.
