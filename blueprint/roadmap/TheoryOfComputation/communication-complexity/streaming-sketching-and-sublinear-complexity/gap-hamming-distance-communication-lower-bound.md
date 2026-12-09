# Chakrabarti–Regev lower bound for Gap-Hamming Distance

The two-way promise randomized communication complexity of $\mathrm{GHD}_{n, g}$ satisfies $R_{1/3}(\mathrm{GHD}_{n, g}) = \Omega(\min(n, n^2 / g^2))$ for $g \ge c_1\sqrt{n}$, and in particular $R_{1/3}(\mathrm{GHD}_{n, \sqrt{n}}) = \Omega(n)$.

## Statement

There exist absolute constants $c_1, c_2 > 0$ such that for every integer $n \ge 1$ and every gap parameter $g$ satisfying $c_1 \sqrt{n} \le g \le n/2$, the two-way public-coin promise randomized communication complexity of $\mathrm{GHD}_{n, g}$ with error at most $1/3$ satisfies

$$
R_{1/3}(\mathrm{GHD}_{n, g}) \ge c_2 \min\!\left(n, \frac{n^2}{g^2}\right).
$$

In particular, at the standard-deviation scale $g = \Theta(\sqrt{n})$, every multi-round bounded-error randomized protocol requires $\Omega(n)$ bits of communication.

## Expansion

Decompose the proof into four self-contained intermediate steps following Chakrabarti–Regev (2012) and Sherstov (2012):

1. *Gaussian Gap-Orthogonality reduction*: show that distinguishing $|\langle x, y \rangle| \le \sqrt{n}$ from $|\langle x, y \rangle| \ge 2\sqrt{n}$ for standard Gaussian vectors $x, y \sim \mathcal{N}(0, I_n)$ reduces with constant probability to discrete $\mathrm{GHD}_{n, \sqrt{n}}$ (via Gaussian rounding).
2. *Gaussian correlation / anti-concentration on large rectangles*: prove that any large measurable product set $A \times B \subseteq \mathbb{R}^n \times \mathbb{R}^n$ of Gaussian measure at least $2^{-\delta n}$ assigns nearly identical probability to the small-inner-product and large-inner-product events (via Talagrand's inequality / Gaussian noise stability or Sherstov's corruption-bound reduction).
3. *Corruption bound*: pass from rectangle-level indistinguishability to a distributional communication lower bound against protocols of depth $o(n)$.
4. *Parameter scaling*: pad $n' = \Theta(n^2 / g^2)$ coordinates into $n$ coordinates to obtain the general $\Omega(\min(n, n^2 / g^2))$ bound for all $g \ge c_1\sqrt{n}$.

## Depends on

- [Gap-Hamming Distance promise problem](gap-hamming-distance-problem.md)

## Proof depends on

- [Gap-Hamming Distance promise problem](gap-hamming-distance-problem.md)

## Sources

- A. Chakrabarti and O. Regev, "An optimal lower bound on the communication complexity of Gap-Hamming-Distance", *SIAM Journal on Computing* 41(5):1299–1317, 2012, Proposition 4.4, [https://doi.org/10.1137/120861072](https://doi.org/10.1137/120861072).
- A. A. Sherstov, "The communication complexity of Gap Hamming Distance", *Theory of Computing* 8(8):197–208, 2012, [https://doi.org/10.4086/toc.2012.v008a008](https://doi.org/10.4086/toc.2012.v008a008).
