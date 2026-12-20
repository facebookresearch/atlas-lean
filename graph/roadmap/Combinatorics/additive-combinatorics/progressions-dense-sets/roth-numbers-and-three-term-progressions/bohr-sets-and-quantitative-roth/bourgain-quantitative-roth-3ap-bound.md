# Bourgain's quantitative upper bound for 3-AP-free sets

Iterating the regular Bohr-set density increment yields Bourgain's quantitative improvement of Roth's theorem: every three-term arithmetic-progression-free subset of $\{1, \dots, N\}$ has size at most $C N (\log\log N / \log N)^{1/2}$.

For an integer $N \ge 3$, let $r_3(N)$ denote the maximum cardinality of a subset $A \subseteq \{1, 2, \dots, N\}$ containing no nontrivial three-term arithmetic progression $x, x + y, x + 2y$ ($y > 0$).

Then there exists an absolute constant $C > 0$ such that for all integers $N \ge 3$,

$$r_3(N) \le C N \left( \frac{\log \log N}{\log N} \right)^{1/2}.$$

The proof embeds $A$ into $\mathbb{Z}/M\mathbb{Z}$ for an odd integer $M \in [2N, 4N]$ (avoiding wrap-around progressions) and iterates the regular Bohr-set density-increment lemma: each density doubling $\alpha \mapsto 2\alpha$ takes $O(\alpha^{-1})$ steps, so the final rank satisfies $d = O(\alpha^{-1})$ and the Bohr-set volume remains $\ge N \exp(-O(\alpha^{-2} \log(1/\alpha)))$, forcing $\alpha^2 \lesssim \log\log N / \log N$. Bourgain (2008) later sharpened the upper bound to $C N (\log\log N)^2 / (\log N)^{2/3}$ by collecting multiple large Fourier coefficients simultaneously.

## Depends on

None.

## Proof depends on

- [Localized density increment on regular Bohr sets for 3-APs](bohr-set-density-increment-3ap.md)
- [Volume lower bound and doubling inequality for Bohr sets](bohr-set-volume-and-doubling-bounds.md)
- [Existence of regular Bohr sets](regular-bohr-set-existence.md)

## Remarks

Later quasipolynomial bounds of Kelley–Meka are recorded at [Kelley–Meka: Roth numbers are below every power of the logarithm](../bounds-for-roth-numbers/roth-number-log-power-decay-holds.md).

## Sources

- J. Bourgain, *On triples in arithmetic progression*, Geom. Funct. Anal. 9(5) (1999), 968–984, Theorem 1, [DOI: 10.1007/s000390050105](https://doi.org/10.1007/s000390050105).
- J. Bourgain, *Roth's theorem on progressions revisited*, J. Anal. Math. 104(1) (2008), 155–192, [DOI: 10.1007/s11854-008-0020-x](https://doi.org/10.1007/s11854-008-0020-x).
