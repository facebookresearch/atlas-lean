# The number of samples of Regev's cryptosystem is below p/32

Fix a constant $\varepsilon > 0$ and, for every $n$, a prime $p = p(n)$ with $n^2 \le p \le 2n^2$, and let $m = \lceil (1 + \varepsilon)(n + 1)\log_2 p \rceil$. Then $m < p/32$ for all sufficiently large $n$.

## Expansion

A good expansion adds a page comparing $(n + 1)\log_2(2n^2)$ with $n^2$ for large $n$.

## Depends on

None.

## Proof depends on

None.

## Sources

- O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*, Journal of the ACM 56(6) (2009), Article 34, doi:[10.1145/1568318.1568324](https://doi.org/10.1145/1568318.1568324) (not read; unverified); read in arXiv:2401.03703v1, whose numbering and pages are used: the choice of parameters at the start of §5, p. 31, where $m$ is written $(1 + \varepsilon)(n + 1)\log p$, and the proof of Claim 5.2, p. 32, which uses $m < p/32$ without proof; its proof is derived here. <https://arxiv.org/abs/2401.03703v1>
