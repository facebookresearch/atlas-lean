# Uniform coefficient transfer with logarithmic multipliers

Fix a Delta domain $\Delta$ at $1$ and a real number $\beta$. Let $(f_u)_{u\in U}$ be a family of functions holomorphic on $\Delta$. Suppose there are functions $a:U\to\mathbb C$ and $K:U\to\mathbb R_{\ge0}$ and constants $A,K_0,b\in\mathbb R$ with $A,K_0\ge0$ such that, for every $u\in U$ and $z\in\Delta$,

$$|a(u)|\le A,\qquad K(u)\le K_0,\qquad \operatorname{Re}a(u)\le b,$$

and

$$|f_u(z)|\le K(u)\left|(1-z)^{-a(u)}\right|\left|-\operatorname{Log}(1-z)\right|^\beta,$$

using the principal logarithm and its induced power. There is a constant $C$, depending only on $A,b,\beta$ and $\Delta$, such that, uniformly for $u\in U$ and all sufficiently large $n$,

$$\left|[z^n]f_u(z)\right|\le C K_0 n^{b-1}(\log n)^\beta.$$

## Expansion

- A settling source for this bound, with the factor $n^{b-1}(\log n)^\beta$ when $\operatorname{Re}a(u)\le b$, for every real $b$.

## Depends on

- [Delta domains](../../singularity-analysis/transfer-theorems/delta-domain.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)

## Proof depends on

- [Uniform coefficient transfer for power remainders](uniform-power-remainder-transfer.md)
- [Local contour bounds for Delta transfer](../../singularity-analysis/transfer-theorems/local-transfer-contour-bound.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.7.1, Lemma IX.2 and Note IX.36, Eqs. (52)–(55) and the logarithmic-multiplier extension, pp. 668–669](https://ac.cs.princeton.edu/home/AC.pdf).
