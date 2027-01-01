# Uniform coefficient extraction at a moving simple pole

Take $0<\rho<R$ and let $N(z,u)$ and $D(z,u)$ be holomorphic on a neighbourhood of $|z|\le R$, $|u-1|<\epsilon$ for some $\epsilon>0$. Suppose that $D(\cdot,1)$ has exactly one zero in $|z|\le R$, simple and at $\rho$, and that $N(\rho,1)\ne0$. Let $\rho(u)$ be the holomorphic root through $\rho$. For every fixed $r\in(\rho,R)$ there is $\delta>0$ such that $\sup_{|u-1|\le\delta}|\rho(u)|<r$ and, uniformly for $|u-1|\le\delta$,

$$
[z^n]\frac{N(z,u)}{D(z,u)}=c(u)\rho(u)^{-n}+O(r^{-n}),
\qquad
c(u)=-\frac{N(\rho(u),u)}{\rho(u)\,\partial_zD(\rho(u),u)}.
$$

The coefficient is taken at $z=0$, and after decreasing $\delta$ if necessary, $c(u)$ is nonzero throughout the parameter disk.

## Depends on

- [Holomorphic Germs At](../../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/holomorphic-germs-at.md)

## Proof depends on

- [A simple zero moves holomorphically](simple-zero-moves-holomorphically.md)
- [Rouché's theorem on a disc](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md)
- [Meromorphic coefficient expansion on a disc](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/meromorphic-disc-coefficients.md)

## Proof outline

The simple-zero theorem supplies $\rho(u)$. For fixed $r$, shrink the parameter disk so that $\rho(u)$ stays inside $|z|<r$ and Rouché's theorem keeps it as the only zero of $D(\cdot,u)$ there. The meromorphic coefficient expansion separates the pole contribution from the integral on $|z|=r$. The corrected negative residue is $c(u)\rho(u)^{-n}$, while compactness of the two circles makes the outer integral $O(r^{-n})$ uniformly in $u$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.6, Theorem IX.9(i) and proof, Eqs. (40)–(41) and the following coefficient estimate, pp. 656–657; §IV.5, Theorem IV.10 and contour proof, pp. 258–259](https://ac.cs.princeton.edu/home/AC.pdf).
  The estimate is the one the proof of Theorem IX.9 derives after (41), from the representation in (i), the simple zero at $\rho$ and $B(\rho,1)\ne0$; the theorem's non-negativity, non-degeneracy and variability hypotheses are not used in it, and the proof's argument applies to any $r\in(\rho,R)$.
- Flajolet and Sedgewick, [book errata](https://ac.cs.princeton.edu/errata), pp. 656–657: replace $z\le R$ by $|z|\le R$ and $\rho<r$ by $\rho<R$ in Theorem IX.9; negate the first term of Eq. (40) and the first term after Eq. (41).
