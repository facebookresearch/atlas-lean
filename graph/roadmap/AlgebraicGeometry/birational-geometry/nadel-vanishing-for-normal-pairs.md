# Nadel vanishing for normal pairs

Let $X$ be a normal complex projective variety and let $\Delta$ be an effective rational Weil divisor with $K_X+\Delta$ rational Cartier. For any projective log resolution $f\colon Y\to X$ of $(X,\Delta)$, let $\mathcal{J}_f=\mathcal{J}_f(X,\Delta)$ be the multiplier ideal computed on that resolution. Let $N$ be a line bundle and $M$ a nef and big rational Cartier divisor, meaning that a positive Cartier multiple of $M$ is nef and big. Suppose $N\equiv K_X+\Delta+M$, where numerical equivalence means agreement of degrees on every integral curve in $X$, with degrees of rational Cartier divisors computed by dividing the degree of a Cartier multiple by that multiple. Then

$$H^j(X,N\otimes\mathcal{J}_f)=0\qquad\text{for every integer }j>0.$$

Let $E_1,\ldots,E_r$ be the distinct prime divisors on $Y$ that are exceptional for $f$ or are strict transforms of components of $\Delta$. Choose compatible canonical divisors $K_X=f_*K_Y$ and define $a_i$ by the equality of rational divisors

$$K_Y-f^*(K_X+\Delta)=\sum_{i=1}^r a_i E_i.$$

The cosupport of $\mathcal{J}_f$ equals the intrinsic non-klt locus, and this locus is computed on $Y$ by the images of the divisors with discrepancy at most $-1$:

$$\operatorname{Supp}(\mathcal{O}_X/\mathcal{J}_f)=\{x\in X\mid (X,\Delta)\text{ is not klt at }x\}=\bigcup_{\substack{1\le i\le r\\a_i\le -1}} f(E_i).$$

The pair need not be klt.

## Depends on

- [Multiplier ideal of a normal pair on a log resolution](multiplier-ideal-of-a-normal-pair.md)
- [Nef and big line bundles](positivity-of-line-bundles/nef-and-big-line-bundles.md)
- [Is Klt](singularities-of-pairs/pairs-discrepancies-and-multiplier-ideals/log-pairs/is-klt.md)

## Proof depends on

- [Kawamata–Viehweg vanishing theorem](vanishing-theorems-and-multiplier-ideals/kawamata-viehweg-vanishing-theorem.md)
- [Relative vanishing theorem for birational morphisms](vanishing-theorems-and-multiplier-ideals/relative-vanishing-for-birational-morphisms.md)

## Sources

- J. Kollár, “Singularities of pairs,” in Algebraic Geometry — Santa Cruz 1995, Proc. Sympos. Pure Math. 62, Part 1, AMS (1997), arXiv:alg-geom/9601026v2, Theorem 2.16 and its proof (p. 13), using Theorem 2.3 (p. 6) and Exercise 2.15 (p. 12).
