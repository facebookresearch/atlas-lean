# Multiplier ideal of a normal pair on a log resolution

Let $X$ be a normal complex variety and let $\Delta$ be an effective rational Weil divisor with $m(K_X+\Delta)$ Cartier for some positive integer $m$. Fix a projective log resolution $f\colon Y\to X$: a projective birational morphism from a smooth variety whose exceptional locus is a divisor, possibly empty, and whose exceptional locus together with the inverse image of the support of $\Delta$ forms a simple normal crossing divisor with its reduced structure. Choose canonical divisors compatibly, so that $K_X=f_*K_Y$. Let $E_1,\ldots,E_r$ be the distinct exceptional prime divisors and strict transforms of the components of $\Delta$. Define the discrepancies $a_i$ by the equality of rational divisors

$$K_Y-f^*(K_X+\Delta)=\sum_{i=1}^{r}a_i E_i,$$

where $f^*(K_X+\Delta)=\frac{1}{m}f^*(m(K_X+\Delta))$. The multiplier ideal on the chosen resolution is the following ideal sheaf on $X$:

$$\mathcal{J}_f(X,\Delta)=f_*\mathcal{O}_Y\left(\sum_{\substack{1\le i\le r\\a_i\le -1}}\lceil a_i\rceil E_i\right)\subseteq\mathcal{O}_X.$$

Here $\lceil a_i\rceil$ is the least integer at least $a_i$, and an empty sum is zero. For fixed $f$, the formula is independent of $m$ and of the compatible canonical divisors: one can compare Cartier multiples using a common multiple, and changing $K_Y$ by a principal divisor changes $K_X$ by the corresponding principal divisor, whose pullback cancels the change to $K_Y$. The notation retains $f$ and makes no assertion of independence from it. When $X$ is smooth, the formula gives the usual multiplier ideal of $\Delta$.

## Depends on

- [Simple normal crossing divisor](simple-normal-crossing-divisor.md)

## Proof depends on

None.

## Sources

- J. Kollár, “Singularities of pairs,” in Algebraic Geometry — Santa Cruz 1995, Proc. Sympos. Pure Math. 62, Part 1, AMS (1997), arXiv:alg-geom/9601026v2, §1.1.3 (p. 4), Definition 3.3 and Convention 3.3.2 (pp. 15–16), and the ideal-sheaf formula in the proof of Theorem 2.16 (p. 13).
- R. Lazarsfeld, “A short course on multiplier ideals,” arXiv:0901.0651v1 (2009), Definition 1.3 (p. 3) and Proposition 1.6 (p. 5) for smooth ambient varieties, and Remark 1.10 (pp. 5–6) for the normal-boundary setting.
