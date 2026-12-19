# The cross ratio with marked points $0$, $1$, and $\infty$ equals its input

For points $w,z_1,z_2,z_3$ of the extended complex plane $\hat{\mathbb{C}}$ with no three entries equal, write $[w,z_1,z_2,z_3]:=(w,z_2;z_1,z_3)$ for the complex cross ratio in Lebl’s ordering. For finite entries the convention is

$$[w,z_1,z_2,z_3]=(w,z_2;z_1,z_3)=\frac{(z_1-w)(z_3-z_2)}{(z_1-z_2)(z_3-w)}.$$

A zero denominator with nonzero numerator gives $\infty$. When exactly one entry is $\infty$, omit the factor containing it from both numerator and denominator. When two entries are $\infty$, replace both by the same finite variable $u$ and take the limit as $u\to\infty$ in $\hat{\mathbb{C}}$.

**Lemma (Lebl, §1.5, p. 25).** For every $w\in\hat{\mathbb{C}}$,

$$[w,0,1,\infty]=w.$$

**Proof.** For every finite $w$, including $w=0$ and $w=1$, no three entries coincide. The fourth-entry-at-infinity formula gives

$$(w,1;0,\infty)=\frac{0-w}{0-1}=w.$$

For $w=\infty$, replace the two infinite entries of $(\infty,1;0,\infty)$ by $u$. For $u\in\mathbb{C}\setminus\{0,1\}$,

$$(u,1;0,u)=\frac{(0-u)(u-1)}{(0-1)(u-u)}=\infty.$$

The value is constant as $u\to\infty$, so $(\infty,1;0,\infty)=\infty$.

## Depends on

- [Extended complex plane](extended-complex-plane.md)

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=25), v1.10, §1.5, p. 25, opening cross-ratio formula, formula for $(z_1,z_2;z_3,\infty)$, the convention for two infinite entries immediately after the four one-infinity formulas, and the paragraph immediately before Exercise 1.5.3.
