# Fixed points of a product map

Let $X$ and $Y$ be sets and let $f:X\to X$ and $h:Y\to Y$ be maps. Define $F:X\times Y\to X\times Y$ by $F(x,y)=(f(x),h(y))$. For every $(x,y)\in X\times Y$,

$$
F(x,y)=(x,y)\quad\Longleftrightarrow\quad f(x)=x\ \text{ and }\ h(y)=y.
$$

The sets need not be finite. If either set is empty, there are no pairs to test.

## Sources

- Mathlib, [`Function.isFixedPt_prodMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/PeriodicPts/Defs.lean#L501-L503) in `Mathlib.Dynamics.PeriodicPts.Defs`.
