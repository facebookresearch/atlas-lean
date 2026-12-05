# A positive test yields a normalized exponential martingale

Let $E$ be a metric space, and let the adapted càdlàg process $X$ solve the [martingale problem](martingale-problems-generic-definition.md) for $L$ in the filtration $(\mathcal F_t)$. Let $g\in\mathcal D(L)$ be a bounded Borel test with bounded $Lg$ and $g(x)\geq c>0$ for every $x\in E$. Then

$$Z_t=\frac{g(X_t)}{g(X_0)}\exp\!\left(-\int_0^t\frac{Lg}{g}(X_r)\,dr\right)$$

is an $(\mathcal F_t)$-martingale starting at $1$. It satisfies $0<Z_t\leq(\lVert g\rVert_\infty/c)\exp(t\lVert Lg\rVert_\infty/c)$ and is therefore bounded on each bounded time interval. On a compact interval, a strictly positive continuous test has such a uniform lower bound. If $g$ is a positive constant, then $Z$ is indistinguishable from $1$; no pointwise premise $Lg=0$ is needed.

## Depends on

- [Martingale problems](martingale-problems-generic-definition.md)

## Proof depends on

- [Product rule for martingale-problem martingales and continuous finite-variation factors](product-rule-for-mp-martingales-and-continuous-f.md)

## Proof

Set $k=Lg/g$ and $V_t=\exp(-\int_0^t k(X_r)\,dr)$. The quotient is bounded Borel, with $\lVert k\rVert_\infty\leq\lVert Lg\rVert_\infty/c$. On each interval $[0,T]$, adaptedness and right continuity give product measurability of $X$ with respect to the Borel sets of $[0,T]$ and $\mathcal F_T$: approximate $X_r$ by its values at the right endpoints of finer deterministic grids capped at $T$. Composing with the Borel $k$ gives a measurable integrand even when $k\circ X$ is not càdlàg. Taking $T=t$ also shows $V_t$ is $\mathcal F_t$-measurable.

The product rule makes $g(X_t)V_t-g(X_0)$ a martingale because its drift $Lg-kg$ vanishes. Thus $Y_t=g(X_t)V_t$ is a martingale as well. Multiplication by the bounded $\mathcal F_0$-measurable factor $1/g(X_0)$ preserves the martingale property: for $s\leq t$, this factor can be taken out of $\mathbb E[Y_t\mid\mathcal F_s]$. This gives $Z$. Its initial value, positivity, and bound follow from the formula and $|\int_0^t k(X_r)\,dr|\leq t\lVert k\rVert_\infty$.

For constant $g=a>0$, the compensated test is $M_t=-\int_0^t Lg(X_r)\,dr$. This martingale starts at zero and has increments bounded in absolute value by $\lVert Lg\rVert_\infty|t-s|$. Its square-integrable increments on an equal partition of $[0,t]$ into $n$ intervals are orthogonal, so $\mathbb E[M_t^2]\leq\lVert Lg\rVert_\infty^2t^2/n$. Hence $M_t=0$ almost surely at each fixed $t$. Intersecting over rational times and using continuity gives $M=0$ simultaneously at all times almost surely. With $g(X_t)/g(X_0)=1$ and $\int_0^t k(X_r)\,dr=-M_t/a$, the formula gives the constant case.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658>, Chapter 4, Lemma 3.2, pp. 174–176: equations (3.1), (3.6), and (3.8) give the forward exponential identity before normalization.
