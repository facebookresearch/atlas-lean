# Conditional one-period no-arbitrage and a positive density

Let $(\Omega,\mathcal F,\mathbb P)$ be a probability space, let $\mathcal G\subseteq\mathcal F$ be a sub-$\sigma$-field, and let $\Delta S$ be an $\mathcal F$-measurable vector in $\mathbb R^d$ of one-period discounted price increments. No finiteness assumption is made on $\Omega$. There is *no arbitrage given $\mathcal G$* if every $\mathcal G$-measurable $\mathbb R^d$-valued $\xi$ with $\xi\cdot\Delta S\ge 0$ almost surely satisfies $\xi\cdot\Delta S=0$ almost surely.

This condition is equivalent to the existence of an $\mathcal F$-measurable $Z>0$ almost surely with

$$
\mathbb E[Z\mid\mathcal G]=1,\qquad
\mathbb E[Z\,|\Delta S|\mid\mathcal G]<\infty,\qquad
\mathbb E[Z\,\Delta S\mid\mathcal G]=0
$$

almost surely. The last conditional expectation is taken coordinatewise, using the difference of the conditional positive and negative parts. These are finite almost surely by the conditional moment bound, even when $Z\,|\Delta S|$ is not globally integrable.

## Proof

Under no arbitrage, take the [one-period martingale measure with bounded density](one-period-bounded-density-martingale-measure.md) and write its density as $D$. Set $r=\mathbb E[D\mid\mathcal G]$. It is finite and strictly positive almost surely, since $D>0$ almost surely and $\mathbb E[D]=1$. Then $Z=D/r$ has conditional expectation one. Its absolute conditional moment is $\mathbb E[D\,|\Delta S|\mid\mathcal G]/r$, which is finite almost surely. The martingale property under the new measure gives $\mathbb E[D\,\Delta S\mid\mathcal G]=0$ by testing on events in $\mathcal G$, so dividing by $r$ gives the last identity. In particular $Z\,d\mathbb P$ is an equivalent probability measure that agrees with $\mathbb P$ on $\mathcal G$.

Conversely, suppose such a $Z$ exists and $\xi\cdot\Delta S\ge0$ almost surely. Set

$$A_n=\{ |\xi|\le n\}\cap\{\mathbb E[Z\,|\Delta S|\mid\mathcal G]\le n\}.$$

The sets $A_n$ are in $\mathcal G$ and exhaust $\Omega$ up to a null set. On $A_n$ the conditional moment bound makes $\mathbf 1_{A_n}Z\,\xi\cdot\Delta S$ integrable, since its absolute expectation is at most $n^2$. Moreover, $\mathbf 1_{A_n}\xi$ is a bounded $\mathcal G$-measurable multiplier and $\mathbf 1_{A_n}Z\,\Delta S$ is integrable. The conditional mean identity therefore gives $\mathbb E[\mathbf 1_{A_n}Z\,\xi\cdot\Delta S]=0$. The integrand is nonnegative, so it vanishes almost surely. Letting $n$ increase and using $Z>0$ gives $\xi\cdot\Delta S=0$ almost surely.

## Why the two density conditions differ

Conditional normalization and a uniform density bound cannot in general be imposed together. For example, let $\mathcal G$ record which cell $A_n$, $n\ge1$, of a countable partition occurred, with $\mathbb P(A_n)=2^{-n}$. On cell $A_n$ let $\Delta S$ be a scalar sign with conditional probability $p_n=2^{-n}$ of $+1$ and probability $1-p_n$ of $-1$. Take the underlying space to have just the two outcomes per cell. There is no arbitrage: a position constant on a cell has a nonnegative gain on both signs only if it is zero. Conditional normalization and the conditional martingale identity give $p_n Z(n,+1)=1/2$, so $Z(n,+1)=1/(2p_n)$ is unbounded.

A bounded martingale density can instead change the weights of the cells. Assign cell $A_n$ weight proportional to $\mathbb P(A_n)p_n$ and split that weight equally between the signs. The ratio of new to old probability is a constant on the positive outcomes and is that constant times $p_n/(1-p_n)\le1$ on the negative outcomes. The new probability is equivalent to $\mathbb P$ but does not agree with it on $\mathcal G$.

## Proof depends on

- [Bounded equivalent martingale measure in one period](one-period-bounded-density-martingale-measure.md)

## Sources

- R. C. Dalang, A. Morton and W. Willinger, "Equivalent martingale measures and no-arbitrage in stochastic securities market models", *Stochastics and Stochastic Reports* 29(2):185–201, 1990
- Y. M. Kabanov and C. Stricker, "A teachers' note on no-arbitrage criteria", *Séminaire de Probabilités XXXV*, Lecture Notes in Mathematics 1755, Springer, 2001
- [Author's copy of Kabanov–Stricker](https://ykabanov.perso.math.cnrs.fr/pdf/pdf71.pdf), Theorem 1 for the bounded-density result used in the proof. The conditional normalization is the division by $\mathbb E[D\mid\mathcal G]$ above.
