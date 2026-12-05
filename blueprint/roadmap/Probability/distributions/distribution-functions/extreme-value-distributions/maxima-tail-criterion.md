# A moving cutoff for an IID maximum

Let $X_1,X_2,\ldots$ be mutually independent real random variables with common CDF $F$, and put $M_n=\max_{1\le i\le n}X_i$ for $n\ge1$. For any sequence of real cutoffs $t_n$ and any finite $\tau\ge0$,

$$
\Pr(M_n\le t_n)\longrightarrow e^{-\tau}
\quad\Longleftrightarrow\quad n\bigl(1-F(t_n)\bigr)\longrightarrow\tau.
$$

## Proof route

Write $p_n=1-F(t_n)$. The probability of *no* exceedance is $(1-p_n)^n$. If $np_n$ has a finite limit, then $p_n\to0$. Conversely, if $(1-p_n)^n$ has a positive limit, then $p_n\to0$: a subsequence with $p_n\ge\varepsilon>0$ would make the powers tend to zero. In either direction $p_n<1$ eventually. The inequalities

$$
p_n\le -\log(1-p_n)\le p_n/(1-p_n)
$$

follow by integrating $1/(1-s)$ from $0$ to $p_n$. They also hold at $p_n=0$; there is no need to divide by $p_n$. They give the equivalence of $np_n\to\tau$ and $-n\log(1-p_n)\to\tau$. Exponentiating, or taking logs at the positive limit, finishes the argument. Nothing requires the cutoffs to tend to $+\infty$: a bounded parent can have $t_n$ approach a finite endpoint.

## Depends on

- [Distribution functions](../properties-of-distribution-functions/distribution-function-properties.md)
- [Mutual independence of real random variables](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Exact IID maximum law](iid-maximum.md)

## Sources

- [Richard A. Davis, *Extreme Value Theory in Time Series Analysis*, Strasbourg (2008), slide 4, “Classical Extreme Value Theory”](https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf#page=2)
- [QRM Tutorial, *Extreme value theory*, §5.1.1, the normalized maximum CDF](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=4)
