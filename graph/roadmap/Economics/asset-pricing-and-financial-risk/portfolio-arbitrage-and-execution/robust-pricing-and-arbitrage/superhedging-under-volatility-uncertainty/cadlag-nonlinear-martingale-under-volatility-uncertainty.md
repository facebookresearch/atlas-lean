# The càdlàg nonlinear martingale under volatility uncertainty

In the [volatility uncertainty setting](volatility-uncertainty-and-stability-under-pasting.md), under the standing assumption, let $X \in \mathcal H$. There is an $\mathbb F$-optional process $Y$ with càdlàg paths such that

1. $Y$ is the minimal $(\mathbb F, P)$-supermartingale, for all $P \in \mathcal P$, with $Y_T = X$: every càdlàg process $S$ that is an $(\mathbb F, P)$-supermartingale for all $P \in \mathcal P$ with $S_T = X$ satisfies $S \ge Y$ outside a $\mathcal P$-polar set;
2. $Y_t = \lim_{r \downarrow t} \mathcal E^\circ_r(X)$ quasi surely for $0 \le t < T$, and $Y_T = X$;
3. for every $P \in \mathcal P$, $P$-almost surely,

    $$Y_t = \operatorname*{ess\,sup}^P_{P' \in \mathcal P(\mathcal F_t, P)} E_{P'}[X \mid \mathcal F_t].$$

Each of the three properties determines $Y$ up to $\mathcal P$-polar sets.

## Depends on

- [Volatility uncertainty and stability under pasting](volatility-uncertainty-and-stability-under-pasting.md)

## Proof depends on

- [Stability under pasting gives time consistency](stability-under-pasting-gives-time-consistency.md)

## Proof route

Time consistency at deterministic times makes $(\mathcal E^\circ_t(X))$ an $(\mathbb F^\circ, P)$-supermartingale for each $P \in \mathcal P$. Take $Y_t$ as the upper limit of $\mathcal E^\circ_r(X)$ along rational $r \downarrow t$; the supermartingale modification theorem shows that the limits exist outside a $P$-null set for each $P$, hence outside a polar set, and give a càdlàg supermartingale. Minimality and the essential supremum representation follow from the supermartingale property and the right continuity of $\mathbb F$.

## Sources

- M. Nutz and H. M. Soner, "Superhedging and dynamic risk measures under volatility uncertainty", *SIAM Journal on Control and Optimization* 50(4):2065–2089, 2012, <https://doi.org/10.1137/100814925>, read from arXiv:1011.2958v2, whose arXiv comment states that it is forthcoming in the journal: Section 4.1, Proposition 4.5 and its proof.
