# Eeckhoudt–Schlesinger risk apportionment

Eeckhoudt and Schlesinger showed that higher-order risk attitudes are preferences for combining good with bad: prudence and temperance are equivalent to choosing between simple fifty-fifty lotteries that apportion harms across states.

**Setting.** Let $I$ be an open interval, $u \colon I \to \mathbb{R}$ smooth, $w \in I$, $k > 0$, and $\varepsilon_1$, $\varepsilon_2$ independent bounded nondegenerate random variables with mean zero, independent of a fair coin. All wealth levels below stay in $I$ and every displayed lottery has finite expected utility; this holds in particular when the wealth levels of a comparison lie in a compact subinterval of $I$. Write $[A, B]$ for the lottery paying $A$ or $B$ with probability one half each, as the coin decides.

**Theorem (Eeckhoudt and Schlesinger 2006).** (i) The utility $u$ weakly prefers $[w - k,\ w + \varepsilon_1]$ to $[w,\ w - k + \varepsilon_1]$ for all such $w$, $k$ and $\varepsilon_1$ if and only if $u''' \ge 0$ (prudence). (ii) It weakly prefers $[w + \varepsilon_1,\ w + \varepsilon_2]$ to $[w,\ w + \varepsilon_1 + \varepsilon_2]$ for all such $w$, $\varepsilon_1$, $\varepsilon_2$ if and only if $u'''' \le 0$ (temperance). (iii) More generally, if $X_N$, $Y_N$ differ by an increase in $N$th-degree risk with $Y_N$ riskier and likewise $X_M$, $Y_M$, all independent of each other and of the coin, then $[w + X_N + Y_M,\ w + Y_N + X_M]$ is weakly preferred to $[w + X_N + X_M,\ w + Y_N + Y_M]$ for all such risks, with wealth levels and expected utilities as above, if and only if $(-1)^{N+M+1} u^{(N+M)} \ge 0$.

**Remarks.** Each preference compares expected utilities, so the conditions follow from Ekern's characterization applied in each state when the wealth levels lie in a compact subinterval of $I$. For the other risks multiply all shocks, $k$ included, by $\lambda < 1$ and let $\lambda \uparrow 1$: the sign condition makes $u$ monotone near each end of $I$, so dominated convergence applies. Parts (i) and (ii) are the cases $N = 1$, $M = 2$ and $N = M = 2$.

## Depends on

- [Ekern: increases in nth-degree risk](ekern-nth-degree-risk.md)

## Proof depends on

- [Ekern: increases in nth-degree risk](ekern-nth-degree-risk.md)

## Sources

- Parts (i)–(ii): [Eeckhoudt, L. and Schlesinger, H. (2006). Putting risk in its proper place. American Economic Review 96, 280-289.](https://doi.org/10.1257/000282806776157777)
- General apportionment comparison in part (iii): [Eeckhoudt, L., Schlesinger, H. and Tsetlin, I. (2008). Apportioning of Risks via Stochastic Dominance. CESifo Working Paper 2467.](https://ideas.repec.org/p/ces/ceswps/_2467.html)
