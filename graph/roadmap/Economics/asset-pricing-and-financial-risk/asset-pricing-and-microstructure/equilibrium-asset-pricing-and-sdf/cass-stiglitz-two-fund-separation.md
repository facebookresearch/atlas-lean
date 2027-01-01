# Cass-Stiglitz preference characterization of two-fund separation

Two-fund monetary separation holds for every distribution of asset returns exactly when all investors have utilities with linear risk tolerance and a common slope. Without a riskless asset, separation for all distributions, in incomplete markets too, holds exactly when all utilities are quadratic, or all are power or logarithmic with at most two different relative risk aversions.

**Setting.** Use the universal class of all markets with finitely many states and unrestricted trading, complete or incomplete, including economies with more than two risky assets for the necessity of part (ii), and portfolio problems with interior optima on the utilities' respective domains; part (i) includes a riskless asset, and in part (ii) no nonzero riskless payoff can be traded. Portfolios with the same terminal payoff count as the same portfolio: choose linearly independent traded payoffs that span all others, the riskless one among them in part (i), and describe every portfolio by its holdings of these. Without this convention holdings are not unique when assets are redundant, as with three copies of one asset, although the optimal terminal wealth is unique. The necessity is not a characterization in a fixed market offering only two risky funds. Investors $k$ choose portfolios to maximize $E[u_k(W_k)]$ for terminal wealth $W_k$, with $u_k$ strictly increasing and three times continuously differentiable with $u_k''<0$ on its domain. Separation means that there are two funds such that, for every initial wealth level and every investor, the optimal portfolio is a combination of the two funds; funds may depend on the return distribution but not on wealth or the investor.

**Theorem (after Cass and Stiglitz 1970).** (i) With a riskless asset, monetary separation (the optimal risky holdings of all investors at all wealth levels are multiples of one common vector, with the balance in the riskless asset) holds for all return distributions if and only if

$$
-\frac{u_k'(w)}{u_k''(w)}=a_k+bw\qquad\text{for every investor }k,
$$

with individual $a_k$ and a common $b$ (exponential when $b=0$, power or logarithmic when $b>0$, quadratic when $b=-1$). The common vector can be a spread of zero net cost, and then it is not a fund whose weights add to one. (ii) Without a riskless asset, separation holds for all return distributions if and only if either all investors have quadratic utility, or every investor has a risk tolerance $-u_k'(w)/u_k''(w)=b_kw$ proportional to wealth and the slopes $b_k$ take at most two different values. For positive wealth the second case is power or logarithmic utility with relative risk aversion $1/b_k$.

**Remark.** With two different slopes in (ii), take one optimal portfolio for each slope and divide it by its initial wealth, which is not zero; the two results serve as the funds. (Unit wealth itself need not allow an interior optimum on the given domain.) Incomplete markets matter for the necessity in (ii). In complete markets, which Cass and Stiglitz consider, two funds also suffice, for example, for an investor whose inverse marginal utility is $y\mapsto y^{-1}+y^{-2}$, since the optimal payoffs are combinations of $\theta^{-1}$ and $\theta^{-2}$, where $\theta$ is the state-price density.

## Expansion

- Sufficiency in (i): under linear risk tolerance with common slope, the first-order conditions imply that optimal risky holdings are affine in wealth with a common direction, giving the common vector.
- Necessity in (i): take two-state and three-state return distributions; separation for all of them forces the ratio of risky holdings to be independent of wealth, which yields a differential equation for $u_k'$.
- Solving the differential equation gives marginal utility of the form $(a_k+bw)^{-1/b}$ or exponential; without a riskless asset, the extra restriction comes from requiring the two funds, not necessarily their weights, to be wealth-independent when no asset is riskless.
- Sufficiency in (ii): choose the linearly independent payoffs such that each has price $1$, and let $R$ be the vector of their gross returns. Then $E[RR^\top]$ is invertible. For quadratic utility the first-order conditions are linear, so every optimal portfolio is a combination of $E[RR^\top]^{-1}\mathbf{1}$ and $E[RR^\top]^{-1}E[R]$. With risk tolerance $b_kw$ the optimal portfolios, at the wealth levels that allow one, are proportional to wealth and, up to that factor, depend only on $b_k$.
- Necessity in (ii) for one investor: suppose that $T=-u'/u''$ is not proportional to wealth and that $u'''(z)\ne0$ for some $z$. Take finitely many states and a function $g$ on them with $E[g]\ne0$, and let the traded payoffs be all $m$ with $E[gm]=0$, so that none of them is riskless. By continuity one can take $z\ne0$. Since $T$ is not proportional to wealth, one can choose $g$ and a traded payoff $c$ with $E[g\,T(c)]\ne0$ such that $c=z$ in three states in which $g$ takes three different values: take a wealth $x$ with $x\,T(z)\ne z\,T(x)$, four states of equal probability with $c=(z,z,z,x)$, and for $g$ three different values with sum $x$ and then $-z$. With prices proportional to $E[u'(c)m]$, the payoff $c$ is optimal at some wealth. Differentiate the first-order conditions twice in wealth: $c'$ is a nonzero multiple of $P=T(c)+\mu\,g/u''(c)$ with a constant $\mu\ne0$, and $c''$ is a combination of $P$, $g/u''(c)$ and $P^2u'''(c)/u''(c)$ in which the last term has a nonzero coefficient. On the three states $c$ is constant, $c'$ is affine in $g$ and not constant, and $c''$ is quadratic in $g$ with a nonzero leading coefficient, so $c$, $c'$ and $c''$ are linearly independent and two funds do not suffice.
- Necessity in (ii) for several investors: in a complete market with state-price density $\theta$ a quadratic utility with risk tolerance $a_k-w$ leads to payoffs $a_k-\lambda\theta$, and a risk tolerance $b_kw$ to multiples of $\theta^{-b_k}$. Powers of $\theta$ with three different exponents are linearly independent when $\theta$ takes three different values. This excludes a third slope and any other mixture of the two cases. One more state of small probability removes the riskless payoff and keeps the independence.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Cass and Stiglitz, The structure of investor preferences and asset returns, and separability in portfolio allocation (1970)](https://doi.org/10.1016/0022-0531(70)90002-5)
- For complete markets and more than two funds: [Dybvig and Liu, On investor preferences and mutual fund separation, Journal of Economic Theory (2018)](https://www.sciencedirect.com/science/article/pii/S0022053117301461)
