# Verrecchia discretionary disclosure with costs

A proprietary cost of disclosure breaks unraveling: the informed manager discloses only sufficiently good news, and the disclosure threshold rises with the cost.

**Setting.** A manager observes $x$ with continuous CDF $F$, positive density on $(\underline x,\overline x)$ where $-\infty<\underline x<\overline x\le\infty$, finite mean, and log-concave $F$. Disclosure is truthful and costs $c>0$. The market price is $x-c$ after disclosure of $x$ and the conditional mean of $x$ given nondisclosure otherwise; the manager maximizes price.

**Theorem (Verrecchia 1983).** Every equilibrium is a threshold policy: disclose if and only if $x>\tau$. If $c<\overline x-\mathbb E x$, the threshold is the unique $\tau\in(\underline x,\overline x)$ with

$$
\int_{\underline x}^{\tau}F(t)\,dt=c\,F(\tau),
$$

and $\tau$ is strictly increasing in $c$; if $c\ge\overline x-\mathbb E x$, there is no disclosure.

**Proof.** With nondisclosure price $P$, disclosure is optimal iff $x-c>P$, so $\tau=P+c$. Consistency $P=\mathbb E[x\mid x\le\tau]$ gives $\tau-\mathbb E[x\mid x\le\tau]=c$, and integration by parts gives $\tau-\mathbb E[x\mid x\le\tau]=\int_{\underline x}^\tau F/F(\tau)$. Log-concavity of $F$ makes this ratio strictly increasing from $0$ to $\overline x-\mathbb E x$. Full disclosure is impossible: it would require $P\le\underline x-c$ while $P\ge\underline x$.

## Depends on

- [Verifiable disclosure game](verifiable-disclosure-game.md)

## Proof depends on

- [Verifiable disclosure game](verifiable-disclosure-game.md)

## Sources

- [Verrecchia, R. (1983). Discretionary disclosure. Journal of Accounting and Economics 5, 179–194](https://doi.org/10.1016/0165-4101(83)90011-3)
