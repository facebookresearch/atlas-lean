# Financing constraints and the value of money

Entrepreneurs have log utility and discount factor $\beta \in (0, 1)$. With capital $k$ and labor $\ell$, an entrepreneur produces $y = Ak^\gamma\ell^{1-\gamma}$, where $0 < \gamma < 1$; capital depreciates to
$\lambda k$, with $0 < \lambda < \beta$. A unit measure of workers has period utility $U[c' - \omega\ell'^{1+\nu}/(1+\nu)]$, where $\omega, \nu > 0$, and consumes its labor income. Each period an
entrepreneur can invest with probability $\pi \in (0, 1)$. Investment is financed by issuing equity against at most a fraction $\theta \in (0, 1)$ of new capital, and by reselling at most a fraction
$\phi \in (0, 1)$ of equity holdings.

1. *Reduced-form profit.* With aggregate capital $K$ and a competitive labor market, an entrepreneur's maximized gross profit is $rk$, where

    $$r = aK^{\alpha-1},\qquad a = \gamma\Bigl(\frac{1-\gamma}{\omega}\Bigr)^{\frac{1-\gamma}{\gamma+\nu}}A^{\frac{1+\nu}{\gamma+\nu}},\qquad \alpha = \frac{\gamma(1+\nu)}{\gamma+\nu} \in (0, 1).$$

2. *The source's conditions on $(\theta, \phi)$.* Let $X = (1-\lambda)\theta + \pi\lambda\phi$. The source defines

    $$\begin{aligned}\Phi(\theta, \phi) ={}& \pi\lambda\beta^2(1-\pi)(1-\phi)\bigl[(1-\lambda)(1-\pi) - X\bigr]\\ &+ \bigl[(\beta-\lambda)(1-\pi) - X\bigr]\bigl[1 - \lambda + \pi\lambda - X\bigr]\bigl[\lambda(1-\beta)(1-\pi) + (1-\lambda)\theta + \lambda(\beta + \pi - \pi\beta)\phi\bigr].\end{aligned}$$

    - If $X < (\beta - \lambda)(1-\pi)$, then $\Phi(\theta, \phi) > 0$, which is the source's Assumption 2.
    - If $\Phi(\theta, \phi) > 0$, then $X < (1-\lambda)(1-\pi)$, so the source's Condition 1, $X > (1-\lambda)(1-\pi)$, fails.

*Proof.*

*Part 1.*

- *Labor supply.* A worker equates $\omega\ell'^\nu = w$, so aggregate labor supply is $(w/\omega)^{1/\nu}$.
- *Labor demand.* Profit maximization gives labor demand $\ell = kL$ with $L = [(1-\gamma)A/w]^{1/\gamma}$. Then $AL^{-\gamma} = w/(1-\gamma)$, so profit per unit of capital is $L(AL^{-\gamma} - w) = \gamma wL/(1-\gamma)$.
- *Market clearing.* Clearing $(w/\omega)^{1/\nu} = KL$ gives

    $$w^{(\gamma+\nu)/(\gamma\nu)} = \omega^{1/\nu}((1-\gamma)A)^{1/\gamma}K .$$

    Hence

    $$r = \frac{\gamma}{1-\gamma}\frac{w^{(1+\nu)/\nu}}{\omega^{1/\nu}K},\qquad w^{(1+\nu)/\nu} = \omega^{\frac{\gamma(1+\nu)}{\nu(\gamma+\nu)}}\bigl((1-\gamma)A\bigr)^{\frac{1+\nu}{\gamma+\nu}}K^\alpha .$$

- *Exponents.* The exponent of $\omega$ in $r$ is

    $$\frac{\gamma(1+\nu) - (\gamma+\nu)}{\nu(\gamma+\nu)} = -\frac{1-\gamma}{\gamma+\nu} .$$

    That of $1 - \gamma$ is $\frac{1+\nu}{\gamma+\nu} - 1 = \frac{1-\gamma}{\gamma+\nu}$. This gives $a$ and $\alpha$, and $\alpha < 1$ because $\gamma < 1$.

*Part 2.*

- *Positive factors.* Two factors are positive for all admissible parameters: $1 - \lambda + \pi\lambda - X > 0$, because $X < (1-\lambda) + \pi\lambda$ when $\theta, \phi < 1$; and the last bracket, whose terms are all positive.
- *Sufficiency.* If $X < (\beta-\lambda)(1-\pi)$, both remaining brackets are positive, since $(\beta-\lambda)(1-\pi) < (1-\lambda)(1-\pi)$. So $\Phi > 0$.
- *Necessity.* If instead $X \ge (1-\lambda)(1-\pi)$:
    - the first term is at most $0$;
    - $(\beta-\lambda)(1-\pi) - X \le (\beta - 1)(1-\pi) < 0$, so the second term is negative.

    Hence $\Phi < 0$. $\square$

Part 1 was also checked numerically: solving the labor market directly for five random parameter sets reproduces $r = aK^{\alpha-1}$ to ten digits. The source states
part 1 as its equations (11)–(12), and part 2 in the text after Assumption 2. Its Claims 1–2, on the first-best allocation under Condition 1 and on valued money with $q > 1$ under Assumption 2, are not stated here,
nor are the dynamic responses to liquidity and productivity shocks and the monetary policy analysis.

This page is read from the NBER Working Paper 17934 version (March 2012) of the frozen 2019 article, with that version's equation and claim numbers. The published
article may differ from it.

## Depends on

None.

## Proof depends on

None.

## Sources

- N. Kiyotaki and J. Moore, "Liquidity, business cycles, and monetary policy", *Journal of Political Economy* 127(6), 2019, <https://doi.org/10.1086/701891>; read from NBER Working Paper 17934 (March 2012), Section 2, equations (1)–(13), Assumptions 1–2, Condition 1 and Claims 1–2.
