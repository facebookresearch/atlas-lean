# Markup equals the relative love for variety

In [monopolistic competition with additive preferences](monopolistic-competition-with-additive-preferences.md), fix $\lambda > 0$ and let $\bar q > 0$ be a local
maximizer of the profit $\pi$ on $q > 0$: $\pi(q) \le \pi(\bar q)$ for all $q > 0$ near $\bar q$. Write $\bar x = \bar q / L$
and $\bar p = u'(\bar x)/\lambda$ for the price at which the output $\bar q$ sells in the firm's profit, and suppose
$\bar p \ne 0$. Then

$$u'(\bar x) + \bar x\,u''(\bar x) = \lambda\,V'(\bar q),$$

and the markup equals the relative love for variety:

$$\frac{\bar p - V'(\bar q)}{\bar p} = r_u(\bar x).$$

Let $R(q) = u'(q/L)\,q/\lambda$ be the revenue. For $h \ne 0$ with $\bar q + h > 0$,

$$R(\bar q + h) - R(\bar q) = \bigl[u'(\bar x + h/L) - u'(\bar x)\bigr]\frac{\bar q + h}{\lambda} + u'(\bar x)\,\frac{h}{\lambda}.$$

Since $u'$ is differentiable at $\bar x$, the quotient $\bigl[u'(\bar x + h/L) - u'(\bar x)\bigr]/(h/L)$ tends to $u''(\bar x)$
as $h \to 0$, so $\bigl[u'(\bar x + h/L) - u'(\bar x)\bigr]/h$ tends to $u''(\bar x)/L$; and $(\bar q + h)/\lambda$ tends to
$\bar q/\lambda$. Hence $\bigl(R(\bar q + h) - R(\bar q)\bigr)/h$ tends to $u''(\bar x)\,\bar q/(L\lambda) + u'(\bar x)/\lambda$, so $R$
has derivative $\bigl(u'(\bar x) + \bar x\,u''(\bar x)\bigr)/\lambda$ at $\bar q$, and $\pi = R - V - F$ has derivative
$\bigl(u'(\bar x) + \bar x\,u''(\bar x)\bigr)/\lambda - V'(\bar q)$ there. As $\bar q > 0$, a function on $\mathbb{R}$ that agrees with
$\pi$ near $\bar q$ has a local maximum at $\bar q$ with this derivative, so by Fermat's theorem the derivative is $0$,
which is the first equation. It gives $V'(\bar q) = \bar p + \bar x\,u''(\bar x)/\lambda$, so
$\bar p - V'(\bar q) = -\bar x\,u''(\bar x)/\lambda$; dividing by $\bar p = u'(\bar x)/\lambda \ne 0$, which also gives $u'(\bar x) \ne 0$,
yields $-\bar x\,u''(\bar x)/u'(\bar x) = r_u(\bar x)$.

## Depends on

- [Monopolistic competition with additive preferences](monopolistic-competition-with-additive-preferences.md)

## Proof depends on

The proof uses the profit function of the model, listed under Depends on, together with:

- [Fermat's theorem at a local maximum](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-rule.md)

## Sources

- E. Zhelobodko, S. Kokovin, M. Parenti and J.-F. Thisse, "Monopolistic competition: beyond the constant elasticity of substitution", *Econometrica* 80(6):2765–2784, 2012, <https://doi.org/10.3982/ecta9986>, Section 2.3: the first-order condition (4) and the markup condition (5), pp. 2770–2771.
