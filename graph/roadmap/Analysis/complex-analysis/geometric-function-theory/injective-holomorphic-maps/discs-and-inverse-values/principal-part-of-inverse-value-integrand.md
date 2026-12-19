# Principal part of the inverse-value integrand

**Lemma (specialization of Lebl, §5.4.1, proof of Theorem 5.4.1, p. 137).** Let $U\subseteq\mathbb C$ be open, let $f:U\to\mathbb C$ be holomorphic and injective, and fix $a\in U$. Set $w=f(a)$. There exist an open neighborhood $V\subseteq U$ of $a$ and a holomorphic function $R:V\to\mathbb C$ such that for every $z\in V\setminus\{a\}$,

$$\frac{z f'(z)}{f(z)-w}=\frac{a}{z-a}+R(z).$$

Thus the function $z\mapsto \frac{z f'(z)}{f(z)-w}$ has a simple pole at $a$ when $a\ne 0$ and extends holomorphically across $a$ when $a=0$.

## Proof

Since $f$ is holomorphic and injective on $U$, $f'(a)\ne 0$. The Taylor expansion at $a$ gives $f(z)-w=(z-a)F(z)$ on an open neighborhood $V\subseteq U$ of $a$, with $F$ holomorphic there and $F(a)=f'(a)\ne 0$. By continuity, shrink $V$ so that $F$ is nonvanishing throughout $V$. Differentiating gives $f'(z)=F(z)+(z-a)F'(z)$. Substituting and writing $z=a+(z-a)$ yields, for every $z\in V\setminus\{a\}$,

$$\frac{z f'(z)}{f(z)-w}=\frac{z}{z-a}+z\frac{F'(z)}{F(z)}=\frac{a}{z-a}+\left(1+z\frac{F'(z)}{F(z)}\right).$$

Set $R(z)=1+zF'(z)/F(z)$ on $V$. This function is holomorphic on $V$ because $F$ never vanishes there. If $a=0$, $R$ supplies the holomorphic extension. If $a\ne 0$, the term $a/(z-a)$ gives a simple pole at $a$.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [An injective holomorphic map has nonvanishing derivative](../deriv-ne-zero-of-inj-on.md): ensures that $f-w$ has a simple zero at $a$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §5.4.1, proof of Theorem 5.4.1, p. 137, for the local weighted logarithmic derivative calculation; §5.6, Lemma 5.6.1, p. 146, and proof of Lemma 5.6.2, p. 147, for the simple zero and the weight $z$ in the inverse-value formula.
