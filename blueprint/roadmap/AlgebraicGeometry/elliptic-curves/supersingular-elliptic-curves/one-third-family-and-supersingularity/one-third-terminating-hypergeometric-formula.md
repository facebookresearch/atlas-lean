# The terminating hypergeometric polynomial of the one-third family

Let $p\ge5$ be prime and $m=\lfloor p/3\rfloor$. Write $(a)_n=\prod_{i=0}^{n-1}(a+i)$, including $(a)_0=1$, and truncate at $n=p-1$ before reduction modulo $p$:

$$P_p(z)=\sum_{n=0}^{p-1}\frac{(1/3)_n(2/3)_n}{(n!)^2}z^n\in\mathbb F_p[z].$$

Then $P_p$ has degree exactly $m$, and

$$Q_p(\lambda)=\lambda^m P_p(27/\lambda)=\sum_{n=0}^m\frac{(3n)!}{(n!)^3}\lambda^{m-n},\qquad h_p(\lambda)=\lambda^{p-1-m}Q_p(\lambda).$$

The middle sum defines the reciprocal-polynomial expression also at $\lambda=0$; it does not use division by zero.

## Proof sketch

In $\mathbb F_p$ the pair of upper parameters $\{1/3,2/3\}$ is $\{-m,m+1\}$: the order is reversed when $p\equiv2\pmod3$. Hence after term $m$ the numerator vanishes while $n!$ stays invertible through $p-1$. At $n=m$ the coefficient is nonzero by the following factorial identity and $3m<p$. More explicitly, separating the factors of $(3n)!$ by residue modulo three gives $27^n(1/3)_n(2/3)_n/(n!)^2=(3n)!/(n!)^3$ for $0\le n\le m$. Reverse the resulting degree-$m$ polynomial and use the multinomial identity.

## Depends on

- [The multinomial Hasse coefficient of the one-third family](one-third-family-hasse-multinomial.md)

## Sources

- Keenan Monks, *On supersingular elliptic curves and hypergeometric functions*, Involve **5** (2012), no. 1, 99–113, [published article](https://msp.org/involve/2012/5-1/involve-v5-n1-p11-p.pdf), §1, definition of the truncated hypergeometric function, p. 100; proof of Theorem 1.1, pp. 105–106.
