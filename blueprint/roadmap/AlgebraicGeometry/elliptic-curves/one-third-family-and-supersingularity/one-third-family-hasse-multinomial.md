# The multinomial Hasse coefficient of the one-third family

For $p\ge5$ prime put $m=\lfloor p/3\rfloor$. For $F_\lambda=wy^2+\lambda wxy+\lambda^2 w^2y-x^3$ the coefficient $h_p(\lambda)=[(wxy)^{p-1}]F_\lambda^{p-1}$ in $\mathbb F_p[\lambda]$ is

$$h_p(\lambda)=\sum_{n=0}^m \frac{(3n)!}{(n!)^3}\lambda^{p-1-n}.$$

As a coefficient identity this holds for all parameter values; it gives an elliptic Hasse coefficient on the smooth locus.

## Proof sketch

Choose the four displayed monomials respectively $a,b,c,d$ times. The powers of $w,x,y$ are $a+b+2c,b+3d,2a+b+c$. They are all $p-1$ precisely when $a=c=d=n$ and $b=p-1-3n$. Thus the integral coefficient before reduction is the sum of $(-1)^n\binom{p-1}{n,n,n,p-1-3n}\lambda^{p-1-n}$ over $3n\le p-1$. Since $p\ne3$, the upper bound is $m$. Reducing the falling product $(p-1)\cdots(p-3n)$ gives $(-1)^{3n}(3n)!$, which cancels the sign $(-1)^n$. All factorials being divided by are units in $\mathbb F_p$.

## Depends on

- [The smooth locus and j-invariant of the one-third family](smooth-one-third-elliptic-family.md)

## Proof depends on

- [The homogeneous Hasse coefficient of a smooth plane cubic](plane-cubic-hasse-coefficient-criterion.md)

## Sources

- Keenan Monks, *On supersingular elliptic curves and hypergeometric functions*, Involve **5** (2012), no. 1, 99–113, [published article](https://msp.org/involve/2012/5-1/involve-v5-n1-p11-p.pdf), proof of Theorem 1.1, pp. 104–105, through the reduction of the three binomial factors.
