# Inconsistency of Fisher's index tests

With at least two goods, no price index can pass Fisher's circular test together with proportionality and the factor reversal test. Hence Fisher's full list, which adds commensurability and determinateness, is inconsistent, and some test must be sacrificed.

**Setting.** Let $N\ge 2$ and $P:\mathbb{R}^N_{++}\times\mathbb{R}^N_{++}\times\mathbb{R}^N_{++}\times\mathbb{R}^N_{++}\to\mathbb{R}_{++}$, written $P(p^0,q^0,p^1,q^1)$. The tests, for all positive arguments, are:

- circularity: $P(p^0,q^0,p^1,q^1)\,P(p^1,q^1,p^2,q^2)=P(p^0,q^0,p^2,q^2)$;
- proportionality: $P(p^0,q^0,\mu p^0,q^1)=\mu$ for $\mu>0$;
- factor reversal: $P(p^0,q^0,p^1,q^1)\,P(q^0,p^0,q^1,p^1)=p^1\cdot q^1/p^0\cdot q^0$;
- commensurability: $P$ is unchanged when every $p^t$ is replaced by $\lambda\odot p^t$ and every $q^t$ by $\lambda^{-1}\odot q^t$, $\lambda\in\mathbb{R}^N_{++}$;
- determinateness: $P$ stays positive and finite when a single price or quantity tends to zero.

**Theorem (Frisch 1930; Eichhorn 1976).** No $P$ satisfies all five tests. In fact no $P$ satisfies circularity, proportionality and factor reversal.

**Proof idea.** Proportionality with $\mu=1$ gives identity; with circularity, $P=\Phi(p^1,q^1)/\Phi(p^0,q^0)$ for $\Phi(a)=P(a^*,a)$. Proportionality forces $\Phi(p,q)=\varphi(p)$ with $\varphi$ linearly homogeneous, and factor reversal gives $\varphi(p)\varphi(q)=c\,p\cdot q$ with $c>0$, so $(p\cdot q)^2=(p\cdot p)(q\cdot q)$ for all positive $p,q$, contradicting the Cauchy–Schwarz inequality for non-parallel vectors.

## Depends on

- [Bilateral index number formulas](bilateral-index-formulas.md)

## Proof depends on

None.

## Sources

- [Frisch (1930), Necessary and Sufficient Conditions regarding the form of an Index Number Which Shall Meet Certain of Fisher's Tests, Journal of the American Statistical Association 25, 397–406](https://doi.org/10.1080/01621459.1930.10502212)
- Eichhorn (1976), Fisher's tests revisited, Econometrica 44, 247–256.
