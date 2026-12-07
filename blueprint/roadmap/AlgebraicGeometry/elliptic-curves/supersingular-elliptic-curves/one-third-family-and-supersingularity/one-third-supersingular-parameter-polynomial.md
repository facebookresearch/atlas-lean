# The supersingular parameter polynomial of the one-third family

For $p\ge5$ prime and $m=\lfloor p/3\rfloor$, the monic polynomial $Q_p$ is the product

$$Q_p(\lambda)=\prod_{\substack{\alpha\in\overline{\mathbb F}_p\setminus\{0,27\}\\ E_{1/3}(\alpha)\ \mathrm{supersingular}}}(\lambda-\alpha).$$

In particular the supersingular parameter criterion on the smooth locus is $Q_p(\lambda)=0$. There are $m$ distinct geometric parameters. Neither excluded parameter is a root, and the count is not a count of $j$-invariants or of rational parameters over $\mathbb F_p$.

## Proof sketch

On the smooth locus $\lambda$ is nonzero, so the factorization of the Hasse coefficient shows that its vanishing is equivalent to $Q_p(\lambda)=0$. For the excluded parameters, $Q_p(0)=(3m)!/(m!)^3\ne0$ and $Q_p(27)=27^m P_p(1)$. The terminating upper parameters give

$$P_p(1)=\sum_{n=0}^m(-1)^n\binom mn\binom{m+n}{n}=(-1)^m,$$

by the binomial convolution (equivalently, take the coefficient of $x^m$ in $(1+x)^m(1-(1+x))^m$). Thus $Q_p(27)\ne0$. For simplicity of the roots, the coefficient recurrence of $P_p$ gives

$$z(1-z)P_p''+(1-2z)P_p'+m(m+1)P_p=0.$$

Indeed, if $c_n=(-m)_n(m+1)_n/(n!)^2$, then $(n+1)^2c_{n+1}=(n-m)(n+m+1)c_n$, including the terminating step. A multiple root $\beta$ away from $0,1$ of order $e$ would contribute a nonzero term of order $e-2$ from $z(1-z)P_p''$, since $2\le e\le m<p$; the other terms cannot cancel it. Also $P_p(0)=1$ and $P_p(1)=(-1)^m$. The reciprocal substitution preserves root multiplicities away from zero. The $m$ roots of the monic $Q_p$ are therefore simple and correspond exactly to supersingular parameters, giving the count and product of Theorem 1.1.

## Depends on

- [The smooth locus and j-invariant of the one-third family](smooth-one-third-elliptic-family.md)
- [The terminating hypergeometric polynomial of the one-third family](one-third-terminating-hypergeometric-formula.md)

## Proof depends on

- [The homogeneous Hasse coefficient of a smooth plane cubic](plane-cubic-hasse-coefficient-criterion.md)

## Sources

- Keenan Monks, *On supersingular elliptic curves and hypergeometric functions*, Involve **5** (2012), no. 1, 99–113, [published article](https://msp.org/involve/2012/5-1/involve-v5-n1-p11-p.pdf), Theorem 1.1, p. 101; Lemma 3.1, pp. 103–104; conclusion of the proof of Theorem 1.1, pp. 105–106.
