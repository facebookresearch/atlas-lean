# Logarithmic derivatives of $p$-torsion functions on elliptic curves over $\mathbb{F}_p$

On an elliptic curve over $\mathbb{F}_p$, sending a point $P$ of order dividing $p$ to $df_P/f_P$, where $\operatorname{div}(f_P)=p(P)-p(O)$, is a group homomorphism into differentials; for $P\ne O$ and $f_P$ normalized to start with $t^{-p}$, the constant term of its expansion at $O$ is the coefficient $f_1$ of $t^{-(p-1)}$ in $f_P$.

Let $p$ be a prime, $E$ an elliptic curve over $\mathbb{F}_p$, $t$ a uniformizer at $O$, and $\Omega_{\mathbb{F}_p}(E)$ the additive group of differentials on $E$. For $P\in E(\mathbb{F}_p)[p]$ let $f_P\in\mathbb{F}_p(E)^\times$ have divisor $p(P)-p(O)$; it is unique up to a nonzero constant, and for $P=O$ it is constant. Define $\lambda(P)=df_P/f_P$.

1. $\lambda(P)$ does not depend on the choice of $f_P$, and $\lambda:E(\mathbb{F}_p)[p]\to\Omega_{\mathbb{F}_p}(E)$ is a group homomorphism; $\lambda(O)=0$.
2. If $P\ne O$ and $f_P$ is scaled so that $f_P=t^{-p}+f_1t^{-(p-1)}+f_2t^{-(p-2)}+\cdots$, then $\lambda(P)=(f_1+\cdots)\,dt$.

Consequently, writing $c(P)$ for the constant term of the expansion of $\lambda(P)$ in powers of $t$ times $dt$, one has $c([a]P)=a\,c(P)$ in $\mathbb{F}_p$ for all $a\in\mathbb{Z}$.

## Depends on


- [Divisors on a curve](../../../../../AlgebraicGeometry/algebraic-curves/divisors-on-curves/divisors-on-a-curve/curve-divisor.md)
- [Order of an element at a place](../../../../../AlgebraicGeometry/algebraic-curves/divisors-on-curves/place/ord.md)
- [Group homomorphisms](../../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)
- [Principal divisors on an elliptic curve](elliptic-curve-principal-divisor.md)

## Proof depends on


- [Constant scaling preserves the logarithmic derivative](log-derivative-constant-scaling.md)
- [Logarithmic derivative of a power product in characteristic p](log-derivative-pth-power-factor.md)
- [Differentiating a normalized Laurent series with pole order p](differentiate-normalized-pole.md)

## Expansion

For Part 1, supply a definition of the space of rational differentials $\Omega_{\mathbb F_p}(E)$, its universal differential $d$, and division of a differential by a nonzero rational function. Supply the divisor-class argument that $p(P)-p(O)$ is principal over $\mathbb F_p$ for $P\in E(\mathbb F_p)[p]$, and that $(Q)-a(P)+(a-1)(O)$ is principal over $\mathbb F_p$ when $Q=[a]P$. Establish that functions with the same divisor differ by a nonzero constant, and use the divisor rules for products and integer powers to verify that $g^pf_P^a$ has divisor $p(Q)-p(O)$ for a function $g$ with the indicated correction divisor. The logarithmic-derivative lemmas give invariance under rescaling and the differential calculation for $g^pf_P^a$. Justify additivity on the whole torsion group by proving cyclicity and using the scalar identity, or by giving a divisor correction for the sum of two points. At $O$, the function is constant and its logarithmic derivative is zero.

For Part 2, supply the local Laurent expansions of rational functions and rational differentials at a uniformizer, and prove that the local expression for $df$ is the termwise derivative of the Laurent expansion of $f$ times $dt$. The formal Laurent-series lemma accounts for the vanishing of the term with coefficient $-p$ and identifies the next coefficient. Combine this calculation with the reciprocal Laurent series to identify the constant term of $df_P/f_P$ in the $dt$ basis. Justify that coefficient extraction gives $c([a]P)=a\,c(P)$, including $c(O)=0$.

For the discrete-logarithm application on anomalous curves, justify that $\#E(\mathbb F_p)=p$ implies every rational point is killed by $p$. Prove $c(P)\ne0$ for $P\ne O$ and justify a bounded-precision computation of the required coefficient of $f_P$.

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 chapters, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, Section 26.4.1, Lemma 26.4.3 and Lemma 26.4.5.
