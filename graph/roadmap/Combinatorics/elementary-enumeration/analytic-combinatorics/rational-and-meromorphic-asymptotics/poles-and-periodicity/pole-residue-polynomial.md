# Residue polynomial for a pole under coefficient extraction

Let $\alpha\ne 0$ and $m\ge 1$. Suppose $F(z)=(z-\alpha)^{-m}H(z)$ on a punctured neighbourhood of $\alpha$, where $H$ is holomorphic at $\alpha$ and $H(\alpha)\ne 0$. There is a polynomial $P\in\mathbb C[X]$ such that, for every $n\ge 0$,

$$\operatorname{Res}_{z=\alpha}\!\left(F(z)z^{-n-1}\right)=\alpha^{-n}P(n).$$

It has degree $m-1$, and its leading coefficient is $(-1)^{m-1}H(\alpha)/(\alpha^m(m-1)!)$.



## Expansion

On a small circle about $\alpha$ avoiding $0$, the residue integral is the Cauchy coefficient of order $m-1$ of $H(z)z^{-n-1}$ at $\alpha$. In the product differentiation rule the term with all $m-1$ derivatives on $z^{-n-1}$ is the only one of top degree in $n$ after removing $\alpha^{-n}$. This is the residue itself, before the sign change when it is used as a contribution to $[z^n]F$.

## Depends on

- [Residue of a function at a point](../../../../../Analysis/complex-analysis/cauchy-theory/residues-and-the-argument-principle/residue-theorem/residue.md)

## Proof depends on

- [The residue as a circle integral](../../../../../Analysis/complex-analysis/cauchy-theory/residues-and-the-argument-principle/residue-theorem/residue-eq-circle-integral.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded 2nd ed., Cambridge University Press, 2024, [§3.2, Definition 3.5, equation (3.7), and Lemma 3.6 with its proof, pp. 80–81](https://acsvproject.com/PemantleWilsonMelczer23.pdf). In the local quotient notation, $H(\alpha)=m!p(\alpha)/q^{(m)}(\alpha)$.
