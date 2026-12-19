# Generator identity on seed-bank monomials

**Lemma (Blath et al., Section 2.2, proof of Theorem 2.8).** Fix $c,K>0$. On the unit square, let $A$ be the differential operator

$$
Af=c(y-x)\partial_x f+cK(x-y)\partial_y f+\tfrac12 x(1-x)\partial_x^2 f.
$$

Let $Q$ be the jump generator on pairs of nonnegative integers $(n,m)$ with rates $cn$ to $(n-1,m+1)$, $cKm$ to $(n+1,m-1)$, and $\binom n2$ to $(n-1,m)$, omitting jumps of rate zero. For $h_{n,m}(x,y)=x^ny^m$ and $h^{x,y}(n,m)=h_{n,m}(x,y)$, the quantities $(Ah_{n,m})(x,y)$ and $(Qh^{x,y})(n,m)$ are equal. Their common value is

$$
\begin{aligned}
&cn\bigl(x^{n-1}y^{m+1}-x^ny^m\bigr)\\
&\quad+cKm\bigl(x^{n+1}y^{m-1}-x^ny^m\bigr)\\
&\quad+\binom n2\bigl(x^{n-1}y^m-x^ny^m\bigr).
\end{aligned}
$$

A summand with coefficient zero is omitted before evaluating any powers, and a zeroth power is the constant $1$ on the whole interval.

## Depends on

- [Discrete generator and limiting seed-bank operator](discrete-generator-and-limiting-seed-bank-operator.md)
- [Seed-bank coalescent](seed-bank-coalescent-active-dormant-lineages.md)

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, “A new coalescent for seed-bank models”, Ann. Appl. Probab. 26(2) (2016), 857–891. Section 2.1, Proposition 2.4; Section 2.2, Definition 2.7, equation (2.5), and proof of Theorem 2.8. <https://arxiv.org/abs/1411.4747>
