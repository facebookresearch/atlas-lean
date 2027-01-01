# Rational model-based projection by virtual substitution

Let $T$ be the theory of $\mathbb Q$ in linear arithmetic with rational constants and scalar multiplication. Fix a quantifier-free formula $\phi(x,\mathbf y)$ in negation normal form and a term order as in [model-guided test selection](rational-projection-test-selection.md). The variables $x,\mathbf y$ are distinct, $\mathbf y$ may be empty, and there are no other free variables. Each literal mentioning $x$ is a positive atom $x=e$, $\ell<x$ or $x<u$ with $e,\ell,u$ rational affine terms in $\mathbf y$.

For a formal test $t$, form $\phi_t$ by replacing these atoms according to the table, leaving all other literals and all Boolean connectives unchanged. Here $a$ is an equality term for the first row and a lower bound for the second.

$$
\begin{array}{c|ccc}
t & x=e & \ell<x & x<u \\ \hline
a & a=e & \ell<a & a<u \\
a+\varepsilon & \bot & \ell\le a & a<u \\
-\infty & \bot & \bot & \top
\end{array}
$$

For every model $M$ of $T$ and valuation $\nu$ satisfying $\phi$, let $t(M,\nu)$ be the selected test. Then $P(M,\nu)=\phi_{t(M,\nu)}$ is a [model-based projection](model-based-projection.md) for $\exists x\,\phi(x,\mathbf y)$. Each output is quantifier-free in $\mathbf y$, holds at the given values of $\mathbf y$ in $M$, and implies $\exists x\,\phi$ modulo $T$. The image of $P$ is finite and its disjunction is equivalent modulo $T$ to $\exists x\,\phi$, with the empty disjunction interpreted as false.

## Depends on

- [Model-based projection](model-based-projection.md)
- [Model-guided test selection for rational projection](rational-projection-test-selection.md)

## Proof depends on

- [The density and endpoint axioms](../../../../Logic/model-theory/first-order-structures-and-their-theories/dense-linear-orders-without-endpoints/the-density-and-endpoint-axioms.md)

## Sources

- A. Komuravelli, A. Gurfinkel, and S. Chaki, "SMT-based Model Checking for Recursive Programs", CAV (2014), arXiv:1405.4028v2, Section 5, pp. 11–12, equation (2) and Theorem 4; Appendix F, pp. 26–27, equations (5)–(8).
