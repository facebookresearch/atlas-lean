# Cutting an eigenfunction at its nodes

Let $q$ be real and locally integrable on $\mathbb R$ with $\sup_{j\in\mathbb Z}\int_j^{j+1}|q|<\infty$. Let $H$ be the lower-semibounded self-adjoint realization of $-d^2/dx^2+q$ given by the form $h[u]=\int_{\mathbb R}(|u'|^2+q|u|^2)\,dx$ on $H^1(\mathbb R)$. Suppose a nonzero eigenfunction $\psi$ with eigenvalue $\lambda$ below the essential spectrum has zeros $x_1<\cdots<x_m$. Set $x_0=-\infty$, $x_{m+1}=\infty$. On each interval $(x_j,x_{j+1})$ retain $\psi$ and set it to zero elsewhere, obtaining $\eta_j$. These $m+1$ functions belong to the form domain, are nonzero and have disjoint interiors of support. For arbitrary complex coefficients they satisfy

$$h\!\left[\sum_{j=0}^m c_j\eta_j\right]=\lambda\left\|\sum_{j=0}^m c_j\eta_j\right\|_2^2.$$

The restrictions need not lie in the operator domain.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Representation of a densely defined closed nonnegative form](../../../operator-theory/spectral-theory/closed-nonnegative-form-representation.md): after shifting the form to make it nonnegative, use the association between the operator and the form; test the eigenfunction against a form-domain vector.

## Expansion

Attach the one-dimensional Sobolev zero-extension rule at a zero trace, and the weak eigenfunction identity tested against a restricted piece, as used after (9.127), p. 254.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=266), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.7, proof of Theorem 9.40, restriction (9.127) and the ensuing form computation, p. 254; form setting (9.118), (9.121) and the discussion after Lemma 9.33, pp. 250–251.
