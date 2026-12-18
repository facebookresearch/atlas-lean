# Bessel sequences and analysis–synthesis operators

A countable family $(e_i)_{i \in I}$ in a Hilbert space $\mathcal{H}$ is a Bessel sequence if its inner-product sequence is square-summable with uniform bound $B \|f\|^2$, which guarantees that the analysis operator into $\ell^2(I)$ and its adjoint synthesis operator are bounded.

Let $\mathcal{H}$ be a Hilbert space over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$ (with inner product linear in the first argument and conjugate-linear in the second; under the opposite convention, swap arguments) and let $I$ be a countable index set. A family $(e_i)_{i \in I}$ in $\mathcal{H}$ is a **Bessel sequence** with Bessel bound $B > 0$ if for every $f \in \mathcal{H}$,

$$
\sum_{i \in I} |\langle f, e_i \rangle|^2 \le B\,\|f\|^2.
$$

Equivalently, the **analysis operator** $C \colon \mathcal{H} \to \ell^2(I)$ defined by $(C f)_i = \langle f, e_i \rangle$ is a bounded linear map with $\|C\| \le \sqrt{B}$, and its Hilbert adjoint is the **synthesis operator** $D = C^* \colon \ell^2(I) \to \mathcal{H}$ given by the unconditionally convergent series

$$
D c = \sum_{i \in I} c_i e_i, \qquad c = (c_i)_{i \in I} \in \ell^2(I),
$$

with $\|D\| = \|C\| \le \sqrt{B}$. Conversely, if $\sum_{i \in I} c_i e_i$ converges in $\mathcal{H}$ for every $c \in \ell^2(I)$ with $\|\sum_{i \in I} c_i e_i\| \le \sqrt{B}\|c\|_{\ell^2(I)}$, then $(e_i)_{i \in I}$ is a Bessel sequence with bound $B$.

## Depends on

- [Synthesis operator of a square-summable family](../../hilbert-spaces/riesz-bases/synthesis-clm.md)
- [Adjoint of a bounded operator on a Hilbert space](../../operator-theory/bounded-operators/operators-on-hilbert-space/adjoints-of-bounded-operators/hilbert-adjoint-operator.md)
- [Cauchy–Schwarz inequality](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Proof depends on

- [Synthesis operator of a square-summable family](../../hilbert-spaces/riesz-bases/synthesis-clm.md)
- [Adjoint of a bounded operator on a Hilbert space](../../operator-theory/bounded-operators/operators-on-hilbert-space/adjoints-of-bounded-operators/hilbert-adjoint-operator.md)
- [Cauchy–Schwarz inequality](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Riesz representation theorem for Hilbert spaces](../../hilbert-spaces/riesz-representation-hilbert.md)

## Sources

- O. Christensen, *An Introduction to Frames and Riesz Bases*, 2nd ed., Birkhäuser, 2016, Chapter 3, §3.2, Theorem 3.2.3, [doi:10.1007/978-3-319-25613-9](https://doi.org/10.1007/978-3-319-25613-9).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 5, §5.1, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
