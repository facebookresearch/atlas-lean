# Trace series of the antipode

Suppose $k$ has characteristic zero and $H=\bigoplus_{m\ge 0}H_m$ is a graded connected Hopf algebra over the field $k$. Thus $H_0=k\cdot 1$, and the antipode $S$ carries each $H_m$ into itself. Assume that every $H_m$ has finite dimension over $k$. Write the dimension series as

$$
h(t)=\sum_{m\ge0}(\dim_k H_m)t^m.
$$

Then the traces of the restrictions of $S$ satisfy the following identity in the formal power series ring $k[[t]]$:

$$
\sum_{m\ge0}\operatorname{tr}_k(S|_{H_m})t^m=\frac{h(t^2)}{h(t)}.
$$

Here the dimensions are viewed as scalars in $k$. The constant term of $h$ is $1$, so the quotient is defined without any convergence assumption.

## Depends on

- The field $k$ has [characteristic](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) zero.
- The multiplication respects the internal grading ($H_pH_q\subseteq H_{p+q}$, as in `GradedAlgebra`); compatibility with the coalgebra grading means $\Delta(H_m)\subseteq\bigoplus_{p+q=m} H_p\otimes_k H_q$ (v2, §1.6, p. 7).
- Each $H_m$ is a [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) over $k$; [Trace and determinant are invariant under semiconjugacy](../../../LinearAlgebra/linear-maps-and-duality/similarity-invariants-of-linear-maps/trace-and-determinant/trace-eq-and-det-eq-of-semiconj.md) explains why the matrix trace of its restricted antipode does not depend on the chosen basis.
- [Units of the power series ring](../../../RingTheory/formal-power-series/units-order-and-completion/unit-criterion.md): in $k[[t]]$, a series is invertible exactly when its constant coefficient is a unit (`PowerSeries.isUnit_iff_constantCoeff`); here $h(0)=1$, and substituting $t^2$ puts $\dim_k H_m$ in degree $2m$.

## Proof depends on

- For endomorphisms of $H$, convolution is $f\star g=\mu\circ(f\otimes g)\circ\Delta$, with $\mu$ the multiplication and $\Delta$ the comultiplication (`LinearMap.convMul_def`), so the first convolution power of the identity is $\Psi_1=\mathrm{id}_H$ (v2, §§1.1–1.2, pp. 3–4).
- The convolution inverse of the identity is the antipode, so $\Psi_{-1}=S$ (§1.2, p. 4).
- With $h_j(t)$ denoting the series of traces of $\Psi_j$ on the graded pieces, Proposition 12, equation (27), at $n=1$ gives $h_1(t^2)=h_1(t)h_{-1}(t)$ (p. 14).

## Expansion

Formalize Corollary 13, equation (28), with a trace on each graded piece and equality in the one-variable formal power series ring.

## Sources

- Marcelo Aguiar and Aaron Lauve, [*The characteristic polynomial of the Adams operators on graded connected Hopf algebras*](https://doi.org/10.2140/ant.2015.9.547), *Algebra & Number Theory* **9** (2015), no. 3, 547–583. Locators for [arXiv:1403.7584v2](https://arxiv.org/abs/1403.7584v2): ground field and convolution, p. 3; Adams operators, p. 4; grading and connectedness, p. 7; finite-dimensional components, p. 9; trace series, pp. 13–14; Proposition 12, equation (27), and Corollary 13, equation (28), with its proof, p. 14.
