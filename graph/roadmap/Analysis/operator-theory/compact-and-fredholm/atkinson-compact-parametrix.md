# Atkinson's compact-parametrix characterization

Let $H_0,H_1$ be complete complex Hilbert spaces and let
$T:H_0\to H_1$ be a bounded complex-linear operator. Write
$\mathcal K(H_i,H_j)$ for the operator-norm closed space of compact
operators. A Fredholm operator has closed range, finite-dimensional kernel
and finite-dimensional cokernel $H_1/\operatorname{ran}T$.

The compact-parametrix characterization is

$$
 T\text{ is Fredholm}
 \quad\Longleftrightarrow\quad
 \exists S:H_1\to H_0\text{ bounded},\
 ST-I_{H_0}\in\mathcal K(H_0),\
 TS-I_{H_1}\in\mathcal K(H_1).
$$

Both compact errors are required. The spaces can be nonseparable or
finite-dimensional, and either space can be zero.

For an endomorphism of one Hilbert space, let
$q:B(H)\to B(H)/\mathcal K(H)$ be the canonical normed-algebra quotient.
The two parametrix equations say that $q(S)$ is a two-sided inverse of
$q(T)$. This uses the quotient's unit, the class of $I_H$, including when
the quotient is the zero algebra.

The index convention is

$$
 \operatorname{ind}T
 =\dim_{\mathbb C}\ker T-\dim_{\mathbb C}(H_1/\operatorname{ran}T).
$$

The characterization supplies the compact-error step needed to pass from
finite-rank perturbations to compact perturbations of this index.

## Depends on

- [Compact endomorphism ideal](calkin-algebra-and-essential-spectrum/calkin/compact-endomorphism-ideal.md).
- [Calkin quotient](calkin-algebra-and-essential-spectrum/calkin/calkin-algebra.md).
- [Canonical quotient map](calkin-algebra-and-essential-spectrum/calkin/class-map.md).

## Proof depends on

- [Finite-dimensional compact eigenspaces](riesz-schauder-theory/finite-dimensional-ker.md).
- [Closed range in Riesz–Schauder theory](riesz-schauder-theory/is-closed-range-smul-one-sub.md).
- [Compactness of adjoints](schauder-s-theorem-on-compact-adjoints/is-compact-operator-adjoint.md).
- [Closed range and orthogonal kernels](riesz-schauder-theory/range-eq-orthogonal-ker-adjoint.md).

## Sources

- John B. Conway, *A Course in Functional Analysis*.

Edition, passage and scope details are recorded in the
[source inventory](../../../../sources/functional-analysis-operator-k-foundations.md#atkinson-scope).
