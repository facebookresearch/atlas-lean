# Recovery of parallel heat intervals from the hub flux

At a common hub prescribe the temperature of finitely many homogeneous intervals. On branch $i$, with $0<x<L_i$ measured away from the hub, the heat equation is $c_i u_t=k_i u_{xx}$, where the capacity per unit length $c_i$, conductivity times area $k_i$, and length $L_i$ are positive. The remote end is either held at zero temperature (D) or insulated (N). There is no extra hub storage or flux. At parameter $s=z^2>0$, prescribe the separated hub signal $e^{st}$ and use the corresponding separated solution $e^{st}W_i(x)$ with $W_i(0)=1$. The observed normalized flux into all branches is

$$
 H(z)=-\frac1z\sum_i k_i W_i'(0).
$$

Equivalently, $H(\sqrt s)$ is the temperature-to-flux transfer coefficient at the real Laplace parameter $s$, divided by $\sqrt s$, in the following sense. Suppose each branch carries a temperature $u_i(x,t)$ such that $u_i$, $\partial_tu_i$, $\partial_xu_i$ and $\partial_x^2u_i$ are continuous on $[0,L_i]\times[0,\infty)$ and bounded in absolute value by $Me^{\alpha t}$ for some constants $M,\alpha$, which solves $c_i\partial_tu_i=k_i\partial_x^2u_i$, satisfies the same remote end condition for all $t\ge0$, vanishes at $t=0$, and takes a common hub value $u_i(0,t)=g(t)$. Then for every real $s>\max(\alpha,0)$ at which the one-sided Laplace transform $\widehat g(s)$ is nonzero, the one-sided Laplace transform at $s$ of the total flux $-\sum_ik_i\partial_xu_i(0,t)$ into the branches, divided by $\sqrt s\,\widehat g(s)$, equals $H(\sqrt s)$. The data are exact values on **any** known sequence $z_j\to+\infty$. Define the scaled length $\ell_i=L_i\sqrt{c_i/k_i}$ and weight $e_i=\sqrt{k_i c_i}$. Group the weights by length and end type, writing $D_\ell,N_\ell\ge0$ for the totals (zero if absent).

The data determine exactly one finite signed list of distinct positive lengths and nonzero coefficients $a_\ell$ such that

$$
 H(z)=\sum_\ell a_\ell\coth(\ell z),\qquad a_\ell=D_\ell-N_\ell+2N_{\ell/2}.
$$

The coefficient on the right is defined at **every** positive length, with zeros omitted from the list. Two families have the same observations if and only if these signed lists coincide, without any nonresonance assumption.

A proposed finite real signed list arises from nonnegative branch weights precisely under the following test. Partition its support by the equivalence $\ell' /\ell\in 2^{\mathbb Z}$. In each nonempty class start at its smallest listed length $b$ and write $a_j=a_{2^j b}$ for $0\le j\le m$ up to the largest listed length, filling gaps with zeros. Then **every weighted suffix** must satisfy

$$
 \sum_{i=j}^m 2^{j-i}a_i\ge0\qquad(0\le j\le m).
$$

For a passing list there is a unique grouped realization with $D^*_\ell N^*_\ell=0$ at every length. Every other grouped realization, and no other, has the form

$$
 N_\ell=N^*_\ell+h_\ell,\qquad D_\ell=D^*_\ell+h_\ell-2h_{\ell/2},
$$

where $h$ is any finitely supported nonnegative function on the positive lengths for which all displayed $D_\ell$ are nonnegative. These are statements about weights at scaled lengths: separate labels, the division of a weight among identical branches, and the individual physical parameters are not recovered. The empty signed list corresponds only to the empty grouped family.

## Depends on

- [The one-sided Laplace transform](../../../../harmonic-analysis/integral-transforms/laplace-transform/laplace.md)
- [Complex hyperbolic cotangent as a quotient](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-cotangent-as-a-quotient.md), used at positive real arguments.

## Proof depends on

- [Anisotropic Fourier law of heat conduction and positive entropy production](../../../../../Physics/thermodynamics-and-heat-transfer/linear-irreversible-transport-and-onsager/anisotropic-fourier-heat-conduction-and-entropy-production.md)
- [Laplace transform of a derivative](../../../../harmonic-analysis/integral-transforms/laplace-transform/laplace-transform-of-a-derivative.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

A good expansion links:

- A page stating that, for $s=z^2>0$, the separated profile $W_i$ with $W_i(0)=1$ exists and is unique, with $-k_iW_i'(0)/z=e_i\coth(\ell_iz)$ for D ends and $e_i\tanh(\ell_iz)$ for N ends.
- A page stating the identity $\tanh x=2\coth(2x)-\coth x$ for $x>0$.
- A page stating that if $\sum_kb_k\coth(\lambda_kz)$, with distinct $\lambda_k>0$, vanishes along a sequence $z_j\to+\infty$, then every $b_k$ is zero.
- A page stating that on one dyadic class the recursion $N^*_j=[2N^*_{j-1}-a_j]_+$, $D^*_j=[a_j-2N^*_{j-1}]_+$ gives the least nonnegative solution of $a_j=D_j-N_j+2N_{j-1}$, and that it has finite support exactly when every weighted suffix $\sum_{i=j}^m2^{j-i}a_i$ is nonnegative.
- A page stating that every other finitely supported nonnegative solution on a class is obtained from the least one by a finitely supported $h\ge0$ as in the statement.
- A page stating that the one-sided Laplace transform in $t$ commutes with $\partial_x$ and $\partial_x^2$ for functions bounded with these derivatives by $Me^{\alpha t}$, used with [Laplace transform of a derivative](../../../../harmonic-analysis/integral-transforms/laplace-transform/laplace-transform-of-a-derivative.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4, Example 1.4.5, (1.4.10)–(1.4.12), printed pp. 18–19, for the conductive heat flux, capacity and constant-coefficient heat equation. The main result is derived here.
