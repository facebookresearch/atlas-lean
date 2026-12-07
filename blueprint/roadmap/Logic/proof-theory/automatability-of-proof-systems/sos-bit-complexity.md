# Exponential bit length for degree-two certificates in the repeated-squaring example

For $n\ge1$, let (K) consist of the equations $x_i^2=x_i$ and $2x_i y_i=y_i$ for $1\le i\le n$, $y_i^2=y_{i+1}$ for $1\le i<n$, and $y_n^2=0$. Add the box constraints $1-x_i^2\ge0$ and $1-y_i^2\ge0$ for every $i$. The $2n$ variables are real; (K) does not impose $y_i^2=y_i$. Set $p_n=\sum_{i=1}^n x_i-2y_1$.

**Theorem (O’Donnell, Theorem 1).** There is a degree-two sum-of-squares proof of $p_n\ge0$. Yet even for the weaker bound $p_n\ge-1/100$, the minimum bit complexity of a degree-two proof is $\Theta(2^n)$ as $n$ grows. Coefficients are written explicitly in binary, not as circuits for computing them. This concerns the least size needed, not an upper bound on every proof or the time to find one.

## Depends on

- [Sum-of-squares certificates for equations and inequalities](../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md). At degree two the squared polynomials are affine and multipliers of the quadratic constraints are constant.

## Proof depends on

- Section 2 gives a degree-two proof modulo (K): square the linear forms $x_i-2^{2^{i-1}}y_i$ and sum them. The chain equations cancel the intervening terms. The box multipliers may all be zero; adding $(1/10)^2$ yields a proof of the relaxed bound.
- Sections 2.1–2.2 compare coefficients of an arbitrary representation. Cauchy–Schwarz and the constant term control the box multipliers even at tolerance $1/100$, forcing doubly exponential coefficient magnitude.

## Expansion

**Derived here.** One can locate the bit obstruction in a particular entry of a rational Gram certificate. Write its free sum of squares as $v^{\mathsf T}Hv$ with $v=(1,x_1,\ldots,x_n,y_1,\ldots,y_n)$ and $H\succeq0$. Use rational constants for the equality multipliers and nonnegative rational constants for the box multipliers. Put $B_i=\sqrt{H_{y_i,y_i}}$; in a decomposition into affine squares, this is precisely the Euclidean norm of their $y_i$ coefficients.

The coefficient inequalities give $1.4B_1\ge2$ and $1.4B_{i+1}\ge B_i^2-0.01$ for $1\le i<n$. Starting from $B_1\ge10/7>1.41$, the second inequality implies $B_{i+1}\ge B_i^2/1.41$ whenever $B_i\ge10/7$. Consequently $B_n\ge1.41((10/7)/1.41)^{2^{n-1}}$. Since $H_{y_n,y_n}=B_n^2$, writing this entry as a reduced fraction with positive denominator requires $\Omega(2^n)$ bits in its numerator. This is an encoding-specific consequence of the proof, not the wording of Theorem 1.

At fixed $n$, add $(T y_n)^2$ to a certificate and subtract $T^2y_n^2$ through the last equality constraint. The represented polynomial is unchanged but the written proof can be arbitrarily long. This is why the theorem’s upper bound concerns minimum complexity.

## Sources

- R. O’Donnell, [“SOS is not obviously automatizable, even approximately”](https://doi.org/10.4230/LIPIcs.ITCS.2017.59), ITCS 2017, §2, system (K) and the explicit proof, pp. 59:3–4; §§2.1–2.2, inequalities (7)–(8) and Theorem 1, pp. 59:5–6.
