# Exponential bit length for degree-two certificates in the repeated-squaring example

For $n\ge1$, use real variables $x_i,y_i$ ($1\le i\le n$), equations $x_i^2=x_i$, $2x_i y_i=y_i$, $y_i^2=y_{i+1}$ for $i<n$ and $y_n^2=0$, and bounds $1-x_i^2,1-y_i^2\ge0$. The first two families of equations hold for every $i$. Put $p_n=\sum_i x_i-2y_1$.

In an expanded rational degree-two Gram certificate of $p_n+1/100\ge0$, the free sum of squares is written $v^{\mathsf T}Hv$ for $v=(1,x_1,\ldots,x_n,y_1,\ldots,y_n)$ and $H\succeq0$; equality multipliers are rational constants, and the box multipliers are nonnegative rational constants. Entries are written as reduced fractions with explicit binary numerators and positive binary denominators. There are constants $c>0$ and $n_0$ such that for all $n\ge n_0$ **every** such certificate needs at least $c\,2^n$ bits for the numerator of $H_{y_n,y_n}$. This lower bound is not a time bound for finding a proof and is not an upper bound on every possible printed certificate.

## Depends on

- [A sum-of-squares certificate for equations and inequalities](../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md).
- The degree-two Gram representation above, in the full affine monomial basis; this is an explicit rational encoding, not an arithmetic circuit for producing a coefficient.

## Proof depends on

- Coefficient comparison modulo the displayed equations and the Cauchy–Schwarz inequalities for positive semidefinite Gram matrices (O’Donnell, §§2.1–2.2).
- With $B_i=\sqrt{H_{y_i,y_i}}$, the proof gives $1.4B_1\ge2$ and $1.4B_{i+1}\ge B_i^2-0.01$. Since $B_1\ge10/7>1.41$, induction gives $B_n\ge1.41((10/7)/1.41)^{2^{n-1}}$. Thus the binary magnitude of the last diagonal entry has exponential length.

## Remarks

The lower bound is not vacuous. Section 2 displays a degree-two sum of squared linear forms for $p_n$ modulo the equations, with integer coefficients; adding $(1/10)^2$ gives the approximation above. At fixed $n$ an already long certificate can be made longer by adding $(T y_n)^2$ and subtracting $T^2y_n^2$ through the equality $y_n^2=0$. There is no universal upper bit-length bound for padded certificates.

## Sources

- R. O’Donnell, [“SOS is not obviously automatizable, even approximately”](https://doi.org/10.4230/LIPIcs.ITCS.2017.59), ITCS 2017, system (K), §2, pp. 59:3–4; coefficient inequalities (7)–(8), §§2.1–2.2 and Theorem 1, pp. 59:5–6. The numerator formulation spells out the magnitude consequence in the rational Gram encoding specified here.
