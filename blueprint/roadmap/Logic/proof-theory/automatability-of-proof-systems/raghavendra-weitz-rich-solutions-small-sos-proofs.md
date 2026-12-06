# Bounded real certificate coefficients for a finite rich solution set

Fix finite lists of equality constraints $P=(p_i)$ with **integer** coefficients and inequality constraints $Q=(q_j)_{j=1}^{\ell}$ with real coefficients in $n$ variables. Let $r$ have real coefficients and degree at most $d$. Suppose $S$ is a finite nonempty [$(\delta,k,\varepsilon)$-rich set](rich-solution-set-of-a-polynomial-system.md) up to degree $d$, $\delta,\varepsilon>0$. Fix $A\ge1$ bounding every coefficient of $P,Q,r$ and every coordinate of every point of $S$ in absolute value.

If $r$ has a degree-at-most-$d$ [certificate](../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md), then it has the following bounded real certificate. Write $e=\max(\{0\}\cup\{\deg q_j:q_j\ne0\})$, $D=d+\max(d,k)+e$, $V=\binom{n+d}{d}$ and $U=\binom{n+D}{D}$. Set

$$H=VA^{d+1}\max(1,1/\delta)\max(1,1/\varepsilon),\qquad B=A+V^2H(1+\ell A).$$

There exist real PSD matrices $C,C_1,\ldots,C_\ell$ on the monomial vector $v_d$ and real polynomials $\lambda_i$ satisfying the identity

$$r=v_d^{\mathsf T}C v_d+\sum_j q_j v_d^{\mathsf T} C_j v_d+\sum_i\lambda_i p_i.$$

Every Gram entry has absolute value at most $H$, every multiplier coefficient has absolute value at most $U! A^{U-1} B$, and every nonzero term of the certificate has total degree at most $D$. These bounds are for magnitudes of real coefficients, not a claim that a rational certificate with polynomial bit length exists.

## Depends on

- [Richness for a finite solution set](rich-solution-set-of-a-polynomial-system.md). The lower bounds $\delta$ and $\varepsilon$ are both strictly positive.
- [Certificate of polynomial nonnegativity](../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md) and the real PSD Gram representation of a sum of squares.

## Proof depends on

- Project the coefficient vector of each square onto the range of the moment matrix $M$. Its difference from the old coefficient vector is in $\ker M$. By completeness the corresponding difference polynomial is an equality combination of degree at most $k$; the difference of squares multiplies it by a polynomial of degree at most $d$, and weighted squares have an additional factor of degree at most $e$. The new square terms have degree at most $2d+e$.
- On $S$ this change preserves evaluations. Averaging over $S$ gives an upper bound $VA^{d+1}$ for the average of $r$. Each projected PSD matrix is supported on the range of $M$, where $M\succeq\delta I$. Robustness gives $q_j>\varepsilon$ at every point. The resulting trace bounds give $H$ for the absolute values of all entries.
- The remaining ideal membership identity is a feasible real linear system for coefficients of the allowed multiplier monomials. It has at most $U$ rows; its matrix entries are integers of absolute value at most $A$. Each right-hand-side coefficient has absolute value at most $B$: for each ordered pair of entries of $v_d$, there is at most one matching coefficient of each $q_j$. Choose linearly independent columns spanning the target and a nonsingular row minor of rank $s\le U$. Its determinant has absolute value at least one. Cramer’s rule and the determinant expansion bound each nonzero unknown by $s!A^{s-1}B$; for rank zero take all multipliers zero.

## Remarks

The integer hypothesis matters to this proof. For $P=(2^{-b}x)$, $S=\{0\}$, $Q$ empty and $r=x$, the moment matrix on $(1,x)$ is $\operatorname{diag}(1,0)$ and richness holds with $d=k=1$ and $\delta=1$. In any degree-one certificate, comparing the linear coefficients forces the equality multiplier to be $2^b$. Bounded input magnitude alone does not bound that multiplier independently of $b$. This is not a counterexample to a result which includes the encoded input length. A bound on real magnitude does not bound rational denominators or justify rounding a Gram matrix.

## Sources

- [Raghavendra and Weitz, *On the Bit Complexity of Sum-of-Squares Proofs*](https://doi.org/10.4230/LIPIcs.ICALP.2017.80), ICALP 2017, article 80, Definition 5, p. 80:5 and Theorem 10 with proof, pp. 80:8–9. This is a restricted consequence of the projection and linear-system argument, with the coefficient field, degree accounting and denominator bound made explicit. The paper states a degree-$k$ conclusion and discusses a bit bound. This formulation neither proves that degree cutoff nor promotes the magnitude bound to an exact binary encoding.
