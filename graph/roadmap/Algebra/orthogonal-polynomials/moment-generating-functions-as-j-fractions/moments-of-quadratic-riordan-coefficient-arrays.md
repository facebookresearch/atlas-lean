# Jacobi fraction and Hankel determinants for a quadratic Riordan array

Let $a,b,c,d$ be real numbers with $b\ne0$ and $b-d\ne0$, and put $D(t)=1+at+bt^2$. Consider the ordinary Riordan coefficient array $R$ with entries

$$
R_{n,k}=[t^n]\,\frac{1+ct+dt^2}{D(t)}\left(\frac{t}{D(t)}\right)^k,\qquad n,k\ge0.
$$

Its normalized moments $\mu_n=(R^{-1})_{n,0}$ are read from the first column of the **inverse** array. In particular, $\mu_0=1$.

The ordinary generating series $\sum_{n\ge0}\mu_n t^n$ has the formal Jacobi continued fraction

$$
\cfrac{1}{1-(a-c)t-\cfrac{(b-d)t^2}{1-at-\cfrac{bt^2}{1-at-\ddots}}}.
$$

The first linear coefficient is $\alpha_0=a-c$ and the first quadratic coefficient is $\beta_1=b-d$. The remaining coefficients are $\alpha_j=a$ for $j\ge1$ and $\beta_j=b$ for $j\ge2$. For every $n\ge0$, the Hankel determinant of these moments is

$$
\det\bigl(\mu_{i+j}\bigr)_{0\le i,j\le n}=(b-d)^n b^{\binom n2}.
$$

## Depends on

- [Meixner-type characterization of Riordan orthogonal polynomial arrays](../riordan-coeff-orth-equiv.md), for the entry convention $[t^n]g(t)h(t)^k$ and the distinction between the coefficient array and its inverse.
- [Jacobi continued fraction expansion](../../../Combinatorics/riordan-arrays-transforms/hankel-continued-fractions/hankel-transforms-and-jacobi-continued-fractions/has-jacobi-fraction.md), for the formal tail equations and the indexing of $\alpha_j$ and $\beta_j$.
- [Hankel transform](../../../Combinatorics/riordan-arrays-transforms/hankel-continued-fractions/hankel-transforms-and-jacobi-continued-fractions/hankel-transform.md), with a determinant of size $n+1$ at index $n$.

## Proof depends on

- [Inverse of a Riordan array from its A- and Z-sequences](../../../Combinatorics/riordan-arrays-transforms/riordan-arrays/a-and-z-sequences-of-riordan-arrays/riordan-array-inverse-via-a-and-z-sequen-2.md), with $d_{00}=1$, $A(t)=D(t)$ and $Z(t)=(a-c)+(b-d)t$: the inverse pair $((A-tZ)/A,t/A)$ is $R$, so these are the production parameters of $R^{-1}$.
- [Specialized Stieltjes matrix](../../../Combinatorics/riordan-arrays-transforms/hankel-continued-fractions/stieltjes-production-matrices/stieltjes-matrix-of.md), with $\lambda=-c$ and $\mu=-d$, for the diagonal and subdiagonal of the production matrix of $R^{-1}$.
- [Moment generating function as a J-fraction](moment-generating-function-as-j-fraction-2.md), to pass from the three-term recurrence to the Jacobi fraction of the normalized moments.
- [Heilermann's formula](../../../Combinatorics/riordan-arrays-transforms/hankel-continued-fractions/heilermann-s-formula/hankel-transform-eq-prod-of-has-jacobi-f.md), for the Hankel determinant in terms of the quadratic coefficients.
- [Explicit inverse of a quadratic Riordan coefficient array](explicit-inverse-of-quadratic-riordan-coefficient-array.md)

## Expansion


Use the [explicit inverse pair](explicit-inverse-of-quadratic-riordan-coefficient-array.md) to express the moment series in terms of the inverse substitution. Compare the second component divided by $t$ with the constant Jacobi fraction in Corollary 4 of Barry–Mesinga Mwafise (p. 8).

Specialize the production matrix on p. 5 of Barry–Mesinga Mwafise to the coefficient array on p. 6. Track how the exceptional first diagonal and subdiagonal entries enter the three-term recurrence before applying the moment and determinant formulas to the two displays on p. 7.

## Sources

- Paul Barry and Arnauld Mesinga Mwafise, [*Classical and Semi-Classical Orthogonal Polynomials Defined by Riordan Arrays, and Their Moment Sequences*](https://cs.uwaterloo.ca/journals/JIS/VOL21/Barry/barry362.pdf), *Journal of Integer Sequences* **21** (2018), Article 18.1.5. The nonzero subdiagonal assumptions and production matrix are on p. 5, the quadratic Riordan array is in §4 on p. 6, and the Jacobi fraction and Hankel transform are the unnumbered formulas at the top of p. 7, before Proposition 3.
