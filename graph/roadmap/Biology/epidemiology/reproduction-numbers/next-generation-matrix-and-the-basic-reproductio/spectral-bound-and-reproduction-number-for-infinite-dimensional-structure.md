# Spectral bound and reproduction number for infinite-dimensional population structure

Let $X$ be an ordered Banach space whose closed cone is generating and normal, as in [Resolvent-positive operators and their spectral bound](../../../../Analysis/operator-theory/resolvent-positive-operators/resolvent-positive-operator.md). Its elements describe the infected part of a population structured by age, space or a continuum of types, and the infection linearized at the disease-free state follows $u'=(B+C)u$. Here:

- $B:D(B)\to X$, which describes transitions and removals, is resolvent-positive with spectral bound $s(B)<0$;
- $C:D(B)\to X$, which describes new infections, is a positive linear map, not assumed bounded.

Put $A=B+C$ on $D(A)=D(B)$. The next-generation operator $-CB^{-1}$ is a bounded positive operator on $X$, and the reproduction number is its spectral radius $\mathcal R_0=r(-CB^{-1})$.

1. If $\mathcal R_0<1$, then $A$ is resolvent-positive and $s(A)<0$.
2. If $A$ is resolvent-positive, then $s(A)$ and $\mathcal R_0-1$ have the same sign:

    $$
    s(A)<0\iff\mathcal R_0<1,\qquad s(A)=0\iff\mathcal R_0=1,\qquad s(A)>0\iff\mathcal R_0>1.
    $$

The value $s(A)=-\infty$, which occurs when $\sigma(A)$ is empty, counts as negative. The matrix counterpart of the first equivalence is [the threshold for the linearized infected subsystem](is-hurwitz-sub-iff-r0-lt-one.md).

## Depends on

- [Resolvent-positive operators and their spectral bound](../../../../Analysis/operator-theory/resolvent-positive-operators/resolvent-positive-operator.md)
- [Spectral radius formula in a complex Banach algebra](../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/spectral-radius-formula.md)

## Proof depends on

- [A positive operator has spectral radius below one exactly when $I-T$ has a positive inverse](../../../../Analysis/operator-theory/resolvent-positive-operators/positive-inverse-criterion-for-spectral-radius-below-one.md)
- [The resolvent of a resolvent-positive operator is positive exactly to the right of the spectral bound](../../../../Analysis/operator-theory/resolvent-positive-operators/spectral-bound-of-a-resolvent-positive-operator.md)
- [The spectral radius of $C(\lambda-B)^{-1}$ is nonincreasing and log-convex in $\lambda$](../../../../Analysis/operator-theory/resolvent-positive-operators/log-convexity-of-the-spectral-radius-of-a-perturbed-resolvent.md)

## Expansion

Find the locator of the threshold theorem in Thieme's paper and compare its hypotheses and conclusions with the statement above; if the paper also states assertion 1, credit it there too.

## Sources

- H. R. Thieme, Spectral bound and reproduction number for infinite-dimensional population structure and time heterogeneity, *SIAM J. Appl. Math.* 70 (2009), 188–211, <https://doi.org/10.1137/080732870>, for the model, the next-generation operator and the relation between the signs of $s(A)$ and $\mathcal R_0-1$ in assertion 2, whose locator in the paper is still to be found (not read; unverified).
- The proof of both assertions, from the linked pages, is derived here. Whether the paper also states assertion 1, or assumes there that $A$ is resolvent-positive, is still to be checked.
