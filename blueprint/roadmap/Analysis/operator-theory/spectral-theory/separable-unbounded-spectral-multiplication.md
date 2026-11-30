# Multiplication representation of a self-adjoint operator on a separable Hilbert space

Let $H$ be a separable complex Hilbert space and let $A$ be a self-adjoint operator on $H$. There exist a finite measure space $(M,\mu)$, a measurable real-valued function $f$ finite almost everywhere, and a unitary linear map $U:H\to L^2(M,\mu;\mathbb C)$ such that
$$x\in D(A)\ \Longleftrightarrow\ f\,Ux\in L^2(M,\mu;\mathbb C),\qquad UAx=f\,Ux\ \text{a.e.}\quad(x\in D(A)).$$
The function $f$ may be unbounded. No nonzero or finite-dimensional hypothesis is imposed on $H$.

## Depends on

- [Densely defined Hilbert operators and adjoints](densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

- [Bounded-normal spectral multiplication](bounded-normal-spectral-multiplication.md)

## Proof outline

The self-adjoint resolvent $R=(A+iI)^{-1}$ is an everywhere-defined bounded normal operator. Its multiplication representation changes the spectral coordinate by $f=1/r-i$, on the domain where that coordinate is square integrable. Resolvent existence and these domain identities are steps of this statement, not assumptions on $A$.

## Sources

- Michael Reed and Barry Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised and enlarged edition, Academic Press, 1980.
- John B. Conway, *A Course in Functional Analysis*, second edition, Springer, 1990.
