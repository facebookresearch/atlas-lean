# Largest value of an inner product on the unit ball of a subspace

Let $H$ be a real or complex inner product space with inner product linear in the second argument, let $S\subseteq H$ be a linear subspace, and let $v\in H$ and $r\in S$ be such that $\langle v-r,f\rangle=0$ for all $f\in S$. Then $\langle v,f\rangle=\langle r,f\rangle$ for all $f\in S$, and $\|r\|^2=\langle v,r\rangle$. If $r\ne0$, then

$$
\max_{f\in S,\ \|f\|\le1}|\langle v,f\rangle|=\|r\| ,
$$

and the maximum is attained exactly at the vectors $f=\omega r/\|r\|$ with a scalar $\omega$ of modulus $1$. If $r=0$, then $\langle v,f\rangle=0$ for all $f\in S$.

If $H$ is a Hilbert space and $S$ is closed, then $r$ exists for every $v$ and is the orthogonal projection of $v$ onto $S$.

## Depends on

- [Hilbert space](inner-product-spaces-and-their-completions/hilbert-space.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Closed subspaces as ranges of orthogonal projections](hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md), for the last sentence

## Expansion

Look for the statement in a textbook on Hilbert spaces and cite it with an exact locator.

## Sources

- John B. Conway, *A Course in Functional Analysis*, 2nd ed., Graduate Texts in Mathematics 96, Springer, 1990, Chapter I (not read; unverified): background, for orthogonal projections and linear functionals on a Hilbert space.
- The statement in this form and its proof are derived here.
