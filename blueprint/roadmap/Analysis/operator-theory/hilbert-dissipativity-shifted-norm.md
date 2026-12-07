# Hilbert dissipativity and the shifted norm bound

Let $H$ be a real or complex Hilbert space, $D\subseteq H$ a linear subspace, and $A:D\to H$ a linear map. Write $I_D:D\hookrightarrow H$ for the inclusion. The dissipativity condition $\operatorname{Re}\langle Ax,x\rangle\le 0$ for all $x\in D$ is equivalent to

$$
\lVert(\lambda I_D-A)x\rVert\ge\lambda\lVert x\rVert
\qquad (x\in D,\ \lambda>0).
$$

In particular, for each real $\lambda>0$ the shifted map is injective, and its inverse, defined **on its range** and valued in $H$, has operator norm at most $1/\lambda$. This does not assert that the range is all of $H$.

## Proof sketch

If $A$ is dissipative, the real part of the inner product of $(\lambda I_D-A)x$ with $x$ is at least $\lambda\lVert x\rVert^2$. Cauchy–Schwarz gives the norm inequality (the case $x=0$ is immediate). Conversely, squaring the norm inequality and expanding the Hilbert norm yields $2\lambda\operatorname{Re}\langle Ax,x\rangle\le\lVert Ax\rVert^2$ for every $\lambda>0$. Divide by $2\lambda$ and let $\lambda$ tend to infinity. Applying the norm inequality to a vector in the kernel gives injectivity, and applying it to the inverse image of any range vector gives the inverse norm bound.

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- Gunter Lumer and R. S. Phillips, *Dissipative operators in a Banach space*, Pacific J. Math. **11** (1961), 679–698, [published paper](https://doi.org/10.2140/pjm.1961.11.679), Hilbert-space condition (1.1), p. 679, and the shifted estimate in the proof of Lemma 3.1, p. 686. The reverse implication here uses the Hilbert norm expansion.
