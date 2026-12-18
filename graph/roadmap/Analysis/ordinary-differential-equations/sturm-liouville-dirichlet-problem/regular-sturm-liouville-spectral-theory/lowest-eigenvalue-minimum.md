# Rayleigh–Ritz minimum for a regular Sturm–Liouville problem

For a regular Sturm–Liouville operator $L$ with separated boundary conditions, the eigenvalues are bounded below. In increasing order they form a sequence $E_0<E_1<\cdots$ tending to $+\infty$. With $Q$ the associated quadratic form and $\|\cdot\|_r$ the weighted norm, the first eigenvalue is

$$
 E_0=\min_{\substack{f\in D(L)\\ \|f\|_r=1}} Q(f)
    =\min_{\substack{f\in D(L)\\ \|f\|_r=1}}\langle f,Lf\rangle_r .
$$

The minimizers are exactly the normalized eigenfunctions for $E_0$.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md)
- [Quadratic form and form domain of a regular Sturm–Liouville operator](quadratic-form-and-form-domain.md)

## Proof depends on

- [Spectral theorem for regular Sturm–Liouville problems](eigenfunction-basis.md)

## Expansion

Attach the form identity $Q(f,g)=\langle f,Lg\rangle_r$ for $g\in D(L)$ and the endpoint estimate for boundary terms of either sign (Teschl, §5.4, (5.73), p. 161, and Problem 5.23, p. 166).

- Prove that $Q(f,g)=\langle f,Lg\rangle_r$ for $g\in D(L)$ and $f$ in the form domain $\mathcal Q(L)$ (stated without proof in Teschl, 2012, §5.4, (5.73)–(5.74), p. 161).
- Prove that if $0\le\alpha\le\pi/2$ and $\pi/2\le\beta<\pi$, then $Q(f)\ge\min_{x\in[a,b]}\bigl(q(x)/r(x)\bigr)\,\|f\|_r^2$ for every $f$ in the form domain (stated without proof in Teschl, 2012, §5.4, proof of Lemma 5.12, p. 162).
- Prove that, under the same boundary conditions, every eigenvalue is at least $\min_{[a,b]}(q/r)$ (stated without proof in Teschl, 2012, §5.4, proof of Lemma 5.12, p. 162).
- Prove that for $f\in D(L)$, $\langle f,Lf\rangle_r=\sum_{j\ge0}|\langle u_j,f\rangle_r|^2E_j$, where $(u_j)$ are the normalized eigenfunctions for the eigenvalues $E_j$ (Teschl, 2012, §5.4, proof of Lemma 5.12, p. 162).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140, author-hosted version, §5.4, Theorem 5.11, p. 160, and Lemma 5.12, (5.75)–(5.76) and its eigenbasis calculation, p. 162.
