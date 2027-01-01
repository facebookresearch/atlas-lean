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
- [The quadratic form of a regular Sturm–Liouville operator on its domain](form-identity-on-the-operator-domain.md)
- [Endpoint values on the form domain of a regular Sturm–Liouville operator](endpoint-estimate-on-the-form-domain.md)
- [Lower bound for the regular Sturm–Liouville form](lower-bound-for-the-regular-sturm-liouville-form.md): the eigenvalues are bounded below.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140, author-hosted version, §5.4, Theorem 5.11, p. 160, and Lemma 5.12, (5.75)–(5.76) and its eigenbasis calculation, p. 162.
