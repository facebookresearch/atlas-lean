# Uniform convergence of the Sturm–Liouville expansion on the form domain

Let $L$ be a regular separated Sturm–Liouville operator on $[a,b]$, with real normalized eigenfunctions $(u_n)_{n\ge0}$ in order of increasing eigenvalue. For every $f\in\mathcal Q(L)$, its eigenfunction series converges to $f$ uniformly on the whole closed interval:

$$
\lim_{N\to\infty}\;\sup_{a\le x\le b}
\left|f(x)-\sum_{n=0}^N\langle u_n,f\rangle_r\,u_n(x)\right|=0.
$$

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md)
- [Quadratic form and form domain of a regular Sturm–Liouville operator](quadratic-form-and-form-domain.md)
- [Spectral theorem for regular Sturm–Liouville problems](eigenfunction-basis.md)
- [Rayleigh–Ritz minimum for a regular Sturm–Liouville problem](lowest-eigenvalue-minimum.md)
- [Extended supremum norm on a set](../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/sup-norm-on.md)
- [Uniform limits of continuous functions are continuous](../../../../Topology/uniform-spaces/uniform-limit-theorem.md) — uniform convergence

## Proof depends on

- [Green kernel of the regular Sturm–Liouville resolvent](green-kernel-resolvent.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

- Prove that $Q(f,g)=\langle f,Lg\rangle_r$ for every $f\in\mathcal Q(L)$ and every $g\in D(L)$ (stated without proof in Teschl, 2012, author-hosted preliminary version, §5.4, (5.73)–(5.74), p. 161).
- Prove that replacing $q$ by $q-q_0$ for a real constant $q_0$ replaces each eigenvalue $E_n$ by $E_n-q_0$ and leaves the eigenfunctions unchanged (stated without proof in Teschl, 2012, author-hosted preliminary version, §5.4, proof of Lemma 5.13, p. 162).
- Prove that if $0\le\alpha\le\pi/2$, $\pi/2\le\beta\le\pi$ and $q>0$ on $[a,b]$, then $\sum_{j=m}^nE_j|\langle u_j,f\rangle_r|^2\le Q(f)$ for every $f\in\mathcal Q(L)$ and all $m\le n$ (Teschl, 2012, author-hosted preliminary version, §5.4, proof of Lemma 5.13, pp. 162–163).
- Prove that if $0$ is not an eigenvalue of $L$, then $\langle u_j,G_0(x,\cdot)\rangle_r=u_j(x)/E_j$ for every $j$ and every $x\in[a,b]$ (Teschl, 2012, author-hosted preliminary version, §5.4, proof of Theorem 5.11, p. 161).
- Prove that for every $x\in[a,b]$ the kernel section $G_0(x,\cdot)$ lies in $\mathcal Q(L)$ and that $x\mapsto Q(G_0(x,\cdot))$ is continuous on $[a,b]$ (stated without proof in Teschl, 2012, author-hosted preliminary version, §5.4, proof of Lemma 5.13, p. 163).
- Prove that if $0\le\alpha\le\pi/2$ and $\pi/2\le\beta\le\pi$, then the eigenfunction series of every $f\in\mathcal Q(L)$ converges to $f$ uniformly on $[a,b]$ (Teschl, 2012, author-hosted preliminary version, §5.4, proof of Lemma 5.13, p. 163).
- Prove that for every piecewise $C^1$ function $f$ on $[a,b]$, every $x\in[a,b]$ and every $\varepsilon>0$, $|f(x)|^2\le\varepsilon\int_a^b|f'|^2\,dt+\bigl(\varepsilon^{-1}+(b-a)^{-1}\bigr)\int_a^b|f|^2\,dt$ (not covered in Teschl, 2012, author-hosted preliminary version, §5.4, Problem 5.23, p. 166).
- Prove that the eigenfunction series of every $f\in\mathcal Q(L)$ converges to $f$ uniformly on $[a,b]$ when $\alpha\in(\pi/2,\pi)$ or $\beta\in(0,\pi/2)$ (not covered in Teschl, 2012, author-hosted preliminary version, §5.4, proof of Lemma 5.13, p. 163).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140, author-hosted version, §5.4, (5.70), p. 160, (5.74), p. 161, and Lemma 5.13, pp. 162–163.
- Read in the author-hosted preliminary version of Teschl's book (PDF created 2012, revised 2013; SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e); step locators follow its printed page numbers.
