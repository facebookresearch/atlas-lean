# Geometric decay of logistic iterates below parameter one

Let $0<r<1$ and $x\in[0,1]$. Write $f_r(u)=ru(1-u)$ and let $x_n=f_r^n(x)$ be the value after $n$ applications of $f_r$, starting at $x_0=x$. The whole forward orbit converges to zero, with the bound

$$
0\le x_n\le r^n x \qquad (n\ge 0).
$$

## Depends on

- [Logistic Map](logistic-map.md)
- [Forward orbit](../../topological-symbolic-dynamics/preperiodic-points-and-grand-orbits/forward-orbit.md)

## Proof depends on

- [Fixed points and multipliers of the logistic map](fixed-points.md) (preservation of the unit interval)

## Expansion

- Prove that for $0<r<1$ the map $f_r$ sends $[0,1]$ into $[0,1]$ (used without proof in Teschl, 2012, author-hosted preliminary version, §10.2, p. 283).
- Prove that for $0<r<1$, $0\le f_r(u)\le ru$ for every $u\in[0,1]$ (stated without proof in Teschl, 2012, author-hosted preliminary version, §10.2, p. 283).
- Prove that for $0<r<1$ and $x\ge0$, a sequence $(a_n)$ with $0\le a_n\le r^nx$ for every $n$ tends to $0$ (used without proof in Teschl, 2012, author-hosted preliminary version, §10.2, p. 283).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=294), AMS Graduate Studies in Mathematics 140, author's preliminary version, §10.2, p. 283, discussion of $0<\mu<1$ before Theorem 10.1; the iteration is (10.7)–(10.8), §10.1, p. 280.
- Read in the author-hosted preliminary version of Teschl's book (PDF created 2012, revised 2013; SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e); step locators follow its printed page numbers.
