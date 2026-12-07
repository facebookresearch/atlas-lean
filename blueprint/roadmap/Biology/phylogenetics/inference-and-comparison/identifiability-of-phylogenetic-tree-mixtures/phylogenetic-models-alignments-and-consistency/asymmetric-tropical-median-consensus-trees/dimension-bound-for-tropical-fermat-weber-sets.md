# Dimension bound for tropical Fermat–Weber sets

For finitely many sites in the tropical projective torus, the minimizers of the summed asymmetric tropical distance need not be unique. This page bounds the dimension of the set of minimizers in terms of the number of sites and the number of coordinates.

**Setting.** On the tropical projective torus $\mathbb R^n/\mathbb R\mathbf 1$, where $\mathbf 1$ is the all-ones vector and $[n]=\{1,\dots,n\}$, the *asymmetric tropical distance* is

$$d_\triangle(a,b)=\sum_{i\in[n]}(b_i-a_i)-n\min_{i\in[n]}(b_i-a_i)=\sum_{i}(b_i-a_i)+n\max_i(a_i-b_i),$$

which is well defined modulo $\mathbb R\mathbf 1$, non-negative, and in general not symmetric. For $m$ sites $V=\{v_1,\dots,v_m\}$, the *Fermat–Weber set* $\mathrm{FW}(V)$ is the set of minimizers of $x\mapsto\sum_{i}d_\triangle(v_i,x)$, and its points are the *Fermat–Weber points*. Identify the torus with the hyperplane $\mathcal H=\{x\in\mathbb R^n:x_1+\dots+x_n=0\}$, which contains exactly one representative of each point, as the source does. Here $\dim\mathrm{FW}(V)$ is the dimension of $\mathrm{FW}(V)$ as a polyhedron in $\mathcal H$, that is, the dimension of its affine hull, and $\gcd(m,n)$ is the greatest common divisor of $m$ and $n$.

**Theorem.** $\dim\mathrm{FW}(V)\le\gcd(m,n)-1$; in particular the Fermat–Weber point is unique when $m$ and $n$ are coprime.

## Sources

- Andrei Comăneci and Michael Joswig, "Tropical medians by transportation", *Mathematical Programming* 205 (2024), 813–839, <https://doi.org/10.1007/s10107-023-01996-8>. Preprint version: arXiv:2205.00036v2 (2023), Theorem 7, Section 3, <https://doi.org/10.48550/arXiv.2205.00036>.
