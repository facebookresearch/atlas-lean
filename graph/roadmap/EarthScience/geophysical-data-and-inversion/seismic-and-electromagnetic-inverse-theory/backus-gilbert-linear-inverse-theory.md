# Backus–Gilbert linear inverse theory and the resolution–variance trade-off

Finitely many linear data never determine an Earth model, but they determine local averages whose averaging kernels and error variances follow an explicit, optimal trade-off curve.

Let $m\in L^2(a,b)$ be an unknown real model, for example a material property as a function of radius. Let $G_1,\dots,G_N\in L^2(a,b)$ be linearly independent data kernels, and let the data be

$$d_i=\int_a^b G_i(r)\,m(r)\,dr+e_i,\qquad i=1,\dots,N,$$

where the errors $e_i$ have zero mean and a symmetric positive-definite covariance matrix $E$.

1. (Non-uniqueness) For error-free data the set of models fitting the data is the affine subspace $m_0+\{G_1,\dots,G_N\}^{\perp}$, which is infinite-dimensional. Its unique element of least $L^2$ norm is $m_0=\sum_j\alpha_jG_j$, where $\Gamma\alpha=d$ and $\Gamma_{ij}=\int_a^bG_iG_j\,dr$ is the nonsingular Gram matrix. A linear functional $\int_a^b f\,m\,dr$ with $f\in L^2(a,b)$ takes the same value for every fitting model if and only if $f\in\mathrm{span}\{G_1,\dots,G_N\}$.

2. (Averaging kernels) Fix $r_0\in[a,b]$ and assume $u_i=\int_a^bG_i\,dr$ are not all zero. For $c\in\mathbb{R}^N$ with $u^{\mathsf T}c=1$, the estimate $\langle m\rangle(r_0)=\sum_ic_id_i$ equals $\int_a^bA(r_0,r)m(r)\,dr+\sum_ic_ie_i$ with unimodular averaging kernel $A(r_0,r)=\sum_ic_iG_i(r)$. Its spread and variance are

    $$s(c)=12\int_a^b(r-r_0)^2A(r_0,r)^2\,dr=c^{\mathsf T}S\,c,\qquad \sigma^2(c)=c^{\mathsf T}E\,c,$$

    with $S_{ij}=12\int_a^b(r-r_0)^2G_iG_j\,dr$. The matrix $S$ is positive definite, and a boxcar kernel of width $L$ centered at $r_0$ and contained in $[a,b]$ has spread $L$.

3. (Trade-off) Let $w>0$ be a fixed scale factor. For each $\theta\in[0,\pi/2]$ the matrix $Q_\theta=\cos\theta\,S+w\sin\theta\,E$ is positive definite, and the problem of minimizing $c^{\mathsf T}Q_\theta c$ subject to $u^{\mathsf T}c=1$ has the unique solution

    $$c(\theta)=\frac{Q_\theta^{-1}u}{u^{\mathsf T}Q_\theta^{-1}u},\qquad \min=\frac{1}{u^{\mathsf T}Q_\theta^{-1}u}.$$

    Along this family, $\theta\mapsto s(c(\theta))$ is nondecreasing and $\theta\mapsto\sigma^2(c(\theta))$ is nonincreasing. The curve $\{(s(c(\theta)),\sigma^2(c(\theta))):\theta\in[0,\pi/2]\}$ is the entire Pareto frontier of the attainable set $\{(s(c),\sigma^2(c)):u^{\mathsf T}c=1\}$. It is convex, and no admissible $c$ has both a smaller spread and a smaller variance than a point on it.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. Backus and F. Gilbert, The resolving power of gross Earth data, *Geophysical Journal of the Royal Astronomical Society* 16 (1968), pp. 169–205, [DOI:10.1111/j.1365-246x.1968.tb00216.x](https://doi.org/10.1111/j.1365-246x.1968.tb00216.x), credited for items 1 and 2, as presented in R. L. Parker, *Geophysical Inverse Theory*, Princeton University Press (1994), [DOI:10.1515/9780691206837](https://doi.org/10.1515/9780691206837), §§2.04–2.05, pp. 65–79, and §4.02, pp. 201–213 (not read; unverified).
- G. Backus and F. Gilbert, Uniqueness in the inversion of inaccurate gross Earth data, *Philosophical Transactions of the Royal Society of London A* 266 (1970), pp. 123–192, [DOI:10.1098/rsta.1970.0005](https://doi.org/10.1098/rsta.1970.0005), credited for the error variance in item 2 and the spread–variance trade-off curve in item 3, as presented in R. L. Parker, *Geophysical Inverse Theory*, Princeton University Press (1994), [DOI:10.1515/9780691206837](https://doi.org/10.1515/9780691206837), §§3.02–3.03, pp. 131–152, and §4.02, pp. 201–213 (not read; unverified).
