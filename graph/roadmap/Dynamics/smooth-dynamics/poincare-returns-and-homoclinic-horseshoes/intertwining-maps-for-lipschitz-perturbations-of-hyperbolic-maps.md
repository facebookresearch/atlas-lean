# Intertwining maps with bounded displacement for Lipschitz perturbations of a hyperbolic linear map

A bounded perturbation of a hyperbolic invertible linear map with a small enough Lipschitz constant is intertwined with the linear map by a unique continuous map that moves each point by a bounded amount. Item 1 below alone gives only this intertwining relation, a semiconjugacy; the map is a homeomorphism, and so a conjugacy, when the perturbed map is invertible.

Let $A$ be an invertible real $n\times n$ matrix with no eigenvalue of modulus $1$. For a complex number $\lambda$ let $G_\lambda=\ker_{\mathbb C}(A-\lambda I)^n\subseteq\mathbb C^n$ be the generalized eigenspace of $A$ for $\lambda$ (zero unless $\lambda$ is an eigenvalue), and put

$$
E^s=\mathbb R^n\cap\bigoplus_{|\lambda|<1}G_\lambda,\qquad E^u=\mathbb R^n\cap\bigoplus_{|\lambda|>1}G_\lambda .
$$

Because $A$ is real, its nonreal eigenvalues come in conjugate pairs of equal modulus, so $\mathbb R^n=E^s\oplus E^u$, and both summands are invariant under $A$. Write $A_s$ and $A_u$ for the restrictions of $A$ to them, and $x=x_s+x_u$ for the decomposition of $x\in\mathbb R^n$. Fix norms on $E^s$ and on $E^u$, give $\mathbb R^n$ the norm $|x|=\max(|x_s|,|x_u|)$, and put

$$
\alpha=\max\bigl(\|A_s\|,\ \|A_u^{-1}\|\bigr),
$$

with operator norms taken for these norms and the operator norm on a zero space taken to be $0$. Suppose $\alpha<1$. Let $g:\mathbb R^n\to\mathbb R^n$ be bounded and satisfy

$$
|g(x)-g(y)|\le\varepsilon\,|x-y|\quad\text{for all }x,y\in\mathbb R^n,\qquad 0\le\varepsilon<\frac{1-\alpha}{2},
$$

and set $f=A+g$. Then:

1. there is exactly one continuous map $\varphi:\mathbb R^n\to\mathbb R^n$ such that $h=\varphi-\mathrm{id}$ is bounded and $\varphi\circ A=f\circ\varphi$;
2. if $f$ is a bijection of $\mathbb R^n$ (for example, if $\varepsilon\,\|A^{-1}\|<1$), this $\varphi$ is a homeomorphism of $\mathbb R^n$, so it conjugates $A$ to $f$;
3. if moreover $g(0)=0$, then $\varphi(0)=0$.

Norms on $E^s$ and $E^u$ with $\|A_s\|<1$ and $\|A_u^{-1}\|<1$ always exist, so the hypothesis $\alpha<1$ is a choice of norm and not a restriction on $A$.

## Depends on

- [Hyperbolic linear map](../stable-manifold-theorem/is-hyperbolic-linear.md)
- [Homeomorphism](../../../Topology/topological-spaces/homeomorphism.md)

## Proof depends on

- [Banach's fixed-point theorem: existence](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md)
- [Banach's fixed-point theorem: uniqueness](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=273), AMS Graduate Studies in Mathematics 140, author's preliminary version, §9.3, pp. 262–264, Lemma 9.7, (9.30)–(9.32), with the splitting into the parts of $A$ inside and outside the unit circle and the choice of norm via Problem 3.48 stated before the lemma; the norm built from the two summands above is one such choice.
