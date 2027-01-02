# Shapiro–Shapley convex-optimization uniqueness theorem for chemical equilibrium

In a single ideal mixture with fixed elemental amounts, the Gibbs energy has exactly one minimizer; it is positive in every species that can occur at all, and it is the unique feasible composition obeying the law of mass action for every reaction.

Let $m,\ell\ge1$. Species $i\in\{1,\dots,m\}$ contain $A_{ki}\ge0$ atoms of element $k\in\{1,\dots,\ell\}$, and every column of the formula matrix $A=(A_{ki})$ is nonzero. Fix $b\in\mathbb{R}^\ell$ and the feasible set

$$P=\{n\in\mathbb{R}^m_{\ge0}:An=b\},$$

and assume $P\ne\emptyset$ and $b\ne0$. Given dimensionless standard potentials $g_1,\dots,g_m\in\mathbb{R}$ (standard chemical potentials divided by $RT$, at fixed $T$ and pressure), let

$$G(n)=\sum_{i=1}^mn_i\Bigl(g_i+\ln\frac{n_i}{N(n)}\Bigr),\qquad N(n)=\sum_{i=1}^mn_i,$$

with $0\ln0=0$. Let $I_+=\{i:n_i>0\text{ for some }n\in P\}$.

*Theorem.* (1) $P$ is a compact polytope not containing $0$, and $G$ is continuous on $P$ and strictly convex on $P$. (2) $G$ has exactly one minimizer $n^*$ on $P$, and $n^*_i>0$ iff $i\in I_+$. (3) There is $\lambda\in\mathbb{R}^\ell$ (element potentials) with $g_i+\ln(n^*_i/N(n^*))=\sum_k\lambda_kA_{ki}$ for every $i\in I_+$; equivalently, for every reaction vector $\nu\in\ker A$ with $\nu_i=0$ for $i\notin I_+$,

$$\prod_{i\in I_+}\Bigl(\frac{n^*_i}{N(n^*)}\Bigr)^{\nu_i}=\exp\Bigl(-\sum_{i\in I_+}\nu_ig_i\Bigr).$$

(4) Conversely, $n^*$ is the only $n\in P$ with $n_i>0$ for all $i\in I_+$ that satisfies these mass-action laws for all such $\nu$.

*Role of $b\ne0$.* $G$ is convex on $\mathbb{R}^m_{\ge0}$ and positively homogeneous of degree one, so it is affine along rays and never strictly convex on a set containing two distinct proportional points. Along a segment $n+s\delta$ the second derivative is $\sum_i\delta_i^2/n_i-(\sum_i\delta_i)^2/N\ge0$ (over $\{n_i>0\}$), with equality iff $\delta$ is proportional to $n$. Hence $G$ is strictly convex on a convex set iff it contains no two distinct proportional points. If $n,tn\in P$ with $t\ne1$, then $b=An=tAn$ forces $b=0$; so $b\ne0$ gives strict convexity. If $b=0$, the nonzero columns force $P=\{0\}$. With several ideal phases, $G$ is a sum of phase-wise homogeneous functions and uniqueness of the phase amounts can fail (a pure species present in two phases with equal standard potentials).

## Context

Undergraduate physical chemistry and convex optimization. This is the rigorous basis for computing chemical equilibria by Gibbs-energy minimization under element balances, and for identifying the minimizer with the solution of the mass-action equations. For an ideal-gas mixture at temperature $T$ and pressure $p$, take $g_i=\mu_i^\circ(T)/(RT)+\ln(p/p^\circ)$ with standard chemical potentials $\mu_i^\circ(T)$ and standard pressure $p^\circ$; then $RT\,G(n)$ is the [Gibbs energy](gibbs-energy-of-an-ideal-gas-mixture.md) $\sum_in_i\bigl(\mu_i^\circ(T)+RT\ln\frac{n_ip}{N(n)p^\circ}\bigr)$ of the mixture, the textbook setting of Moran and Shapiro. If $P$ contains a point with all $n_i>0$, then $I_+$ contains every species and the minimizer is strictly positive; this is the case of [Existence and uniqueness of chemical equilibrium for an ideal-gas mixture](existence-and-uniqueness-of-chemical-equilibrium-for-ideal-gases.md). Coupling the equilibrium composition to an adiabatic energy balance is a separate node.

## Depends on

- [Chemical potential in terms of relative activity](../reaction-gibbs-energy-and-equilibrium-constants/chemical-potential-in-terms-of-relative-activity.md)
- [Reaction quotient and thermodynamic equilibrium constant](../reaction-gibbs-energy-and-equilibrium-constants/reaction-quotient-and-equilibrium-constant.md)

## Proof depends on

- [Reaction quotient and thermodynamic equilibrium constant](../reaction-gibbs-energy-and-equilibrium-constants/reaction-quotient-and-equilibrium-constant.md)
- [Ideal entropy of mixing](../entropy-heat-engines-and-the-third-law/entropy-of-mixing.md)

## Expansion

Compactness: $c=A^{\mathsf T}\mathbf{1}$ has positive entries, so $c^{\mathsf T}n=\mathbf{1}^{\mathsf T}b$ bounds $N$ on $P$. Strict convexity: the Hessian computation above, together with $0\notin P$ and the absence of proportional pairs. Existence and uniqueness of $n^*$ follow from continuity and strict convexity. Positivity: by convexity of $P$ there is $\bar n\in P$ with $\bar n_i>0$ for all $i\in I_+$; if $n^*_i=0$ for some $i\in I_+$, the one-sided derivative of $s\mapsto G(n^*+s(\bar n-n^*))$ at $0$ is $-\infty$, contradicting minimality. On the face $\{n_i=0,\ i\notin I_+\}$ containing $P$, $G$ is differentiable at $n^*$, and the Lagrange condition puts $\nabla G(n^*)$ in the row space of $A$ restricted to $I_+$, which is (3). For (4), the mass-action laws say the same gradient condition, which is sufficient for a minimum of a convex function on an affine slice. For a strictly positive feasible composition, linearly independent rows of $A$ and fewer elements than species, the positivity and uniqueness in (2) and the element potentials in (3) are on the pages [Minimizers of the Gibbs energy of an ideal-gas mixture are strictly positive](gibbs-energy-minimizers-are-strictly-positive.md), [Uniqueness of the Gibbs-energy minimizer of an ideal-gas mixture](uniqueness-of-the-gibbs-energy-minimizer.md) and [Element-potential form of the Gibbs-energy minimum of an ideal-gas mixture](element-potential-form-of-the-gibbs-energy-minimum.md). A good expansion adds planned pages for the Hessian identity of $n\mapsto\sum_in_i\ln(n_i/N(n))$ with its Cauchy–Schwarz equality case, for the Lagrange multiplier rule for a convex function on a face of a polytope, and for the law of mass action in element-potential form, and then states (1)–(4) as separate statements.

## Sources

- N. Z. Shapiro and L. S. Shapley, *Mass action laws and the Gibbs free energy function*, Journal of the Society for Industrial and Applied Mathematics 13 (1965), no. 2, 353–375, doi:10.1137/0113020.
- M. J. Moran and H. N. Shapiro, *Fundamentals of Engineering Thermodynamics*, 6th edition, Wiley, 2008, for chemical equilibrium and the equilibrium constant.
