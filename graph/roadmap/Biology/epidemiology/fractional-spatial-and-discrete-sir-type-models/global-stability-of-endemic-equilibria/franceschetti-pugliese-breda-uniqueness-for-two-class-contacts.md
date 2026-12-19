# Franceschetti–Pugliese–Breda uniqueness of the endemic equilibrium for two-age-class contact matrices

In the age-structured SIR model whose contact rates are constant on two age classes (a $2\times 2$ WAIFW matrix), there is exactly one endemic equilibrium whenever the spectral radius of the linearized fixed-point map exceeds one, and every nonzero fixed point of that map lies in the interior of the positive quadrant.

Let a stationary population on ages $(0,\omega)$ have age density $n(a)=K\pi(a)>0$, where $\pi$ is the survival function, let infectives recover at rate $\gamma>0$ with lifelong immunity, and let the fractions $x=S/n$, $y=I/n$ satisfy the age-structured SIR equations with $x(0,t)=1$, $y(0,t)=0$ and force of infection $\lambda(a,t)=\int_0^\omega\beta(a,s)n(s)y(s,t)\,ds$. Let $0<\alpha<\omega$, $I_1=(0,\alpha)$, $I_2=(\alpha,\omega)$ and $\beta(a,a')=\sum_{i,j=1}^{2}\beta_{ij}\mathbf{1}_{I_i}(a)\mathbf{1}_{I_j}(a')$ with $\beta_{ij}\ge 0$, $\beta_{12}>0$ and $\beta_{21}+\beta_{22}>0$. Endemic equilibria correspond to fixed points $x=(x_1,x_2)\ne 0$ in $\mathbb{R}^2_+$, the constant forces of infection on $I_1,I_2$, of the map with $\phi_s(t)=\int_0^se^{\tau(\gamma-t)}\,d\tau$:

**Theorem (Franceschetti, Pugliese and Breda, 2012, Theorems 2(a) and 3).** Under the hypotheses above, with

$$
\tilde\Phi_i(x)=\beta_{i1}\int_0^{\alpha}n(\xi)e^{-\gamma\xi}x_1\phi_\xi(x_1)\,d\xi+\beta_{i2}\int_\alpha^{\omega}n(\xi)e^{-\gamma\xi}\Bigl(x_1\phi_\alpha(x_1)+x_2e^{\alpha(x_2-x_1)}\bigl(\phi_\xi(x_2)-\phi_\alpha(x_2)\bigr)\Bigr)d\xi,\quad i=1,2,
$$

and $T=\tilde\Phi'(0)$, if $r(T)>1$ then $\tilde\Phi$ has exactly one fixed point in $\operatorname{Int}\mathbb{R}^2_+$, every nonzero fixed point in $\mathbb{R}^2_+$ lies in the interior, and $\det\bigl(I-\tilde\Phi'(x^*)\bigr)>0$ at that fixed point $x^*$; so the model has exactly one endemic equilibrium. The proof combines a bounded open set $G$ containing all nonzero fixed points with fixed-point index $i(\tilde\Phi,G)=1$, the inequality $\det(I-\tilde\Phi'(x))>0$ at every interior fixed point, which gives each fixed point local index $1$, and the index sum formula. For a three-class contact matrix the source constructs parameters at which the fold condition $\det(I-\tilde\Phi'(x^*))=0$ holds at a fixed point and, checking transversality numerically, exhibits multiple endemic equilibria; that example is not part of this theorem.

## Depends on

None.

## Proof depends on

- [Perron root of an irreducible Metzler matrix](../../../../LinearAlgebra/special-matrices/m-matrices-and-hurwitz-stability/exists-perron.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Reduction of endemic equilibria with two-class contact rates to fixed points of the planar map $\tilde\Phi$ and absence of nonzero boundary fixed points under $\beta_{12}>0$, $\beta_{21}+\beta_{22}>0$.
2. Fixed-point index $i(\tilde\Phi,G)=1$ on a bounded set containing all nonzero fixed points when $r(T)>1$, and existence of a positive fixed point.
3. The inequality $\det(I-\tilde\Phi'(x))>0$ at interior fixed points, isolation of fixed points and the index-sum count giving uniqueness.

## Sources

- [A. Franceschetti, A. Pugliese and D. Breda, *Multiple endemic states in age-structured $SIR$ epidemic models*, Mathematical Biosciences and Engineering 9 (2012), 577-599](https://doi.org/10.3934/mbe.2012.9.577)
