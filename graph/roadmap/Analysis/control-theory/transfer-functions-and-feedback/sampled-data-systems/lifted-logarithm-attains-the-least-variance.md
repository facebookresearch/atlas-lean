# At a minimizing center $c$, the logarithm of a unitary with angles lifted into $[c-\pi,c+\pi)$ attains the least variance, with no angle mass at the cut and lifted mean $c$

Let $H$ be a nonzero complex Hilbert space, with inner product linear in the second slot, and let $U$ be a unitary operator on $H$. Write $\mathbb T=\mathbb R/2\pi\mathbb Z$ and let $E_U$ be the projection-valued measure of $U$ carried to angles by $\theta\mapsto e^{-i\theta}$, so that $U=\int e^{-i\theta}\,dE_U(\theta)$. For a unit vector $f$ let $\mu_f(B)=\|E_U(B)f\|^2$ for Borel $B\subseteq\mathbb T$, a Borel probability measure with $\langle f,U^nf\rangle=\int e^{-in\theta}\,d\mu_f(\theta)$ for $n\in\mathbb Z$. For $c\in\mathbb R$ write $d(\theta,c)=\min_{k\in\mathbb Z}|\theta-c+2\pi k|$, for any representative of $\theta$, and $\Phi_f(c)=\int d(\theta,c)^2\,d\mu_f(\theta)$. For a self-adjoint operator $A$ on $H$, possibly unbounded, with domain $D(A)$, put $V_A(f)=\|(A-\langle f,Af\rangle)f\|^2$ if $f\in D(A)$ and $V_A(f)=+\infty$ otherwise. A *logarithm* of $U$ is a self-adjoint $A$ with $e^{-iA}=U$, the exponential taken by spectral calculus.

For $c\in\mathbb R$ let $L_c(\theta)$ be the representative of $\theta\in\mathbb T$ in $[c-\pi,c+\pi)$, a bounded Borel function, and put $B_c=\int L_c\,dE_U$.

**Lemma.**

1. For every $c\in\mathbb R$, $B_c$ is a bounded self-adjoint operator with $\sigma(B_c)\subseteq[c-\pi,c+\pi]$ and $e^{-iB_c}=U$.
2. If $c$ minimizes $\Phi_f$, then $\mu_f$ has no atom at the cut $c+\pi\bmod2\pi$, the lifted mean is $\int L_c\,d\mu_f=\langle f,B_cf\rangle=c$, and $V_{B_c}(f)=\Phi_f(c)=\min\Phi_f$.

## Depends on

- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Multiplication representation of a bounded normal operator on a separable Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/bounded-normal-spectral-multiplication.md) and [Hilbert direct sum of representations](../../../operator-algebras/representations-and-states/hilbert-direct-sum/hilbert-direct-sum.md): $E_U$ exists on an arbitrary $H$, as the direct sum of the projection-valued measures on a maximal orthogonal family of cyclic subspaces $\overline{\operatorname{span}}\{U^jg:j\in\mathbb Z\}$, each separable and reducing $U$.
- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md), for $B_c$.

## Proof depends on

- [Every self-adjoint logarithm of a unitary has variance at a unit vector at least the least mean squared circular distance of the angle law](lower-bound-for-the-variance-of-a-unitary-logarithm.md), for the lower bound $V_{B_c}(f)\ge\min\Phi_f$.
- The spectral integral of $E_U$, linked under Depends on, for the image projection-valued measure of $B_c$, its exponential, and the bounded inverse of $z-B_c$ for $z\notin[c-\pi,c+\pi]$.
- The bound $2\varepsilon^2$ on symmetric second differences of $c\mapsto d(\theta,c)^2$, and their value $-4\pi\varepsilon+2\varepsilon^2$ at the cut, for $0<\varepsilon<\pi$.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
