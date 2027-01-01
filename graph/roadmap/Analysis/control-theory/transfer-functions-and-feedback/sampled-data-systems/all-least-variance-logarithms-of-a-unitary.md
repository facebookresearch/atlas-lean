# The self-adjoint logarithms of a unitary with least variance at a unit vector are a lifted logarithm on the cyclic space of the vector and any logarithm on its complement

Let $H$ be a nonzero complex Hilbert space, with inner product linear in the second slot, and let $U$ be a unitary operator on $H$. Write $\mathbb T=\mathbb R/2\pi\mathbb Z$ and let $E_U$ be the projection-valued measure of $U$ carried to angles by $\theta\mapsto e^{-i\theta}$, so that $U=\int e^{-i\theta}\,dE_U(\theta)$. For a unit vector $f$ let $\mu_f(B)=\|E_U(B)f\|^2$ for Borel $B\subseteq\mathbb T$, a Borel probability measure with $\langle f,U^nf\rangle=\int e^{-in\theta}\,d\mu_f(\theta)$ for $n\in\mathbb Z$. For $c\in\mathbb R$ write $d(\theta,c)=\min_{k\in\mathbb Z}|\theta-c+2\pi k|$, for any representative of $\theta$, and $\Phi_f(c)=\int d(\theta,c)^2\,d\mu_f(\theta)$. For a self-adjoint operator $A$ on $H$, possibly unbounded, with domain $D(A)$, put $V_A(f)=\|(A-\langle f,Af\rangle)f\|^2$ if $f\in D(A)$ and $V_A(f)=+\infty$ otherwise. A *logarithm* of $U$ is a self-adjoint $A$ with $e^{-iA}=U$, the exponential taken by spectral calculus. Let $C_f=\overline{\operatorname{span}}\{U^jf:j\in\mathbb Z\}$ be the cyclic space of $f$, with orthogonal projection $Q$, and for $c\in\mathbb R$ let $B_c$ be the lifted logarithm of [At a minimizing center $c$, the logarithm of a unitary with angles lifted into $[c-\pi,c+\pi)$ attains the least variance, with no angle mass at the cut and lifted mean $c$](lifted-logarithm-attains-the-least-variance.md). Say that $C_f$ *reduces* $A$ when $Q$ maps $D(A)$ into $D(A)$ and $AQu=QAu$ for every $u\in D(A)$.

**Theorem.** A logarithm $A$ of $U$ satisfies $V_A(f)=\min\Phi_f$ exactly when, for some $c\in\mathbb R$ minimizing $\Phi_f$,

- $C_f\subseteq D(A)$ and $Ag=B_cg$ for every $g\in C_f$, and
- $C_f$ reduces $A$, and the part of $A$ in $C_f^\perp$ is a self-adjoint logarithm of the restriction of $U$ to $C_f^\perp$.

Conversely every such combination, with any self-adjoint logarithm of $U|_{C_f^\perp}$ on the complement, is a logarithm of $U$ with least variance at $f$. An atom of $E_U$ at the cut $c+\pi$ that $f$ does not see ($E_U(\{c+\pi\})f=0$) places no constraint on the complement.

## Depends on

- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Multiplication representation of a bounded normal operator on a separable Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/bounded-normal-spectral-multiplication.md) and [Hilbert direct sum of representations](../../../operator-algebras/representations-and-states/hilbert-direct-sum/hilbert-direct-sum.md): $E_U$ exists on an arbitrary $H$, as the direct sum of the projection-valued measures on a maximal orthogonal family of cyclic subspaces $\overline{\operatorname{span}}\{U^jg:j\in\mathbb Z\}$, each separable and reducing $U$.
- [At a minimizing center $c$, the logarithm of a unitary with angles lifted into $[c-\pi,c+\pi)$ attains the least variance, with no angle mass at the cut and lifted mean $c$](lifted-logarithm-attains-the-least-variance.md), for $B_c$ and for the absence of an atom of $\mu_f$ at the cut.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): logarithms and their domains on an arbitrary Hilbert space.

## Proof depends on

- [The spectral law at a unit vector of any self-adjoint logarithm of a unitary wraps onto the angle law of the unitary](wrapping-the-spectral-law-of-a-unitary-logarithm.md), for the wrapping of the spectral law of $A$ at every unit vector.
- [Every self-adjoint logarithm of a unitary has variance at a unit vector at least the least mean squared circular distance of the angle law](lower-bound-for-the-variance-of-a-unitary-logarithm.md), for the equality case of the lower bound.
- [Recovering a mixed inner product from diagonal values](../../../hilbert-spaces/vector-identities-and-inequalities/complex-polarization-of-a-linear-operator/recovering-a-mixed-inner-product-from-diagonal-v.md), to pass from the scalar wrapping identities to $E_U(B)=E_A(q^{-1}(B))$.
- The calculus of $A$, linked under Depends on, for bounded Borel functions of $A$ preserving $D(A)$ and commuting with $A$, and for the closedness of $A$.

## Expansion

- Formalize the theorem.

## Sources

- Derived here.
