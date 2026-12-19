# Inaba's threshold and stability theorem for the age-structured SIR epidemic

For the age-structured SIR epidemic in a stable population, the basic reproduction number is the spectral radius of a positive next-generation operator in age; the disease-free state is globally stable when $R_0<1$, an endemic steady state exists when $R_0>1$, and it is unique and stable under proportionate mixing.

Let a stable population on ages $[0,a_\dagger)$ have survival $\ell(a)>0$, let the force of infection be $\lambda(t,a)=\int_0^{a_\dagger}\beta(a,\sigma)i(t,\sigma)\,d\sigma$ with nonnegative bounded kernel $\beta$, and let recovery be at rate $\gamma>0$. Let $\mathcal K$ be the next-generation operator on $L^1(0,a_\dagger)$ at the disease-free state, positive, compact and nonsupporting (irreducible), and $R_0=r(\mathcal K)$.

**Theorem (Inaba, 1990).** Under the hypotheses above, if $R_0<1$ the disease-free steady state is globally asymptotically stable, and if

$$
R_0=r(\mathcal K)>1 ,
$$

then at least one endemic steady state exists; if moreover $\beta(a,\sigma)=\beta_1(a)\beta_2(\sigma)$ (proportionate mixing), the endemic steady state is unique and is locally asymptotically stable for $R_0$ close to $1$, the endemic branch bifurcating forward from the disease-free state at $R_0=1$.

## Depends on

None.

## Proof depends on

- [Krein–Rutman theorem for $C(K)$](../../../../Analysis/operator-theory/spectral-theory/krein-rutman.md)
- [Spectral bound and reproduction number for infinite-dimensional population structure](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/spectral-bound-and-reproduction-number-for-infinite-dimensional-structure.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Normalized age-structured SIR model and its semigroup formulation.
2. Next-generation operator, Krein-Rutman theory and the definition of $R_0$.
3. Global stability below threshold, existence of endemic states above threshold and uniqueness under separable kernels.

## Sources

- [H. Inaba, *Threshold and stability results for an age-structured epidemic model*, Journal of Mathematical Biology 28 (1990), 411-434](https://doi.org/10.1007/BF00178326)
