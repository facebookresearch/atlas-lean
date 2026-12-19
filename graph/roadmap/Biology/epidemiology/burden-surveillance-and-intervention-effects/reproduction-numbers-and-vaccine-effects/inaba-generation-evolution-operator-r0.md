# Inaba's generation evolution operator and R0 in heterogeneous environments

For linear renewal epidemic models in a periodic environment, the generation-to-generation map is a single positive operator $K$ on periodic incidence profiles, so the per-generation growth factor $\lim\|K^n\|^{1/n}$ exists and equals the periodic $R_0=r(K)$; $R_0>1$ gives a positive Malthusian exponent and $R_0<1$ excludes nonnegative ones.

Let incidence satisfy $b(t)=\int_0^\infty\Psi(t,\tau)\,b(t-\tau)\,d\tau$ with a nonnegative kernel $\Psi$ that is $T$-periodic in $t$, continuous, and satisfies $\int_0^\infty\sup_t\Psi(t,\tau)\,d\tau<\infty$. On the Banach lattice $C_T$ of continuous $T$-periodic functions define the generation operator $(Kv)(t)=\int_0^\infty\Psi(t,\tau)v(t-\tau)\,d\tau$, assumed compact and irreducible, so that generation $n+1$ of incidence is $K$ applied to generation $n$.

**Theorem (Inaba, 2012).** Under the hypotheses above, the generational growth factor exists and

$$
R_0=\lim_{n\to\infty}\|K^n\|^{1/n}=r(K)>0,
$$

there is a positive periodic eigenfunction $v$ with $Kv=R_0v$, and for every nonnegative nonzero initial generation $v_0\in C_T$ one has $\|K^nv_0\|^{1/n}\to R_0$. Moreover, if the tilted operators $(K_\lambda v)(t)=\int_0^\infty e^{-\lambda\tau}\Psi(t,\tau)v(t-\tau)d\tau$, $\lambda\ge 0$, are compact, then $\lambda\mapsto r(K_\lambda)$ is continuous and nonincreasing on $[0,\infty)$ with limit $0$ as $\lambda\to\infty$; hence if $R_0>1$ there is $\lambda_0>0$ with $r(K_{\lambda_0})=1$ (a positive Malthusian exponent), while if $R_0<1$ then $r(K_\lambda)\le R_0<1$ for every $\lambda\ge 0$, so no nonnegative Malthusian exponent exists. Negative tilts are not considered, since $K_\lambda$ need not be defined for $\lambda<0$.

## Depends on

None.

## Proof depends on

- [Krein–Rutman theorem for $C(K)$](../../../../Analysis/operator-theory/spectral-theory/krein-rutman.md)
- [Spectral radius formula in a complex Banach algebra](../../../../Analysis/operator-algebras/spectral-radius-formula.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Generation operator on periodic incidence profiles and its positivity, compactness and irreducibility.
2. Gelfand's formula, Krein-Rutman eigenfunction and convergence of the generational growth factor from any positive initial generation.
3. Monotonicity of $\lambda\mapsto r(K_\lambda)$ and the sign relation between $R_0-1$ and the Malthusian exponent.

## Sources

- [H. Inaba, *On a new perspective of the basic reproduction number in heterogeneous environments*, Journal of Mathematical Biology 65 (2012), 309-348](https://doi.org/10.1007/s00285-011-0463-z)
