# Exact Newton remainder of $1/(t-z)$ at m complex nodes

Let $m\ge0$, let $z_1,\dots,z_m\in\mathbb C$, with repetitions allowed, and write $\omega_j(w)=\prod_{i=1}^j(w-z_i)$, with $\omega_0=1$.

**Lemma.** For all $t,z\in\mathbb C$ with $t\neq z$ and $t\notin\{z_1,\dots,z_m\}$,

$$
\frac1{t-z}=\sum_{j=1}^m\frac{\omega_{j-1}(z)}{\omega_j(t)}+\frac{\omega_m(z)}{(t-z)\,\omega_m(t)}.
$$

For $m=0$ the sum is empty and the identity is trivial. The point $z$ may coincide with nodes; then the remainder term vanishes to the order of that node in $z$.

## Depends on

- Only the arithmetic of the complex numbers is used.

## Proof depends on

- Induction on $m$ with the identity $\dfrac1{t-z}-\dfrac1{t-z_{m+1}}=\dfrac{z-z_{m+1}}{(t-z)(t-z_{m+1})}$; no further result is used.

## Expansion

- Formalize the identity.

## Sources

- Derived here.
