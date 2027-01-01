# Lower semicontinuity of the Dirichlet energy along linear combinations

Let $\Omega\subset\mathbb R^d$ be open, $k\ge1$, and for $i=1,\ldots,k$ let $u_{j,i}\rightharpoonup v_i$ weakly in $H^1(\Omega)$ as $j\to\infty$. For $w\in H^1(\Omega)$ put $E(w)=\int_\Omega|\nabla w|^2\,dx$. Then for every $c\in\mathbb R^k$

$$
E\Bigl(\sum_{i=1}^kc_iv_i\Bigr)\le\liminf_{j\to\infty}E\Bigl(\sum_{i=1}^kc_iu_{j,i}\Bigr).
$$

If moreover $\Omega$, $D$ and $V_D$ are as for the [energy form for mixed Dirichlet and Robin data](energy-form-for-mixed-dirichlet-and-robin-data.md), all $u_{j,i}$ lie in $V_D$ and $\alpha_j\ge0$, then the right side is at most $\liminf_jQ_{\alpha_j,D}\bigl(\sum_ic_iu_{j,i}\bigr)$.

## Depends on

- [Energy form for mixed Dirichlet and Robin data](energy-form-for-mixed-dirichlet-and-robin-data.md)
- [Sobolev space $H^1(U)$](../../weak-solutions-of-elliptic-equations/mem-h1-on.md), on an arbitrary open set, for $H^1(\Omega)$, its weak gradient and its norm
- [Dirichlet form of a gradient operator](../../weak-solutions-of-elliptic-equations/gradient-form.md)

## Proof depends on

- [Bounded operators preserve weak convergence](../../../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/tendsto-apply-of-forall-tendsto.md)
- [Weak lower semicontinuity of the norm](../../../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-forall-tendsto.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
