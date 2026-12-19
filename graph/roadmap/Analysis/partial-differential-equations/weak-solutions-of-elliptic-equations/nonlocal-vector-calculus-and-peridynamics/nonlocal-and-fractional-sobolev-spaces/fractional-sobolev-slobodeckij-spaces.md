# Fractional Sobolev–Slobodeckij spaces

For $s \in (0, 1)$ and $p \in [1, \infty)$, the fractional Sobolev–Slobodeckij space $W^{s,p}(\Omega)$ consists of $L^p(\Omega)$ functions with finite Gagliardo double-integral seminorm; when $p = 2$, $H^s(\Omega) = W^{s,2}(\Omega)$ is a Hilbert space.

Let $d \ge 1$, let $\Omega \subseteq \mathbb{R}^d$ be an open set, let $s \in (0, 1)$, and let $p \in [1, \infty)$.

**(1) Gagliardo seminorm.** For measurable $u : \Omega \to \mathbb{R}$, the Gagliardo seminorm of order $s$ and exponent $p$ is

$$
[u]_{W^{s,p}(\Omega)} = \left( \int_\Omega \int_\Omega \frac{|u(x) - u(y)|^p}{|x - y|^{d + sp}} \,dx\,dy \right)^{1/p}.
$$

**(2) Sobolev–Slobodeckij space.** The fractional Sobolev space $W^{s,p}(\Omega)$ consists of all $u \in L^p(\Omega)$ with $[u]_{W^{s,p}(\Omega)} < \infty$, equipped with the Banach norm

$$
\|u\|_{W^{s,p}(\Omega)} = \Bigl(\|u\|_{L^p(\Omega)}^p + [u]_{W^{s,p}(\Omega)}^p\Bigr)^{1/p}.
$$

For $p = 2$, write $H^s(\Omega) = W^{s,2}(\Omega)$, a Hilbert space with inner product

$$
\langle u, v \rangle_{H^s(\Omega)} = \int_\Omega u(x) v(x)\,dx + \int_\Omega \int_\Omega \frac{(u(x) - u(y))(v(x) - v(y))}{|x - y|^{d + 2s}} \,dx\,dy.
$$

**(3) Higher fractional orders and zero-extension subspace.** For non-integer $s > 1$, writing $s = m + \sigma$ with $m = \lfloor s \rfloor \in \mathbb{N}$ and $\sigma \in (0, 1)$, $W^{s,p}(\Omega)$ consists of $u \in W^{m,p}(\Omega)$ whose weak derivatives $D^\alpha u$ of order $|\alpha| = m$ belong to $W^{\sigma, p}(\Omega)$. The space $W^{s,p}_0(\Omega)$ is the closure of $C_c^\infty(\Omega)$ in $W^{s,p}(\Omega)$, and

$$
\widetilde{W}^{s,p}(\Omega) = \bigl\{u \in W^{s,p}(\mathbb{R}^d) : u = 0 \text{ a.e. on } \mathbb{R}^d \setminus \Omega\bigr\}.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- [E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev spaces*, Bull. Sci. Math. 136(5) (2012), 521–573](https://doi.org/10.1016/j.bulsci.2011.12.004), Section 2, equations (2.1)–(2.3) and (2.10)–(2.12), and Section 3.
