# Critical integers of a pure motive

An integer $n \in \mathbb{Z}$ is critical for a pure motive $M$ over $\mathbb{Q}$ in Deligne's sense if neither the archimedean Euler factor $L_\infty(M, s)$ nor its dual factor $L_\infty(M^\vee, 1 - s)$ has a pole at $s = n$.

**Definition (Archimedean factor and critical integers of a pure motive).** Let $M$ be a pure motive over $\mathbb{Q}$ of weight $w \in \mathbb{Z}$ with coefficients in a number field $E$, whose Betti realization $H_B(M)$ carries a pure Hodge structure of weight $w$ over $\mathbb{R}$,

$$
H_B(M) \otimes_{\mathbb{Q}} \mathbb{C} = \bigoplus_{p + q = w} H^{p, q}(M),
$$

with Hodge numbers $h^{p,q} = \dim_{E \otimes \mathbb{C}} H^{p,q}(M)$ and infinite Frobenius involution $F_\infty$ exchanging $H^{p,q}$ and $H^{q,p}$. When $w = 2p_0$ is even, let $H^{p_0, p_0} = H^{p_0, +} \oplus H^{p_0, -}$ be the decomposition into eigenspaces where $F_\infty$ acts by $(-1)^{p_0}$ and $(-1)^{p_0 + 1}$, of dimensions $h^{p_0, +}$ and $h^{p_0, -}$ respectively. Using Deligne's archimedean Gamma factors $\Gamma_{\mathbb{R}}(s) = \pi^{-s/2}\Gamma(s/2)$ and $\Gamma_{\mathbb{C}}(s) = 2(2\pi)^{-s}\Gamma(s)$, the **archimedean $L$-factor** of $M$ is

$$
L_\infty(M, s) = \prod_{p < q} \Gamma_{\mathbb{C}}(s - p)^{h^{p, q}} \cdot \begin{cases} \Gamma_{\mathbb{R}}(s - p_0)^{h^{p_0, +}}\,\Gamma_{\mathbb{R}}(s - p_0 + 1)^{h^{p_0, -}} & \text{if } w = 2p_0 \text{ is even,} \\ 1 & \text{if } w \text{ is odd.} \end{cases}
$$

An integer $n \in \mathbb{Z}$ is **critical** for $M$ if neither $L_\infty(M, s)$ nor $L_\infty(M^\vee, 1 - s)$ has a pole at $s = n$, where $M^\vee$ is the dual motive of weight $-w$. Equivalently, $n$ is critical for $M$ if and only if $0$ is critical for the Tate twist $M(n)$ (whose archimedean factor satisfies $L_\infty(M(n), s) = L_\infty(M, s + n)$). A motive $M$ is called **critical** if $0$ is a critical integer for $M$.

## Remarks

The poles of $\Gamma_{\mathbb{R}}(s)$ lie at $s \in 2\mathbb{Z}_{\le 0} = \{0, -2, -4, \dots\}$ and the poles of $\Gamma_{\mathbb{C}}(s)$ lie at $s \in \mathbb{Z}_{\le 0} = \{0, -1, -2, \dots\}$. Consequently, $M$ has at least one critical integer only if $h^{p,p} = 0$ or $F_\infty$ acts as a single scalar on $H^{p,p}$ when $w = 2p$.

## Depends on

- [Archimedean factor of an L-datum](../../axiomatic-l-functions/arch-factor.md)
- [Dual archimedean factor of an L-datum](../../axiomatic-l-functions/arch-factor-dual.md)
- [L-data](../../axiomatic-l-functions/ldatum.md)
- [Dual L-function of an L-datum](../../axiomatic-l-functions/lfun-dual.md)

## Proof depends on

- [Archimedean factor of an L-datum](../../axiomatic-l-functions/arch-factor.md)
- [Dual archimedean factor of an L-datum](../../axiomatic-l-functions/arch-factor-dual.md)

## Sources

- Pierre Deligne, *Valeurs de fonctions $L$ et périodes d'intégrales*, in *Automorphic Forms, Representations and $L$-Functions*, Proceedings of Symposia in Pure Mathematics 33, Part 2, American Mathematical Society, 1979, §1.3 and §5.3, pp. 313–346, <https://doi.org/10.1090/pspum/033.2/546622>.
