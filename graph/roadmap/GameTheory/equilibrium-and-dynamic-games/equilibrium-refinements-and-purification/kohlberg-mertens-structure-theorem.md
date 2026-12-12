# Kohlberg–Mertens structure theorem for Nash equilibria

Kohlberg and Mertens (1986) showed that the graph of the Nash equilibrium correspondence over the space of all games with fixed finite strategy sets is, up to homeomorphism, just a copy of that space, and that the projection from the graph to the space of games is homotopic to this homeomorphism in a way that extends to the one-point compactifications. The theorem underlies their theory of strategically stable sets of equilibria and yields, among other consequences, that every game has a stable set of equilibria contained in a single connected component of its equilibrium set.

## Statement

Fix a finite player set $N$ and nonempty finite pure strategy sets $S_i$, and let $\mathcal{G}=\mathbb{R}^{N\times S}$ be the space of games and $\Sigma=\prod_i\Delta(S_i)$ the space of mixed strategy profiles. The equilibrium graph is

$$
E=\lbrace (G,\sigma)\in\mathcal{G}\times\Sigma : \sigma\text{ is a Nash equilibrium of } G\rbrace ,
$$

and $p\colon E\to\mathcal{G}$ is the projection $p(G,\sigma)=G$.

Write each game as $G=(\tilde G,g)$, where $g_i(s_i)=|S_{-i}|^{-1}\sum_{s_{-i}\in S_{-i}}G_i(s_i,s_{-i})$ and $\tilde G_i(s)=G_i(s)-g_i(s_i)$; this identifies $\mathcal{G}$ linearly with $\tilde{\mathcal{G}}\times\prod_i\mathbb{R}^{S_i}$, where $\tilde{\mathcal{G}}$ is the subspace of games with $\sum_{s_{-i}}\tilde G_i(s_i,s_{-i})=0$ for all $i$ and $s_i$. Define $\theta\colon E\to\mathcal{G}$ by $\theta(G,\sigma)=(\tilde G,z)$ with

$$
z_i(s_i)=\sigma_i(s_i)+G_i(s_i,\sigma_{-i})\quad\text{for all } i\in N,\quad s_i\in S_i .
$$

1. **Homeomorphism.** $\theta$ is a homeomorphism of $E$ onto $\mathcal{G}$. Its inverse sends $(\tilde G,z)$ to $(G,\sigma)$, where $\sigma_i$ is the Euclidean nearest point of $\Delta(S_i)$ to $z_i$ and $G=(\tilde G,g)$ with $g_i=z_i-\sigma_i-\tilde G_i(\cdot,\sigma_{-i})$.
2. **Structure theorem.** The linear homotopy $(t,x)\mapsto(1-t)p(x)+t\theta(x)$, $t\in[0,1]$, is proper, so it extends to the one-point compactifications. Hence the extension $\bar p\colon\bar E\to\bar{\mathcal{G}}$ of $p$ to the one-point compactifications, a map between spheres of dimension $|N|\cdot|S|$, is homotopic to a homeomorphism; in particular $\bar p$ has degree one for the orientations induced by $\theta$, that is, when $\bar E$ carries the orientation for which the extension $\bar\theta$ of $\theta$ has degree one.
3. **Stable sets.** Call a closed set $T$ of Nash equilibria of $G$ stable if it is minimal with the following property: for every $\varepsilon\gt 0$ there is $\delta_0\gt 0$ such that, for every completely mixed $\tau\in\Sigma$ and every $\delta$ with $0\lt\delta_i\lt\delta_0$ for all $i$, the perturbed game $G(\delta,\tau)$ has a Nash equilibrium within distance $\varepsilon$ of $T$. Then every game $G\in\mathcal{G}$ has a stable set, and it has one contained in a single connected component of its set of Nash equilibria.

## Depends on

- [Existence of mixed Nash equilibria in finite games](../../noncooperative-games/nash-s-theorem/exists-is-mixed-nash.md)
- [Extensive-form assessments and perturbations](extensive-form-assessments-and-perturbations.md)

## Proof depends on

- [Existence of mixed Nash equilibria in finite games](../../noncooperative-games/nash-s-theorem/exists-is-mixed-nash.md)
- [Extensive-form assessments and perturbations](extensive-form-assessments-and-perturbations.md)

## Expansion

- Characterize best replies by the nearest-point retraction: $\sigma_i$ is a best reply to $\sigma_{-i}$ exactly when $\sigma_i$ is the nearest point of $\Delta(S_i)$ to $\sigma_i+G_i(\cdot,\sigma_{-i})$.
- Verify that the two maps in the homeomorphism statement are continuous and mutually inverse, using the decomposition $G_i(s_i,\sigma_{-i})=g_i(s_i)+\tilde G_i(s_i,\sigma_{-i})$.
- Properness: $\theta(x)-p(x)$ is bounded on the part of $E$ over any bounded set of $\tilde G$, and $\tilde G$ is preserved, so preimages of compact sets under the homotopy are compact.
- Degree theory for proper maps and one-point compactifications, and the Kinoshita-type argument that a degree-one projection forces an essential connected component, which is then refined to a minimal stable set.

## Sources

- Elon Kohlberg and Jean-François Mertens, "On the Strategic Stability of Equilibria", *Econometrica* 54(5):1003–1037, 1986, [doi:10.2307/1912320](https://doi.org/10.2307/1912320).
