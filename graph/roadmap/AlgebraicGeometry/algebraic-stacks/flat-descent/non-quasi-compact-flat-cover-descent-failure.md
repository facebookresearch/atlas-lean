# Failure of effective descent when quasi-compactness is dropped from fpqc coverings

Dropping the quasi-compactness condition from fpqc coverings invalidates effective descent for quasi-coherent sheaves: the infinite flat cover $\{\mathrm{Spec}(\mathbb{Z}_{(p)}) \to \mathrm{Spec}(\mathbb{Z})\}_p$ admits a rank-$1$ free descent datum whose global descent equalizer vanishes, so no descended module exists.

The fpqc covering condition requires every affine open of the target to be covered by the images of finitely many affine opens of the covering schemes. Dropping this quasi-compactness hypothesis breaks descent in two distinct ways.

**Theorem (Necessity of quasi-compactness in fpqc coverings).**

**Infinite flat surjective cover failing effective module descent.** Let $S = \mathrm{Spec}(\mathbb{Z})$ and consider the family

$$\mathcal{U} = \bigl\{f_p \colon U_p = \mathrm{Spec}(\mathbb{Z}_{(p)}) \longrightarrow \mathrm{Spec}(\mathbb{Z})\bigr\}_{p \text{ prime}}.$$

Each $f_p$ is flat (being a localization) and $\mathcal{U}$ is jointly surjective on points, yet no finite subfamily covers $S$. For distinct primes $p \neq q$, every prime $\ell$ is invertible in $\mathbb{Z}_{(p)} \otimes_{\mathbb{Z}} \mathbb{Z}_{(q)}$, so $U_p \times_S U_q \cong \operatorname{Spec}(\mathbb{Q})$, while $U_p \times_S U_p \cong U_p$. Set $N_p = \mathbb{Z}_{(p)}$ for every prime $p$, with transition isomorphisms $\varphi_{p,p} = \mathrm{id}_{\mathbb{Z}_{(p)}}$ and

$$\varphi_{p,q} \colon \mathbb{Q} \xrightarrow{\;\sim\;} \mathbb{Q}, \qquad x \longmapsto \frac{p}{q} x \qquad (p \neq q).$$

For every triple of primes $(p, q, r)$, $\varphi_{q,r} \circ \varphi_{p,q} = \varphi_{p,r}$ (including all cases with repeated primes), so $(N_p, \varphi_{p,q})$ is a valid descent datum of rank-$1$ free modules. If $M$ were a $\mathbb{Z}$-module with compatible isomorphisms $\alpha_p \colon M_{(p)} \xrightarrow{\sim} \mathbb{Z}_{(p)}$, then any $m \in M$ would map to $x_p = \alpha_p(m \otimes 1) \in \mathbb{Z}_{(p)} \subset \mathbb{Q}$ satisfying $(p/q) x_p = x_q$, so $c = p x_p \in \mathbb{Q}$ would be independent of $p$ and satisfy $v_p(c) = v_p(x_p) + 1 \ge 1$ for every prime $p$. This forces $c = 0$, hence $x_p = 0$ and $m \otimes 1 = 0$ in $M_{(p)}$ for every prime $p$; since the natural map $M \to \prod_p M_{(p)}$ is injective, $M = 0$, contradicting $M \otimes_{\mathbb{Z}} \mathbb{Z}_{(p)} \cong \mathbb{Z}_{(p)} \neq 0$. Thus the global descent equalizer vanishes and $(N_p, \varphi_{p,q})$ is not effective (a self-contained elementary verification of the failure of non-quasi-compact flat descent).

**Non-fpqc flat surjection with quasi-compact source and canonical non-quasi-compactness.** Let $X = X_1 \cup X_2$ be the infinite-dimensional affine space with doubled origin where $X_1 = X_2 = \operatorname{Spec}(k[t_1, t_2, \dots])$ glued along $X_1 \setminus \{0\} = X_2 \setminus \{0\}$, and let $Y = X_1 \amalg \operatorname{Spec}(\mathcal{O}_{X_2, 0})$. The natural map $f \colon Y \to X$ is flat and surjective with quasi-compact source $Y$, yet $\{f \colon Y \to X\}$ is not an fpqc covering because no quasi-compact open $W \subset Y$ maps onto the affine open $X_2$ (`Tag 0H7E`). Furthermore, $\operatorname{Spec}(\mathbb{Z})$ is not quasi-compact in the canonical topology on schemes: for a nonprincipal ultrafilter $U$ on the set of primes, the infinite flat family $\{\mathrm{Spec}(\mathbb{Z}_A) \to S\}_{A \in U}$ (where $\mathbb{Z}_A$ inverts every prime in $A$) is a universal effective epimorphism with no finite subfamily that is a universal effective epimorphism (`Tag 0EUF`, `Tag 0EUG`).

## Depends on

- [Fpqc descent for quasi-coherent sheaves](fpqc-descent-for-quasi-coherent-sheaves.md)
- [Descent datum for quasi-coherent sheaves](descent-datum-for-quasi-coherent-sheaves.md)
- [Universal effective epimorphisms for fpqc coverings](fpqc-universal-effective-epimorphisms.md)

## Proof depends on

- [Fpqc descent for quasi-coherent sheaves](fpqc-descent-for-quasi-coherent-sheaves.md)
- [Descent datum for quasi-coherent sheaves](descent-datum-for-quasi-coherent-sheaves.md)
- [Universal effective epimorphisms for fpqc coverings](fpqc-universal-effective-epimorphisms.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Definition ([Tag 022B](https://stacks.math.columbia.edu/tag/022B)), Example ([Tag 0H7E](https://stacks.math.columbia.edu/tag/0H7E)), Lemma ([Tag 0EUF](https://stacks.math.columbia.edu/tag/0EUF)), and Lemma ([Tag 0EUG](https://stacks.math.columbia.edu/tag/0EUG)).
- A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in *Fundamental Algebraic Geometry*, Math. Surveys Monogr. 123, AMS, 2005, §2.3.2 (pp. 32–33) and §4.2.1 (pp. 83–85).
