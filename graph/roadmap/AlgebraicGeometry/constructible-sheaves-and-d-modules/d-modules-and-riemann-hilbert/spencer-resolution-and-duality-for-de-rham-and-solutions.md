# Spencer resolution and duality between de Rham and solution complexes

On a complex manifold $X$ of dimension $n \ge 1$, the locally free Spencer resolution identifies the analytic de Rham complex $\operatorname{DR}_X(\mathcal{M})$ with $R\mathcal{H}om_{\mathcal{D}_X}(\mathcal{O}_X, \mathcal{M})[n]$ and relates the solution complex $\operatorname{Sol}_X(\mathcal{M})$ to $\operatorname{DR}_X(\mathbb{D}_X \mathcal{M})$.

Recall the analytic de Rham functor and the holomorphic solution functor on $D^b(\mathcal{D}_X)$:

$$
\operatorname{DR}_X(\mathcal{M}^\bullet) = \omega_X \otimes^L_{\mathcal{D}_X} \mathcal{M}^\bullet, \qquad \operatorname{Sol}_X(\mathcal{M}^\bullet) = R\mathcal{H}om_{\mathcal{D}_X}(\mathcal{M}^\bullet, \mathcal{O}_X),
$$

with $\operatorname{DR}_X(\mathcal{M})$ placed in cohomological degrees $-n, \dots, 0$ via the holomorphic de Rham complex shifted by $[n]$.

**Theorem (Spencer resolution and duality).** Let $X$ be a complex manifold of dimension $n \ge 1$.

1. **Spencer comparison.** The locally free Spencer resolution $\mathcal{D}_X \otimes_{\mathcal{O}_X} \bigwedge^\bullet \Theta_X$ of $\mathcal{O}_X$ yields a canonical functorial isomorphism in $D^b(\mathbb{C}_X)$ for every $\mathcal{M}^\bullet \in D^b(\mathcal{D}_X)$:

$$
\operatorname{DR}_X(\mathcal{M}^\bullet) \cong R\mathcal{H}om_{\mathcal{D}_X}(\mathcal{O}_X, \mathcal{M}^\bullet)[n].
$$

2. **Compatibility with $\mathcal{D}$-module duality.** Letting the holonomic duality functor be

$$
\mathbb{D}_X(\mathcal{M}^\bullet) = R\mathcal{H}om_{\mathcal{D}_X}(\mathcal{M}^\bullet, \mathcal{D}_X) \otimes_{\mathcal{O}_X} \omega_X^{\otimes -1}[n],
$$

every coherent complex $\mathcal{M}^\bullet \in D^b_{\mathrm{coh}}(\mathcal{D}_X)$ satisfies

$$
\operatorname{Sol}_X(\mathcal{M}^\bullet)[n] \cong \operatorname{DR}_X(\mathbb{D}_X \mathcal{M}^\bullet).
$$

## Depends on

- [Coherence of $\mathcal{D}_X$ and existence of good filtrations](existence-of-good-filtrations.md)
- [Actual Ordinary DR](../../not-yet-classified/native-ordinary-drsol-models/actual-ordinary-dr.md)
- [Actual Ordinary Sol](../../not-yet-classified/native-ordinary-drsol-models/actual-ordinary-sol.md)

## Proof depends on

- [Sheaf of linear differential operators $\mathcal{D}_X$ and order filtration](sheaf-of-differential-operators-and-order-filtration.md)
- [Actual Ordinary DR](../../not-yet-classified/native-ordinary-drsol-models/actual-ordinary-dr.md)
- [Actual Ordinary Sol](../../not-yet-classified/native-ordinary-drsol-models/actual-ordinary-sol.md)

## Sources

- Ryoshi Hotta, Kiyoshi Takeuchi, and Toshiyuki Tanisaki, *D-Modules, Perverse Sheaves, and Representation Theory*, Progress in Mathematics 236, Birkhäuser, 2008, Section 4.2 (Lemma 4.2.1 and Proposition 4.2.3), [DOI: 10.1007/978-0-8176-4523-6](https://doi.org/10.1007/978-0-8176-4523-6).
- Masaki Kashiwara and Pierre Schapira, *Sheaves on Manifolds*, Grundlehren der mathematischen Wissenschaften 292, Springer, 1990, Section 11.2, [DOI: 10.1007/978-3-662-02661-8](https://doi.org/10.1007/978-3-662-02661-8).
