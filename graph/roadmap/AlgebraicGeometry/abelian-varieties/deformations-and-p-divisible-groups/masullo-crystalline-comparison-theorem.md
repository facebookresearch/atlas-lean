# Masullo's crystalline comparison theorem

**Theorem (Masullo, Theorem 6.2.1).** Let $S$ carry a quasi-coherent divided power ideal $(\mathcal I_0,\eta)$, and let $X$ be an $S$-scheme on which $\eta$ extends to $\mathcal I_0\mathcal O_X$. Suppose $X\hookrightarrow Y$ is a closed immersion into a smooth $S$-scheme. Write $D_Y(X)$ for its divided power envelope relative to $\eta$, and $\mathcal J$ for the divided power ideal of $X$ in the envelope. For $n\geq 1$, let $D_n$ be the closed subscheme of the envelope defined by $n!\mathcal J^{[n]}$, where $\mathcal J^{[n]}$ is the $n$th divided power filtration ideal. Write $\delta_n$ for the induced divided powers on the ideal of $X$ in $D_n$. Each $D_n$ has the same underlying space as $X$.

Let $\mathcal F$ be a quasi-coherent crystal on Masullo's crystalline site: its realization on each thickening is quasi-coherent, and pullback along a morphism of thickenings identifies the realizations. Write $\mathcal F_n$ for its realization on $(X,D_n,\delta_n)$ and $\Omega^\bullet_{D_n/S,\delta_n}$ for the relative divided power de Rham complex. The natural comparison is a quasi-isomorphism

$$
R\Gamma((X/S)_{\mathrm{cris}},\mathcal F)
\xrightarrow{\sim}
R\Gamma\!\left(X_{\mathrm{Zar}},\varprojlim_{n\geq 1}
\left(\mathcal F_n\otimes_{\mathcal O_{D_n}}\Omega^\bullet_{D_n/S,\delta_n}\right)\right).
$$

The differential in each tensor complex uses the connection induced by the crystal. The inverse limit is taken term by term as sheaves on the common Zariski space, before taking derived global sections.

## Depends on

- [Masullo's crystalline site over a divided power base](masullo-crystalline-site.md)

## Sources

- A. M. Masullo, [*Crystalline cohomology over general bases*](https://arxiv.org/abs/2011.11182v1), Definition 6.1.2 and the envelope tower preceding Definition 6.1.4, p. 30; Proposition 6.1.6, p. 31; Theorem 6.2.1 and formulas (6.2.1) and (6.2.2), pp. 31–32.
