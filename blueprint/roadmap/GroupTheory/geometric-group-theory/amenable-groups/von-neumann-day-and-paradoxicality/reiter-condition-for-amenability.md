# Reiter's condition P_p characterizing amenability

For any `$1 \le p < \infty$`, a discrete group `$G$` admits a left-invariant mean if and only if for every finite subset `$F \subseteq G$` and `$\varepsilon > 0$` there is a finitely supported nonnegative `$f \in \ell^p(G)$` with `$\|f\|_p = 1$` and `$\|g \cdot f - f\|_p < \varepsilon$` for all `$g \in F$`.

**Theorem (Reiter, 1965).** Let `$G$` be a discrete group and let `$1 \le p < \infty$`. Then `$G$` admits a left-invariant mean if and only if `$G$` satisfies **Reiter's condition** `$(P_p)$`: for every finite subset `$F \subseteq G$` and every `$\varepsilon > 0$`, there exists a finitely supported nonnegative function `$f \in \ell^p(G)$` with `$\|f\|_p = 1$` such that

$$
\|g \cdot f - f\|_p < \varepsilon \qquad \text{for all } g \in F,
$$

where `$(g \cdot f)(x) = f(g^{-1}x)$`.

## Expansion

Statement prerequisites:

- [Left-invariant mean on a group](../left-invariant-mean.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

Proof prerequisites:

- [Left-invariant mean on a group](../left-invariant-mean.md)
- [Banach–Alaoglu–Bourbaki theorem](../../../../Analysis/banach-spaces/duality-and-weak-topologies/banach-alaoglu-theorem/banach-alaoglu-bourbaki.md)
- [Hahn–Banach extension of a linear functional dominated by a sublinear functional](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-real-sublinear.md)

## Sources

- Hans Reiter, *On some properties of locally compact groups*, Indag. Math. (Proc. Kon. Ned. Akad. Wet.) 27 (1965), 697–701, [DOI 10.1016/S1385-7258(65)50071-8](https://doi.org/10.1016/S1385-7258(65)50071-8).
- Alan L. T. Paterson, *Amenability*, Mathematical Surveys and Monographs, vol. 29, American Mathematical Society (1988), [DOI 10.1090/surv/029](https://doi.org/10.1090/surv/029), Chapter 0 and Chapter 4.
- Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)*, New Mathematical Monographs, vol. 11, Cambridge University Press (2008), Appendix G, Theorem G.3.2, [DOI 10.1017/CBO9780511542749](https://doi.org/10.1017/CBO9780511542749).
