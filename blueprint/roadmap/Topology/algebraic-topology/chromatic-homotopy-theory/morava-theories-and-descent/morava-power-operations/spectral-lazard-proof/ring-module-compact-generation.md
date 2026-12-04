# The free rank-one module compactly generates module spectra

For a commutative ring spectrum $R$, the infinity-category $\operatorname{Mod}_R$ is presentable and stable, and $R$ is a compact generator. Its full infinity-category of compact objects is $\operatorname{Perf}(R)$, and $\operatorname{Ind}(\operatorname{Perf}(R))\simeq\operatorname{Mod}_R$. Thus every $N$ is the colimit of the canonical filtered diagram $\operatorname{Perf}(R)_{/N}\to\operatorname{Mod}_R$.

## Proof sketch

The free-module adjunction identifies maps from the shifts of $R$ with homotopy groups of the underlying spectrum. These maps detect equivalences, and the shifts of $R$ are compact. Finite cell constructions and retracts preserve compactness. Stable Ind-reconstruction identifies the compact objects with the thick closure of $R$ and recovers $\operatorname{Mod}_R$. Restricted Yoneda gives the canonical filtered compact-object slice presentation.

## Depends on

- [perfect ring module spectrum](perfect-ring-module-spectrum.md)
- [kappa compact object](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/kappa-compact-object.md)
- [ind completion](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/ind-completion.md)

## Proof depends on

- [stable ind compact reconstruction](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/stable-ind-compact-reconstruction.md)

## Expansion

Construct the canonical compact-object slice and prove its filtered Ind-presentation in the stable module model, including the free-module compactness and generator test.

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, AGT15(2015)2065–2131, DOI10.2140/agt.2015.15.2065. — [checked edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Preceding Theorem2.9, p.2072, Ind(Perf_R)=Mod_R and the canonical filtered perfect-module slice.
- Akhil Mathew, The Galois group of a stable homotopy theory, Advances in Mathematics291(2016)403–541, DOI10.1016/j.aim.2015.12.017. — [checked edition](https://arxiv.org/pdf/1404.2156v2), §2.4, author-version p.11, paragraph before Theorem2.29: the unit of Mod(R) is a compact generator; stable Ind discussion §2.1–§2.2, author-version pp.5–7.
