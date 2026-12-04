# The right regular module compactly generates module spectra

For an associative unital ring spectrum $R$, the infinity-category $\operatorname{Mod}_R$ of right modules is presentable and stable, and the right regular module $R$ is a compact generator. Its compact objects are the perfect right modules. After choosing small representatives of the perfect modules,

$$
\operatorname{Ind}(\operatorname{Perf}(R))\simeq\operatorname{Mod}_R.
$$

Every $N$ is the colimit of its canonical filtered perfect-module slice $\operatorname{Perf}(R)_{/N}\to\operatorname{Mod}_R$.

## Proof sketch

The free right-module adjunction identifies maps from shifts of $R$ with homotopy groups of the underlying spectrum, so these shifts are compact and detect equivalences. Finite cells and retracts are compact. Stable Ind-reconstruction identifies the compact right modules with the thick closure of $R$ and reconstructs the module category. Restricted Yoneda gives the canonical filtered compact-object slice. The general perfect/Ind construction is the one preceding BF Theorem2.9, here carried out for right modules. A commutative symmetric-monoidal compact-unit argument is not used.

## Depends on

- [perfect ring module spectrum](perfect-ring-module-spectrum.md)
- [kappa compact object](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/kappa-compact-object.md)
- [ind completion](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/ind-completion.md)

## Proof depends on

- [stable ind compact reconstruction](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/stable-ind-compact-reconstruction.md)

## Expansion

Construct the actual generic right-module compact-object slice and its filtered Ind-presentation, including free-module compactness and the generator test. Preserve the chosen stable-module-model comparison.

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, AGT15(2015)2065–2131, DOI10.2140/agt.2015.15.2065. — [checked source](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Paragraph preceding Theorem2.9, p.2072: general associative perfect/Ind presentation, used for right modules.
