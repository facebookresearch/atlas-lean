# Tensors and cotensors of EKMM modules

For an EKMM $S$-algebra $R$, $R$-modules $M,N$ and a based compactly generated space $K$, the module tensor is $M\wedge K$ and the cotensor is $S\wedge_{\!\mathcal L}F(K,N)$. They have natural homeomorphisms

$$
\mathscr M_R(M\wedge K,N)\cong\mathsf{Top}_*(K,\mathscr M_R(M,N))\cong\mathscr M_R(M,S\wedge_{\!\mathcal L}F(K,N)).
$$


For an unbased space $K$, use $K_+$ in this formula. The tensors and indexed colimits are created in $S$-modules or spectra; cotensors and indexed limits use the source's $S\wedge_{\!\mathcal L}$ correction.

## Proof sketch

Use the spectrum tensor/function-space adjunction. The module-map conditions are equalizers, and the adjunction preserves these equalizers by its naturality in the two actions. This gives the homeomorphisms, not only set bijections. The $S\wedge_{\!\mathcal L}$ correction returns the function object to the unital $S$-module category.

## Depends on

- [Ekmm module topological enrichment](ekmm-module-topological-enrichment.md)
- [Tensored cotensored topological category](../../../../CategoryTheory/enriched-categories/topological-categories/tensored-cotensored-topological-category.md)

## Proof depends on

- [Compactly generated exponential law](../../../compactness/compactly-generated-spaces/compactly-generated-exponential-law.md)

## Expansion

Represent the exact EKMM smash-with-space, spectrum function object and unital S-module correction inputs. The source's indexed-colimit/limit creation statements must be linked to those carrier constructors before this construction is ready.

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May, Rings, Modules, and Algebras in Stable Homotopy Theory, Mathematical Surveys and Monographs 47, AMS, 1997. — [checked source](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), II Proposition 1.4 and VII (2.7), Proposition 2.8, pp. 32 and 132.
