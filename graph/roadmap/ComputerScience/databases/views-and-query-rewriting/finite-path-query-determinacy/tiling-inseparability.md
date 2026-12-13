# Finite shadability and absence of any shading are recursively inseparable

The set $\mathcal A$ of grid instances with a proper shading of some finite square and the set $\mathcal B$ with no proper shading of any square grid are recursively inseparable. Thus every set $C$ of instances with $\mathcal A\subseteq C$ and $C\cap\mathcal B=\varnothing$ is undecidable. The two classes are not defined as complements: the definition of $\mathcal B$ also tests the infinite quarter plane.

## Depends on

- [Proper shadings of square grids](grid-shadings.md)
- [Recursive inseparability](../../../../Logic/model-theory/undecidable-theories/recursively-inseparable.md)

## Proof depends on

- [The empty-tape outputs 1 and 0 are recursively inseparable](machine-output-inseparability.md)

## Expansion

Section 5 invokes a standard encoding of machine computations using the empty-tape output lemma. It does not specify the encoding into shades and forbidden pairs. Exhibiting that encoding and justifying its two outcomes remains a proof obligation.

## Sources

- G. Głuch, J. Marcinkowski and P. Ostropolski-Nalewaja, [*The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*](https://doi.org/10.4230/LIPIcs.ICDT.2019.15), ICDT 2019, LIPIcs 127, article 15, Lemma 5.6 and the sentence immediately before it, p. 15:8.
