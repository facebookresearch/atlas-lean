# Berkovich formulation of the Fundamental Theorem of Tropical Geometry

For any closed subvariety $X \subseteq \mathbb{G}_{m,K}^n$ over a complete non-Archimedean field $K$, the image $\operatorname{trop}(X^{\mathrm{an}})$ equals $\operatorname{trop}(X_L)$ over any complete algebraically closed nontrivially valued extension $L/K$, without taking any closure.

Let $(K, |\cdot|)$ be a complete non-Archimedean valued field (possibly trivially valued or not algebraically closed), let $L/K$ be any complete algebraically closed nontrivially valued field extension extending $|\cdot|$, let $X = V(I) \subseteq \mathbb{G}_{m,K}^n$ be a closed subscheme, and let $\operatorname{trop} : X^{\mathrm{an}} \to \mathbb{R}^n$ be the Berkovich tropicalization map. Then

$$\operatorname{trop}(X^{\mathrm{an}}) = \operatorname{trop}(I \cdot L[x_1^{\pm 1}, \dots, x_n^{\pm 1}]) = \bigcap_{f \in I \setminus \{0\}} \operatorname{trop}(V(f)).$$

Whereas the pointwise image $\operatorname{val}(X(L))$ over a nontrivially valued algebraically closed extension $L/K$ is merely dense in $\operatorname{trop}(X_L)$ (and $\operatorname{val}(X(K))$ over $K$ itself may be empty or restricted to $\{0\}$ when $K$ is trivially valued), every real point $w \in \operatorname{trop}(X_L)$—including points with irrational coordinates outside $\Gamma_{v_L}^n$—is attained by an actual point $x \in X^{\mathrm{an}}$.

## Depends on

- [Tropicalization map from Berkovich analytification](tropicalization-map-from-berkovich-analytification.md)
- [Fundamental Theorem of Tropical Algebraic Geometry](../../varieties-and-projective-geometry/tropical-varieties/tropical-variety-eq-closure-valuations-o.md)

## Proof depends on

- [Initial-ideal characterization of tropical varieties](monomial-free-initial-ideal-characterization-of-tropicalization.md)
- [Tropicalization map from Berkovich analytification](tropicalization-map-from-berkovich-analytification.md)
- [Non-emptiness and compactness of the Berkovich spectrum](../affinoid-algebras-and-berkovich-spaces/berkovich-spaces/berkovich-spectrum-nonempty-compact-hausdorff.md)

## Sources

- Sam Payne, *Analytification is the limit of all tropicalizations*, Mathematical Research Letters 16 (2009), no. 3, 543–556 ([doi:10.4310/MRL.2009.v16.n3.a13](https://doi.org/10.4310/MRL.2009.v16.n3.a13)), Section 2, pp. 545–547.
- Walter Gubler, *A Guide to Tropicalizations*, in *Algebraic and Combinatorial Aspects of Tropical Geometry*, Contemporary Mathematics 589, American Mathematical Society, 2013, pp. 125–189 ([doi:10.1090/conm/589/11745](https://doi.org/10.1090/conm/589/11745)), Proposition 4.10 and Theorem 4.11, pp. 139–141.
