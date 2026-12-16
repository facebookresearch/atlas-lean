# Coordinate projection matroid certificate of generic identifiability

Let $\Delta_r=\{x\in\mathbb R^{r+1}: x_i\ge 0\text{ for all }i,\ \sum_i x_i=1\}$. For $M\subseteq\mathbb R^{r+1}$ let $I(M)\subseteq\mathbb R[x_0,\dots,x_r]$ be the ideal of real polynomials vanishing on $M$, let $\dim M$ be the Krull dimension of $\mathbb R[x_0,\dots,x_r]/I(M)$ (so $\dim\emptyset=\bot$), and call a set $S$ of coordinates *independent* for $M$ if the classes of the $x_i$, $i\in S$, in $\mathbb R[x_0,\dots,x_r]/I(M)$ are algebraically independent over $\mathbb R$ (for $I(M)$ prime, this is independence in the coordinate projection matroid of the Zariski closure of $M$).

**Proposition (matroid certificate).** Let $M_1,M_2\subseteq\Delta_r$ with $I(M_1)$ and $I(M_2)$ prime and $\dim M_1\ge\dim M_2$. If some set $S$ of coordinates is independent for $M_2$ but not for $M_1$, then

$$\dim(M_1\cap M_2)<\min(\dim M_1,\dim M_2).$$

Hollering and Sullivant state this as Proposition 3.1 for irreducible algebraic models, the images of rational maps into $\Delta_r$ (Section 2.1), with vanishing ideals in $\mathbb C[p]$.

## Remarks

The source's claims beyond the statement above. Hollering and Sullivant, Definition 2.1. Hollering and Sullivant, Proposition 3.2, citing their reference [21, Proposition 2.5]. Hollering and Sullivant, Corollary 3.5. The locators are those of the arXiv preprint (v1); the article was published in *Journal of Symbolic Computation* 104 (2021), 142–158.

## Sources

- B. Hollering, S. Sullivant, "Identifiability in phylogenetics using algebraic matroids", arXiv:1909.13754 (2019), <https://doi.org/10.48550/arXiv.1909.13754>. Section 2 (Definitions 2.1, 2.5, 2.7; Propositions 2.2, 2.6, 2.8) and Section 3 (Propositions 3.1, 3.2; Algorithms 3.3, 3.6; Lemma 3.4; Corollary 3.5); Example 5.11.
