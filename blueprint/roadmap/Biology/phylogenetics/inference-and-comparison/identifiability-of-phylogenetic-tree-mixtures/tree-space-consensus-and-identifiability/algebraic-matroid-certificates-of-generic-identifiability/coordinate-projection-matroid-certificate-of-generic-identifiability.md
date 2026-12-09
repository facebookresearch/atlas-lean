# Coordinate projection matroid certificate of generic identifiability

Let $\Delta_r=\{x\in\mathbb R^{r+1}: x_i\ge 0\text{ for all }i,\ \sum_i x_i=1\}$. For $M\subseteq\mathbb R^{r+1}$ let $I(M)\subseteq\mathbb R[x_0,\dots,x_r]$ be the ideal of real polynomials vanishing on $M$, let $\dim M$ be the Krull dimension of $\mathbb R[x_0,\dots,x_r]/I(M)$ (so $\dim\emptyset=\bot$), and call a set $S$ of coordinates *independent* for $M$ if the classes of the $x_i$, $i\in S$, in $\mathbb R[x_0,\dots,x_r]/I(M)$ are algebraically independent over $\mathbb R$ (for $I(M)$ prime, this is independence in the coordinate projection matroid of the Zariski closure of $M$).

**Proposition (matroid certificate).** Let $M_1,M_2\subseteq\Delta_r$ with $I(M_1)$ and $I(M_2)$ prime and $\dim M_1\ge\dim M_2$. If some set $S$ of coordinates is independent for $M_2$ but not for $M_1$, then

$$\dim(M_1\cap M_2)<\min(\dim M_1,\dim M_2).$$

Hollering and Sullivant state this as Proposition 3.1 for irreducible algebraic models, the images of rational maps into $\Delta_r$ (Section 2.1), with vanishing ideals in $\mathbb C[p]$.

## Remarks

The source's claims beyond the statement above. "Let $\{M_s\}_{s=1}^k$ be a collection of algebraic models that sit inside the probability simplex $\Delta_r$, then the parameter $s$ is generically identifiable if for each 2-subset $\{s_1,s_2\}\subset[k]$, $\dim(M_{s_1}\cap M_{s_2})<\min(\dim(M_{s_1}),\dim(M_{s_2}))$" (display set inline) (Hollering and Sullivant, Definition 2.1). "Let $k$ be a field of characteristic zero and $V\subset k^n$ be a variety parameterized by $\phi$ with Jacobian $J(\phi)$ defined as in Equation (1). Then the matrix obtained by plugging in generic parameter values into $J(\phi)$ gives a linear matroid over $k$ which is the same as that defined by $J(\phi)$ with symbolic parameters over $k(\theta)$ and thus the same as $\mathcal M(V)$." (Hollering and Sullivant, Proposition 3.2, citing their reference [21, Proposition 2.5]). "Let $S\in\mathcal M(J(\phi),k(\theta))$ and let $E\subseteq k$ be a finite set such that $|E|>\alpha$ where $\alpha$ is the degree of an $|S|\times|S|$ minor of $J(\phi)_S$ that is not identically zero. Let $r_1,\dots,r_d$ be selected independently and uniformly at random from $E$ and let $J=J(\phi)|_r$ be the specialization of $J(\phi)$ at $r_1\dots r_d$. Then $P(S\notin\mathcal M(J))\le\frac{\alpha}{|E|}$." (display set inline) (Hollering and Sullivant, Corollary 3.5). The quotations are from the arXiv preprint (v1); the article was published in *Journal of Symbolic Computation* 104 (2021), 142–158.

## Sources

- B. Hollering, S. Sullivant, "Identifiability in phylogenetics using algebraic matroids", arXiv:1909.13754 (2019), <https://doi.org/10.48550/arXiv.1909.13754>. Section 2 (Definitions 2.1, 2.5, 2.7; Propositions 2.2, 2.6, 2.8) and Section 3 (Propositions 3.1, 3.2; Algorithms 3.3, 3.6; Lemma 3.4; Corollary 3.5); Example 5.11.
