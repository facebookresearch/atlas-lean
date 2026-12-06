# Local Jacquet–Langlands correspondence for inner forms of GLₙ

Over a local field $F$ and central division algebra $D$ of degree $n$, the local Jacquet–Langlands correspondence is a unique bijection between irreducible smooth representations of $D^\times$ and essentially square-integrable representations of $\mathrm{GL}_n(F)$ characterized by a signed character identity on regular elliptic elements.

Let $F$ be a local field of characteristic $0$ (non-archimedean or archimedean) and let $D$ be a central division algebra over $F$ of degree $n \ge 2$ (so $\dim_F D = n^2$; for $n = 2$, $D$ is the unique quaternion division algebra over $F$). An element $g' \in D^\times$ is **regular elliptic** if its reduced characteristic polynomial over $F$ is separable (automatically irreducible over $F$ if $D$ is a division algebra); an element $g \in \mathrm{GL}_n(F)$ **matches** $g' \in D^\times$ (written $g \leftrightarrow g'$) if $g$ and $g'$ have the same characteristic polynomial, in which case $g$ is regular elliptic semisimple in $\mathrm{GL}_n(F)$.

Denote by $\Pi(D^\times)$ the set of isomorphism classes of irreducible admissible representations of $D^\times$ (all finite-dimensional when $F$ is non-archimedean, since $D^\times / F^\times$ is compact) and by $\Pi_{\mathrm{disc}}(\mathrm{GL}_n(F))$ the set of isomorphism classes of irreducible essentially square-integrable representations of $\mathrm{GL}_n(F)$. Denote by $\Theta_\pi$ the Harish-Chandra distribution character (a locally integrable function on regular semisimple elements).

**Theorem (Local Jacquet–Langlands correspondence: Jacquet–Langlands for $n = 2$; Rogawski and Deligne–Kazhdan–Vignéras for $n \ge 2$).** There exists a unique bijection

$$\mathrm{JL} \colon \Pi(D^\times) \xrightarrow{\;\sim\;} \Pi_{\mathrm{disc}}(\mathrm{GL}_n(F))$$

such that for every $\pi' \in \Pi(D^\times)$ and every pair of matching regular elliptic elements $g \in \mathrm{GL}_n(F)$ and $g' \in D^\times$ ($g \leftrightarrow g'$),

$$\Theta_{\mathrm{JL}(\pi')}(g) = (-1)^{n - 1}\,\Theta_{\pi'}(g').$$

Moreover, $\mathrm{JL}$ preserves central characters ($\omega_{\mathrm{JL}(\pi')} = \omega_{\pi'}$), twists by characters of $F^\times$, contragredients, formal degrees (with compatible Haar measures), and Godement–Jacquet local $L$- and $\varepsilon$-factors:

$$L(s, \mathrm{JL}(\pi')) = L(s, \pi'), \qquad \varepsilon(s, \mathrm{JL}(\pi'), \psi) = (-1)^{n - 1}\,\varepsilon(s, \pi', \psi).$$

Special case $n = 2$: over a non-archimedean local field $F$, the trivial representation $\mathbf{1}_{D^\times}$ of a quaternion division algebra maps to the Steinberg representation $\mathrm{St}_2$ of $\mathrm{GL}_2(F)$ (illustrating the $(-1)^{n-1} = -1$ sign in the $\varepsilon$-factor), while every higher-dimensional irreducible representation of $D^\times$ maps to a supercuspidal representation of $\mathrm{GL}_2(F)$. Over $F = \mathbb{R}$, irreducible representations of $\mathbb{H}^\times$ map to the discrete series representations $D_k$ of $\mathrm{GL}_2(\mathbb{R})$.

## Depends on

- [Essentially square-integrable representations of GLₙ](../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/essentially-square-integrable-representations-of-gl-n.md), for irreducible essentially square-integrable representations of $\mathrm{GL}_n(F)$
- [Smooth and admissible representations of p-adic groups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md), for distribution characters $\Theta_\pi$ and irreducible admissible representations
- [Godement–Jacquet local functional equation and local L- and ε-factors](godement-jacquet-local-functional-equation.md), for local $L$- and $\varepsilon$-factors of $\mathrm{GL}_n(F)$ and $D^\times$

## Proof depends on

- [Smooth and admissible representations of p-adic groups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md), for linear independence of distribution characters
- [Essentially square-integrable representations of GLₙ](../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/essentially-square-integrable-representations-of-gl-n.md), for character orthogonality relations of discrete series representations
- [Godement–Jacquet local functional equation and local L- and ε-factors](godement-jacquet-local-functional-equation.md), for compatibility of local $L$- and $\varepsilon$-factors under transfer

## Sources

- H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Math. 114, Springer, 1970, Chapter I, §4 and Chapter III, §15, Theorem 15.1 ([DOI](https://doi.org/10.1007/BFb0058988)).
- J. D. Rogawski, "Representations of GL(n) and division algebras over a p-adic field", Duke Math. J. 50 (1983), 161–196, Theorem 5.8 ([DOI](https://doi.org/10.1215/S0012-7094-83-05006-8)).
- P. Deligne, D. Kazhdan, and M.-F. Vignéras, "Représentations des algèbres centrales simples p-adiques", in *Représentations des groupes réductifs sur un corps local*, Hermann, Paris, 1984, pp. 33–117, Théorème B.2 ([WorldCat](https://search.worldcat.org/title/11916204)).
