# Decoding orbits from small Markov rectangles

Let $f=f_M$ be the hyperbolic linear automorphism of the torus $\mathbb T^N=\mathbb R^N/\mathbb Z^N$ induced by a matrix $M\in\mathrm{GL}_N(\mathbb Z)$ with no eigenvalue of modulus one. Take a norm adapted to $M$, so that $\mathrm{ch}(M)=\max\{\lVert M|_{E^s}\rVert,\lVert M^{-1}|_{E^u}\rVert\}<1$ on the stable and unstable subspaces $E^s,E^u$, and fix $\epsilon_0>0$ such that the projection $\mathbb R^N\to\mathbb T^N$ is injective on the ball of radius $2\epsilon_0\max\{\lVert M\rVert,\lVert M^{-1}\rVert\}/(1-\mathrm{ch}(M))$. Points $x,y$ at distance at most $\epsilon_0$ have a local product $[x,y]$, the intersection of the local stable manifold of $x$ with the local unstable manifold of $y$.

A *rectangle* is a set $R\subseteq\mathbb T^N$ of diameter at most $\epsilon_0$ with $[x,y]\in R$ for all $x,y\in R$. It is *proper* if it is the closure of its interior. For $x\in R$, write $W^s_R(x)$ and $W^u_R(x)$ for the intersections of $R$ with the local stable and unstable manifolds of $x$. A *Markov partition* is a finite cover $\mathcal R=(R_\alpha)_{\alpha\in\Lambda}$ of $\mathbb T^N$ by proper rectangles such that, for all $\alpha,\beta\in\Lambda$:

- the interiors $\mathring R_\alpha$ and $\mathring R_\beta$ are disjoint if $\alpha\ne\beta$;
- if $x\in\mathring R_\alpha$ and $f(x)\in\mathring R_\beta$, then $f(W^s_{R_\alpha}(x))\subset W^s_{R_\beta}(f(x))$ and $W^u_{R_\beta}(f(x))\subset f(W^u_{R_\alpha}(x))$.

Its incidence matrix $A$ has $A_{\alpha\beta}=1$ if $f(\mathring R_\alpha)\cap\mathring R_\beta\ne\emptyset$ and $A_{\alpha\beta}=0$ otherwise. Let $(X_A,\sigma_A)$ be the associated subshift of finite type. Then:

1. for every $\omega\in X_A$, the intersection $\bigcap_{n\in\mathbb Z}f^{-n}(R_{\omega_n})$ is a single point $\pi(\omega)$;
2. the map $\pi:X_A\to\mathbb T^N$ is continuous and surjective, and $f\circ\pi=\pi\circ\sigma_A$;
3. for every $\sigma_A$-invariant ergodic probability measure $\mu$ with support $X_A$,

    $$\mu\bigl(\{\omega\in X_A:\operatorname{Card}\pi^{-1}(\pi(\omega))>1\}\bigr)=0.$$

## Proof sketch

For $\omega\in X_A$, the second property of a Markov partition makes $R_{\omega_0}\cap f^{-1}(R_{\omega_1})\cap\dots\cap f^{-n}(R_{\omega_n})$ a nonempty stable sub-rectangle of $R_{\omega_0}$ for every $n\ge0$. By compactness the intersection over all $n\ge0$ is a nonempty stable sub-rectangle. In the same way the intersection over $n\le0$ is a nonempty unstable sub-rectangle, so the intersection over $n\in\mathbb Z$ is nonempty. Two of its points have orbits that $\epsilon_0$-shadow each other, so they are equal by the shadowing lemma.

By compactness, the diameter of $\bigcap_{|n|\le n_0}f^{-n}(R_{\omega_n})$ tends to zero as $n_0\to\infty$, which proves continuity. The relation $f\circ\pi=\pi\circ\sigma_A$ holds by construction. Every point of $\bigcap_{n\in\mathbb Z}f^{-n}(\bigcup_\alpha\mathring R_\alpha)$ lies in the image of $\pi$. That set is dense by Baire's theorem and the image is compact, so $\pi$ is surjective.

For the third claim, $\nu=\pi_*\mu$ is $f$-invariant and ergodic with support $\mathbb T^N$. The points with several preimages lie in $\bigcup_{n\in\mathbb Z}f^n(\partial\mathcal R)$, where $\partial\mathcal R=\partial^s\mathcal R\cup\partial^u\mathcal R$ is the union of the stable and unstable parts of the boundaries. The second property gives $f(\partial^s\mathcal R)\subset\partial^s\mathcal R$, so $\nu(\partial^s\mathcal R)=\nu(F)$ for the closed set $F=\bigcap_{n\ge0}f^n(\partial^s\mathcal R)$. This set satisfies $f^{-1}(F)=F$ and does not have full measure, so it is null by ergodicity. The unstable part is treated in the same way.

## Remarks

The source's claims beyond the statement above. "Sous les hypothèses du théorème, on peut montrer que, pour tout $x$ dans $\mathbb T^N$, on a $\operatorname{Card}\pi^{-1}(x)\le(\operatorname{Card}\Lambda)^2$." (Benoist and Paulin, Remark (1) after Theorem 12.4, p. 135: every fibre of $\pi$ has at most $(\operatorname{Card}\Lambda)^2$ points.)

## Expansion

Derived here, not stated by the cited sources: a direct construction of the decoder for a given small Markov cover, with an explicit scale, the boundary analysis behind the measure statement, and the bound on every fibre by the square of the alphabet size, following Adler's no-diamond argument.

A word can determine a point even when the point does not determine its word. Let $f$ be the automorphism of $X=\mathbb R^d/\mathbb Z^d$ induced by a matrix $M\in\mathrm{GL}(d,\mathbb Z)$ with no eigenvalue on the unit circle. The input is a **given** Markov cover. Its finitely many rectangles are nonempty, are the closures of their interiors, and have disjoint interiors. Each lifts in a product chart to $S_i\times U_i$ in the stable and unstable spaces. A stable plaque varies the first coordinate and fixes the second; an unstable plaque does the reverse. Whenever $x$ and $fx$ are interior to rectangles $i$ and $j$, respectively, $f$ takes the stable plaque of $x$ **into** that of $fx$, and its image of the unstable plaque of $x$ **contains** that of $fx$.

Take a product maximum norm for which $M$ contracts stable vectors and $M^{-1}$ contracts unstable vectors by factors at most $a<1$. Here is a sufficient scale: choose an expansivity bound $c$ below the product-chart radius with $(1+\max(\lVert M\rVert,\lVert M^{-1}\rVert))c$ less than the shortest nonzero lattice length, and take the lifted diameters at most $\delta<c$. Indeed, displacements of norm at most $c$ between corresponding points on two orbits have unique short lifts. At successive times the lifts differ from the prescribed linear evolution by a lattice vector of length less than the lattice minimum, hence follow that evolution exactly. A linear orbit bounded in both time directions has neither an unstable nor a stable component.

**From pairs to paths.** Allow the transition $i\to j$ only if an interior point of $i$ lands in the interior of $j$. Use its lift to write the step between the two chosen boxes as $M$ followed by translation. There cannot be two deck choices even for a closed overlap: their difference has norm at most $(1+\lVert M\rVert)\delta$. Thus the plaque conditions at the witness give inclusions for the *whole* coordinate factors on that branch: the stable factor maps inside the next stable factor, and the unstable factor maps over the next unstable factor. For a path of any finite length choose the first stable coordinate and the last unstable coordinate in their interiors. Run the first forward and the second backward. Invertibility on each subspace preserves openness, so the resulting points realise all the letters simultaneously in their interiors.

For a bilateral allowed word $w$, put $K_N(w)=\bigcap_{|j|\le N} f^{-j}R_{w_j}$. These compact sets are nonempty and nested. In a window of radius $N$, two realisations in the closed boxes follow the same deck choices. Their central stable coordinates differ by at most $a^N\delta$, using the first box; their unstable coordinates satisfy the same estimate using the last. Consequently the diameters tend to zero uniformly in the word. Write $\pi(w)$ for the one point left. Agreement on a central window now proves continuity; shifting the window proves $\pi\sigma=f\pi$, where $(\sigma w)_j=w_{j+1}$. To see why the image is the *whole* torus, remove all integer iterates of the rectangle boundaries. Their complement is dense by Baire's theorem. Each remaining point supplies its own interior word, and the image of the compact space of allowed words is closed.

**How many names?** Off those iterated boundaries every letter is forced. On a boundary, split the faces into $B^s$, the union of the products $S_i\times\partial U_i$, and $B^u$, the union of $\partial S_i\times U_i$, projected to $X$. Then $fB^s\subseteq B^s$ and $f^{-1}B^u\subseteq B^u$. For example, approach a point on a stable face from the interior with images interior to one fixed next rectangle (pass to a subsequence). If the limiting image were off all stable faces, its unstable coordinate would have an open ball inside that next unstable factor. The covering inclusion for unstable plaques would pull a neighbourhood back inside the original unstable factor, contradicting the boundary coordinate. Reverse time for the other inclusion.

An invariant ergodic probability of full support on the shift pushes forward to an invariant ergodic probability of full support on $X$: inverse images preserve invariance and the inverse image of every nonempty open set is nonempty open. The decreasing sequence $f^n B^s$ for $n\ge0$ has constant measure. Its intersection is invariant and misses an open set, so has measure zero. Use negative time for $B^u$. All integer translates of both faces together are therefore null. For **each** such shift law, almost every word is the only name of its image. Nowhere denseness by itself would not prove this: if a periodic name lies over a multiply named orbit, the uniform probability on its shift orbit is invariant. Mixing it with a full-support ergodic shift law preserves full support but gives positive mass to ambiguous names. The invariant orbit law need not be a single atom: a fixed point of the torus need not have a fixed name.

There is also a bound that applies to *every* fibre, not just typical ones. The interiors have the finite-word property above, and their two-sided joins shrink, so they form a topological Markov generator. Closing each simultaneous interior window gives the same decoded point as $K_N$ in the all-time limit, since the smaller nested windows are nonempty. Assume now that the mesh is less than $c/2$.

For the no-diamond argument, suppose two names of one point have the same end letters on a window but different interiors. Realise the first block at a point visiting the *interiors* throughout that window. In a name of this point replace just this block by the second one: the end letters make the splice admissible. Outside the block the two new orbits lie in the same rectangle; inside it they are within twice the mesh, via the orbit of the original common image. Expansivity makes the two new points equal. But an interior visit forces its letter, contradicting the change. Thus there is no diamond. Given more names of one point than ordered pairs of letters, take finitely many of them exceeding that number and enlarge one window until it distinguishes all of them. Some two now agree at its ends and differ inside, which is impossible. Thus each fibre has size at most the square of the alphabet size.

For a general Markov generator of an expansive homeomorphism the small mesh may only be reached after recoding with longer blocks; the bound then uses that larger alphabet. Neither bound computes a particular fibre. Allocating shared sides to half-open atoms instead chooses a label **from a point** for a measured partition; it is not an inverse for this decoder on all words.

### What a good expansion contains

- Realise every finite interior-admissible path in a given small Markov cover and bound the diameter of its central two-sided window uniformly as the window grows.
- Decode the whole bilateral path shift continuously onto the torus, with one image per word and with one shift step corresponding to one iterate.
- Prove uniqueness off the iterated boundary and nullity of multiply named fibres for every invariant ergodic full-support path law, using one-sided trapping of the two boundary parts.
- Bound fibre size by the square of the alphabet size for a Markov generator below half expansivity, and obtain a uniform bound after higher-block refinement in the general expansive generator case.

## Depends on

- [The torus as a product of circles](../../ergodic-theory/lax-approximation-theorem/torus.md)
- [The bilateral full shift](../full-shift-and-cellular-automata/full-shift-space.md)
- [The unit shift](../full-shift-and-cellular-automata/unit-shift.md)
- [Finite forbidden patterns, here on the integers](../decision-problems-for-subshifts-of-finite-type/subshifts-of-finite-type-on-groups.md)

## Proof depends on

- [Baire's theorem](../../../Topology/general-topology/baire-category-theorem.md)

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §12.1, pp. 130–132, for the adapted norm, $\epsilon_0$, the local product and the shadowing lemma (Lemmas 12.1 and 12.2); §12.2, pp. 132–135, for rectangles, Markov partitions, Theorem 12.4 with its proof, and Remark (1). The existence of Markov partitions is Theorem 12.5, in §12.4.
- F. Paulin, [*Introduction aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_SysDynM2.pdf), 2022–23, Theorem 6.38, p. 199, and [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, Theorem 12.29, p. 359: the same theorem, for rectangles of diameter at most a sufficiently small $\epsilon>0$.
- R. L. Adler, [*Symbolic dynamics and Markov partitions*](https://arxiv.org/pdf/math/9607214v1), arXiv:math/9607214v1: (5.9)–(5.11), pp. 21–22; Theorem 6.5, p. 24; Lemmas 6.7–6.9, pp. 25–26, for the bound on fibres through diamonds.
