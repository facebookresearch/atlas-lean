# Deforming sublevels across a regular band

For a smooth real function on a manifold without boundary, a compact closed band with no critical point gives a strong deformation retraction of the upper sublevel onto the lower one.

Let $f:M\to\mathbb R$ be smooth on a finite-dimensional, Hausdorff, second-countable smooth manifold without boundary. Write $L_t=f^{-1}(t)$ and $A_t=\{x:f(x)\le t\}$. Suppose $a<b$ and $K=f^{-1}([a,b])$ is compact and contains no critical point, endpoints included. The retraction concerns $A_b$, but compactness is needed only for $K$, not for $A_a$ or $M$.

## Expansion

- Choose a smooth Riemannian metric. On a relatively compact open neighbourhood of $K$ without critical points, multiply $\nabla f/\|\nabla f\|^2$ by a smooth cutoff equal to one near $K$ and supported in that neighbourhood. Extended by zero this field is complete, by compactness of its support. Its flow $\Phi_s$ increases $f$ at unit speed while in $K$.
- Identify the band with $L_a\times[a,b]$ by sending $(p,t)$ to $\Phi_{t-a}(p)$. The inverse sends $x$ to $(\Phi_{a-f(x)}(x),f(x))$. These smooth maps identify each slice with its level; for the empty band both sides are empty.
- On $A_b$, flow each point $x$ for time $-s\max(f(x)-a,0)$ as $s$ goes from zero to one. This is a strong deformation retraction onto $A_a$: above $a$ the height decreases to $a$, and on $A_a$ the flow time is always zero.
- Deduce that the inclusion $A_a\hookrightarrow A_b$ induces an isomorphism on singular homology in every degree, for example with rational coefficients. It is the inclusion itself, not just an abstract isomorphism of Betti numbers, that is identified this way.

## Depends on

- [Critical values of a smooth map](../sard-s-theorem/critical-values.md)
- [Riemannian gradient](../../riemannian-geometry/riemannian-gradient-and-hessian/riemannian-gradient.md)

## Proof depends on

- [Regular levels in local coordinates](../regular-level-sets/regular-level-set-local-graph.md)
- [Existence of a smooth Riemannian metric](../../riemannian-geometry/riemannian-metric-existence.md)
- [Smooth partitions of unity](../partition-of-unity-existence.md)
- [Pairing the gradient with a tangent vector](../../riemannian-geometry/riemannian-gradient-and-hessian/inner-riemannian-gradient.md)
- [Homology is invariant under weak homotopy equivalences](../../../Topology/algebraic-topology/singular-homology/weak-equivalence-homology-isomorphism.md)

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), M1 Orsay, 2025–26, §§6.3–6.4, Theorem 6.13, Proposition 6.14(8), Theorem 6.17 and its proof, pp. 228–230, 233–235. The course assumes compact sublevels; its cutoff construction on p. 235 uses just the compact regular band.
- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf), ENS, 2006–07, exercise E.89(1–2), pp. 118–119 (the open-band product for a compact manifold).
- Ralph L. Cohen, Kevin Iga and Paul Norbury, [*Topics in Morse Theory: Lecture Notes*](https://math.stanford.edu/~ralph/morsecourse/biglectures.pdf), 9 August 2006, §5.1, Theorem 5.1 and Corollary 5.2, pp. 33–35 (regular interval and extension over the lower sublevel).
- Tau Ceti Project, [Morse theory roadmap, §2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/MorseTheory/README.md#22-deformation-and-adapted-fields), compact-band deformation and its product form.
