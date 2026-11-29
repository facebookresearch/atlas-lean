# Wedge duality from a finite smooth cover

On an oriented manifold, one compactly supported factor suffices to integrate a wedge product. The ordinary factor restricts to open sets; the compact factor extends from them by zero. These opposite directions explain why the two cohomologies pair. Write $H^k$ and $H_c^k$ for ordinary and compactly supported real de Rham cohomology on smooth Hausdorff second-countable manifolds without boundary, of dimension $n\ge1$.

## Expansion

- **Pairing on classes.** On oriented $M$ define $P_M^k[\alpha]([\beta])=\int_M\alpha\wedge\beta$ for closed $\alpha$ of degree $k$ and compactly supported closed $\beta$ of degree $n-k$. This descends in each variable: changing a representative by a permitted coboundary changes the integrand by the derivative of a compactly supported form, up to the Leibniz sign. Its integral is zero by boundaryless Stokes.
- **Restriction and extension are adjoint.** For oriented open $A\subset M$ with the induced orientation, $\langle\alpha|_A,b\rangle_A=\langle\alpha,e_{A,M}b\rangle_M$. Thus ordinary restrictions from $M=U\cup V$ are adjoint to the compact extension-sum; ordinary difference on $O=U\cap V$ is adjoint to the compact signed pair of extensions.
- **Connecting maps.** If $\theta$ is closed of degree $k-1$ on $O$, lift it as $\eta_U|_O-\eta_V|_O$; the $d\eta$'s glue to represent $\delta_o[\theta]$. Split closed $\beta$ of compact support and degree $n-k$ as the extension-sum of $b_U,b_V$; $db_U|_O=-db_V|_O$ represents $\delta_c[\beta]$. Integrating $d(\eta_i\wedge b_i)$ on each open gives $\langle\delta_o[\theta],[\beta]\rangle_M=(-1)^k\langle[\theta],\delta_c[\beta]\rangle_O$. Here the ordinary factor always comes first.
- **Finite-cover duality.** Suppose $M$ is oriented and has a finite open cover in which every nonempty intersection of one or more members is **diffeomorphic** to $\mathbb R^n$. Then $P_M^k:H^k(M)\to (H_c^{n-k}(M))^*$ is an isomorphism for $0\le k\le n$, and the groups are finite dimensional. On one chart pair the ordinary constants with the compact unit-integral class; the other degrees vanish. Adjoining one set to the previous union gives an overlap covered by the earlier sets intersected with it, again a shorter such cover. Apply exactness and the five lemma to ordinary Mayer–Vietoris and the dual of its compact counterpart, multiplying the dual connecting arrow by the displayed sign. The same induction gives finiteness. If $M$ is also compact, $H_c=H$, so complementary Betti numbers agree and their alternating sum vanishes in odd dimension.
- **Top degree without a finite-cover assumption.** On any connected oriented $M$, integration gives $H_c^n(M)\cong\mathbb R$. Split a compact top form by a locally finite partition on oriented coordinate balls: only finitely many terms meet its support. On each ball its piece differs from its integral times a unit-integral bump by a derivative with compact primitive. Unit bumps in two overlapping balls represent the same global class by comparison with a bump inside their overlap and extension of the primitives by zero. Joining balls along a path transports every piece to a multiple of one class; integration sends that class to one.
- **The untwisted nonorientable case.** For connected nonorientable $M$, $H_c^n(M)=0$. Its orientation double cover is connected, oriented and proper over $M$. The pullback of a compact top form is invariant under the orientation-reversing deck involution, hence has integral zero. The preceding top-degree computation gives a compact primitive even when the cover is noncompact. Averaging this primitive with its deck pullback yields an invariant compact primitive; it descends in covering charts and its support projects into a compact set. The descended primitive differentiates to the original form since covering pullback is injective.

## Depends on

- [Proper pullback, extension by zero and the compact connecting map](proper-pullback-and-gluing-by-zero.md)
- [The compact Euclidean class measured by its integral](line-integration-and-local-classes.md)

## Proof depends on

- [Existence of subordinate smooth partitions of unity](../partition-of-unity-existence.md)
- [The five lemma for exact rows of groups](../../../Algebra/not-yet-classified/exactness-transport/original-grp-cat-five-lemma.md), applied to the underlying additive groups of the two cohomology sequences.

## Sources

- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf), ENS, 2006–07, pp. 236–237 (Euclidean ordinary cohomology and Th. 6.19 on ordinary Mayer–Vietoris), p. 258 (Cor. 6.41 on compactly supported exact top forms), and §6.5, Prop. 6.50, Th. 6.51 and consequences 6.52–6.55, pp. 265–268. The finite-cover statement here uses smooth Euclidean intersections, rather than passing from a homeomorphism to a smooth computation.
- Frédéric Paulin, [*Variétés différentielles et formes différentielles*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/polyPaulin2018.pdf), Paris-Saclay, 2018–19, §4.5, Th. 4.51 and Prop. 4.55, pp. 124–126.
- Lorenzo Sadun, [*Notes on Differential Forms*](https://arxiv.org/pdf/1604.07862v1), ch. 6, §§2–3, pp. 52–55: comparison of bumps along overlapping charts in the compact case and a sketch of the duality argument. In the top-degree argument above compactness is needed only for the support being split.
- Tau Ceti Project, [differential geometry roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md), §§7.3–7.4 and 9.1–9.3, especially the coordinate-ball and orientation-cover arguments of §9.2.
