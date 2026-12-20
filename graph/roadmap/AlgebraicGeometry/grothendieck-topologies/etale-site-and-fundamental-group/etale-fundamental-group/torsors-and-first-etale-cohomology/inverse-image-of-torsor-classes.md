# Inverse image of torsor classes

Let $g \colon Y \to X$ be a morphism of schemes, $R$ a ring and $M$ a sheaf of $R$-modules on the
small étale site $X_{\mathrm{et}}$. For an $M$-torsor $P$, the inverse image $g^{-1} P$ is a
$g^{-1} M$-torsor on $Y_{\mathrm{et}}$, and

$$g^*[P] = [g^{-1} P] \in \operatorname{Ext}^1(R, g^{-1} M),$$

for the pullback map $g^*$ with $c$ the identity of $g^{-1} M$. If $P$ is the torsor of a Galois
covering $V \to X$ with group $M$, then $g^{-1} P$ is the torsor of the Galois covering
$V \times_X Y \to Y$, with the induced action; so for $M$ constant, through the identification of
$g^{-1} M$ with the constant sheaf on $Y_{\mathrm{et}}$, the map $g^*$ sends the class of $V$ to the
class of $V \times_X Y$.

The inverse image of the extension $0 \to M \to E_P \to R \to 0$ attached to $P$ is the extension
attached to $g^{-1} P$, and $g^*$ is computed by applying the exact functor $g^{-1}$ to extensions.
The same holds for the inverse image along any morphism of sites given by a continuous and
cocontinuous functor, of which the inverse image along an isomorphism of schemes is a special case.

## Depends on

- [Pullback of étale cohomology along a morphism of schemes](pullback-of-etale-cohomology.md), for
  $g^{-1}$ and $g^*$
- [The class of a torsor](class-of-a-torsor.md), for $[P]$
- [The torsor of a Galois covering](torsor-of-a-galois-covering.md), for the torsor of $V$

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Lemma 59.36.2 (Tag 03Q1), item 4, $f^{-1} h_V = h_{X \times_Y V}$ for $V \to Y$ étale; Lemma
  21.4.3 (Tag 03AJ), the first paragraph of its proof.
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in Mathematics
  224, Springer, 1971; read in the annotated edition of the Société Mathématique de France
  (Documents Mathématiques 3, 2003), arXiv:math/0206203v2: Exposé XI, §4, p. 226 (Définition 4.1 is
  stable under base change) and p. 228 (the associated bundles are compatible with any base change
  $T \to S$).
