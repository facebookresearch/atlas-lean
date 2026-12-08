# Zero-framed knot trace and the trace embedding lemma for smooth sliceness

By the trace embedding lemma, a smooth knot $K \subset S^3$ is smoothly slice if and only if its zero-framed trace $X_0(K)$ embeds smoothly in $S^4$, so knots with diffeomorphic zero-framed traces are simultaneously smoothly slice or non-slice.

For an oriented smooth knot $K \subset S^3 = \partial B^4$, the *zero-framed knot trace* $X_0(K)$ is the compact smooth oriented $4$-manifold with boundary $S^3_0(K)$ obtained by attaching a $4$-dimensional $2$-handle $D^2 \times D^2$ to $B^4$ along $K \subset \partial B^4$ with Seifert (zero) framing:

$$
X_0(K) = B^4 \cup_{K, 0} h^2.
$$

**Theorem (Trace embedding lemma; Akbulut 1977; Piccirillo 2020, Lemma 2.1).** Let $K, K' \subset S^3$ be smooth oriented knots.

1. $K$ is smoothly slice ($g_4(K) = 0$) if and only if $X_0(K)$ admits a smooth embedding into $S^4$.
2. Consequently, if $X_0(K)$ and $X_0(K')$ are diffeomorphic (preserving orientation), then $K$ is smoothly slice if and only if $K'$ is smoothly slice.

By contrast, diffeomorphic zero-framed traces do not preserve positive slice genus in general: the minimal genus of a smoothly embedded surface generating $H_2(X_0(K); \mathbb{Z}) \cong \mathbb{Z}$ is the *$0$-shake genus* $g_s^0(K) \le g_4(K)$, which is invariant under trace diffeomorphism but can be strictly smaller than $g_4(K)$ (Piccirillo 2019).

## Depends on

- [Smooth four-ball slice genus of a knot](smooth-four-ball-slice-genus.md)
- [Smoothly slice (smooth knot version)](../knots-links-and-ambient-isotopy/smoothly-slice.md)

## Proof depends on

- [Smooth four-ball slice genus of a knot](smooth-four-ball-slice-genus.md)
- [Smoothly slice (smooth knot version)](../knots-links-and-ambient-isotopy/smoothly-slice.md)

## Expansion

Decompose into: (1) smooth $4$-manifold handlebody attachments and Seifert $0$-framing of a knot $K \subset \partial B^4$; (2) constructing a smooth embedding $X_0(K) \hookrightarrow S^4$ from a smooth slice disk $D \subset B^4$ by gluing the $2$-handle along a tubular neighborhood of $D$ in the complementary $4$-ball of $S^4 = B^4_+ \cup_{S^3} B^4_-$; (3) the converse direction: given a smooth embedding $X_0(K) \hookrightarrow S^4$, removing the open $4$-ball $B^4 \subset X_0(K)$ leaves the $2$-handle core $D^2 \times \{0\}$ as a smooth slice disk for $K$ inside the complementary $4$-ball $S^4 \setminus \operatorname{int}(B^4) \cong B^4$; and (4) deducing trace-equivalence invariance of smooth sliceness.

## Sources

- S. Akbulut, *On 2-dimensional homology classes of 4-manifolds*, Math. Proc. Cambridge Philos. Soc. 82 (1977), no. 1, 99-106, [doi:10.1017/S0305004100053718](https://doi.org/10.1017/S0305004100053718).
- L. Piccirillo, *Shake genus and slice genus*, Geom. Topol. 23 (2019), no. 5, 2665-2684, [doi:10.2140/gt.2019.23.2665](https://doi.org/10.2140/gt.2019.23.2665).
- L. Piccirillo, *The Conway knot is not slice*, Ann. of Math. (2) 191 (2020), no. 2, 581-591, Section 2, Lemma 2.1, [doi:10.4007/annals.2020.191.2.5](https://doi.org/10.4007/annals.2020.191.2.5).
- R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, Graduate Studies in Mathematics 20, Amer. Math. Soc. (1999), Chapter 4 and Chapter 5, [doi:10.1090/gsm/020](https://doi.org/10.1090/gsm/020).
