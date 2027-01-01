# Disc compactness gives harmonic comparison for the directional negative logarithm

**Lemma (Lebl, §2.5, proof of Theorem 2.5.6(iv) ⇒ (i), pp. 92–93).** Let $U\subsetneq\mathbb C^n$ be a domain in which a family of closed analytic discs lying in $U$ has relatively compact union of full images whenever the union of its boundary images is relatively compact in $U$. Let $\Delta\subset\mathbb C$ be an open disc with $a+b\xi\in U$ for all $\xi\in\overline\Delta$, where $a,b\in\mathbb C^n$. Fix a Euclidean unit vector $c$, and let $u:\overline\Delta\to\mathbb R$ be continuous on $\overline\Delta$ and harmonic on $\Delta$. If $-\log\rho_c(a+b\xi)\le u(\xi)$ for all $\xi\in\partial\Delta$, then the inequality holds on $\overline\Delta$. Here $\rho_c$ is the directional disc radius and $-\log(+\infty)=-\infty$.

## Proof

By harmonic approximation from above, it suffices to treat $u$ harmonic on a neighborhood of $\overline\Delta$. On a slightly larger disc write $u=\operatorname{Re} f$ for a holomorphic function $f$. For a complex parameter $t$ with $|t|<1$, set

$$
\phi_t(\xi)=a+b\xi+t e^{-f(\xi)}c.
$$

At each $\xi\in\partial\Delta$, the boundary inequality gives $\rho_c(a+b\xi)\ge e^{-u(\xi)}=|e^{-f(\xi)}|$. Hence $\phi_t(\partial\Delta)\subset U$ for $|t|<1$. For any $0<R<1$, the boundary images for $|t|\le R$ together form a compact subset of $U$, by joint continuity on the product of the closed parameter disc and $\partial\Delta$.

The full image $\phi_0(\overline\Delta)$ is compact in $U$, so the full images remain in $U$ for all sufficiently small $|t|$. Let $R_*$ be the supremum of radii $R\in(0,1)$ for which all full images with $|t|<R$ lie in $U$. If $R_*<1$, the discs with $|t|<R_*$ lie in $U$ and their boundary images are contained in the compact boundary union for $|t|\le R_*$. A constant $\phi_t$ is not a closed analytic disc, but its full image equals its boundary image, a point of that compact boundary union. For the nonconstant maps, composed with an affine bijection from the closed unit disc onto $\overline\Delta$, disc compactness makes the union of their full images relatively compact in $U$. So the union of all these full images is relatively compact in $U$. Its compact closure contains the full images at $|t|=R_*$ by continuity. Joint continuity and compactness then keep the full images in $U$ up to a strictly larger parameter radius below $1$, contradicting the supremum. Thus $R_*=1$.

For every $\xi\in\overline\Delta$, the values of $t e^{-f(\xi)}$ for $|t|<1$ fill the open scalar disc of radius $e^{-u(\xi)}$. The inclusion of all the full images in $U$ therefore gives $\rho_c(a+b\xi)\ge e^{-u(\xi)}$, which is the desired comparison.

## Depends on

- [Closed analytic discs and the compactness condition for their images](closed-analytic-discs.md)
- [Directional disc radius](directional-disc-radius.md)
- [Real logarithm](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Harmonic comparison functions admit majorants harmonic past the disc boundary](harmonic-majorants-past-the-disc-boundary.md)

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*, v4.5, §2.5, proof of Theorem 2.5.6(iv) ⇒ (i), pp. 92–93](https://www.jirka.org/scv/scv.pdf#page=92), especially the deformation and compactness argument on p. 93.
- Jiří Lebl, [*Tasty Bits of Several Complex Variables*, v4.5, §2.4, p. 79](https://www.jirka.org/scv/scv.pdf#page=79), paragraph following Exercise 2.4.3, for the holomorphic real-part representation on simply connected domains; [Exercise 2.4.13, p. 82](https://www.jirka.org/scv/scv.pdf#page=82) for the harmonic comparison reduction.
