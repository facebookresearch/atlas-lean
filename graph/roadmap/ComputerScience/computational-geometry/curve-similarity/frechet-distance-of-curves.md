# Fréchet distance of curves

Let $E$ be a pseudometric space with distance $\operatorname{dist}$; the source's case is $E = \mathbb{R}^d$ with the Euclidean distance $\operatorname{dist}(x, y) = \|x - y\|$. A *curve* in $E$ is a continuous map $\pi : [0, 1] \to E$. A *reparameterization* ([Curve Reparameterization](curve-reparameterization.md)) is a continuous bijection $f : [0, 1] \to [0, 1]$ with $f(0) = 0$ and $f(1) = 1$. For curves $\pi, \sigma$ and reparameterizations $f, g$, the *leash length* ([Frechet Leash Length](frechet-leash-length.md); the source's height of the walk $(f, g)$) is

$$h_{\pi,\sigma}(f, g) = \max_{t \in [0,1]} \operatorname{dist}\big(\pi(f(t)), \sigma(g(t))\big),$$

and the *Fréchet distance* between $\pi$ and $\sigma$ is

$$d_F(\pi, \sigma) = \inf_{f, g} h_{\pi,\sigma}(f, g),$$

the infimum over all pairs of reparameterizations $f, g$, a nonempty set of leash lengths (it contains the leash length of the identity pair) bounded below by $0$.

## Remarks

The source's claims beyond the statement above. Har-Peled (Section 33.1.3) focuses on *polygonal* curves, those obtained by joining finitely many segments.

## Sources

- S. Har-Peled, *Geometric Approximation Algorithms*, revised online chapter "Fréchet distance: How to walk your dog" (Chapter 33), <https://sarielhp.org/book/chapters/frechet.pdf>: Section 33.1.3 and Definition 33.1.6 (reparameterizations, leash length $h_{\pi,\sigma}(f, g)$ and the Fréchet distance)
