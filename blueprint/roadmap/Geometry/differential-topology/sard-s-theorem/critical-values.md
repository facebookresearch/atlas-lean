# Critical values of a map to Euclidean space

Let $M$ be a Hausdorff, second-countable
smooth manifold without boundary modelled on a finite-dimensional real normed space, and let
$f : M \to \mathbb{R}^n$ be a map. The set of critical values of $f$ is the image under $f$ of its
critical set, the set of points $x \in M$ at which the manifold derivative of $f$ at $x$ is not
surjective.

## A regular value need not lie in a band of regular values

This is a qualification of an inference, **not** a correction to the regular-band theorem.

Isolation of a Morse critical point is a statement in the source. Even if **all fibres are finite** and **no two critical points have the same height**, the critical heights need not form a closed set in the target. They can accumulate at a value whose fibre is one regular point.

Here is a connected one-dimensional example. On the open interval $M=(-1/4,\infty)$ set $g(t)=e^{-t}(2+\sin 2t)$. Put $f=g$ for $t\ge0$, and $f(t)=g(t)-3e^{4+1/t}$ for $t<0$. The correction is flat at zero. Its only purpose is to give the oscillating positive tail's limiting height, zero, a genuine regular preimage. The function is smooth and bounded below.

Write $\alpha=\arctan(1/2)$. The factorisation

$$
 g'(t)=-2e^{-t}\sin t\,(2\sin t+\cos t)
$$

shows that the critical points on the tail are exactly the maxima $k\pi$ for $k\ge0$ and the minima $k\pi-\alpha$ for $k\ge1$. All are simple zeros of the derivative. On $(-1/4,0)\subset(-\alpha,0)$, both $g$ and the negative correction are strictly increasing with positive derivative. At the left end the limiting value of $f$ is $g(-1/4)-3<0$; at zero its value is 2. Thus $f^{-1}(0)$ is a singleton and its point is regular.

The maximum and minimum heights are respectively $A_k=2e^{-k\pi}$ and $B_k=(6/5)e^{\alpha-k\pi}$. For $k\ge1$, $A_k>B_k>A_{k+1}$: the first inequality follows by strict increase from the minimum to its following maximum; the second follows from $6/5>2e^{-\pi}$. Hence the heights are all distinct and converge to zero. For each positive height the far tail lies strictly below it; on the remaining bounded part there are only finitely many monotonicity intervals. Nonpositive heights have at most one preimage. Every fibre is therefore finite, but no neighbourhood of zero consists of regular values. In fact the preimage of every closed height interval with zero in its interior contains a whole far tail and is noncompact.

The useful positive test is **compactness over an interval**, not compactness over its middle point. For a $C^1$ real-valued function, if $f^{-1}([a-\delta,a+\delta])$ is compact for some $\delta>0$, its intersection with the closed critical set has compact image. If $a$ is regular, this image misses $a$, so a smaller interval contains no critical value. For a Morse function the same compact set contains only finitely many critical points because those points are isolated. Neither argument requires globally distinct critical heights. It is now legitimate, at the regularity of Theorem 6.17, to use normalised gradient transport on the smaller compact band.

## References for the regular-value example

- Frédéric Paulin, [*Topological Introduction to Geometry*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=217), pp. 217–220 and [224–225](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=224) (Morse points and critical heights); [pp. 233–235](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=233) (Theorem 6.17, regular bands); [p. 270, n. 148](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=270) (the collar application).
