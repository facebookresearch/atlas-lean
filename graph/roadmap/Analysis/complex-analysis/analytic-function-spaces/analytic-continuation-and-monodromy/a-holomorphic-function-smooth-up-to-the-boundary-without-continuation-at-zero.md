# A holomorphic function smooth up to the boundary without continuation at zero

Let $H=\{z\in\mathbb C:\operatorname{Re}z>0\}$, and choose the holomorphic square root $g$ on $H$ with $g(1)=1$. Then

$$f(z)=\exp\!\left(-\frac{1}{g(z)}\right)$$

is holomorphic on $H$ and extends smoothly, in the real variables, to the closed half-plane. Despite this smoothness, there is no neighborhood $V$ of $0$ and no holomorphic function on $V$ agreeing with $f$ on $V\cap H$.

## Depends on

- [Holomorphic function element](holomorphic-function-element.md): continuation through zero would in particular give a holomorphic function on a disc about zero agreeing with the original function on the inner side.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smoothness up to the boundary is real differentiability of every order within the closed half-plane, with continuous derivatives there.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy is complex differentiability on the open domain; a square root here means a holomorphic $g$ with $g(z)^2=z$.

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): write $u=1/g=\exp(-\operatorname{Log}(z)/2)$. This formula is holomorphic near every nonzero point of the closed half-plane. For $z=|z|e^{i\theta}$ there, $|\theta|\le\pi/2$, so $|u|=|z|^{-1/2}$ and $\operatorname{Re}u\ge |u|/\sqrt2$. Thus the decay estimate below holds also along the imaginary axis.
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): $u^2=1/z$ gives $u^{\prime}=-u^3/2$. Inductively $f^{(k)}=P_k(u)e^{-u}$ with $P_0=1$ and $P_{k+1}(u)=u^3(P_k(u)-P_k^{\prime}(u))/2$. To bound the exponential, for real $a$ the squared modulus of $e^{a+it}$ has derivative $2\operatorname{Re}(i|e^{a+it}|^2)=0$ in $t$. Hence $|e^{-u}|=e^{-\operatorname{Re}u}$.
- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): as $s=|u|\to\infty$, $s^d e^{-s/\sqrt2}\to0$ for every integer $d\ge0$: bound $e^{s/\sqrt2}$ below by its term of degree $d+1$. Consequently each $f^{(k)}$ is $o(|z|^N)$ at zero for every $N\ge0$. Off zero each mixed real partial with $a$ derivatives in $x$ and $b$ in $y$ is $i^b f^{(a+b)}$. Set these partials to zero at the origin. They are continuous there, and each is $o(|z|)$, so its next derivative within the closed half-plane at zero is again zero. Induction gives real smoothness there.
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md): a holomorphic continuation on a disc about zero would be its convergent power series on a smaller disc. Along positive $x$ it equals $e^{-1/\sqrt{x}}>0$, so some coefficient must be nonzero. If the first nonzero coefficient has degree $d$, division by $x^d$ must give a nonzero limit there, contrary to $f(x)=o(x^d)$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=223), v1.10 (November 5, 2026), §10.1, Exercise 10.1.6(a)–(d) and the sentence following it, printed p. 223. Lebl specifies the branch, the function, smooth extension to the closed half-plane and failure of holomorphic extension at zero. The verification is posed as an exercise; part (d) hints at estimating the real partial derivatives.
