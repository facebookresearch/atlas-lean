# Test-function convergence of reflected-kernel Riemann sums

**Lemma (Dyatlov, §6.2.1, proof of Lemma 6.8, (6.22)–(6.23), p. 72).** Let $n\ge 1$ and let $k\in C_c^\infty(\mathbb R^n)$ have integral one and support in the closed unit ball. Fix $\varepsilon>0$, put $k_\varepsilon(z)=\varepsilon^{-n}k(z/\varepsilon)$, and take $h\in C_c^\infty(\mathbb R^n;\mathbb C)$. For $\delta>0$ define the finite sum

$$
R_\delta(y)=\delta^n\sum_{a\in\delta\mathbb Z^n}k_\varepsilon(a-y)h(a).
$$

Then $h_\varepsilon(y)=\int_{\mathbb R^n}k_\varepsilon(x-y)h(x)\,dx$ is a test function and $R_\delta\to h_\varepsilon$ in the test-function topology as $\delta\to0^+$: the functions have a common compact support bound, and every derivative converges uniformly in $y$.

## Proof

The sums and the integral vanish outside the compact set $K=\{x-z:x\in\operatorname{supp}h,\ z\in\operatorname{supp}k_\varepsilon\}$. The integral is smooth by differentiation under the integral over the fixed compact support of $h$. For each derivative multi-index $\alpha$, put $F_\alpha(x,y)=h(x)\partial_y^\alpha[k_\varepsilon(x-y)]$. Then $\partial_y^\alpha h_\varepsilon$ is the integral of $F_\alpha$ in $x$, and $\partial_y^\alpha R_\delta$ is the integral of the step function that takes the value $F_\alpha(a,y)$ on the cube $a+[0,\delta)^n$.

For $0<\delta\le 1$, the integrand and the step function vanish in the $x$ variable outside a single compact box containing $\operatorname{supp}h+[0,1]^n$. The function $F_\alpha$ is continuous and supported in $\operatorname{supp}h\times K$, so it is uniformly continuous. In each cube the sampling point is at distance at most $\sqrt n\,\delta$ from $x$. Thus the difference between the integrand and its step approximation tends uniformly to zero in both variables. Integrating over the fixed box gives uniform convergence in $y$ for this derivative. This holds for every $\alpha$.

## Depends on

- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md)

## Sources

- Semyon Dyatlov, [*Lecture notes for 18.155: distributions, elliptic regularity, and applications to PDEs*](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=72), 1 December 2026, §6.2.1, (6.17) and (6.19), p. 71; proof of Lemma 6.8, step 2, (6.22)–(6.23), p. 72.
