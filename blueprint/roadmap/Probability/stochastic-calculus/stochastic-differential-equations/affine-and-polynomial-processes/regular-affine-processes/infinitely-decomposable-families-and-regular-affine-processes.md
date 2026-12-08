# Regular affine processes are exactly the infinitely decomposable Markov processes

Let $D = \mathbb{R}_+^m \times \mathbb{R}^n$, $D_\Delta = D \cup \{\Delta\}$, and let $\Omega$, $\mathcal F^0$ and $X$ be the canonical path space, σ-algebra and process of an
[affine Markov process](affine-markov-process.md). For $\omega, \omega' \in \Omega$ let $\omega + \omega'$ be the path $t \mapsto \omega(t) + \omega'(t)$, with the value $\Delta$ at every $t$ where
$\omega(t) = \Delta$ or $\omega'(t) = \Delta$; since $D$ is closed under addition this is a path in $D_\Delta$. With $f_u(\Delta) = 0$, this convention makes the transforms multiply under addition: $f_u(\omega(t) + \omega'(t)) = f_u(\omega(t))f_u(\omega'(t))$. For probability measures $P$, $Q$ on $(\Omega, \mathcal F^0)$ let $P * Q$ be the image of
$P \otimes Q$ under $(\omega, \omega') \mapsto \omega + \omega'$.

Call a family $(P^x)_{x \in D}$ of probability measures on $(\Omega, \mathcal F^0)$ with $P^x[X_0 = x] = 1$, under which $X$ is a Markov process with transition kernels $(p_t)$ on $D_\Delta$ as on
the affine Markov process page, a *Markov family*. It is *regular* if $p_s(x, \cdot) \to p_t(x, \cdot)$ weakly on $D$ as $s \to t$ for all $t$ and $x$, and the right derivative
$\partial_t^+\int f_u\,dp_t(x, \cdot)|_{t=0}$ exists for all $x \in D$ and $u \in \mathbb{C}_-^m \times i\mathbb{R}^n$ and is continuous at $u = 0$. A Markov family is *infinitely decomposable* if for every
$k \ge 1$ there is a regular Markov family $(P^{(k), x})_{x \in D}$ with

$$
P^{x^{(1)} + \dots + x^{(k)}} = P^{(k), x^{(1)}} * \dots * P^{(k), x^{(k)}}\qquad\text{for all } x^{(1)}, \dots, x^{(k)} \in D .
$$

Then a Markov family $(P^x)_{x \in D}$ is a [regular affine process](regular-affine-process.md) if and only if it is infinitely decomposable. (An infinitely decomposable family is
regular: take $k = 1$, so that $P^x = P^{(1), x}$.)

## Depends on

- [Affine Markov process](affine-markov-process.md)
- [Regular affine process](regular-affine-process.md)

## Proof depends on

- [Characterization of regular affine processes](characterization-of-regular-affine-processes.md)
- [Admissible parameters of an affine process](admissible-parameters-of-an-affine-process.md)

## Proof outline

The source proves this in its Section 10.3, following its reference [85], through its Lemma 10.3. A proof must establish, as pages of their own or derived arguments:

- the lemma: for regular Markov families $(P^{(i), x})$, $i = 1, 2, 3$, the identity $P^{(1), x} * P^{(2), \xi} = P^{(3), x + \xi}$ for all $x, \xi \in D$ holds if and only if every finite-dimensional
  transform $g^{(i)}(x)$ $= E^{(i), x}[\exp\sum_{l=0}^N\langle u^{(l)}, X_{t_l}\rangle]$, $u^{(l)} \in \mathbb{C}_-^m \times i\mathbb{R}^n$, has the form $\rho^{(i)}e^{\langle\psi, x\rangle}$ with a common $\psi \in \mathbb{C}^d$ and $\rho^{(1)}\rho^{(2)} = \rho^{(3)}$;
  this needs that $g = g^{(3)}/(g^{(1)}(0)g^{(2)}(0))$, which is measurable with $g(x)g(\xi) = g(x + \xi)$, is exponential when it vanishes nowhere on $D$ (the step named on the page
  [extension of the transform of an affine process](../affine-processes-are-regular/extension-of-the-transform-to-q.md)), and the case split according to whether the $g^{(i)}$ vanish;
- "only if": for parameters $(a, \alpha, b, \beta, c, \gamma, m, \mu)$, the parameters $(a/k, \alpha, b/k, \beta, c/k, \gamma, m/k, \mu)$ are admissible, the regular affine family they give by the linked
  characterization has exponents $\phi/k$ and $\psi$, and the Markov property gives the finite-dimensional transforms of both families in the form the lemma needs;
- "if": each $p_t(x, \cdot)$ is an infinitely divisible substochastic distribution, whose characteristic function vanishes nowhere on $\mathbb{R}^d$, so the lemma with $N = 0$ gives the
  affine form of $P_tf_u$; the fact on infinitely divisible distributions is not linked from this page.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Definition 2.14, Theorem 2.15 and Section 10.3 (Lemma 10.3 and the proof). Read in the publisher's open-access copy (Project Euclid).
