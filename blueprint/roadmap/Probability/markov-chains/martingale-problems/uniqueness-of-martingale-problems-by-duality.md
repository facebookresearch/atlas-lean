# Uniqueness for martingale problems by duality

Let $(E,\mathcal E)$ and $(F,\mathcal G)$ be measurable spaces. Suppose $H:E\times F\to\mathbb R$ is bounded and $\mathcal E\otimes\mathcal G$-measurable. Its sections $H(\cdot,y)$ are **measure-determining**: if two probability measures on $E$ integrate every such section to the same value, they are equal. Fix one Markov family $(Y,(\mathbb P^y)_{y\in F})$ on $F$, started at $y$ under $\mathbb P^y$, before choosing any solution.

Assume that for every probability law $\mu$ on $E$, every solution $X$ of the [$(A,\mu)$ martingale problem](martingale-problems-generic-definition.md) in the class under consideration satisfies, for all $t\ge 0$ and $y\in F$,

$$
\mathbb E[H(X_t,y)] = \int_E \mathbb E^y[H(x,Y_t)]\,\mu(dx).
$$

Then any two such solutions with initial law $\mu$ have the same one-time laws. This conclusion uses only the measurable structures. For the finite-dimensional conclusion, take the setting of the martingale-problem lemma: $E$ is a metric space with its Borel $\sigma$-field $\mathcal E$, $A$ consists of pairs $(f,g)$ of bounded measurable functions (for an operator, $g=Af$), and solutions are in the same specified continuous or càdlàg path class, with the adaptedness and measurability required for the compensated time integrals. Use this class for every initial law. It is preserved by deterministic time shifts and its almost-sure path condition is preserved by absolutely continuous changes of probability. In this setting the solutions also have the same finite-dimensional distributions, on $(E^n,\mathcal E^{\otimes n})$ for each $n$.

## Proof

**What the dual fixes.** Fix $t,y$ and write $(\Omega,\mathcal A,\mathbb P^y)$ for the dual probability space. The map $(x,\omega)\mapsto(x,Y_t(\omega))$ pulls a measurable rectangle $C\times D$ back to $C\times Y_t^{-1}(D)$. Since the rectangles generate $\mathcal E\otimes\mathcal G$, this map is measurable. Thus $h(x,\omega)=H(x,Y_t(\omega))$ is $\mathcal E\otimes\mathcal A$-measurable. Each section is measurable by fixing one coordinate, and $|h|\le M$ for a common finite bound $M$.

In particular the section integral is measurable in $x$, not just defined separately for each $x$. Indeed, for $S\in\mathcal E\otimes\mathcal A$ write $S_x=\{\omega:(x,\omega)\in S\}$. For $S=C\times B$, the function $x\mapsto\mathbb P^y(S_x)$ is $\mathbf 1_C(x)\mathbb P^y(B)$. The sets for which this function is measurable include the whole product and are closed under complements and countable disjoint unions: their section probabilities are respectively $1-\mathbb P^y(S_x)$ and sums of section probabilities. The $\pi$–$\lambda$ theorem therefore gives the assertion for all product-measurable $S$. Apply it to simple functions by linearity and to $h^+$ and $h^-$ by increasing simple approximation and monotone convergence. Subtracting gives a measurable function

$$
k_{t,y}(x)=\int_\Omega h(x,\omega)\,\mathbb P^y(d\omega)
            =\int_F H(x,z)\,Q_t(y,dz),\qquad Q_t(y,\cdot)=\mathcal L_{\mathbb P^y}(Y_t).
$$

Every section is integrable, $|k_{t,y}|\le M$, and $\int |h|\,d(\mu\otimes\mathbb P^y)\le M$ since the product is a probability measure. The [product-integral formula](../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md) gives $\int_E k_{t,y}\,d\mu=\int h\,d(\mu\otimes\mathbb P^y)$. No coupling with $X$ is needed. For two solutions $X,X'$ from $\mu$, the assumed identity thus equates the integrals of $H(\cdot,y)$ under their time-$t$ laws to the **same** number $\int_E k_{t,y}\,d\mu$. This holds for every $y$, so the laws coincide. Nothing in the argument restricted $\mu$.

**Why every initial law matters.** Apply the [one-time-to-finite-dimensional lemma](from-one-time-marginal-uniqueness-to-fdd-uniquen.md) in the path class above. To see which initial laws it uses, suppose the joint laws through $s=t_j$ agree, for $t_1<\cdots<t_j<t_{j+1}$. Let $Z$ indicate a past rectangle $\{X_{t_i}\in C_i,\ 1\le i\le j\}$, and use the same sets for $X'$. Its probability $p$ is common. If $p=0$, every extension of the rectangle has probability zero. Otherwise weight each solution's law on its probability space by $Z/p$ and shift time by $s$. The new initial law is $\nu(C)=\mathbb E[Z\mathbf 1_C(X_s)]/p$, the same for both by the joint-law hypothesis.

The shifted process is still a solution: for $(f,g)\in A$, put $M_t=f(X_t)-f(X_0)-\int_0^t g(X_r)\,dr$. Its shifted compensated increment from $u$ to $v$ is $M_{s+v}-M_{s+u}$. Against any bounded $\mathcal F_{s+u}$-measurable test $V$ its weighted expectation is $\mathbb E[(M_{s+v}-M_{s+u})ZV]/p=0$, since $Z$ is $\mathcal F_s$-measurable. The density is bounded, so integrability is preserved; the shift and weighting preserve the path condition. One-time uniqueness **from $\nu$**, at lag $t_{j+1}-s$, now gives equal last-coordinate probabilities under the two weighted laws. Multiplying by $p$ proves agreement on the extended rectangle. Starting with the one-time result and inducting gives equality on all rectangles; they determine probability measures on the finite product $\sigma$-field. Reordering or repeating coordinates also preserves equality. This does not require identifying that $\sigma$-field with the full Borel field of a nonseparable product, or asserting uniqueness on an arbitrary path-space $\sigma$-field.

## Why a different dual for each solution fails

On $E=F=\{0,1\}$ with all subsets measurable, take $H(x,y)=\mathbf 1_{\{x=y\}}$. Its two sections read off the two point masses. For a chain whose transition matrices $P_t$ are symmetric, duality with itself at deterministic starts reads $P_t(x,y)=P_t(y,x)$; integrating in $x$ gives the identity for any start law. Consider the constant chain and the chain that changes state at each jump of a rate-$\lambda>0$ Poisson process. Both are càdlàg solutions of the same martingale problem with only constant tests and $A c=0$: every compensated process is zero. Both transition matrices are symmetric. But from $0$ the constant chain has mass zero at $1$, while the flipping chain is at $1$ exactly when its jump count $N_t$ is odd. Since $\mathbb E[(-1)^{N_t}]=e^{-2\lambda t}$, that mass is $(1-e^{-2\lambda t})/2$. Thus allowing each solution its own dual gives no uniqueness. With a fixed dual, the identity instead prescribes each mass as $\int Q_t(y,\{x\})\,\mu(dx)$.

The same example separates one-time and joint information at a single start law. Start both chains uniformly: they remain uniform at every time, yet for $t>0$ the probability that $X_t=X_0$ is $1$ for the constant chain and $(1+e^{-2\lambda t})/2$ for the flipping chain. Weighting by $\mathbf 1_{\{X_0=0\}}$ changes the uniform initial law to $\delta_0$, precisely where their marginals differ.

## Depends on

- [Martingale problems](martingale-problems-generic-definition.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Product integral as an iterated integral](../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Approximation of nonnegative measurable functions by simple functions](../../../MeasureTheory/integration/approximation-by-simple-functions/exists-monotone-tendsto.md)
- [Monotone convergence theorem](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Uniqueness of one-time marginals implies uniqueness of finite-dimensional distributions for martingale problems](from-one-time-marginal-uniqueness-to-fdd-uniquen.md)

## Expansion

The source question is which result in Chapter 4 gives the duality criterion in this form: does it assume the expectation identity for all initial laws, or obtain it under additional hypotheses? The criterion above takes the identity as a hypothesis; it neither constructs a solution nor deduces the identity from generators.

## Sources

- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658), Wiley (1986), Chapter 4 (duality; chapter-level reference).
