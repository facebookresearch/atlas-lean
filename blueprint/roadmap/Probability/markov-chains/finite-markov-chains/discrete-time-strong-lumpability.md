# Strong lumpability in discrete time

Let $X=(X_n)$ be a Markov chain on a finite nonempty set $S$ with stochastic
matrix $P$, relative to a filtration $(\mathcal F_n)$, and let
$\varphi:S\to T$ be onto a finite nonempty set. Put
$V(x,a)=\mathbf 1_{\{\varphi(x)=a\}}$. If $PV=V\bar P$ for a real matrix
$\bar P$ on $T$, then $\bar P$ is stochastic and $Y_n=\varphi(X_n)$ is a
Markov chain with transition matrix $\bar P$, both relative to
$(\mathcal F_n)$ and relative to its own natural filtration
$\mathcal F_n^Y=\sigma(Y_0,\dots,Y_n)$. For every initial law of $X$, the
initial law of $Y$ is its pushforward under $\varphi$ and the same $\bar P$
works. For a nonsurjective map the conclusion is on the image, with the
quotient matrix restricted to that image if it was given on a larger set.

## Depends on

- [Finite-state Markov chain with a given transition matrix](is-finite-markov-chain.md)
- [Stochastic matrix](../kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Fiber sums of a finite matrix quotient](finite-matrix-quotient-fiber-sums.md)

## Proof depends on

- [One-step Markov property for finite-state events](cond-exp-indicator.md)
- [Tower property of conditional expectation](../../foundations/conditional-expectation/tower-property/tower-property.md)

## Proof

The quotient calculation gives the entries and stochasticity of $\bar P$.
Equivalently, if the block-transition sums are given and constant on each
fiber, they specify this unique matrix. The event $Y_{n+1}=b$ is the event
$X_{n+1}\in\varphi^{-1}(b)$, so the original chain's one-step Markov property
gives, almost surely,

$$\mathbb P(Y_{n+1}=b\mid\mathcal F_n)
  =\sum_{\varphi(y)=b}P(X_n,y)=\bar P(Y_n,b).$$

The projected chain is adapted to $(\mathcal F_n)$. The right-hand side is
also measurable for $\mathcal F_n^Y\subseteq\mathcal F_n$, so the tower
property gives the same formula with $\mathcal F_n^Y$ on the left. The
calculation does not use the initial law.

## Sources

- J. P. Tian and D. Kannan, *Lumpability and Commutativity of Markov Processes*,
  Stochastic Analysis and Applications 24 (2006), 685–702,
  [§2, Definition 2.2 and Theorems 2.3 and 2.5](https://people.nmsu.edu/jtian/publications/2006-3.pdf),
  presenting the Kemeny–Snell criterion. The conditional-expectation proof
  above states explicitly which filtrations the one-step identity holds for.
