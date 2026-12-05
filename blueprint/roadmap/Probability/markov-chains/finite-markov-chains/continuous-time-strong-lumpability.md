# Strong lumpability in continuous time

Let $Q$ be a rate matrix on a finite nonempty set $S$, let $X$ be the canonical
finite-state chain with generator $Q$, and let $\varphi:S\to T$ be onto a finite
nonempty set. Put $V(x,a)=\mathbf 1_{\{\varphi(x)=a\}}$. If $QV=V\bar Q$
for a real matrix $\bar Q$ on $T$, then $\bar Q$ is a rate matrix and
$e^{uQ}V=Ve^{u\bar Q}$ for every $u\ge 0$.

For every initial law of $X$, $Y_t=\varphi(X_t)$ has the canonical finite-state
chain law with generator $\bar Q$ and the pushed-forward initial law. It is
Markov with respect to the natural filtration of $X$ and to its own. More
precisely, for every bounded $g:T\to\mathbb R$ and $0\le s\le t$, almost surely,

$$\mathbb E[g(Y_t)\mid\mathcal F_s^X]
  =(e^{(t-s)Q}Vg)(X_s)=(e^{(t-s)\bar Q}g)(Y_s),$$

and the same formula holds conditioning on $\mathcal F_s^Y$. Here
$\mathcal F_s^Z=\sigma(Z_r:0\le r\le s)$. For a nonsurjective map the
conclusion is on the image, with the generator restricted to that image if it
was given on a larger set.

## Depends on

- [Rate matrix](../finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Path of a continuous-time Markov chain](../finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Transition semigroup of a continuous-time Markov chain](../finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)
- [Natural filtration of a process](../../stochastic-calculus/blumenthal-zero-one-law/natural-filtration.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Fiber sums of a finite matrix quotient](finite-matrix-quotient-fiber-sums.md)

## Proof depends on

- [Intertwining passes to the exponential](../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/exp-mul-eq-mul-exp-of-mul-eq.md)
- [Conditional expectation of a finite-chain state function](../finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/conditional-expectation-of-finite-ctmc-state-function.md)
- [Tower property of conditional expectation](../../foundations/conditional-expectation/tower-property/tower-property.md)

## Proof

The quotient calculation gives the rate-matrix conditions. Apply exponential
intertwining to $uQ$, $u\bar Q$ and $V$. Apply the canonical chain's
conditional-expectation formula to $f=g\circ\varphi=Vg$. That formula holds
for the whole natural past: its proof inserts $s$ into each finite past grid,
uses the full finite-dimensional product law, and extends from past cylinders
to $\mathcal F_s^X$. A joint law for just the present and future states would
not suffice. Exponential intertwining makes the result a function of $Y_s$,
so the tower property gives the formula for
$\mathcal F_s^Y\subseteq\mathcal F_s^X$.

Applying this identity successively at ordered times gives the
finite-dimensional product laws of the chain with generator $\bar Q$. A map
between finite discrete spaces preserves right continuity and left limits, so
the image has the same law on the càdlàg path space with its coordinate
σ-field, which is determined by those finite-dimensional laws.

## Sources

- J. P. Tian and D. Kannan, *Lumpability and Commutativity of Markov Processes*,
  Stochastic Analysis and Applications 24 (2006), 685–702,
  [§2, Lemmas 2.7–2.8 and Theorems 2.10–2.11](https://people.nmsu.edu/jtian/publications/2006-3.pdf),
  for the quotient generator and semigroup. The filtration proof above uses
  the canonical path's full finite-dimensional product law.
