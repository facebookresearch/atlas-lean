# Regular affine process

An [affine Markov process](affine-markov-process.md) $(X, (P^x)_{x \in D})$ with semigroup $(P_t)$ is *stochastically
continuous* if $p_s(x, \cdot) \to p_t(x, \cdot)$ weakly on $D$ as $s \to t$, that is, $\int f\,dp_s(x, \cdot) \to \int f\,dp_t(x, \cdot)$ for every bounded
continuous $f : D \to \mathbb{R}$, for every $t \ge 0$ and $x \in D$. It is *regular* if it is
stochastically continuous and the right-hand derivative $\partial_t^+P_tf_u(x)|_{t=0}$ exists for all $x \in D$ and
$u \in \mathbb{C}_-^m \times i\mathbb{R}^n$ and is continuous at $u = 0$ for all $x \in D$. A *regular affine process* is an affine process that is regular.

## Depends on

- [Affine Markov process](affine-markov-process.md)

## Proof depends on

None. This page is a definition; it asserts nothing that needs a proof.

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *The Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Definitions 2.4 and 2.5. The source's equivalence of stochastic continuity with continuity of $\phi$ and $\psi$ in $t$ uses Lévy's continuity theorem on $\mathbb{R}^d$ and is not stated here.
