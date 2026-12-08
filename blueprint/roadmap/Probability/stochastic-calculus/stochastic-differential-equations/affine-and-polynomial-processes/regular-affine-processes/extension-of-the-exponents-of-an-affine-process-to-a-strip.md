# Extension of the exponents of an affine process to a strip

Let $X$ be an [affine Markov process](affine-markov-process.md) on $D = \mathbb{R}_+^m \times \mathbb{R}^n$ with transition kernels $p_t$, semigroup $(P_t)$ and exponents $\phi$, $\psi$,
let $\pi, \rho \in \mathbb{R}_+^d$,

$$
V = \{q \in \mathbb{R}^d : -\pi_l \le q_l \le \rho_l \text{ for } l = 1, \dots, d\}
$$

and $S = \{u \in \mathbb{C}^d : \mathrm{Re}\,u \in V\}$, which contains $i\mathbb{R}^d$. Fix $t \ge 0$ and
suppose that $\int_De^{\langle q, \xi\rangle}\,p_t(x, d\xi) < \infty$ for all $q \in V$ and $x \in D$. Then $\mathcal O(t) = \{u \in S : P_tf_u(0) \ne 0\}$ is open in $S$, and for every simply connected set
$\mathcal V$ with $i\mathbb{R}^d \subseteq \mathcal V \subseteq \mathcal O(t)$ there is a unique continuous extension of $\phi(t, \cdot)$ and $\psi(t, \cdot)$ to $\mathcal V$ with
$P_tf_u(x) = e^{\phi(t, u) + \langle\psi(t, u), x\rangle}$ for all $x \in D$ and $u \in \mathcal V$.

## Depends on

- [Affine Markov process](affine-markov-process.md)

## Proof depends on

- [Exponential moments of a finite measure are holomorphic on a strip](exponential-moments-of-a-finite-measure-on-a-strip.md)

## Proof outline

The source proves this as Lemma 3.2, from the continuity of $u \mapsto P_tf_u(0)$ on $S$ by dominated convergence and the arguments of
Lemmas 3.1 and A.2. A proof must establish:

- continuity of $u \mapsto P_tf_u(x)$ on $S$, by dominated convergence with the bound $|f_u(\xi)| \le \sum e^{\langle c, \xi\rangle}$ over the vertices $c$ of $V$, so that $\mathcal O(t)$ is open;
- the product identity $P_tf_u(x)P_tf_u(\xi) = P_tf_u(x + \xi)P_tf_u(0)$ on $S$, from $i\mathbb{R}^d$, for which the page on [exponential moments of a finite measure](exponential-moments-of-a-finite-measure-on-a-strip.md) gives
  holomorphy in the interior of $S$; $S$ may have empty interior in some coordinates, where $\pi_l = \rho_l = 0$;
- a continuous logarithm of $P_tf_u(0)$ on the simply connected $\mathcal V$, normalized on $i\mathbb{R}^d$;
- the two Cauchy-equation steps named on the page [extension of the transform of an affine process](../affine-processes-are-regular/extension-of-the-transform-to-q.md), with
  $x \mapsto e^{-\phi(t, u)}P_tf_u(x)$ in place of the normalized transform there.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Section 3, Lemma 3.2 and its proof. Read in the publisher's open-access copy (Project Euclid).
