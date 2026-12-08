# Extension of the exponents of a regular affine process in time

Let $X$ be a [regular affine process](regular-affine-process.md) on $D = \mathbb{R}_+^m \times \mathbb{R}^n$ with semigroup $(P_t)$ and exponents $\phi$, $\psi$, normalized as in the
source so that $\phi(t, \cdot)$ is continuous on $i\mathbb{R}^d$ with $\phi(t, 0) = 0$, and let $\mathcal U = \mathbb{C}_-^m \times i\mathbb{R}^n$ with $\mathbb{C}_- = \{\zeta : \mathrm{Re}\,\zeta \le 0\}$. Then the set

$$
\mathcal O = \bigl\{(t, u) \in \mathbb{R}_+ \times \mathcal U : P_sf_u(0) \ne 0 \text{ for all } s \in [0, t]\bigr\}
$$

is open in $\mathbb{R}_+ \times \mathcal U$, and $\phi$ and $\psi$ have a unique continuous extension to $\mathcal O$ such that $P_tf_u(x) = e^{\phi(t, u) + \langle\psi(t, u), x\rangle}$ for all $x \in D$ and
$(t, u) \in \mathcal O$.

## Depends on

- [Regular affine process](regular-affine-process.md)

## Proof depends on

None among the pages here.

## Proof outline

The source proves this as Lemma 3.1. A proof must establish, as pages of their own or derived arguments:

- that $P_sf_u(x) \to P_tf_u(x)$ as $s \to t$ uniformly for $u$ in compact subsets of $\mathcal U$, from stochastic continuity and tightness, so that $(t, u) \mapsto P_tf_u(x)$ is
  jointly continuous and $\mathcal O$ is open;
- that $\mathcal O$ is simply connected, and a continuous logarithm of $(t, u) \mapsto P_tf_u(0)$ on it with value $0$ on $\{0\} \times \mathcal U$;
- the product identity $P_tf_u(x)P_tf_u(\xi) = P_tf_u(x + \xi)P_tf_u(0)$ for $u \in \mathcal U$. The [product identity for the transform of an affine process](../affine-processes-are-regular/product-identity-of-the-transform-on-the-closed-half-space.md)
  proves it for the affine processes of that card, whose transition laws are probability measures; its proof uses only that they have mass at most $1$, and the
  possibly killed process here needs that version stated;
- the two Cauchy-equation steps named on the page [extension of the transform of an affine process](../affine-processes-are-regular/extension-of-the-transform-to-q.md): the exponential
  form of nowhere-vanishing measurable multiplicative functions on $D$, and that $x \mapsto e^{-\phi(t, u)}P_tf_u(x)$ vanishes nowhere on $D$ for $(t, u) \in \mathcal O$.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Section 3, Lemma 3.1 and its proof, with Remark 2.3 for the normalization of $\phi$. Read in the publisher's open-access copy (Project Euclid).
