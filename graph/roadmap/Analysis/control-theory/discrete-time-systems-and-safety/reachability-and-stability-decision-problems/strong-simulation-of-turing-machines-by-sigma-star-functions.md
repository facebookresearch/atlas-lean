# Strong simulation of Turing machines by sigma-star functions in dimension two

**Lemma (Blondel, Bournez, Koiran and Tsitsiklis, Lemma 4.3).** Let $M$ be a Turing machine in the quintuple model of Section 3, with finite tape alphabet $\Sigma$, finite state set $Q$ and halting state $0$: the machine halts if and only if its internal state is $0$. Let

$$
C = \Sigma^\omega \times \Sigma^\omega \times Q
$$

be its configuration space, where $\Sigma^\omega$ is the set of infinite words over $\Sigma$. The first word records the scanned symbol and the symbols to its right; the second records the symbols to its left, excluding the scanned symbol. A configuration is terminal when its internal state is $0$, and nonterminal otherwise. Write $c \vdash c'$ when the nonterminal configuration $c$ has successor $c'$.

There exist a $\sigma^*$-function $g_M: \mathbb R^2 \to \mathbb R^2$, a decoding function $\nu': [0,1]^2 \to C$ and subsets

$$
\mathcal N^\infty \subset \mathcal N^1 \subset [0,1]^2,
\qquad
\mathcal N^1_{\neg term} \subset \mathcal N^1
$$

such that:

1. $g_M(\mathcal N^\infty) \subseteq \mathcal N^\infty$ and $\nu'(\mathcal N^\infty) = C$.
2. Each of $\mathcal N^1_{\neg term}$ and $\mathcal N^1$ is the Cartesian product of two finite unions of closed intervals in $\mathbb R$. The set $\mathcal N^1_{\neg term}$ is at a positive distance from $(0,0)$.
3. For every $x \in \mathcal N^1$, the configuration $\nu'(x)$ is nonterminal if and only if $x \in \mathcal N^1_{\neg term}$.
4. For every $x \in \mathcal N^1_{\neg term}$, $g_M(x) \in [0,1]^2$ and

$$
\nu'(x) \vdash \nu'(g_M(x)).
$$

## Depends on

None.

## Proof depends on

- Lemma 4.1 (Section 4, pp. 450–451).
- Lemma 4.2 and Corollary 4.1 (Section 4, p. 451).

## Expansion

- Define the Turing machine quintuple model: instructions $[q_i,s_j,s_k,D,q_l]$ specify the current state, scanned symbol, replacement symbol, tape-shift direction and new state; $D$ is a left-shift, right-shift or no-shift of the tape; no two instructions have the same first two entries, and the machine halts exactly in state $0$ (Section 3, pp. 448–449).
- Define the configuration space $C = \Sigma^\omega \times \Sigma^\omega \times Q$ and partial successor function $\vdash: C \to C$, undefined on terminal configurations; define mortal configurations by eventual arrival at a terminal configuration under repeated succession, and immortal configurations otherwise (Section 3, pp. 448–449).
- Define the scalar saturation function $\sigma(x)=x$ for $|x|\leq 1$, $\sigma(x)=1$ for $x\geq 1$ and $\sigma(x)=-1$ for $x\leq -1$, and its componentwise extension (Section 2, p. 444).
- Define a $\sigma$-function $\mathbb R^n\to\mathbb R^{n'}$ as $x\mapsto\sigma(Ax+b)$ with $A\in\mathbb Q^{n'\times n}$ and $b\in\mathbb Q^{n'}$, and a $\sigma^*$-function as a composition of finitely many $\sigma$-functions (Section 2, p. 444; Section 4, p. 451).
- Define a piecewise affine function using a finite cover by intersections of finitely many open or closed halfspaces, with an affine restriction on each member of the cover (Section 2, p. 444).
- Define a closed box as a Cartesian product of closed intervals in $\mathbb R$ (Section 4, p. 451).
- Prove Lemma 4.1: there exist a piecewise affine function $g_M:\mathbb R^2\to\mathbb R^2$ and an encoding $\nu:C\to[0,1]^2$ satisfying $g_M(\nu(c))=\nu(c')$ whenever $c\vdash c'$ (Section 4, pp. 450–451).
- Prove the extension assertion of Lemma 4.2 for a function $f:P\to[-1,1]^2$ affine on each box of a finite union $P$ of disjoint closed boxes in $\mathbb R^2$ (Section 4, p. 451).
- Prove Corollary 4.1: the function $g_M$ in Lemma 4.1 can be chosen to be a $\sigma^*$-function, using Lemma 4.2 (Section 4, p. 451).
- Prove Lemma 4.3 by constructing the decoding function and sets satisfying conditions 1–4 from Lemma 4.1 and Corollary 4.1 (Section 4, pp. 452–453).

## Sources

- Vincent D. Blondel, Olivier Bournez, Pascal Koiran and John N. Tsitsiklis, "The stability of saturated linear dynamical systems is undecidable", *Journal of Computer and System Sciences* 62(3), 2001, pp. 442–462, <https://doi.org/10.1006/jcss.2000.1737>; authors' copy at <http://web.mit.edu/people/jnt/Papers/J085-01-vb-satur.pdf>: Lemma 4.3, p. 452, and its proof, pp. 452–453; Lemma 4.1, pp. 450–451; Lemma 4.2 and Corollary 4.1, p. 451; definitions in Section 2, p. 444, Section 3, pp. 448–449, and Section 4, p. 451.
