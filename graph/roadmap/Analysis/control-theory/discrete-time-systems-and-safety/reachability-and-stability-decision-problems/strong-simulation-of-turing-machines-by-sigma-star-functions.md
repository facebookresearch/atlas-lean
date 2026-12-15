# Strong simulation of Turing machines by sigma-star functions in dimension two

Let $M$ be a Turing machine in the quintuple model, with finite tape alphabet $\Sigma$, finite state set $Q$ and halting state $0$: the machine halts if and only if its internal state is $0$. Let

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

None.

## Expansion

- Define a Turing machine in the quintuple model: a finite state set $Q$ with halting state $0$, a finite tape alphabet $\Sigma$, a doubly infinite tape, and instructions $[q_i,s_j,s_k,D,q_l]$ (present state, scanned symbol, printed symbol, direction of the tape shift: left, right or none, new state), no two with the same first two entries; the machine halts exactly in state $0$ (Section 3, p. 448).
- Define the successor function $\vdash$ on configurations: a nonterminal configuration goes to the configuration that results from applying the quintuple for its internal state and scanned symbol, and $\vdash$ is undefined on terminal configurations (Section 3, pp. 448–449).
- Define the saturation function $\sigma:\mathbb R\to\mathbb R$, $\sigma(x)=x$ for $|x|\le 1$, $\sigma(x)=1$ for $x\ge 1$, $\sigma(x)=-1$ for $x\le -1$, applied componentwise on $\mathbb R^n$ (Section 2, p. 444).
- Define a $\sigma$-function $\mathbb R^n\to\mathbb R^{n'}$ as a map $x\mapsto\sigma(Ax+b)$ with $A\in\mathbb Q^{n'\times n}$ and $b\in\mathbb Q^{n'}$ (Section 2, p. 444).
- Define a $\sigma^*$-function as a composition of finitely many $\sigma$-functions (Section 4, p. 451).
- Define a piecewise affine function $\mathbb R^n\to\mathbb R^{n'}$ as one for which $\mathbb R^n$ is a finite union of sets, each an intersection of finitely many open or closed halfspaces, on each of which the function is affine (Section 2, p. 444).
- Define a closed box as a Cartesian product of closed intervals in $\mathbb R$ (Section 4, p. 451).
- Prove that for every Turing machine $M$ with configuration space $C$ there are a piecewise affine function $g_M:\mathbb R^2\to\mathbb R^2$ and a function $\nu:C\to[0,1]^2$ with $g_M(\nu(c))=\nu(c')$ for all $c,c'\in C$ with $c\vdash c'$ (Lemma 4.1, pp. 450–451).
- Prove that if $P$ is a finite union of disjoint closed boxes of $\mathbb R^2$ and $f:P\to[-1,1]^2$ is affine on each box of $P$, then there is a $\sigma^*$-function $g:\mathbb R^2\to\mathbb R^2$ equal to $f$ on $P$ (Lemma 4.2, p. 451; misprint: $\sigma$-function for $\sigma^*$-function).

## Sources

- Vincent D. Blondel, Olivier Bournez, Pascal Koiran and John N. Tsitsiklis, "The stability of saturated linear dynamical systems is undecidable", *Journal of Computer and System Sciences* 62(3), 2001, pp. 442–462, <https://doi.org/10.1006/jcss.2000.1737>; authors' copy at <http://web.mit.edu/people/jnt/Papers/J085-01-vb-satur.pdf>: Lemma 4.3, p. 452, and its proof, pp. 452–453; Lemma 4.1, pp. 450–451; Lemma 4.2 and Corollary 4.1, p. 451; definitions in Section 2, p. 444, Section 3, pp. 448–449, and Section 4, p. 451.
