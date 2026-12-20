# Adversary progress changes little per query

Let $f : D \to \{0,1\}$ with $D \subseteq \{0,1\}^N$, let $\Gamma$ be an [adversary matrix](../adversary-output-condition/is-adversary-matrix.md) for $f$, and let $\alpha$ be a unit vector indexed by $D$. For $i \in [N]$ let $\Gamma_i = \Gamma \circ D_i$ be the matrix obtained from $\Gamma$ by setting $\Gamma_{xy}$ to $0$ whenever $x_i = y_i$, where $(D_i)_{xy} = 1$ if $x_i \ne y_i$ and $0$ otherwise and $\circ$ is the entrywise product. Let $A = U_T O_x U_{T-1} \cdots U_1 O_x U_0$ be a $T$-query [quantum query algorithm](query-algorithm.md), with an initial state that does not depend on the input and with $O_x$ the [bit oracle](bit-oracle.md) of the input $x$, and let $|\psi_x^t\rangle$ be its [state after $U_t$](query-state.md) on input $x$. For $t \in \{0, \dots, T\}$ let

$$S_t = \sum_{x,y \in D} \Gamma_{xy}\,\alpha_x^* \alpha_y\,\langle \psi_x^t | \psi_y^t \rangle.$$

Then for every $t \in \{0, \dots, T-1\}$,

$$|S_t - S_{t+1}| \le 2 \max_{i \in [N]} \|\Gamma_i\|,$$

where $\|\cdot\|$ is the operator norm.

## Depends on

- [Adversary matrix](../adversary-output-condition/is-adversary-matrix.md)
- [Query algorithm](query-algorithm.md)
- [Bit oracle](bit-oracle.md)
- [State after `t` queries](query-state.md)

## Proof depends on

None.

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, §12.1, p. 100, Claim 2 (proved there in Exercise 3 of Chapter 12, p. 106). <https://arxiv.org/pdf/1907.09415v6>
- P. Høyer, T. Lee and R. Špalek, "Negative weights make adversaries stronger", *Proceedings of the 39th Annual ACM Symposium on Theory of Computing (STOC 2007)*, pp. 526–535, arXiv:quant-ph/0611054v2, Theorem 2, p. 3, the generalized adversary bound: item 2 of its proof (pp. 7–8) bounds the decrease of the proof's progress function in one query by $2\max_i \|\Gamma \circ D_i\|$.
