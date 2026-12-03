# For XOR games the entangled and commuting-operator values coincide and are attained

Let $G$ be a two-player XOR game: finite question sets $\mathcal{X}$ and $\mathcal{Y}$, a probability distribution $\mu$ on $\mathcal{X} \times \mathcal{Y}$, answers in $\{0,1\}$, and a predicate $V(x,y,a,b)$ that depends on the answers only through $a \oplus b$; write $V(x,y,c)$ for its value when $a \oplus b = c$. Then $\omega^*(G) = \omega^{co}(G)$. With $m = \min(|\mathcal{X}|, |\mathcal{Y}|)$, this value is attained by a strategy of local dimension $2^{\lceil m/2 \rceil}$: the players share a maximally entangled state on $\lceil m/2 \rceil$ qubits, so each player's Hilbert space has dimension $2^{\lceil m/2 \rceil}$. The value is the optimum of the semidefinite program

$$
\omega^*(G) = \frac{1}{2} \sum_{x,y} \mu(x,y) \big(V(x,y,0) + V(x,y,1)\big) + \frac{1}{2} \max_{M} \sum_{x \in \mathcal{X},\, y \in \mathcal{Y}} \mu(x,y) \big(V(x,y,0) - V(x,y,1)\big) M_{x,y},
$$

where $M$ ranges over the real positive semidefinite matrices indexed by $\mathcal{X} \sqcup \mathcal{Y}$ with all diagonal entries $1$, that is, over the Gram matrices of families of unit vectors $(u_x)_{x \in \mathcal{X}}$, $(v_y)_{y \in \mathcal{Y}}$, with $M_{x,y} = \langle u_x, v_y \rangle$.

In particular no XOR game separates $C_{qa}$ from $C_{qc}$. Here a game separates $C_{qa}$ from $C_{qc}$ when its entangled value $\omega^*(G)$, the supremum over $C_{qa}$, is strictly smaller than its commuting-operator value $\omega^{co}(G)$, the supremum over $C_{qc}$; such a game witnesses $C_{qa} \ne C_{qc}$. So the separating games of the negative answer to Tsirelson's problem are necessarily not XOR games.

## Proof sketch

The bias of an XOR game strategy depends only on the correlation matrix $\langle \psi | A_x B_y | \psi \rangle$ of $\pm 1$ observables. Tsirelson's theorem identifies these matrices, for commuting and for tensor-product strategies alike, with the matrices $(\langle u_x, v_y \rangle)$ of inner products of unit vectors, which gives the program above. Projecting one family of vectors onto the span of the other shows that an optimal family can be taken in $\mathbb{R}^m$ with $m = \min(|\mathcal{X}|, |\mathcal{Y}|)$, and unit vectors in $\mathbb{R}^m$ are realized by Clifford-algebra observables on two spaces of dimension $2^{\lceil m/2 \rceil}$ with a maximally entangled state.

## Depends on

- [Quantum correlation sets C_q, C_qs, C_qa and C_qc](quantum-correlation-sets-q-qs-qa-qc.md)
- [Two-player nonlocal games: classical and entangled values](../two-player-nonlocal-games-classical-and-entangled-values.md)

## Proof depends on

- [Classical and entangled values of the CHSH game](../the-chsh-game/classical-and-entangled-values-of-the-chsh-game.md)
- [Tsirelson's bound is attained](../tsirelson-bound-tight.md)

## Sources

- Boris S. Tsirelson, "Quantum generalizations of Bell's inequality", Letters in Mathematical Physics 4 (1980), 93–100.
- Richard Cleve, Peter Hoyer, Benjamin Toner, John Watrous, "Consequences and limits of nonlocal strategies", CCC (2004); revised version arXiv:quant-ph/0404076v2 (2010), §5.3, Theorem 4 (Tsirelson's correspondence), Proposition 5 (the value as a maximum over unit vectors in $\mathbb{R}^m$, $m = \min(|S|, |T|)$, which can be cast as a semidefinite program) and §5.4, Theorem 10 (an optimal strategy sharing a maximally entangled state on $\lceil m/2 \rceil$ qubits).
- Tsuyoshi Ito, Hirotada Kobayashi, Daniel Preda, Xiaoming Sun, Andrew C.-C. Yao, "Generalized Tsirelson inequalities, commuting-operator provers, and multi-prover interactive proof systems", 23rd Annual IEEE Conference on Computational Complexity (CCC 2008), 187–198, <https://doi.org/10.1109/CCC.2008.12>; arXiv:0712.2163v2, §3.1, which states, citing Tsirelson (1980), that the entangled value of a two-player XOR game does not change when the entangled players are replaced by commuting-operator players, so $\omega^*(G) = \omega^{co}(G)$.
