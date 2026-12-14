# Adversary progress changes little per query

Let $D \subseteq \{0,1\}^N$, let $\alpha$ be a unit vector indexed by $D$ and let $\Gamma$ be a real matrix indexed by $D$. For $i \in [N]$ let $\Gamma_i = \Gamma \circ D_i$ be the matrix obtained from $\Gamma$ by setting $\Gamma_{xy}$ to $0$ whenever $x_i = y_i$, where $(D_i)_{xy} = 1$ if $x_i \ne y_i$ and $0$ otherwise and $\circ$ is the entrywise product. For each $x \in D$ let $\psi_x$ be a vector of norm at most $1$ on the register (query index, answer bit, workspace), and let $O_x$ be the [bit oracle](bit-oracle.md) of $x$. Then

$$\Bigl|\sum_{x,y \in D} \Gamma_{xy}\,\alpha_x^* \alpha_y\,\bigl(\langle \psi_x | \psi_y \rangle - \langle O_x \psi_x | O_y \psi_y \rangle\bigr)\Bigr| \le 2 \max_{i \in [N]} \|\Gamma_i\|,$$

where $\|\cdot\|$ is the operator norm.

## Depends on

- [Bit oracle](bit-oracle.md)

## Proof depends on

None.

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, §12.1, Claim 2. <https://arxiv.org/pdf/1907.09415v6>
- P. Høyer, T. Lee and R. Špalek, "Negative weights make adversaries stronger", *Proceedings of the 39th Annual ACM Symposium on Theory of Computing (STOC 2007)*, arXiv:quant-ph/0611054.
