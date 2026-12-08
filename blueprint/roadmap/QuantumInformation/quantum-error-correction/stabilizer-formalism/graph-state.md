# Graph state

Let $G = (V, E)$ be a finite simple graph on $n$ qubits, $V = \{1, \dots, n\}$. The *graph state* of $G$ is the vector

$$|G\rangle = \prod_{\{a, b\} \in E} CZ_{ab}\, |+\rangle^{\otimes n},$$

where $CZ_{ab}$ is the controlled-$Z$ gate on qubits $a, b$, so that $\prod_{\{a, b\} \in E} CZ_{ab}$ is diagonal with entry $(-1)^{\sum_{\{a, b\} \in E} v_a v_b}$ at the basis state $|v\rangle$, and $|+\rangle^{\otimes n}$ is the uniform superposition with every amplitude $1/\sqrt{2}^{\,n}$. Its characterisation as a stabilizer state of the correlation operators $K_a = X_a \prod_{b \in N_a} Z_b$ is stated on [Graph states are stabilizer states](graph-state-stabilizer.md).

## Sources

- M. Hein, J. Eisert and H. J. Briegel, *Multiparty entanglement in graph states*, Phys. Rev. A 69 (2004), 062311, [arXiv:quant-ph/0307130](https://arxiv.org/abs/quant-ph/0307130), Section II, equations (6)–(7) (the correlation operators $K_G^{(a)}$ and the graph state $|G\rangle$) and the equivalent description by Ising interactions (controlled-$Z$ gates) on $|+\rangle^{\otimes n}$.
- M. Van den Nest, J. Dehaene and B. De Moor, *Graphical description of the action of local Clifford transformations on graph states*, Phys. Rev. A 69 (2004), 022316, [arXiv:quant-ph/0308151](https://arxiv.org/abs/quant-ph/0308151), Section II.
