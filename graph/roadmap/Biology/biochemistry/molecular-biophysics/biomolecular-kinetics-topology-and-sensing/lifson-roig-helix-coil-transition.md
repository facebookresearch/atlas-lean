# Lifson-Roig theorem: transfer-matrix solution of the helix-coil transition with residue-based helix weights

The Lifson-Roig model of the helix-coil transition assigns statistical weights to residues, and its partition function is given by powers of a three-by-three transfer matrix, giving exact helix content and its sharp but continuous transition.

Let a polypeptide have $N$ residues, each in state $h$ or $c$. A helical residue with helical neighbours on both sides has weight $w>0$, a helical residue at a helix end has weight $v>0$, and a coil residue has weight $1$. The partition function is $Z_N=\sum\prod(\text{weights})$ over all $2^N$ states, and the helix fraction is $\theta_N=\frac{1}{N}\partial\log Z_N/\partial\log w$ evaluated with the source's counting of hydrogen-bonded residues.

**Theorem (Lifson and Roig, 1961).** Under the hypotheses above, there is a $3\times3$ matrix $M(v,w)$ and vectors $a,b$ such that $Z_N=a^{\top}M^{N}b$; the largest eigenvalue $\lambda_1(v,w)$ governs the limit, and the model is equivalent to the Zimm-Bragg model with parameters:

$$
Z_N=a^{\top}M^{N}b,\qquad \lim_{N\to\infty}\tfrac1N\log Z_N=\log\lambda_1(v,w),\qquad s=\frac{w}{1+v},\quad \sigma=\frac{v^{2}}{(1+v)^{4}} .
$$

Since $\lambda_1$ is a simple eigenvalue depending analytically on the weights, the helix fraction varies smoothly and the transition is sharp but not a phase transition, the sharpness being controlled by the small nucleation parameter $\sigma$.

## Depends on

None.

## Proof depends on

- [Transfer-matrix identity and eigenvalues for the Zimm–Bragg model](../../../../Biology/biochemistry/molecular-foundations/folding-and-hybridization-thermodynamics/zimm-bragg-transfer-matrix-identity.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Residue-based helix-coil model and statistical weights.
2. Transfer matrix construction and partition function.
3. Largest eigenvalue, helix fraction and helix-length distribution.
4. Correspondence with the Zimm-Bragg parameters $s$ and $\sigma$.

## Sources

- [S. Lifson and A. Roig, *On the theory of helix-coil transition in polypeptides*, Journal of Chemical Physics 34 (1961), 1963-1974.](https://doi.org/10.1063/1.1731802)
