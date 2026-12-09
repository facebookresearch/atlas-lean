# Exact low Fourier coefficients on a residue fiber

Fix $N\ge1$, $A\subseteq[N]$, and a nonempty interval $I\subseteq[N]$. In the notation of the signed functional, put $M_0=8\prod_{3\le p<P,\ p\text{ prime}}p$ and $f_s(n)=M_0\mathbf1_A(n)\mathbf1_{n\equiv s\pmod{M_0}}$. Fix $B\subseteq\mathcal P_N$, $q_B=\prod_{p\in B}p$ (empty product $1$), $D=M_0q_B$, and $S=\mathcal P_N\setminus B$. The residue $s\pmod{M_0}$ and a point $z_B\in X_B$ determine one class $a\pmod D$ by the Chinese remainder theorem.

Freeze the $B$ coordinates of the lift at $z_B$, leaving $g_I=(L_{I,\mathcal P_N,Q}f_s)(z_B,\cdot)$ on $X_S$. For every character $\xi$ of $X_S$ with $q(\xi)q_B\le Q$, its normalized Fourier coefficient is exactly

$$
\widehat g_I(\xi)=\frac{D}{|I|}\sum_{\substack{n\in I\cap A\\ n\equiv a\pmod D}} e(-n\xi).
$$

The cutoff condition keeps **all** characters on $X_B$ above this frequency. Summing them enforces the residue conditions by orthogonality. Neither square avoidance nor an induction hypothesis is needed for the identity.

This step follows the argument of a 2026 unrefereed preprint.

## Depends on

- [The signed square-difference functional](signed-square-difference-functional.md)

## Proof depends on

- Character orthogonality on the frozen coordinates and the Chinese remainder theorem.

## Sources

- OpenAI, [“A power saving for square-difference-free sets”](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-power-saving-for-square-difference-free-sets-September-24-2026/paper.pdf#page=36), September 24, 2026, Lemma 7.1, (7.5)–(7.6) (p. 36).
- [Interval coefficient after fixing the prime coordinates](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/IntervalCoefficient.lean#L63-L81), in the accompanying public formalization.
- [Combining the small and frozen residue conditions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/CRTTransfer.lean#L108-L119), in the accompanying public formalization.
