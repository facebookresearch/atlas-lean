# Transfer to a shorter square-step interval

Let $N$ be sufficiently large and let $A\subseteq[N]$ have no positive square difference. Take $B\subseteq\mathcal P_N$ with $q_B\le N^\tau$. Write $S=\mathcal P_N\setminus B$, $D=M_0q_B$, $N'=\lceil N/D^2\rceil$, and $\lambda=D^2N'/N$. For arbitrary choices $s_v\pmod{M_0}$ and $z_{B,v}\in X_B$, one per slot, set $g_v=(\mathcal L_{[N],\mathcal P_N,Q} f_{s_v})(z_{B,v},\cdot)$. The mixed comparison, including identical choices in every slot, is

$$
|Z_S((g_v)_v)|\le \lambda^d\mathcal Y(N')+C_{\rm tr}N^{-\sigma_0},\qquad 1\le N'<N.
$$

The threshold and $C_{\rm tr}$ are uniform in $A,B$ and all the slot choices.

This step follows the argument of a 2026 unrefereed preprint.

## Depends on

- [The signed square-difference functional](signed-square-difference-functional.md)
- [Exact low Fourier coefficients on a residue fiber](square-step-fiber-coefficients.md)

## Proof depends on

- The signed Hölder inequality and square-affine invariance (Proposition 4.1 and Lemma 4.2), conductor decay (Lemma 4.3), and uniform lift moments and specialization (Lemmas 5.2–5.3).

## Sources

- OpenAI, [“A power saving for square-difference-free sets”](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-power-saving-for-square-difference-free-sets-September-24-2026/paper.pdf#page=36), September 24, 2026, Proposition 7.2, (7.7)–(7.9) (pp. 36–37), and the square-step identity (7.14)–(7.19) (pp. 38–39).
- [Square-step children and preservation of avoidance](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/Endpoint.lean#L37-L53), in the accompanying public formalization.
- [Transfer with the exact child-length prefactor](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/CRTTransfer.lean#L120-L138), in the accompanying public formalization.
- [Uniform transfer with the ceiling envelope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/IntervalTransfer.lean#L15-L29), in the accompanying public formalization.
- [Passage from diagonal bounds to slotwise mixed inputs](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/MixedTransfer.lean#L15-L28), in the accompanying public formalization.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
