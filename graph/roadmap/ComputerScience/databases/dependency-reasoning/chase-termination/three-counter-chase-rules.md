# Existential rules for the three-counter simulation

Fix a three-counter machine $\mathcal M$ and its configuration encoding using the first $m+3$ primes, where $m$ is the number of states. Put $p=\prod_{j=1}^{m+3}p_j$. Fix a table of positive coprime numerator–denominator pairs $(a_i,b_i)$ for $0\le i<p$. Require that for each configuration $C$, if $i$ is the least nonnegative remainder of $\operatorname{enc}(C)$ modulo $p$, then $(a_i/b_i)\operatorname{enc}(C)$ is the code of the next configuration if one exists, and equals $\operatorname{enc}(C)$ otherwise.

Use distinct predicate symbols: unary $\mathsf{End}$ and $\mathsf{Flood}$, binary $S_0,S,G$ and $R_i$, and ternary $T_i$, with $0\le i<p$. In a premise, $S^k(u,v)$ for $k\ge 1$ abbreviates the conjunction of $k$ successive $S$-atoms from $u$ to $v$, with fresh intermediate variables for each occurrence of the abbreviation. The variables need not take distinct values. With the table held fixed, $\mathcal R_{\mathcal M}$ consists of the following implications, with all free variables universally quantified and each line involving $i$ included for every $0\le i<p$:

$$
\begin{aligned}
S_0(x,y)&\to S(x,y),\\
\mathsf{End}(x)&\to S(x,x),\\
R_i(x,y)\land S(y,z)&\to R_{(i+1)\bmod p}(x,z),\\
T_i(x,y,z)\land S^{b_i}(y,y')\land S^{a_i}(z,z')&\to T_i(x,y',z'),\\
S^2(x,y)&\to G(x,y),\\
G(x,y)\land R_i(x,y)\land T_i(x,y,z)&\to G(x,z),\\
S(x,y)&\to\mathsf{Flood}(y),\\
\mathsf{Flood}(x)\land\mathsf{Flood}(y)\land\mathsf{Flood}(z)&\to G(x,y)\land\bigwedge_{j=0}^{p-1}\bigl(R_j(x,y)\land T_j(x,y,z)\bigr),\\
G(y,z)\land\mathsf{End}(z)&\to\exists x\,\left(S_0(x,y)\land R_0(x,x)\land\bigwedge_{j=0}^{p-1}T_j(x,x,x)\right).
\end{aligned}
$$

## Depends on

- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)
- [Three-counter machines with a time counter](three-counter-machine.md)
- [Prime-exponent coding of three-counter configurations](three-counter-configuration-code.md)

## Proof depends on

None.

## Sources

- Lucas Larroque and Quentin Manière, “Will My Favorite Chases Terminate If Evaluating Conjunctive Queries Does? One Does Not Simply Decide This”, Proceedings of the Thirty-Fifth International Joint Conference on Artificial Intelligence (IJCAI 2026), pp. 3935–3942, doi:10.24963/ijcai.2026/438; arXiv:2605.12349v1, §3, Figure 1 and the residue-table convention in Proposition 10.
