# Moore's algebra of a Turing machine

A *Turing machine* $T$ is a finite list of instructions $(s, r, w, d, t)$, read as "in state $s$ reading $r$, write $w$, move $d$ and enter state $t$", with $r, w \in \{0, 1\}$ and $d \in \{\mathrm L, \mathrm R\}$. Its states are $\mu_0, \ldots, \mu_n$, with initial state $\mu_1$ and halting state $\mu_0$; no instruction begins with $\mu_0$, and for each $1 \le i \le n$ and $r \in \{0, 1\}$ exactly one instruction begins with $(\mu_i, r)$. The machine *halts* if its computation from $\mu_1$ on the tape $\tau : \mathbb Z \to \{0, 1\}$ with $\tau(x) = 0$ for all $x$ stops.

Let $U = \{1, 2, H\}$, $W = \{C, D, \partial C, \partial D\}$, $A = \{0\} \cup U \cup W$, $V^s_{ir} = \{C^s_{ir}, D^s_{ir}, M^r_i, \partial C^s_{ir}, \partial D^s_{ir}, \partial M^r_i\}$ for $0 \le i \le n$ and $r, s \in \{0, 1\}$, $V_{ir} = V^0_{ir} \cup V^1_{ir}$, $V_i = V_{i0} \cup V_{i1}$ and $V = V_0 \cup \cdots \cup V_n$. Write $\partial$ for the permutation of $V \cup W$ of order $2$ that exchanges each $X$ with $\partial X$, and read $\partial y$ as $0$ when $y \notin V \cup W$. *Moore's algebra* $A'(T)$ has carrier $A \cup V$ and the following operations.

1. The constant $0$ and $x \wedge y$, equal to $x$ if $x = y$ and to $0$ otherwise.
2. The multiplication with $2 \cdot D = H \cdot C = D$, $1 \cdot C = C$, $2 \cdot \partial D = H \cdot \partial C = \partial D$, $1 \cdot \partial C = \partial C$, and $x \cdot y = 0$ otherwise.
3. $J(x, y, z)$, equal to $x$ if $x = y$, to $x \wedge z$ if $x = \partial y \in V \cup W$, and to $0$ otherwise; $J'(x, y, z)$, equal to $x \wedge z$ if $x = y$, to $x$ if $x = \partial y \in V \cup W$, and to $0$ otherwise; and $K(x, y, z)$, equal to $y$ if $x = \partial y \in V \cup W$, to $z$ if $x = y = \partial z \in V \cup W$, and to $x \wedge y \wedge z$ otherwise.
4. $S_0(u, x, y, z)$, $S_1(u, x, y, z)$ and $S_2(u, v, x, y, z)$, each equal to $x$ if $x \in \{y, z\}$ and to $0$ if $x \notin \{y, z\}$ when, respectively, $u \in V_0$, $u \in \{1, 2\}$ and $u = \partial v \in V \cup W$, and equal to $0$ otherwise.
5. $T(w, x, y, z)$, equal to $w \cdot x$ if $w \cdot x = y \cdot z$ and $(w, x) = (y, z)$, to $\partial(w \cdot x)$ if $w \cdot x = y \cdot z \ne 0$ and $(w, x) \ne (y, z)$, and to $0$ otherwise.
6. $I(x)$, equal to $C^0_{10}$ if $x = 1$, to $M^0_1$ if $x = H$, to $D^0_{10}$ if $x = 2$, and to $0$ otherwise.
7. For each instruction $(\mu_i, r, s, \mathrm L, \mu_j)$ and each $t \in \{0, 1\}$, the operation $L_{irt}(x, y, u)$, equal to $C^{s'}_{jt}$ if $x = y = 1$ and $u = C^{s'}_{ir}$ for some $s'$, to $M^t_j$ if $x = H$, $y = 1$ and $u = C^t_{ir}$, to $D^s_{jt}$ if $x = 2$, $y = H$ and $u = M^r_i$, to $D^{s'}_{jt}$ if $x = y = 2$ and $u = D^{s'}_{ir}$ for some $s'$, to $\partial v$ if $u \in V$ and these cases give $L_{irt}(x, y, \partial u) = v \in V$, and to $0$ otherwise.
8. For each instruction $(\mu_i, r, s, \mathrm R, \mu_j)$ and each $t \in \{0, 1\}$, the operation $R_{irt}(x, y, u)$, equal to $C^{s'}_{jt}$ if $x = y = 1$ and $u = C^{s'}_{ir}$ for some $s'$, to $C^s_{jt}$ if $x = H$, $y = 1$ and $u = M^r_i$, to $M^t_j$ if $x = 2$, $y = H$ and $u = D^t_{ir}$, to $D^{s'}_{jt}$ if $x = y = 2$ and $u = D^{s'}_{ir}$ for some $s'$, to $\partial v$ if $u \in V$ and these cases give $R_{irt}(x, y, \partial u) = v \in V$, and to $0$ otherwise.
9. For each operation $F$ of the forms $L_{irt}$ and $R_{irt}$, with $x \prec y$ meaning $(x, y) \in \{(2, 2), (2, H), (1, 1)\}$: $U^0_F(x, y, z, u)$, equal to $\partial F(y, z, u)$ if $x \prec z$, $x \ne y$ and $F(y, z, u) \ne 0$, to $F(y, z, u)$ if $x \prec z$, $x = y$ and $F(y, z, u) \ne 0$, and to $0$ otherwise; and $U^1_F(x, y, z, u)$, equal to $\partial F(x, y, u)$ if $x \prec z$, $y \ne z$ and $F(x, y, u) \ne 0$, to $F(x, y, u)$ if $x \prec z$, $y = z$ and $F(x, y, u) \ne 0$, and to $0$ otherwise.

*McKenzie's algebra* $A(T)$ has the same carrier and all of these operations except $K$.

## Depends on

- [Algebras of a finite type](algebras-of-a-finite-type.md)

## Proof depends on

None.

## Sources

- Matthew Moore, "The undecidability of the definability of principal subcongruences", *The Journal of Symbolic Logic* 80 (2015), no. 2, 384–432, doi:10.1017/jsl.2014.51; read as arXiv:1301.5588v3, <https://arxiv.org/abs/1301.5588v3>: Section 2.
