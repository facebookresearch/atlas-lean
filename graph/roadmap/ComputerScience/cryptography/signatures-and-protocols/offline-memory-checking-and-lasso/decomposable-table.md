# Decomposable lookup tables

Fix a field $\mathbb F$ and natural numbers $c \ge 1$ and $k$. Consider a family of tables $\mathbf T_m$, one for each $m \in \mathbb N$, of size $N = 2^{cm}$, each indexed by $c$ chunks $r = (r_1, \dots, r_c)$ of $m = \log N/c$ bits. The family is *$c$-decomposable* with $k$ subtables if there are, for every $m$, tables $T_{m,1}, \dots, T_{m,k}$ of size $2^m = N^{1/c}$, indexed by $\{0,1\}^m$, a polynomial $g_m$ over $\mathbb F$ in $k$ variables of degree at most $1$ in each variable and of total degree at most $k$, and chunk assignments $i_1, \dots, i_k \in \{1, \dots, c\}$, such that

$$\mathbf T_m[r] = g_m\bigl(T_{m,1}[r_{i_1}], \dots, T_{m,k}[r_{i_k}]\bigr) \quad \text{for every index } r,$$

and the [multilinear extension](table-multilinear-ext.md) of each subtable $T_{m,j}$ is computed by an [arithmetic circuit](../../../../TheoryOfComputation/algebraic-complexity/arithmetic-circuits/arithmetic-circuit.md) of size at most $C \cdot cm + D = C \log N + D$, with constants $C$ and $D$ that do not depend on $m$ or $j$. The polynomials $g_m$, the chunk assignments, the subtables and the circuits may depend on $m$; circuit size counts additions, subtractions and multiplications, and the bound includes $m = 0$ ($N = 1$).

## Sources

- Srinath Setty, Justin Thaler, Riad Wahby, "Unlocking the Lookup Singularity with Lasso", EUROCRYPT (2024), IACR ePrint 2023/1216. The sources state the subtable evaluation cost as $O(\log N)$ field operations; its reading above, by arithmetic circuits of size at most $C \log N + D$, is introduced here.
- Arasu Arun, Srinath Setty, Justin Thaler, "Jolt: SNARKs for Virtual Machines via Lookups", EUROCRYPT (2024), IACR ePrint 2023/1217.
