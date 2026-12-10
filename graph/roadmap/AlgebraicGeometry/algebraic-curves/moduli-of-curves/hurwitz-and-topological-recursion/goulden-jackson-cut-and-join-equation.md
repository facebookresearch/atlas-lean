# Goulden–Jackson cut-and-join operator and PDE for Hurwitz numbers

Multiplying a permutation by a transposition either cuts one cycle of length $i + j$ into two cycles of lengths $i, j$ or joins two cycles of lengths $i, j$ into one cycle of length $i + j$, translating into the Goulden–Jackson cut-and-join PDE for the Hurwitz generating function.

Define the disconnected and connected generating series of simple Hurwitz numbers in power-sum indeterminates $\mathbf{p} = (p_1, p_2, \dots)$ and branch-point parameter $u$:

$$H^\bullet(u; \mathbf{p}) := 1 + \sum_{d \ge 1} \sum_{r \ge 0} \sum_{\mu \vdash d} h^\bullet_{r;\mu} \, \frac{u^r}{r!} \, p_\mu, \qquad H^\circ(u; \mathbf{p}) := \log H^\bullet(u; \mathbf{p}) = \sum_{g \ge 0} \sum_{d \ge 1} \sum_{\mu \vdash d} h_{g;\mu} \, \frac{u^{2g - 2 + d + \ell(\mu)}}{(2g - 2 + d + \ell(\mu))!} \, p_\mu.$$

Define the **cut-and-join differential operator**

$$M := \frac{1}{2} \sum_{i, j \ge 1} \left( (i + j) p_i p_j \frac{\partial}{\partial p_{i+j}} + i j \, p_{i+j} \frac{\partial^2}{\partial p_i \partial p_j} \right).$$

**Theorem (Goulden–Jackson 1997).** The disconnected generating series satisfies the linear evolution equation with initial condition $H^\bullet(0; \mathbf{p}) = \exp(p_1)$:

$$\frac{\partial H^\bullet}{\partial u} = M H^\bullet \quad \Longrightarrow \quad H^\bullet(u; \mathbf{p}) = e^{u M} e^{p_1},$$

and the connected generating series satisfies the nonlinear quadratic **cut-and-join equation** with $H^\circ(0; \mathbf{p}) = p_1$:

$$\frac{\partial H^\circ}{\partial u} = \frac{1}{2} \sum_{i, j \ge 1} \left[ (i + j) p_i p_j \frac{\partial H^\circ}{\partial p_{i+j}} + i j \, p_{i+j} \left( \frac{\partial^2 H^\circ}{\partial p_i \partial p_j} + \frac{\partial H^\circ}{\partial p_i} \frac{\partial H^\circ}{\partial p_j} \right) \right].$$

Moreover, $M$ acts diagonally on the Schur symmetric functions $s_\lambda(\mathbf{p})$ with eigenvalue $f_2(\lambda)$: $M s_\lambda = f_2(\lambda) s_\lambda$.

## Depends on

- [Simple and double Hurwitz numbers](simple-and-double-hurwitz-numbers.md)

## Proof depends on

- [Simple and double Hurwitz numbers](simple-and-double-hurwitz-numbers.md)
- [Burnside–Frobenius character formula for simple and double Hurwitz numbers](burnside-frobenius-character-formula-for-hurwitz-numbers.md)

## Sources

- I. P. Goulden and D. M. Jackson, *Transitive factorisations into transpositions and holomorphic mappings on the sphere*, Proc. Amer. Math. Soc. 125 (1997), §2, Lemma 2.2 and Theorem 3.2, pp. 51–60, [https://doi.org/10.1090/s0002-9939-97-03880-x](https://doi.org/10.1090/s0002-9939-97-03880-x).
- R. Vakil, *Genus $0$ and $1$ Hurwitz numbers: recursions, formulas, and graph-theoretic interpretations*, Trans. Amer. Math. Soc. 353 (2001), §2, pp. 4025–4038, [https://doi.org/10.1090/s0002-9947-01-02776-3](https://doi.org/10.1090/s0002-9947-01-02776-3).
