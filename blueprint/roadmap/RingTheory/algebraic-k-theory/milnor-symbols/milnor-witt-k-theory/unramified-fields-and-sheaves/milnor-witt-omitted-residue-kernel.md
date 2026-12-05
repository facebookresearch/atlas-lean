# The omitted-residue kernel on a local surface

Let $X$ be a local integral essentially smooth surface over an infinite perfect field of characteristic different from two, with fraction field $F$ and closed point $z$. Fix a codimension-one divisor $y_0$ smooth over the base and choose its uniformizer. Write $M_n(X)$ for the intersection of the codimension-one residue kernels in $K_n^{MW}(F)$, and $H_y^1$ for the quotient by the residue kernel at $y$. Through the $y_0$ residue, the kernel of $K_n^{MW}(F)/M_n(X)\to\bigoplus_{y\ne y_0}H_y^1$ identifies with the unramified subgroup $M_{n-1}(\mathcal O_{y_0,z})\subset K_{n-1}^{MW}(\kappa(y_0))$.

## Proof sketch

The affine-line-over-DVR complex gives this equality on a geometric presentation. Its étale diagram first shows that the unramified subgroup on $y_0$ lies in the omitted-residue kernel. To prove the reverse inclusion, take a representative as a finite sum of symbols, present its zero and pole divisors together with $y_0$, and lift the symbols modulo $M_n(X)$. Their affine-line residues satisfy the same vanishing conditions, so the affine-line kernel equality kills the class modulo the $y_0$ unramified subgroup. Restriction back proves injectivity of the resulting quotient.

## Depends on

- [Surjectivity after omitting one smooth divisor](milnor-witt-omitted-residue-surjectivity.md)

## Proof depends on

- [Étale lifting of local Milnor–Witt symbols](milnor-witt-etale-symbol-lifting.md)
- [Milnor–Witt boundaries on an affine line over a DVR](milnor-witt-affine-line-over-dvr-boundary.md)
- [The affine-line Milnor–Witt residue sequence](milnor-witt-affine-line-residue-sequence.md)

## Sources

- Morel, *A¹-Algebraic Topology over a Field* — [author copy](https://www.math.lmu.de/~morel/Prepublications/A1TopologyLNM.pdf), Lemma 2.29, pp. 81–82, Theorem 2.30 and Lemma 2.31, p. 82.
- Morel, *A¹-Algebraic Topology over a Field*, Lecture Notes in Mathematics 2052 (2012) — [published book](https://doi.org/10.1007/978-3-642-29514-0).
