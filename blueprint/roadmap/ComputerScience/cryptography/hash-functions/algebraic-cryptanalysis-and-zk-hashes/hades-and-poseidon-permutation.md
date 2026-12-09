# Hades design strategy and the Poseidon permutation

Poseidon instantiates the Hades SPN design over $\mathbb{F}_p^t$ by sandwiching $R_P$ partial rounds (applying the power S-box $x \mapsto x^\alpha$ to only one state word) between $R_f$ leading and $R_f$ trailing full rounds with an MDS linear layer.

Let $\mathbb{F}_p$ be a large prime field, $t \ge 2$ the state width, and $\alpha \ge 3$ the smallest positive integer with $\gcd(\alpha, p - 1) = 1$ (so $S(x) = x^\alpha$ is a bijection on $\mathbb{F}_p$; typically $\alpha = 3$ or $\alpha = 5$). Fix round counts $R_F = 2 R_f$ (even, for full rounds) and $R_P \ge 1$ (for partial rounds), round-constant vectors $c^{(r)} \in \mathbb{F}_p^t$, and an invertible $t \times t$ Maximum Distance Separable (MDS) matrix $M \in \mathbb{F}_p^{t \times t}$ (every square submatrix of $M$ is nonsingular).

The *Poseidon permutation* $\Pi_{\mathrm{Poseidon}} : \mathbb{F}_p^t \to \mathbb{F}_p^t$ applies $R_F + R_P$ rounds in three consecutive stages:

1. **First $R_f$ full rounds:** In each full round $r$, apply $\mathrm{AddRoundConstants}$ ($x \mapsto x + c^{(r)}$), the full S-box layer $(x_1, \dots, x_t) \mapsto (x_1^\alpha, \dots, x_t^\alpha)$, and the MDS linear layer $x \mapsto M x$.
2. **Middle $R_P$ partial rounds:** In each partial round $r$, apply $\mathrm{AddRoundConstants}$, the **partial** S-box layer $(x_1, x_2, \dots, x_t) \mapsto (x_1^\alpha, x_2, \dots, x_t)$ (applying $x \mapsto x^\alpha$ to only the first state element), and the MDS linear layer $x \mapsto M x$.
3. **Final $R_f$ full rounds:** Apply $R_f$ more full rounds of the same form as stage 1.

Because each partial round requires only one S-box evaluation (rather than $t$), Poseidon lowers multiplicative constraint count in R1CS and Plonkish circuits while using the outer full rounds to block statistical differential/linear attacks and the partial rounds to raise algebraic degree.

## Depends on

- [Structural properties of SPNs and Feistel networks](../../symmetric-key/block-cipher-constructions/spn-and-feistel-structure.md)

## Proof depends on

None.

## Sources

- L. Grassi, R. Lüftenegger, C. Rechberger, D. Rotaru, and M. Schofnegger, "On a Generalization of Substitution-Permutation Networks: The HADES Design Strategy", *EUROCRYPT 2020*, LNCS 12106, Springer, 2020, Sections 2–3 ([DOI 10.1007/978-3-030-45724-2_23](https://doi.org/10.1007/978-3-030-45724-2_23)).
- L. Grassi, D. Khovratovich, C. Rechberger, A. Roy, and M. Schofnegger, "Poseidon: A New Hash Function for Zero-Knowledge Proof Systems", *USENIX Security Symposium 2021*, Sections 2–3 ([USENIX Security 2021](https://www.usenix.org/conference/usenixsecurity21/presentation/grassi)).
