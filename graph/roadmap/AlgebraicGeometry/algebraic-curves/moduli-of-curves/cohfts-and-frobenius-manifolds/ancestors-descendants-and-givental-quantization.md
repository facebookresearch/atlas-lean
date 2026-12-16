# Ancestor and descendant potentials of a CohFT and Givental's quantization formula

In Givental's quantization formalism, the descendant partition function $\mathcal{D}_\Omega$ of a semisimple CohFT $\Omega = R \cdot (T_R \cdot \omega)$ equals the action of the quantized symplectic operator $\widehat{R}$ on the product of $N$ copies of the Witten–Kontsevich $\tau$-function.

For any CohFT $\Omega$ on $(V, \eta)$ with basis $\{e_1, \dots, e_N\}$, define the **descendant potential**

$$\mathcal{D}_\Omega(\mathbf{t}; \hbar) := \exp\!\left( \sum_{g \ge 0} \hbar^{2g - 2} \sum_{n \ge 1} \frac{1}{n!} \sum_{\substack{\alpha_1, \dots, \alpha_n \\ d_1, \dots, d_n \ge 0}} \left( \int_{\overline{\mathcal{M}}_{g,n}} \Omega_{g,n}(e_{\alpha_1}, \dots, e_{\alpha_n}) \prod_{i=1}^n \psi_i^{d_i} \right) \prod_{i=1}^n t^{\alpha_i}_{d_i} \right).$$

Weyl-quantizing quadratic Hamiltonians on Givental's symplectic loop space $(\mathcal{H}, \Omega)$ assigns to every $R(z) = \exp(\sum_{k \ge 1} r_k z^k) \in G_+$ a differential operator $\widehat{R} = \exp\bigl(\sum_{k \ge 1} \widehat{r_k z^k}\bigr)$ acting on formal Fock-space partition functions (with quadratic second-order differential terms encoding the edge propagator $V_R(z, w)$).

**Theorem (Givental 2001; Teleman 2012).** For a semisimple CohFT $\Omega = R \cdot (T_R \cdot \omega)$ with normalized idempotent basis $\{\tilde{e}_1, \dots, \tilde{e}_N\}$ and eigenvalues $\Delta_1, \dots, \Delta_N \in \mathbb{C}^\times$, the descendant partition function satisfies Givental's quantization formula

$$\mathcal{D}_\Omega(\mathbf{t}; \hbar) = \widehat{R} \, \prod_{i=1}^N Z_{\mathrm{WK}}\bigl(\mathbf{t}^{(i)}; \sqrt{\Delta_i}\, \hbar\bigr)$$

(up to the canonical genus-$1$ constant factor and dilaton shift $t_1^\alpha \mapsto t_1^\alpha - \delta^\alpha_{\mathbf{1}}$), expressing every semisimple CohFT potential directly in terms of $N$ decoupled copies of the Witten–Kontsevich KdV $\tau$-function.

## Depends on

- [Kontsevich–Manin axioms for a cohomological field theory (CohFT)](cohomological-field-theory-axioms.md)
- [Givental's symplectic loop space and twisted loop group](givental-symplectic-loop-space-and-twisted-loop-group.md)
- [Givental's $R$-matrix and translation actions on cohomological field theories](givental-r-matrix-and-translation-action-on-cohfts.md)
- [Witten's free energy $F(t_0, t_1, \dots)$ and partition function $Z_{\mathrm{WK}}$](../witten-kontsevich-and-kdv/witten-free-energy-and-tau-function.md)

## Proof depends on

- [Kontsevich–Manin axioms for a cohomological field theory (CohFT)](cohomological-field-theory-axioms.md)
- [Givental's symplectic loop space and twisted loop group](givental-symplectic-loop-space-and-twisted-loop-group.md)
- [Givental's $R$-matrix and translation actions on cohomological field theories](givental-r-matrix-and-translation-action-on-cohfts.md)
- [Witten's free energy $F(t_0, t_1, \dots)$ and partition function $Z_{\mathrm{WK}}$](../witten-kontsevich-and-kdv/witten-free-energy-and-tau-function.md)

## Sources

- A. B. Givental, *Gromov–Witten invariants and quantization of quadratic Hamiltonians*, Mosc. Math. J. 1 (2001), §1 and §5, pp. 551–568, [https://doi.org/10.17323/1609-4514-2001-1-4-551-568](https://doi.org/10.17323/1609-4514-2001-1-4-551-568).
- Y.-P. Lee, *Invariance of tautological equations I: conjectures and applications*, J. Eur. Math. Soc. 10 (2008), §2–§3, pp. 399–413, [https://doi.org/10.4171/JEMS/115](https://doi.org/10.4171/JEMS/115).
- C. Teleman, *The structure of 2D semi-simple field theories*, Invent. Math. 188 (2012), §1.4, pp. 532–536, [https://doi.org/10.1007/s00222-011-0352-5](https://doi.org/10.1007/s00222-011-0352-5).
