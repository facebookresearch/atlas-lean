# Sum of powers of all square matrices modulo an integer

Fix integers $n>1$, $d>1$ and $k\ge 1$. In the ring $M_d(\mathbb Z/n\mathbb Z)$, form

$$S_{d,k}(n)=\sum_{A\in M_d(\mathbb Z/n\mathbb Z)} A^k.$$

The sum runs over every matrix, including singular ones. The exponent denotes repeated matrix multiplication, not an entrywise power.

Fortuny, Grau, Oller-Marcén and Rúa give the following two cases:

- If $d=2$, $n\equiv 2\pmod 4$, $k>1$ and $k\equiv 0,1,5\pmod 6$, then $S_{d,k}(n)=(n/2)I_2$. Here $n/2$ is the integer half of $n$, reduced modulo $n$, and $I_2$ is the identity matrix.
- Otherwise $S_{d,k}(n)=0$ in $M_d(\mathbb Z/n\mathbb Z)$.

## Depends on

- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md) gives the coefficient ring by taking the ideal $n\mathbb Z$ in $\mathbb Z$.
- [Sum over a finite set](../../sums-and-products-over-finite-sets/sum.md) applies to the additive group of matrices: the $d^2$ entries vary independently over $\mathbb Z/n\mathbb Z$.

## Proof depends on

- For a prime modulus $p$, Proposition 1 recalls the result of Brawley, Carlitz and Levine that the sum vanishes unless both $p$ and $d$ equal two.
- For $M_2(\mathbb F_2)$, Proposition 2 uses $A^8=A^2$ to make the sums periodic from exponent two onward, and evaluates the initial sums to obtain the stated exponent classes.
- Proposition 3 lifts from $p^s$ to $p^{s+1}$ by grouping matrices according to their reduction, and Corollary 1 deduces vanishing at prime powers other than the exceptional prime modulus and size.
- Lemma 2 counts $(n/m)^{d^2}$ lifts of each matrix modulo a divisor $m$ of $n$, so the [Chinese remainder theorem for pairwise comaximal ideals](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md) combines the prime-power sums entrywise with their multiplicities.
- [Power sums of two-by-two matrices modulo two](two-by-two-power-sum-mod-two.md)
- [Lifting a matrix power sum to the next prime power](matrix-power-sum-prime-power-lift.md)
- [Vanishing of matrix power sums at higher prime powers](matrix-power-sum-prime-power-vanishing.md)
- [Reduction of a matrix power sum to a divisor](matrix-power-sum-divisor-reduction.md)

## Expansion

The missing prime-modulus base case is vanishing for every positive exponent when $(p,d)\ne(2,2)$: Proposition 1, p. 2, of arXiv:1505.08132v1 cites Brawley, Carlitz and Levine, Corollary 3.2. The higher-prime-power vanishing page takes that base case as a hypothesis for these pairs, and the source proof of the lift also uses its first-power instance. Proposition 2 supplies the sum at the exceptional pair $(p,d)=(2,2)$, and vanishing at $2^s$ for $d=2$ and $s\ge 2$ follows from the lift without the general base case. The lift still requires the digit decomposition of Lemma 1: each integer matrix with entries in $\{0,\ldots,p^{s+1}-1\}$ has a unique expression $A+p^sB$ with the entries of $A$ in $\{0,\ldots,p^s-1\}$ and those of $B$ in $\{0,\ldots,p-1\}$. For assembly modulo $n$, Lemma 2 gives the weighted component at each prime-power divisor, and the Chinese remainder theorem combines these components entrywise. In the nonzero case $n/2$ is odd, so the weighted component modulo two is the identity, and all odd prime-power components are zero. Their common representative modulo $n$ is $(n/2)I_2$.

## Related results

- [Nonzero power sums over finite rings of characteristic two](https://github.com/facebookresearch/atlas-lean/blob/4159d7f81f1562fc3e9c6542746b943e66725c0f/graph/roadmap/Algebra/big-operators/finite-sums-and-products-in-rings/power-sums-in-characteristic-two/nonzero-power-sums.md) (#42388) treats arbitrary finite unital rings of characteristic two. Its full matrix rings over $\mathbb F_2$ give the overlap $n=2$; the present theorem also treats other moduli, but only full matrix rings over $\mathbb Z/n\mathbb Z$.

## Sources

- P. Fortuny, J. M. Grau, A. M. Oller-Marcén and I. F. Rúa, *On power sums of matrices over a finite commutative ring*, *International Journal of Algebra and Computation* **27** (2017), no. 5, 547–560. DOI: `10.1142/S0218196717500278`; Zbl 1372.15026. Locators for [arXiv:1505.08132v1](https://arxiv.org/abs/1505.08132v1): definition of the sum, p. 1; residue-ring setup and Proposition 1, p. 2; Proposition 2, pp. 2–3; Proposition 3 and Corollary 1, p. 3; Lemma 2, pp. 3–4; Theorem 3 and proof, p. 4.
