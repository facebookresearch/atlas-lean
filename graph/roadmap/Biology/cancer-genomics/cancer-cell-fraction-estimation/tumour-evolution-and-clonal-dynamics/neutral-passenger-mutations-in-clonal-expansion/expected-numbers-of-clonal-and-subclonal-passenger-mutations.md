# Expected numbers of clonal and subclonal passenger mutations

Let the cells of a tumour grown from one cell divide at rate $b$ and die at rate $d$, with $0 \le d < b$, let $\delta = d/b$, and let $u$ be a real number (for $0 \le u \le 1$, the probability that a division gives a new passenger). For $z \ge 1$ let $\mu_z$ be the law, in the large-time model, of the eventual cell fraction of a passenger with a surviving lineage that arose beside $z$ other cells, and let $p = 1/(1+\delta)$. For a set $S$ of cell fractions, the *[first-step equations](../../is-first-step-solution.md)* for the expected numbers $m_k$ of passengers whose eventual fraction lies in $S$, conditioned on non-extinction, are

$$m_1 = u(1-\delta)\,\mu_1(S) + m_2, \qquad m_k = \frac{u(1-\delta)}{1+\delta}\,\mu_k(S) + p\,m_{k+1} + (1-p)\,m_{k-1} \quad (k \ge 2), \qquad m_k \to 0 \ (k \to \infty);$$

the expected number of such passengers is $m_1$. For $k \ge 2$ the equations use the probabilities $p$ and $1-p$ that the process without conditioning next divides or loses a cell.

**General form.** For every set $S$ with $\sum_{z \ge 1} \mu_z(S) < \infty$, the equations have a solution, and every solution has $m_1 = \sum_{z \ge 1} u\,\mu_z(S)$.

**Subclonal passengers.** Let $0 < \alpha < 1$. Then $\mu_z\bigl((\alpha, 1)\bigr) = \bigl(1-\alpha(1-\delta)\bigr)^z - \delta^z$ for every natural number $z$, the equations for $S = (\alpha, 1)$ have a solution, and every solution has

$$m_1 = \sum_{z=1}^{\infty} u\Bigl(\bigl(1-\alpha(1-\delta)\bigr)^z - \delta^z\Bigr) = \frac{u\,(1-\alpha)}{(1-\delta)\,\alpha}.$$

**Clonal passengers.** $\mu_z(\{1\}) = \delta^z$ for every natural number $z$, the equations for $S = \{1\}$ have a solution, and every solution has

$$m_1 = \sum_{z=1}^{\infty} u\,\delta^z = \frac{\delta u}{1-\delta}.$$

**Allele-frequency form.** Take the allele frequency of a mutation to be half its cell fraction (heterozygous mutations in a diploid tumour with no copy-number change). For $0 < f < 1/4$, the equations for the cell fractions $x$ with $x/2 \in (f, 1/4)$ have a solution, and every solution has

$$m_1 = \frac{u}{2(1-\delta)}\left(\frac1f - \frac{1}{0.25}\right).$$

For all real $u'$ and $\delta'$, $\frac{u}{2(1-\delta)}\bigl(\frac1f - \frac{1}{0.25}\bigr) = \frac{u'}{2(1-\delta')}\bigl(\frac1f - \frac{1}{0.25}\bigr)$ for every $0 < f < 1/4$ if and only if $u/(1-\delta) = u'/(1-\delta')$: this $1/f$ law determines $u/(1-\delta)$, and pairs $(u, \delta)$ with the same $u/(1-\delta)$ give the same law.

## Remarks

The source's claims beyond the statement above. Bozic, Gerold and Nowak, Results, after Eq. (7): "Interestingly, for $\delta$ close to 1, the number of subclonal mutations with frequency above 50% is approximately equal to the number of clonal passengers collected during tumor progression." On their fits to colorectal tumours (same section): "For MSS cancers, assuming a normal passenger mutation rate in the exome $u = 0.015$ leads to birth-death ratio $\delta = 0.997$."

## Related topics

- [Eventual fraction of a passenger mutation in a birth–death expansion](eventual-fraction-of-a-passenger-mutation-in-a-birth-death-expansion.md): the law $\mu_z$ of the eventual cell fraction, with an atom of mass $\delta^z$ at $1$, and its distribution function.

## Sources

- I. Bozic, J. M. Gerold, M. A. Nowak, "Quantifying clonal and subclonal passenger mutations in cancer evolution", PLoS Computational Biology 12 (2016) e1004731, Results Eqs (5)–(7) and Methods Eqs (37)–(46), <https://doi.org/10.1371/journal.pcbi.1004731> (PMC4734774).
