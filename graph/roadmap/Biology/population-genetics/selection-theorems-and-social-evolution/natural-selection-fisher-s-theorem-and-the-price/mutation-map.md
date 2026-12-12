# Two-locus haploid selection with uniform mutation

Let $A$ be a finite set of $n$
alleles, carried at each of the two loci of a haploid population, $W$ an $A \times A$ matrix
of haplotype fitnesses and $\tau$ a real number. For a pair $z = (x, y)$ of allele-frequency
vectors of the two loci, `mutationMap W τ z` is the pair $(x', y')$ with
$x'_i = (1 - n\tau)\, x_i (W y)_i / (x^\top W y) + \tau$ and
$y'_j = (1 - n\tau)\, y_j (x^\top W)_j / (x^\top W y) + \tau$,
with a quotient by $0$ read as $0$. The quotients are one generation of selection in linkage
equilibrium, the discrete replicator map
`MathlibExt.GameTheory.CoordinationReplicator.replicatorMap W` of the coordination game
$(W, W)$. When $0 \le \tau \le 1/n$, the affine part is mutation of each allele to each other
allele of its locus with probability $\tau$.

## Sources

- introduced here, for the dynamics with mutation, equation (2) of §3.1, of R. Mehta, I. Panageas, G. Piliouras, P. Tetali and V. V. Vazirani, *Mutation, sexual reproduction and survival in dynamic environments*, 8th Innovations in Theoretical Computer Science Conference (ITCS 2017), LIPIcs 67 (2017), 16:1–16:29 (the version read), derived there in Appendix C.8 from mutation to each other allele with probability $\tau$, which is stated there for a positive fitness matrix (§3.1), with $\tau > 0$ in §3.1, $\tau \le 1/n$ in Appendix C.8 and the feasible values $0 \le \tau \le 1/n$ in §7.
