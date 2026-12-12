# Reading a real solution from a guard set

For a quantifier-free formula $\Phi(x_1,\ldots,x_n)$ over the ordered real field, there are an art gallery instance $(P,g)$ with rational polygon vertices and rational constants $c_i,d_i$ with $c_i>0$ for $1\le i\le n$ such that:

- If $\Phi$ has a real solution, then $P$ has a guard set of size $g$.
- For every guard set $G$ of $P$ of size $g$, there is a real solution $(x_1,\ldots,x_n)$ of $\Phi$ for which $(c_ix_i+d_i,0)\in G$ for every $i$.

The second assertion reads a solution from each such guard set; it does not require that every solution be represented.

## Proof idea

In the bounded arithmetic system the designated variable represents the original coordinate with a positive rational scale. The polygon construction places its guard at that variable's value plus a rational horizontal offset. This changes the translation $d_i$, not the scale $c_i$.

## Depends on

- [The existential theory of the reals as a decision problem](existential-theory-of-the-reals.md)
- [The point-guard art gallery problem](point-guard-problem.md)

## Proof depends on

- [Recovering ETR coordinates from a bounded system](etr-coordinate-recovery.md)
- [Reducing ETR-INV to guarding a simple polygon](etr-inv-to-guards.md)

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, “The Art Gallery Problem is $\exists\mathbb{R}$-complete,” *Journal of the ACM* 69(1), Article 4, §4, proof of Theorem 16 and Lemma 19 (scale), and §5.14, Theorems 54–55 (guard positions and recovery). [Published article](https://doi.org/10.1145/3486220); [arXiv:1704.06969v4](https://arxiv.org/abs/1704.06969v4), §3, proof of Theorem 7 and Lemma 10, and §4.14, Theorems 45–46.
